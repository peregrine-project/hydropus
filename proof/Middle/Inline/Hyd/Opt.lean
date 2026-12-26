import Middle.Inline.Hyd.Chk
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# The optimiser (not trusted)

The inlining kind `c4`: `simp` and then `dce` on every declaration, in
rounds. **Nothing is proved about this file and nothing has to be**: `Hyd/Chk.lean` checks every declaration that a round gives,
and a declaration that is not accepted keeps its body.

Rules of `simp`:
* copies, projection and `cases` of a known constructor or literal, builtins on literals;
* calls of functions that are small, or used once, and that are not the loop breaker of a recursion cycle;
* join points used once, or small, are copied to their jumps.

After the rounds, a function with a self tail call returns through a join point (`throughJp`).

Details:
* the name of the source variable goes into the `binderName` of the target (the hint of the checker);
* it runs before `wrapDs`, so a closure of a builtin is a partial application of the builtin itself;
* two rules that change no count on the corpus are left out: applications of known closures, and `cases` of a value whose tag
  an enclosing `cases` has fixed.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Opt

open LcnfProof.Impure

abbrev C := Code .impure
abbrev A := Arg .impure
abbrev D := Decl .impure
abbrev V := LetValue .impure

/-- What the optimiser knows about a target variable. -/
inductive Fact where
  | ctor (i : CtorInfo) (as : List A)
  | lit (l : LitValue)

def Fact.tag? : Fact → Option Nat
  | .ctor i _ => some i.cidx
  | .lit l => tagOf (litVal l)

/-- The literals that the arguments are known to be. -/
def litArgs (K : FVarId → Option Fact) : List A → Option (List IVal)
  | [] => some []
  | .fvar x :: l => match K x with
    | some (.lit v) => (litArgs K l).map (litVal v :: ·)
    | _ => none
  | _ :: _ => none

structure Opts where
  /-- functions that are not recursive are inlined up to the size `small` -/
  inl : Bool := true
  /-- functions with one occurrence are inlined -/
  once : Bool := true
  /-- join points are copied to their jumps, if used once or small -/
  jps : Bool := true
  /-- builtins on literals are evaluated -/
  fold : Bool := true
  /-- a cycle keeps one function that is not inlined; off: no function on a cycle is inlined -/
  breakers : Bool := true
  small : Nat := 12
  jpSmall : Nat := 5
  /-- the third round is the last one that changes a program of the corpus -/
  rounds : Nat := 3
  deriving Inhabited

/-! ## Sizes and occurrences -/

def altCode : Alt .impure → C
  | .alt _ _ c _ => c
  | .ctorAlt _ c _ => c
  | .default c => c

def altWith : Alt .impure → C → Alt .impure
  | .alt n ps _ h, c => .alt n ps c h
  | .ctorAlt i _ h, c => .ctorAlt i c h
  | .default _, c => .default c

partial def size : C → Nat
  | .let _ k => size k + 1
  | .jp d k => size d.value + size k
  | .cases cs => cs.alts.foldl (fun n a => n + size (altCode a)) 1
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => size k + 1
  | .return _ | .unreach _ => 0
  | _ => 1

partial def returns : C → Nat
  | .let _ k => returns k
  | .jp d k => returns d.value + returns k
  | .cases cs => cs.alts.foldl (fun n a => n + returns (altCode a)) 0
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => returns k
  | .return _ => 1
  | _ => 0

partial def jumps (j : FVarId) : C → Nat
  | .let _ k => jumps j k
  | .jp d k => jumps j d.value + jumps j k
  | .cases cs => cs.alts.foldl (fun n a => n + jumps j (altCode a)) 0
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => jumps j k
  | .jmp i _ => if i == j then 1 else 0
  | _ => 0

/-- The functions that the code calls or closes over, with repetitions. -/
partial def callees : C → List Name
  | .let d k => match d.value with
    | .fap f _ _ | .pap f _ _ => f :: callees k
    | _ => callees k
  | .jp d k => callees d.value ++ callees k
  | .cases cs => cs.alts.toList.flatMap fun a => callees (altCode a)
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => callees k
  | _ => []

/-! ## The program -/

structure G where
  o : Opts
  root : Name
  P : IProg
  prog : Std.HashMap Name D
  /-- functions that are not inlined because of recursion -/
  recs : Std.HashSet Name
  occ : Std.HashMap Name Nat
  /-- the size of a function with the small functions that will be inlined in it -/
  wt : Std.HashMap Name Nat

def bodyOf (g : G) (f : Name) : Option (D × C) := match g.prog[f]? with
  | some d => match d.value with
    | .code b => some (d, b)
    | _ => none
  | none => none

partial def reach (succ : Name → List Name) : List Name → Std.HashSet Name → Std.HashSet Name
  | [], s => s
  | f :: fs, s => if s.contains f then reach succ fs s else reach succ (succ f ++ fs) (s.insert f)

/-- The loop breakers: as long as a cycle is left, its largest function is taken out, so that a small wrapper on a cycle
can still be inlined. -/
partial def breakers (names : List (Name × Nat)) (succ : Name → List Name) (cut : Std.HashSet Name) : Std.HashSet Name :=
  let next (f : Name) := (succ f).filter (!cut.contains ·)
  let cyc := names.filter fun (f, _) => !cut.contains f && (reach next (next f) {}).contains f
  match cyc with
  | [] => cut
  | c :: cs => breakers cyc succ (cut.insert (cs.foldl (fun m x => if x.2 > m.2 then x else m) c).1)

/-- `G.wt`: without the callees in the count, a chain of small functions that each call the next one twice doubles at every
step. -/
partial def weightsOf (small : Nat) (size : Name → Nat) (calls : Name → List Name) (cut : Std.HashSet Name) (f : Name) :
    StateM (Std.HashMap Name Nat) Nat := do
  if let some w := (← get)[f]? then return w
  let mut w := size f
  for h in calls f do
    if !cut.contains h then
      let wh ← weightsOf small size calls cut h
      if wh ≤ small then w := w + (wh - 1)
  modify (·.insert f w)
  return w

def mkG (o : Opts) (root : Name) (P : IProg) (ds : Array D) : G := Id.run do
  let prog : Std.HashMap Name D := ds.foldl (fun m d => if m.contains d.name then m else m.insert d.name d) {}
  let mut occ : Std.HashMap Name Nat := {}
  let mut callM : Std.HashMap Name (List Name) := {}
  for d in ds do
    if let .code b := d.value then
      let cs := callees b
      for f in cs do occ := occ.insert f (occ.getD f 0 + 1)
      callM := callM.insert d.name (cs.filter prog.contains)
  let calls := fun f => callM.getD f []
  let succM : Std.HashMap Name (List Name) := callM.fold (fun m f l => m.insert f l.eraseDups) {}
  let succ := fun f => succM.getD f []
  let sizes := ds.toList.map fun d => (d.name, match d.value with | .code b => size b | _ => 0)
  let self := sizes.foldl (fun (s : Std.HashSet Name) (f, _) => if (succ f).contains f then s.insert f else s) {}
  let recs := if o.breakers then breakers sizes succ self else
    sizes.foldl (fun s (f, _) => if (reach succ (succ f) {}).contains f then s.insert f else s) self
  let sizeM : Std.HashMap Name Nat := sizes.foldl (fun m (f, n) => m.insert f n) {}
  let wt := ((sizes.forM fun (f, _) => discard (weightsOf o.small (fun f => sizeM.getD f 0) calls recs f)).run {}).2
  return { o, root, P, prog, recs, occ, wt }

/-! ## The simplifier -/

/-- Where a `return` goes: out of the function, to a join point, or to a stored continuation. -/
inductive Kont where
  | ret
  | jmp (j : FVarId)
  | bind (i : Nat)
  deriving Inhabited

inductive JRef where
  | out (j : FVarId)
  | copy (i : Nat)
  deriving Inhabited

structure Env where
  σ : Std.HashMap FVarId A := {}
  K : Std.HashMap FVarId Fact := {}
  J : Std.HashMap FVarId JRef := {}
  κ : Kont := .ret
  depth : Nat := 0
  deriving Inhabited

/-- Stored code: the body of a join point, or the rest after an inlined call (one parameter). -/
structure Susp where
  ps : Array FVarId
  body : C
  env : Env
  /-- the size with the copies that the body's own jumps make -/
  w : Nat := 0
  deriving Inhabited

structure S where
  next : Nat := 0
  susp : Array Susp := #[]
  budget : Nat := 0
  /-- functions with one occurrence that were inlined in this round -/
  once : Std.HashSet Name := {}
  /-- what copies of small functions may still add to the program, over all rounds -/
  grow : Nat := 0

abbrev M := ReaderT G (StateM S)

def fresh : M FVarId := modifyGet fun s => (⟨.num `_hi s.next⟩, { s with next := s.next + 1 })

def sArg (e : Env) : A → A
  | .fvar x => e.σ.getD x (.fvar x)
  | a => a

def sVar (e : Env) (x : FVarId) : FVarId := match e.σ[x]? with
  | some (.fvar y) => y
  | _ => x

def suspend (u : Susp) : M Nat := modifyGet fun s => (s.susp.size, { s with susp := s.susp.push u })

/-- The size of the code after its jumps to stored join points have been replaced by copies. -/
partial def weight (e : Env) (s : S) : C → Nat
  | .let _ k => weight e s k + 1
  | .jp d k => weight e s d.value + weight e s k
  | .cases cs => cs.alts.foldl (fun n a => n + weight e s (altCode a)) 1
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => weight e s k + 1
  | .jmp j _ => match e.J[j]? with
    | some (.copy i) => max 1 (s.susp[i]!).w
    | _ => 1
  | .return _ => match e.κ with
    | .bind i => (s.susp[i]!).w
    | _ => 0
  | .unreach _ => 0
  | _ => 1

/-- The fact, if the options allow its use. -/
def Env.fact (e : Env) (x : FVarId) : Option Fact := e.K[x]?

def erasedLet (y : FVarId) (src : FVarId) (ty : Lean.Expr) : LetDecl .impure :=
  { fvarId := y, binderName := src.name, type := ty, value := .erased }

/-- The literal of a builtin's result, in the type of the variable that gets it. -/
def resLit (ty : Lean.Expr) (n : Nat) : Option LitValue :=
  if ty == ImpureType.uint8 && n < 256 then some (.uint8 n.toUInt8)
  else if (ty == ImpureType.object || ty == ImpureType.tobject || ty == ImpureType.tagged) && n < 2 ^ 32 then some (.nat n)
  else none

mutual

partial def simp (e : Env) (c : C) : M C := do
  match c with
  | .let d k => simpLet e d k
  | .jp d k =>
    let o := (← read).o
    let n := jumps d.fvarId k
    if n == 0 then return ← simp e k
    let v := d.value
    let dup : Bool := match e.κ with
      | .bind _ => returns v == 0
      | _ => true
    let w := weight e (← get) v
    if o.jps && (n == 1 || w ≤ o.jpSmall && dup) then
      let i ← suspend ⟨d.params.map (·.fvarId), v, e, w⟩
      return ← simp { e with J := e.J.insert d.fvarId (.copy i) } k
    let j' ← fresh
    let (e', ps') ← bindPs e d.params
    let v' ← simp e' v
    let k' ← simp { e with J := e.J.insert d.fvarId (.out j') } k
    return .jp (.mk j' d.fvarId.name ps' d.type v') k'
  | .jmp j as =>
    let as' := as.map (sArg e)
    match e.J[j]? with
    | some (.out j') => return .jmp j' as'
    | some (.copy i) =>
      let u := (← get).susp[i]!
      -- a parameter bound to an erased argument needs a variable
      let mut e' := { u.env with K := e.K }
      let mut pre := []
      for (p, a) in u.ps.toList.zip as'.toList do
        match a with
        | .fvar _ => e' := { e' with σ := e'.σ.insert p a }
        | _ =>
          let x ← fresh
          pre := pre ++ [erasedLet x p ImpureType.object]
          e' := { e' with σ := e'.σ.insert p (.fvar x) }
      let b ← simp e' u.body
      return pre.foldr (fun d k => Code.let d k) b
    | none => return .jmp j as'
  | .cases cs =>
    let x := sVar e cs.discr
    if let some t := (e.fact x).bind Fact.tag? then
      if let some b := altForTag cs.alts.toList t then return ← simp e b
    let alts ← cs.alts.mapM fun a => return altWith a (← simp e (altCode a))
    return .cases (.mk cs.typeName cs.resultType x alts)
  | .return y =>
    let y' := sVar e y
    match e.κ with
    | .ret => return .return y'
    | .jmp j => return .jmp j #[.fvar y']
    | .bind i =>
      let u := (← get).susp[i]!
      simp { u.env with K := e.K, σ := u.env.σ.insert u.ps[0]! (.fvar y') } u.body
  | .uset x i y k _ => return .uset (sVar e x) i (sVar e y) (← simp { e with K := {} } k)
  | .sset x i n y t k _ => return .sset (sVar e x) i n (sVar e y) t (← simp { e with K := {} } k)
  | c => return c

partial def bindPs (e : Env) (ps : Array (Param .impure)) : M (Env × Array (Param .impure)) := do
  let mut e := e
  let mut out := #[]
  for p in ps do
    let y ← fresh
    e := { e with σ := e.σ.insert p.fvarId (.fvar y) }
    out := out.push { p with fvarId := y, binderName := p.fvarId.name }
  return (e, out)

/-- `let d := v` with `v` already translated; `kv` is what is known about it. -/
partial def emit (e : Env) (d : LetDecl .impure) (v : V) (k : C) (kv : Option Fact := none) : M C := do
  let y ← fresh
  let e' := { e with σ := e.σ.insert d.fvarId (.fvar y) }
  let e' := match kv with
    | some kv => { e' with K := e'.K.insert y kv }
    | none => e'
  return .let { d with fvarId := y, binderName := d.fvarId.name, value := v } (← simp e' k)

/-- `x` is `y`. -/
partial def aliasK (e : Env) (x y : FVarId) (k : C) : M C := simp { e with σ := e.σ.insert x (.fvar y) } k

partial def simpLet (e : Env) (d : LetDecl .impure) (k : C) : M C := do
  match d.value with
  | .lit l => emit e d (.lit l) k (some (.lit l))
  | .erased => emit e d .erased k
  | .fvar f as =>
    let f' := sVar e f
    let as' := as.map (sArg e)
    if as'.isEmpty then aliasK e d.fvarId f' k else emit e d (.fvar f' as') k
  | .ctor i as _ =>
    let as' := as.map (sArg e)
    emit e d (.ctor i as') k (some (.ctor i as'.toList))
  | .oproj i x _ =>
    let x' := sVar e x
    match e.fact x' with
    | some (.ctor _ as) =>
      match as[i]? with
      | some (.fvar y) => aliasK e d.fvarId y k
      | some _ => emit e d .erased k
      | none => emit e d (.oproj i x') k
    | _ => emit e d (.oproj i x') k
  | .uproj i x _ => emit e d (.uproj i (sVar e x)) k
  | .sproj i n x _ => emit e d (.sproj i n (sVar e x)) k
  | .pap f as _ => emit e d (.pap f (as.map (sArg e))) k
  | .fap f as _ => call e d f (as.map (sArg e)) k
  | v => emit e d v k

/-- `let d := f as; k` with translated arguments. -/
partial def call (e : Env) (d : LetDecl .impure) (f : Name) (as : Array A) (k : C) : M C := do
  let g ← read
  match bodyOf g f with
  | none =>
    if g.prog.contains f || !g.o.fold then return ← emit e d (.fap f as) k
    match g.P.prim? f, litArgs e.fact as.toList with
    | some (_, h), some vs =>
      match (h vs : Option IVal) with
      | some (.num n) =>
        match resLit d.type n with
        | some l => emit e d (.lit l) k (some (.lit l))
        | none => emit e d (.fap f as) k
      | _ => emit e d (.fap f as) k
    | _, _ => emit e d (.fap f as) k
  | some (dd, b) =>
    let sz := size b
    let s ← get
    let one := g.o.once && g.occ.getD f 0 == 1 && !s.once.contains f
    -- a copy of up to 4 instructions is not larger than the call and its counts
    let cost := if one then 0 else g.wt.getD f sz - 4
    if !g.recs.contains f && f != g.root && dd.params.size == as.size && e.depth < 12 &&
        (one || g.o.inl && g.wt.getD f sz ≤ g.o.small && cost ≤ s.grow) && s.budget ≥ sz then
      set { s with budget := s.budget - sz, grow := s.grow - cost, once := if one then s.once.insert f else s.once }
      return ← inlineK e d dd b as k
    emit e d (.fap f as) k

partial def inlineK (e : Env) (d : LetDecl .impure) (dd : D) (b : C) (as : Array A) (k : C) : M C := do
  let mut pre := []
  let mut σ : Std.HashMap FVarId A := {}
  for (p, a) in dd.params.toList.zip as.toList do
    match a with
    | .fvar _ => σ := σ.insert p.fvarId a
    | _ =>
      let x ← fresh
      pre := pre ++ [erasedLet x p.fvarId p.type]
      σ := σ.insert p.fvarId (.fvar x)
  let eb : Env := { e with σ := σ, J := {}, depth := e.depth + 1 }
  let tail : Bool := match k with
    | .return z => z == d.fvarId
    | _ => false
  let r ← if tail then simp { eb with κ := e.κ } b
    else if returns b ≤ 1 then do
      let i ← suspend ⟨#[d.fvarId], k, e, weight e (← get) k⟩
      simp { eb with κ := .bind i } b
    else do
      let j ← fresh
      let y ← fresh
      let k' ← simp { e with σ := e.σ.insert d.fvarId (.fvar y) } k
      let b' ← simp { eb with κ := .jmp j } b
      pure (.jp (.mk j d.fvarId.name #[⟨y, d.fvarId.name, d.type, false⟩] d.type k') b')
  return pre.foldr (fun d k => Code.let d k) r

end

/-! ## Dead code -/

/-- A value that can be left out: it cannot run forever. -/
def pureV (g : G) : V → Bool
  | .ctor .. | .pap .. | .lit .. | .erased | .oproj .. | .uproj .. | .sproj .. => true
  | .fvar _ as => as.isEmpty
  | .fap f _ _ => !g.prog.contains f && (g.P.prim? f).isSome
  | _ => false

abbrev Uses := Std.HashSet FVarId

partial def dce (g : G) (dead : Std.HashMap FVarId (Array Bool)) : C → C × Uses
  | .let d k =>
    let (k', u) := dce g dead k
    if pureV g d.value && !u.contains d.fvarId then (k', u)
    else (.let d k', (lvVars d.value).foldl (·.insert ·) u)
  | .jp d k =>
    let (v', uv) := dce g dead d.value
    let keep := d.params.map fun p => uv.contains p.fvarId
    let (k', uk) := dce g (dead.insert d.fvarId keep) k
    if !uk.contains d.fvarId then (k', uk)
    else
      let ps := (d.params.zip keep).filterMap fun (p, b) => if b then some p else none
      (.jp (.mk d.fvarId d.binderName ps d.type v') k', uv.fold (·.insert ·) uk)
  | .cases cs =>
    let (alts, u) := cs.alts.foldl (fun (as, u) a =>
      let (c, u') := dce g dead (altCode a)
      (as.push (altWith a c), u'.fold (·.insert ·) u)) (#[], ({} : Uses).insert cs.discr)
    (.cases (cs.updateAlts alts), u)
  | .jmp j as =>
    let as' := match dead[j]? with
      | some m => (as.zip m).filterMap fun (a, b) => if b then some a else none
      | none => as
    (.jmp j as', (argVars as').foldl (·.insert ·) (({} : Uses).insert j))
  | .return x => (.return x, ({} : Uses).insert x)
  | .uset x i y k _ => let (k', u) := dce g dead k; (.uset x i y k', (u.insert x).insert y)
  | .sset x i n y t k _ => let (k', u) := dce g dead k; (.sset x i n y t k', (u.insert x).insert y)
  | c => (c, {})

/-! ## One round -/

def simpDecl (d : D) : M D := do
  match d.value with
  | .code b =>
    let (e, ps) ← bindPs {} d.params
    modify fun s => { s with susp := #[], budget := 400 + 4 * size b }
    let b' ← simp e b
    return { d with params := ps, value := .code (dce (← read) {} b').1 }
  | _ => return d

def progSize (ds : Array D) : Nat := ds.foldl (fun n d => match d.value with
  | .code b => n + size b
  | _ => n) 0

def prune (root : Name) (ds : Array D) : Array D :=
  let m : Std.HashMap Name D := ds.foldl (fun m d => if m.contains d.name then m else m.insert d.name d) {}
  let r := reach (fun f => match m[f]? with
    | some d => match d.value with
      | .code b => (callees b).eraseDups
      | _ => []
    | none => []) [root] {}
  ds.filter fun d => r.contains d.name

/-! ## Self tail calls -/

/-- Whether the code contains `let x := self as; return x`. -/
partial def selfTail (self : Name) : C → Bool
  | .let d k => (match d.value, k with
      | .fap f _ _, .return x => f == self && x == d.fvarId
      | _, _ => false) || selfTail self k
  | .jp d k => selfTail self d.value || selfTail self k
  | .cases cs => cs.alts.any fun a => selfTail self (altCode a)
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => selfTail self k
  | _ => false

/-- Every `return` becomes a jump to `j`. -/
partial def retJmp (j : FVarId) : C → C
  | .let d k => .let d (retJmp j k)
  | .jp d k => .jp (.mk d.fvarId d.binderName d.params d.type (retJmp j d.value)) (retJmp j k)
  | .cases cs => .cases (cs.updateAlts (cs.alts.map fun a => altWith a (retJmp j (altCode a))))
  | .return x => .jmp j #[.fvar x]
  | c => c

/-- A function with a self tail call returns through a join point. The emitter with counts makes a jump of a direct self tail
call without a change of a count behind it, and its proof excludes that form (`codeOK`, `PureVeir/Proof/RcRlink/LinkR.lean`).
Through the join point the emitter leaves the call, and the pass on the finished function makes the jump. -/
def throughJp (d : D) : Option D :=
  match d.value with
  | .code b =>
    if selfTail d.name b then
      let j : FVarId := ⟨.num `_ht 0⟩
      let y : FVarId := ⟨.num `_ht 1⟩
      some { d with value := .code (.jp (.mk j j.name #[⟨y, y.name, ImpureType.tobject, false⟩] d.type (.return y)) (retJmp j b)) }
    else none
  | _ => none

/-- The new declarations of the functions that `root` reaches. -/
def round (o : Opts) (root : Name) (P : IProg) (ds : Array D) (s : S) : Array D × S :=
  let ds := prune root ds
  (ds.mapM simpDecl).run (mkG o root P ds) |>.run { s with once := {} }

end Middle.Inline.Hyd.Opt
