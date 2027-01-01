import Middle.Inline.Dpe.Defs
import Middle.Inline.Hyd.Defs
import Middle.Inline.Hyd.Fast.Scope
import Middle.Inline.Pass.Keep

/-!
# Dead parameters and equal functions: the tables and the targets

Nothing is proved about this file and nothing has to be: `dpeWith` checks what it gives.

**Dead parameters.** A parameter is dead if the body uses it only in arguments that go, or in `let`s without an effect whose variable is dead. `solve` starts with
all parameters dead and takes out those that are used, until nothing changes; only the callers of a changed function are looked at again. So a
parameter that a group of functions only passes around is found dead. At least one parameter of a function stays.

**Equal functions.** `classes` starts with the functions of the same form, where the names of called functions do not count, and splits a class as long as two of its functions call functions of
different classes. The names of variables count: `canon` numbers them in the order of the text, for the comparison.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Dpe

open LcnfProof.Impure
open Middle.Inline.Hyd (Opt.altCode Opt.altWith Opt.callees Opt.prune)

abbrev Ds := Array (Decl .impure)
abbrev Vars := Std.HashSet FVarId

/-! ## Dead parameters -/

/-- For each function, which parameters are used. -/
abbrev Used := Std.HashMap Name (Array Bool)

/-- `true` for the places that stay, up to the last one that goes. -/
def keepOf (u : Array Bool) : List Bool := (u.toList.reverse.dropWhile id).reverse

/-- The arguments that stay. -/
def staying (U : Used) (pap : Bool) (f : Name) (as : Array Ar) : Array Ar := match U[f]? with
  | some u => let m := keepOf u; if pap && as.size < m.length then as else (keepL m as.toList).toArray
  | none => as

def addArgs (s : Vars) (as : Array Ar) : Vars := as.foldl (fun s a => match a with | .fvar x => s.insert x | _ => s) s

def addV (U : Used) (s : Vars) : LV → Vars
  | .ctor _ as _ => addArgs s as
  | .oproj _ x _ | .uproj _ x _ | .sproj _ _ x _ => s.insert x
  | .fap f as _ => addArgs s (staying U false f as)
  | .pap f as _ => addArgs s (staying U true f as)
  | .fvar x as => addArgs (s.insert x) as
  | _ => s

/-- A `let` that can be left out: it calls no function of the program. -/
def noCall (prim : Name → Bool) : LV → Bool
  | .ctor .. | .pap .. | .lit .. | .erased | .oproj .. | .uproj .. | .sproj .. => true
  | .fap f _ _ => prim f
  | _ => false

/-- The used variables of the code, and the `let`s that nothing uses. -/
partial def usedC (prim : Name → Bool) (U : Used) (s : Vars × List FVarId) : Cd → Vars × List FVarId
  | .let d k =>
    let s := usedC prim U s k
    if noCall prim d.value && !s.1.contains d.fvarId then (s.1, d.fvarId :: s.2) else (addV U s.1 d.value, s.2)
  | .jp d k => usedC prim U (usedC prim U s k) d.value
  | .jmp _ as => (addArgs s.1 as, s.2)
  | .cases cs => cs.alts.foldl (fun s a => usedC prim U s (Opt.altCode a)) (s.1.insert cs.discr, s.2)
  | .return x => (s.1.insert x, s.2)
  | .uset x _ y k _ | .sset x _ _ y _ k _ => let s := usedC prim U s k; ((s.1.insert x).insert y, s.2)
  | _ => s

def bodyOf (d : Decl .impure) : Option Cd := match d.value with
  | .code b => some b
  | _ => none

/-- The functions of `todo` are looked at again. -/
partial def solve (prim : Name → Bool) (prog : Std.HashMap Name (Decl .impure)) (callers : Std.HashMap Name (List Name)) : List Name → Std.HashSet Name → Used → Used
  | [], _, U => U
  | f :: todo, inTodo, U =>
    let inTodo := inTodo.erase f
    match prog[f]?, U[f]? with
    | some d, some u => match bodyOf d with
      | some b =>
        let (s, _) := usedC prim U ({}, []) b
        let u' := (d.params.zip u).map fun (p, b) => b || s.contains p.fvarId
        if u' == u then solve prim prog callers todo inTodo U else
          let (todo, inTodo) := (callers.getD f List.nil).foldl (fun (t, i) g => if i.contains g then (t, i) else (g :: t, i.insert g)) (todo, inTodo)
          solve prim prog callers todo inTodo (U.insert f u')
      | none => solve prim prog callers todo inTodo U
    | _, _ => solve prim prog callers todo inTodo U

def usedOf (prim : Name → Bool) (root : Name) (ds : Ds) : Used :=
  let prog : Std.HashMap Name (Decl .impure) := ds.foldl (fun m d => m.insertIfNew d.name d) {}
  let fs := ds.toList.map (·.name)
  let calls := ds.toList.map fun d => (d.name, ((bodyOf d).map Opt.callees).getD [] |>.eraseDups)
  let callers : Std.HashMap Name (List Name) := calls.foldl (fun m (f, gs) => gs.foldl (fun m g => m.insert g (f :: m.getD g List.nil)) m) {}
  let U : Used := ds.foldl (fun m d => m.insertIfNew d.name (d.params.map fun _ => d.name == root || (bodyOf d).isNone)) {}
  let U := solve prim prog callers fs (Std.HashSet.ofList fs) U
  -- a function keeps a parameter
  let bare := fs.filter fun f => match U[f]? with | some u => u.size > 0 && u.all (!·) | none => false
  if bare.isEmpty then U else
    let U := bare.foldl (fun U f => U.insert f ((U.getD f #[]).modify ((U.getD f #[]).size - 1) fun _ => true)) U
    solve prim prog callers fs (Std.HashSet.ofList fs) U

/-! ### The target -/

def putV (T : Std.HashMap Name Entry) : LV → LV
  | .fap f as h => match T[f]? with
    | some e => .fap e.name (keepL e.keep as.toList).toArray h
    | none => .fap f as h
  | .pap f as h => match T[f]? with
    | some e => if e.keep.length ≤ as.size then .pap e.name (keepL e.keep as.toList).toArray h else .pap f as h
    | none => .pap f as h
  | v => v

partial def putC (T : Std.HashMap Name Entry) (D : Vars) : Cd → Cd
  | .let d k => if D.contains d.fvarId then putC T D k else .let { d with value := putV T d.value } (putC T D k)
  | .jp d k => .jp (.mk d.fvarId d.binderName d.params d.type (putC T D d.value)) (putC T D k)
  | .cases cs => .cases (cs.updateAlts (cs.alts.map fun a => Opt.altWith a (putC T D (Opt.altCode a))))
  | .uset x i y k h => .uset x i y (putC T D k) h
  | .sset x i o y t k h => .sset x i o y t (putC T D k) h
  | c => c

def putD (T : Std.HashMap Name Entry) (D : List FVarId) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (putC T (Std.HashSet.ofList D) b)
    | v => v }

/-- The table for dead parameters, and the target. The functions of `K` get no version and stay. -/
def dpeOf (K : Passes.Keep) (prim : Name → Bool) (root : Name) (ds : Ds) : Table × Ds :=
  let U := usedOf prim root (Opt.prune root (Passes.others K ds))
  let T : Table := ds.toList.filterMap fun d => match U[d.name]?, bodyOf d with
    | some u, some b => if u.all id then none else
      some { fn := d.name, name := .str d.name "_dp", keep := keepOf u,
             dead := ((d.params.zip u).toList.filterMap fun (p, b) => if b then none else some p.fvarId) ++ (usedC prim U ({}, []) b).2 }
    | _, _ => none
  let M : Std.HashMap Name Entry := T.foldl (fun m e => m.insertIfNew e.fn e) {}
  let dead (d : Decl .impure) := (M[d.name]?.map (·.dead)).getD []
  let old := ds.map fun d => if K.contains d.name then d else putD M (dead d) d
  let new := old.filterMap fun d => M[d.name]?.map fun e => { d with name := e.name, params := (keepL e.keep d.params.toList).toArray }
  (T, old ++ new)

/-- **Dead parameters are removed.** -/
def dpeDs (K : Passes.Keep) (root : Name) (pr : Middle.M4.Prims) (ds : Ds) : Ds :=
  let r := dpeOf K (fun f => (pr f).isSome) root ds
  if r.1.isEmpty then ds else dpeWith r.1 pr ds r.2

/-! ## Equal functions -/

/-- The variables are numbered in the order of the text. The map is persistent: `canonC` keeps it while it goes through the rest, and a `Std.HashMap` would
be copied at each binder. -/
structure Num where
  next : Nat := 0
  σ : Hyd.Fast.PM FVarId Nat := .empty
  /-- the binders keep the name of the source variable, the hint of `Hyd.chkDecl` -/
  hint : Bool := false

def Num.name (n : Num) (x : FVarId) : Name := if n.hint then x.name else .anonymous

def Num.bind (n : Num) (x : FVarId) : Num := { n with next := n.next + 1, σ := n.σ.insert x n.next }
def Num.get (n : Num) (x : FVarId) : FVarId := match n.σ.get x with
  | some i => ⟨.num `_eq i⟩
  | none => x
def Num.arg (n : Num) : Ar → Ar
  | .fvar x => .fvar (n.get x)
  | a => a
def Num.param (n : Num) (p : Param .impure) : Param .impure := { p with fvarId := n.get p.fvarId, binderName := n.name p.fvarId }

def Num.val (n : Num) : LV → LV
  | .ctor i as h => .ctor i (as.map n.arg) h
  | .oproj i x h => .oproj i (n.get x) h
  | .uproj i x h => .uproj i (n.get x) h
  | .sproj i o x h => .sproj i o (n.get x) h
  | .fap f as h => .fap f (as.map n.arg) h
  | .pap f as h => .pap f (as.map n.arg) h
  | .fvar x as => .fvar (n.get x) (as.map n.arg)
  | v => v

/-- The code with the variables numbered. -/
partial def canonC (n : Num) : Cd → StateM Nat Cd
  | .let d k => do
    let v := n.val d.value
    let n := { n with next := ← modifyGet fun i => (i, i + 1) }.bind d.fvarId
    return .let { fvarId := n.get d.fvarId, binderName := n.name d.fvarId, type := d.type, value := v } (← canonC n k)
  | .jp d k => do
    let ps ← d.params.mapM fun p => return (p, ← modifyGet fun i => (i, i + 1))
    let nb := ps.foldl (fun n (p, i) => { n with next := i }.bind p.fvarId) n
    let v ← canonC nb d.value
    let n := { n with next := ← modifyGet fun i => (i, i + 1) }.bind d.fvarId
    return .jp (.mk (n.get d.fvarId) (n.name d.fvarId) (d.params.map nb.param) d.type v) (← canonC n k)
  | .jmp j as => return .jmp (n.get j) (as.map n.arg)
  | .cases cs => do
    let alts ← cs.alts.mapM fun a => return Opt.altWith a (← canonC n (Opt.altCode a))
    return .cases (.mk .anonymous cs.resultType (n.get cs.discr) alts)
  | .return x => return .return (n.get x)
  | .uset x i y k h => return .uset (n.get x) i (n.get y) (← canonC n k) h
  | .sset x i o y t k h => return .sset (n.get x) i o (n.get y) t (← canonC n k) h
  | c => return c

/-- The declaration with its variables numbered. -/
def canon (hint : Bool) (d : Decl .impure) : Decl .impure := match d.value with
  | .code b =>
    let n := d.params.foldl (fun (n : Num) p => n.bind p.fvarId) { hint }
    { d with params := d.params.map n.param, value := .code (canonC n b |>.run' n.next) }
  | _ => d

/-- The called functions get the names of their classes. -/
partial def nameC (cl : Name → Name) : Cd → Cd
  | .let d k => .let { d with value := match d.value with
      | .fap f as h => .fap (cl f) as h
      | .pap f as h => .pap (cl f) as h
      | v => v } (nameC cl k)
  | .jp d k => .jp (.mk d.fvarId d.binderName d.params d.type (nameC cl d.value)) (nameC cl k)
  | .cases cs => .cases (cs.updateAlts (cs.alts.map fun a => Opt.altWith a (nameC cl (Opt.altCode a))))
  | .uset x i y k h => .uset x i y (nameC cl k) h
  | .sset x i o y t k h => .sset x i o y t (nameC cl k) h
  | c => c

/-- The first function of each class, for the functions of one form. A class is split until all its functions call functions of the same classes. -/
partial def classes (fs : List (Name × List Name)) (cl : Std.HashMap Name Name) : Std.HashMap Name Name :=
  let (cl', _) := fs.foldl (fun (q : Std.HashMap Name Name × Std.HashMap (Name × List Name) Name) (f, gs) =>
    let key := (cl.getD f f, gs.map fun g => cl.getD g g)
    match q.2[key]? with
    | some r => (q.1.insert f r, q.2)
    | none => (q.1.insert f f, q.2.insert key f)) ({}, {})
  if fs.all fun (f, _) => cl'[f]? == cl[f]? then cl else classes fs cl'

/-- The table for equal functions. -/
def dupOf (root : Name) (ds : Ds) : Table :=
  let ds := (Opt.prune root ds).map (canon false)
  let known : Std.HashSet Name := Std.HashSet.ofList (ds.toList.map (·.name))
  let fs := ds.toList.filterMap fun d => match d.value with
    | .code b => if d.name == root || d.params.isEmpty then none else some (d.name, d, b)
    | _ => none
  -- the form: the parameters and the body, where a called function of the program has no name
  let form (d : Decl .impure) (b : Cd) := (d.params.map (·.type), d.params.map (·.fvarId), d.type, nameC (fun g => if known.contains g then `_ else g) b)
  let (cl, _) := fs.foldl (fun (q : Std.HashMap Name Name × List (UInt64 × Array Lean.Expr × Array FVarId × Lean.Expr × Cd × Name)) (f, d, b) =>
    let k := form d b
    let h := hash (Opt.callees k.2.2.2) |>.toNat.toUInt64
    match q.2.find? fun (h', a, b, c, e, _) => h == h' && a == k.1 && b == k.2.1 && c == k.2.2.1 && e == k.2.2.2 with
    | some (_, _, _, _, _, r) => (q.1.insert f r, q.2)
    | none => (q.1.insert f f, (h, k.1, k.2.1, k.2.2.1, k.2.2.2, f) :: q.2)) ({}, [])
  let cl := classes (fs.map fun (f, _, b) => (f, (Opt.callees b).filter known.contains)) cl
  fs.filterMap fun (f, _, _) => match cl[f]? with
    | some g => if g == f then none else some { fn := f, name := g }
    | none => none

/-- The numbered forms of the functions in the table and of those that take their places. -/
def numbered (T : Table) (ds : Ds) : Std.HashMap Name (Decl .impure) :=
  let S : Std.HashSet Name := T.foldl (fun s e => (s.insert e.fn).insert e.name) {}
  ds.foldl (fun m d => if S.contains d.name then m.insertIfNew d.name (canon true d) else m) {}

/-- **Equal functions are merged**, if `good` holds for the result: the calls of two functions with data of different types become calls of one function, and
then an analysis of the program may need more time or fail. First the optimiser's checker accepts the numbers as names of their variables. The functions of `K` stay,
and no other function takes the place of one of them, or the other way round. -/
def dupDs (K : Passes.Keep) (good : Ds → Bool) (root : Name) (pr : Middle.M4.Prims) (ds : Ds) : Ds :=
  let T := dupOf root (Passes.others K ds)
  if T.isEmpty then ds else
    let N := numbered T ds
    let ds₁ := Hyd.acceptDs pr Hyd.fuelG (fun f => N[f]?) ds
    let M : Std.HashMap Name Entry := T.foldl (fun m e => m.insertIfNew e.fn e) {}
    let ds' := dpeWith T pr ds₁ (ds₁.map fun d => if K.contains d.name then d else putD M List.nil d)
    if good ds' then ds' else ds

end Middle.Inline.Dpe
