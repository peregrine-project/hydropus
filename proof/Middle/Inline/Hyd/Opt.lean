import Middle.Inline.Hyd.Chk
import Lean.Util.SCC
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# The walk of the passes `inline`, `joins`, `shrink` and `cse` (not trusted)

`simp` and then `dce` on every declaration. **Nothing is proved about this file and nothing has to be**: `Hyd/Chk.lean` checks every declaration that a pass gives,
and a declaration that is not accepted keeps its body.

Every pass does what the checker asks of a target: no copy `let x := y`, no projection and no `cases` of a known constructor or literal. Beside that, each pass has rules of
its own (`Opts`; `Hyd/Defs.lean` has the options of each):
* `inline` (`inl`, `once`): calls of small functions (`inlineCost`) and of functions with one occurrence;
* `joins` (`jps`, `jpCases`): join points with several jumps, if they are small, or if they only select an alternative that each jump knows (`copies`);
* `shrink` (`jp1`, `fold`): join points with one jump, builtins on literals;
* `cse` (`cse`): what was computed before in scope.

**Only `inline` and `joins` copy code.** A function on a cycle of calls that is a loop breaker is never inlined.

After the passes, a function with a self tail call returns through a join point (`throughJp`).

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
  /-- a join point with one jump is put in the place of the jump. With two erased arguments this can make the code longer, and then it needs `jps` (`erasedArgs`) -/
  jp1 : Bool := true
  /-- small join points are copied to their jumps -/
  jps : Bool := true
  /-- with `jps`: join points that begin with a `cases` of a parameter are copied to their jumps, if each jump gives it a known constructor and the code does not
  grow (`splits`) -/
  jpCases : Bool := true
  /-- with `jps`: a join point is not copied if this makes a second copy of a recursive call that is not in tail position (`deepCall`) -/
  joinCall : Bool := true
  /-- a small function with such a call is not inlined where it is called in tail position: the pass `contify` after `inline` makes one join point of these calls. Only the
  pass `inline` asks for it, with `joinCall`; a list without `contify` must not -/
  tailCall : Bool := false
  /-- with `tailCall`: also a function that applies one of its parameters is not inlined at several ends of a function, if the application comes back (`appParam`). Nobody knows yet whether
  this is a recursive call: the copies for known arguments (`specialise`) will tell. Only the groups `moves` and `copies` ask for it; what is left the group `simplify` inlines -/
  tailApp : Bool := false
  /-- builtins on literals are evaluated -/
  fold : Bool := true
  /-- a cycle keeps one function that is not inlined; off: no function on a cycle is inlined -/
  breakers : Bool := true
  /-- a function that only builds closures (`closBody`) is inlined, also on a cycle: its body calls nothing -/
  clos : Bool := false
  /-- an unused call of a function that only builds objects goes (`pureV`). Only the pass `cse` asks for it: it makes functions smaller, and a function under the limit `small` is copied to
  all its callers -/
  unused : Bool := false
  /-- a projection, a builtin or a call that was computed before in scope is not computed again (`Env.E`) -/
  cse : Bool := true
  small : Nat := 12
  jpSmall : Nat := 5
  /-- the greatest number of rounds of `inline`, `joins` and `shrink` -/
  rounds : Nat := 3
  /-- applications of join point parameters move to the jumps (`Pass/Push.lean`; `Passes.items` reads it) -/
  push : Bool := true
  /-- a constructor of all fields of a known object is the object (`Pass/Known.lean`; `Passes.items` reads it) -/
  known : Bool := true
  /-- a value is computed only on the paths that use it (`Pass/Sink.lean`; `Passes.items` reads it) -/
  sink : Bool := true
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

/-- The number of erased arguments in the jumps to `j`. Where the body takes the place of a jump, a parameter with such an argument needs a `let`, so with two of them the code can become
longer: the jump is one instruction. -/
partial def erasedArgs (j : FVarId) : C → Nat
  | .let _ k => erasedArgs j k
  | .jp d k => erasedArgs j d.value + erasedArgs j k
  | .cases cs => cs.alts.foldl (fun n a => n + erasedArgs j (altCode a)) 0
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => erasedArgs j k
  | .jmp i as => if i == j then (as.filter fun a => !(a matches .fvar _)).size else 0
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

/-- The code only builds partial applications and constructors, and returns: the fixpoint `fix x := pap f x (pap fix)` of a function that
takes its arguments one by one. -/
partial def closBody : C → Bool
  | .let d k => (match d.value with
      | .pap .. | .ctor .. | .lit _ | .erased => true
      | _ => false) && closBody k
  | .return _ => true
  | _ => false

/-! ## The program -/

structure G where
  o : Opts
  root : Name
  P : IProg
  prog : Std.HashMap Name D
  /-- functions that are not inlined because of recursion -/
  recs : Std.HashSet Name
  occ : Std.HashMap Name Nat
  /-- the size of a function with the small functions that will be inlined in it (for `inl`) -/
  wt : Std.HashMap Name Nat
  /-- a number for each strongly connected component of the graph of calls (for `joinCall`) -/
  comp : Std.HashMap Name Nat := {}
  /-- functions that can return an object they have made (`freshOf`) -/
  fresh : Std.HashSet Name := {}

def bodyOf (g : G) (f : Name) : Option (D × C) := match g.prog[f]? with
  | some d => match d.value with
    | .code b => some (d, b)
    | _ => none
  | none => none

partial def reach (succ : Name → List Name) : List Name → Std.HashSet Name → Std.HashSet Name
  | [], s => s
  | f :: fs, s => if s.contains f then reach succ fs s else reach succ (succ f ++ fs) (s.insert f)

/-- The functions of the edges `next` turned around, for the functions `names` without repetitions. -/
def turn (names : List Name) (next : Name → List Name) : Std.HashMap Name (List Name) :=
  names.foldl (fun m f => (next f).foldl (fun m g => m.insert g (f :: m.getD g [])) m) {}

/-- The functions of the list are taken out of the graph, and then those that have no edge left. `pred` are the edges turned around and `deg` is the
number of edges that a function still has. -/
partial def peel (pred : Std.HashMap Name (List Name)) : List Name → Std.HashMap Name Nat → Std.HashSet Name → Std.HashSet Name
  | [], _, gone => gone
  | f :: fs, deg, gone =>
    let r := (pred.getD f []).foldl (fun (q : List Name × Std.HashMap Name Nat) p =>
      let k := q.2.getD p 0 - 1
      (if k == 0 then p :: q.1 else q.1, q.2.insert p k)) (fs, deg)
    peel pred r.1 r.2 (gone.insert f)

/-- The functions of `names` from which no path along `next` is infinite. They are on no cycle. -/
def ending (names : List Name) (next : Name → List Name) : Std.HashSet Name :=
  peel (turn names next) (names.filter fun f => (next f).isEmpty) (names.foldl (fun m f => m.insert f (next f).length) {}) {}

/-- The functions of `names` on a cycle of `next`. The test by `reach`, which reads a part of the graph for each function, is only for those on a path
between two cycles, so that it costs nothing in a program without recursion. -/
def onCycle (names : List (Name × Nat)) (next : Name → List Name) : List (Name × Nat) :=
  let fs := (names.foldl (fun (q : List Name × Std.HashSet Name) f => if q.2.contains f.1 then q else (f.1 :: q.1, q.2.insert f.1)) ([], {})).1
  let gone := ending fs next
  let fs := fs.filter (!gone.contains ·)
  let next' (f : Name) := (next f).filter (!gone.contains ·)
  let pred := turn fs next'
  let gone' := ending fs fun f => pred.getD f []
  names.filter fun (f, _) => !gone.contains f && !gone'.contains f && (reach next' (next' f) {}).contains f

/-- The loop breakers: as long as a cycle is left, its largest function is taken out, so that a small wrapper on a cycle
can still be inlined. -/
partial def breakers (names : List (Name × Nat)) (succ : Name → List Name) (cut : Std.HashSet Name) : Std.HashSet Name :=
  let next (f : Name) := (succ f).filter (!cut.contains ·)
  let cyc := onCycle (names.filter fun (f, _) => !cut.contains f) next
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

/-! ## Functions that return a new object

The value of a call can be used a second time instead of a second call. If the call makes an object, that costs an update in place: the object
then has two owners. A number has no such update, and an object that the call only finds in its arguments is alive until the second call
anyway. So only the calls of functions outside `freshOf` are shared. -/

/-- Where the values of a body come from: the `let`s, the arguments of the jumps for each parameter of a join point, and the returned variables. -/
structure Flow where
  lets : Std.HashMap FVarId V := {}
  jps : Std.HashMap FVarId (Array FVarId) := {}
  args : Std.HashMap FVarId (List A) := {}
  rets : List FVarId := []

partial def flowOf (s : Flow) : C → Flow
  | .let d k => flowOf { s with lets := s.lets.insert d.fvarId d.value } k
  | .jp d k =>
    let ps := d.params.map (·.fvarId)
    let s := { s with jps := s.jps.insert d.fvarId ps, args := ps.foldl (fun m p => m.insert p []) s.args }
    flowOf (flowOf s d.value) k
  | .cases cs => cs.alts.foldl (fun s a => flowOf s (altCode a)) s
  | .jmp j as => (((s.jps.getD j #[]).zip as)).foldl (fun s (p, a) => { s with args := s.args.insert p (a :: s.args.getD p []) }) s
  | .return x => { s with rets := x :: s.rets }
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => flowOf s k
  | _ => s

/-- What can be returned: an object made here, a part of an argument, and the results of calls. -/
structure Ret where
  made : Bool := false
  found : Bool := false
  calls : List Name := []

/-- `isNum`: a function known to return numbers. The arguments of the other calls can be part of the result. -/
partial def retOf (isPrim isNum : Name → Bool) (s : Flow) : List FVarId → Std.HashSet FVarId → Ret → Ret
  | [], _, r => r
  | x :: l, seen, r =>
    if seen.contains x then retOf isPrim isNum s l seen r else
    let seen := seen.insert x
    let go := retOf isPrim isNum s
    if let some as := s.args[x]? then go (argVars as.toArray ++ l) seen r else
    match s.lets[x]? with
    | none => go l seen { r with found := true }
    | some v => match v with
      | .lit _ | .erased | .uproj .. | .sproj .. => go l seen r
      | .ctor i as _ => go l seen { r with made := r.made || !(as.isEmpty && i.usize == 0 && i.ssize == 0) }
      | .oproj _ y _ => go (y :: l) seen { r with found := true }
      | .fvar y as => if as.isEmpty then go (y :: l) seen r else go l seen { r with made := true }
      | .fap f as _ => if isPrim f || isNum f then go l seen r else go (argVars as ++ l) seen { r with calls := f :: r.calls }
      | _ => go l seen { r with made := true }

/-- The functions that can return an object they have made. Two steps, each linear in the program: first those that return only numbers. -/
def freshOf (isPrim : Name → Bool) (ds : Array D) : Std.HashSet Name :=
  let fl := ds.toList.map fun d => match d.value with
    | .code b => (d.name, some (flowOf {} b))
    | _ => (d.name, none)
  let known : Std.HashSet Name := fl.foldl (fun s (f, _) => s.insert f) {}
  let rets (isNum : Name → Bool) : List (Name × Ret) := fl.map fun (f, s) => match s with
    | some s => (f, retOf isPrim isNum s s.rets {} {})
    | none => (f, { made := true })
  -- the functions with the property `p`, and those that return the result of one of them
  let close (rs : List (Name × Ret)) (p : Ret → Bool) : Std.HashSet Name :=
    let m : Std.HashMap Name (List Name) := rs.foldl (fun m (f, r) => m.insert f r.calls) {}
    let back := turn (rs.map (·.1)) fun f => m.getD f []
    reach (fun f => back.getD f []) ((rs.filter fun (_, r) => p r || r.calls.any (!known.contains ·)).map (·.1)) {}
  let notNum := close (rets fun _ => false) fun r => r.made || r.found
  close (rets fun f => known.contains f && !notNum.contains f) (·.made)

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
  let wt := if o.inl then ((sizes.forM fun (f, _) => discard (weightsOf o.small (fun f => sizeM.getD f 0) calls recs f)).run {}).2 else {}
  let comp : Std.HashMap Name Nat := if o.jps && o.joinCall || o.tailCall then
      (Lean.SCC.scc (sizes.map (·.1)) succ).zipIdx.foldl (fun m (fs, i) => fs.foldl (fun m f => m.insert f i) m) {} else {}
  -- the weights need a function of every cycle in `recs`; the inlining of a closure body calls nothing
  let recs := if o.clos then ds.foldl (fun (s : Std.HashSet Name) d => match d.value with
      | .code b => if closBody b then s.erase d.name else s
      | _ => s) recs else recs
  let fresh := if o.cse then freshOf (fun f => !prog.contains f && (P.prim? f).isSome) ds else {}
  return { o, root, P, prog, recs, occ, wt, comp, fresh }

/-- The values that are shared: literals, projections, builtins, and calls of functions that make no object. The literals are among them because two
calls `Nat.beq x 0` have the same arguments only if the two `0` are one variable. -/
def G.shared (g : G) (v : V) : Bool := g.o.cse && match v with
  | .lit _ | .oproj .. | .uproj .. | .sproj .. => true
  | .fap f _ _ => if g.prog.contains f then !g.fresh.contains f else (g.P.prim? f).isSome
  | _ => false

/-! ## The simplifier -/

/-- Where a `return` goes: out of the function, to a join point, or to a stored continuation. -/
inductive Kont where
  | ret
  | jmp (j : FVarId)
  | bind (i : Nat)
  deriving Inhabited

/-- What a join point of the source is: a join point of the target, where a jump has the weight `w` (`weight`, computed at its first use) and `ret` says that it only returns its
argument (`returnsVar`), or code that takes the place of the jumps. -/
inductive JRef where
  | out (j : FVarId) (w : Thunk Nat) (ret : Bool)
  | copy (i : Nat)
  deriving Inhabited

structure Env where
  σ : Std.HashMap FVarId A := {}
  K : Std.HashMap FVarId Fact := {}
  J : Std.HashMap FVarId JRef := {}
  /-- the projections, builtins and calls that the target has computed: the variable, its type, and whether it is shared (`G.shared`) -/
  E : Std.HashMap V (FVarId × Lean.Expr × Bool) := {}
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
  /-- the function whose body is walked -/
  self : Name := .anonymous
  /-- the calls in that body, for `Opts.tailApp` -/
  calls : List Name := []
  /-- functions with one occurrence that this pass has inlined -/
  once : Std.HashSet Name := {}
  /-- what copies of small functions may still add to the program -/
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

/-- The size of the code after its jumps to stored join points have been replaced by copies, also those that `shrink` will replace: a join point with one jump. -/
partial def weight (e : Env) (s : S) : C → Nat
  | .let _ k => weight e s k + 1
  | .jp d k => weight e s d.value + weight e s k
  | .cases cs => cs.alts.foldl (fun n a => n + weight e s (altCode a)) 1
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => weight e s k + 1
  | .jmp j _ => match e.J[j]? with
    | some (.copy i) => max 1 (s.susp[i]!).w
    | some (.out _ w _) => max 1 w.get
    | none => 1
  | .return _ => match e.κ with
    | .bind i => (s.susp[i]!).w
    | _ => 0
  | .unreach _ => 0
  | _ => 1

/-- `n` less the weight of the code, if the weight is at most `n`. It stops where the weight is larger: in a long row of matches each join point has all matches after it, and the time
of `weight` for each of them would grow with the square of the length. -/
partial def fits (e : Env) (s : S) (n : Nat) : C → Option Nat
  | .let _ k => if n = 0 then none else fits e s (n - 1) k
  | .jp d k => (fits e s n d.value).bind fun n => fits e s n k
  | .cases cs => if n = 0 then none else cs.alts.foldl (fun r a => r.bind fun n => fits e s n (altCode a)) (some (n - 1))
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => if n = 0 then none else fits e s (n - 1) k
  | c => let w := weight e s c; if w ≤ n then some (n - w) else none

/-- The fact, if the options allow its use. -/
def Env.fact (e : Env) (x : FVarId) : Option Fact := e.K[x]?

/-- For each jump to `j` in the code, the tag of its argument `i` if it is a constructor or a literal: by a `let` of the code (`T`) or by what is
known before it. -/
partial def jumpTags (e : Env) (j : FVarId) (i : Nat) (T : Std.HashMap FVarId Nat) : C → List (Option Nat)
  | .let d k => match d.value with
    | .ctor c _ _ => jumpTags e j i (T.insert d.fvarId c.cidx) k
    | .lit l => jumpTags e j i (match (Fact.lit l).tag? with | some t => T.insert d.fvarId t | none => T) k
    | _ => jumpTags e j i T k
  | .jp d k => jumpTags e j i T d.value ++ jumpTags e j i T k
  | .cases cs => cs.alts.toList.flatMap fun a => jumpTags e j i T (altCode a)
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => jumpTags e j i T k
  | .jmp j' as => if j' != j then [] else [match as[i]? with
    | some (.fvar x) => T[x]?.orElse fun _ => (e.fact (sVar e x)).bind Fact.tag?
    | _ => none]
  | _ => []

/-- The code returns `x` from the function and does nothing else. `out`: a `return` of the code leaves the function (`Env.κ`); `rj`: the join points that only return their
argument. -/
partial def returnsVar (out : Bool) (rj : FVarId → Bool) (x : FVarId) : C → Bool
  | .return y => out && y == x
  | .jmp j as => rj j && as.size == 1 && argVars as == [x]
  | .let d k => match d.value with
    | .fvar y as => as.isEmpty && y == x && returnsVar out rj d.fvarId k
    | _ => false
  | _ => false

/-- The join point only returns its argument. -/
def returnsJp (out : Bool) (rj : FVarId → Bool) (d : FunDecl .impure) : Bool := match d.params with
  | #[p] => returnsVar out rj p.fvarId d.value
  | _ => false

/-- The join points in scope that only return their argument. -/
def Env.rets (e : Env) (j : FVarId) : Bool := e.J[j]? matches some (.out _ _ true)

/-- The code has a call of a function that calls `self` back, and the call is not in tail position. Such a call comes back to the code after it, and the processor predicts
the return and the branches there by the place of the call: each copy of the code is a place of its own. `out` and `rj` are those of `returnsVar`. **The one test for all passes**:
`joins` (`copies`), `inline` (`call`) and `contify`. -/
partial def deepCall (g : G) (self : Name) (out : Bool) (rj : FVarId → Bool) : C → Bool
  | .let d k => (match d.value with
      | .fap f _ _ => (g.comp[f]?.any fun i => g.comp[self]? == some i) && !returnsVar out rj d.fvarId k
      | _ => false) || deepCall g self out rj k
  | .jp d k => deepCall g self out rj d.value || deepCall g self out (if returnsJp out rj d then fun j => j == d.fvarId || rj j else rj) k
  | .cases cs => cs.alts.any fun a => deepCall g self out rj (altCode a)
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => deepCall g self out rj k
  | _ => false

/-- The code applies one of the variables `u`, not in tail position. Of a chain `y := f a; z := y b` only the last application counts. -/
partial def appParam (u : List FVarId) : C → Bool
  | .let d k => match d.value with
    | .fvar f as =>
      if as.isEmpty || !u.contains f then appParam u k
      else if returnsVar true (fun _ => false) d.fvarId k then false
      else match k with
        | .let d' _ => match d'.value with
          | .fvar y _ => if y == d.fvarId then appParam (d.fvarId :: u) k else true
          | _ => true
        | _ => true
    | _ => appParam u k
  | .jp d k => appParam u d.value || appParam u k
  | .cases cs => cs.alts.any fun a => appParam u (altCode a)
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => appParam u k
  | _ => false

/-- Whether the join point `d` can be copied to its jumps in `k` since each of them takes a known alternative: its body is a
`cases` of a parameter, each jump gives this parameter a known tag, and the alternatives that are copied are together not larger than the body and have
not more returns. A `match` on a number gives this form: a test, whose two results jump to a `cases` of the result. The pass for the reuse of memory does
not look for a constructor in a join point, so the copy also lets it use the memory of a dead object there. -/
def splits (g : G) (e : Env) (s : S) (d : FunDecl .impure) (k : C) : Bool :=
  match d.value with
  | .cases cs => match d.params.findIdx? (·.fvarId == cs.discr) with
    | some i =>
      let tags := jumpTags e d.fvarId i {} k
      match tags.mapM fun t => t.bind (altForTag cs.alts.toList) with
      | some bs => (bs.map (weight e s)).sum ≤ weight e s d.value && (bs.map returns).sum ≤ returns d.value &&
        -- a jump copies one alternative, so one that a single jump takes can have such a call
        !(g.o.joinCall && (tags.zip bs).any fun (t, b) => 1 < (tags.filter (· == t)).length && deepCall g s.self (e.κ matches .ret) e.rets b)
      | none => false
    | none => false
  | _ => false

/-- **Which join points with several jumps in `k` are copied** (the pass `joins`): the small ones, where the copies do not repeat the rest of a caller, and those of `splits`. -/
def copies (g : G) (e : Env) (s : S) (d : FunDecl .impure) (k : C) : Bool :=
  (fits e s g.o.jpSmall d.value).isSome && (!(e.κ matches .bind _) || returns d.value == 0) && !(g.o.joinCall && deepCall g s.self (e.κ matches .ret) e.rets d.value) || g.o.jpCases && splits g e s d k

/-- **Which functions are inlined wherever they are called** (the pass `inline`): those of the weight `small` at most. The result is what a copy adds to the program. A copy of up to
4 instructions is not larger than the call and its counts, and the copy of a function with one occurrence takes the place of the function. -/
def inlineCost (g : G) (s : S) (f : Name) (sz : Nat) : Option Nat :=
  let w := g.wt.getD f sz
  let cost := if g.occ.getD f 0 == 1 then 0 else w - 4
  if g.o.inl && w ≤ g.o.small && cost ≤ s.grow then some cost else none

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
    let g ← read
    let n := jumps d.fvarId k
    if n == 0 then return ← simp e k
    let v := d.value
    let s ← get
    if if n == 1 then (if erasedArgs d.fvarId k ≤ 1 then g.o.jp1 else g.o.jps) else g.o.jps && copies g e s d k then
      -- only `copies` reads the weights
      let i ← suspend ⟨d.params.map (·.fvarId), v, e, if g.o.jps then weight e s v else 0⟩
      return ← simp { e with J := e.J.insert d.fvarId (.copy i) } k
    let j' ← fresh
    let (e', ps') ← bindPs e d.params
    let v' ← simp e' v
    let k' ← simp { e with J := e.J.insert d.fvarId (.out j' (if n == 1 && g.o.jps then .mk fun _ => weight e s v else .pure 1) (returnsJp (e.κ matches .ret) e.rets d)) } k
    return .jp (.mk j' d.fvarId.name ps' d.type v') k'
  | .jmp j as =>
    let as' := as.map (sArg e)
    match e.J[j]? with
    | some (.out j' _ _) => return .jmp j' as'
    | some (.copy i) =>
      let u := (← get).susp[i]!
      -- a parameter bound to an erased argument needs a variable
      let mut e' := { u.env with K := e.K, E := e.E }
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
      simp { u.env with K := e.K, E := e.E, σ := u.env.σ.insert u.ps[0]! (.fvar y') } u.body
  | .uset x i y k _ => return .uset (sVar e x) i (sVar e y) (← simp { e with K := {}, E := {} } k)
  | .sset x i n y t k _ => return .sset (sVar e x) i n (sVar e y) t (← simp { e with K := {}, E := {} } k)
  | c => return c

partial def bindPs (e : Env) (ps : Array (Param .impure)) : M (Env × Array (Param .impure)) := do
  let mut e := e
  let mut out := #[]
  for p in ps do
    let y ← fresh
    e := { e with σ := e.σ.insert p.fvarId (.fvar y) }
    out := out.push { p with fvarId := y, binderName := p.fvarId.name }
  return (e, out)

/-- `let d := v` with `v` already translated; `kv` is what is known about it. A value that was computed before is not computed again. -/
partial def emit (e : Env) (d : LetDecl .impure) (v : V) (k : C) (kv : Option Fact := none) : M C := do
  let g ← read
  let share := g.shared v
  if share then
    if let some (y, ty, true) := e.E[v]? then
      if ty == d.type then return ← aliasK e d.fvarId y k
  let y ← fresh
  -- without `cse` too: `call` asks for the calls that were kept
  let E := if share || v matches .fap .. then e.E.insertIfNew v (y, d.type, share) else e.E
  let e' := { e with σ := e.σ.insert d.fvarId (.fvar y), E }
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
  -- a call that was kept before is not inlined now: the checker takes the first call for its value
  if e.E.contains (.fap f as) then return ← emit e d (.fap f as) k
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
    if !g.recs.contains f && f != g.root && dd.params.size == as.size && e.depth < 12 && s.budget ≥ sz then
      if g.o.once && g.occ.getD f 0 == 1 && !s.once.contains f then
        set { s with budget := s.budget - sz, once := s.once.insert f }
        return ← inlineK e d dd b as k
      let wait := g.o.tailCall && returnsVar (e.κ matches .ret) e.rets d.fvarId k && (deepCall g s.self true (fun _ => false) b ||
        g.o.tailApp && 1 < s.calls.count f && appParam (dd.params.toList.map (·.fvarId)) b)
      if let some cost := if wait then none else inlineCost g s f sz then
        set { s with budget := s.budget - sz, grow := s.grow - cost }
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

/-- A value that can be left out: it cannot run forever. Such a call is one of a builtin, or one of a function that only builds objects, for example the instance of a monad. An
instance is often too large to be inlined, and the calls of its operations no longer need it when they are direct calls. -/
def pureV (g : G) : V → Bool
  | .ctor .. | .pap .. | .lit .. | .erased | .oproj .. | .uproj .. | .sproj .. => true
  | .fvar _ as => as.isEmpty
  | .fap f as _ => match g.prog[f]? with
    | some d => g.o.unused && d.params.size == as.size && (match d.value with
      | .code b => closBody b
      | _ => false)
    | none => (g.P.prim? f).isSome
  | _ => false

abbrev Uses := Std.HashSet FVarId

/-- The union: the smaller set goes into the larger one. -/
def union (u v : Uses) : Uses := if u.size ≤ v.size then u.fold (·.insert ·) v else v.fold (·.insert ·) u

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
      (.jp (.mk d.fvarId d.binderName ps d.type v') k', union uv uk)
  | .cases cs =>
    let (alts, u) := cs.alts.foldl (fun (as, u) a =>
      let (c, u') := dce g dead (altCode a)
      (as.push (altWith a c), union u' u)) (#[], ({} : Uses).insert cs.discr)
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
    let calls := if (← read).o.tailApp then callees b else []
    modify fun s => { s with susp := #[], budget := 400 + 4 * size b, self := d.name, calls }
    let b' ← simp e b
    return { d with params := ps, value := .code (dce (← read) {} b').1 }
  | _ => return d

def progSize (ds : Array D) : Nat := ds.foldl (fun n d => match d.value with
  | .code b => n + size b
  | _ => n) 0

/-- The numbers of join points, jumps and calls in the code, added to `n`. -/
partial def shapeC (n : Nat × Nat × Nat) : C → Nat × Nat × Nat
  | .let d k => shapeC (if d.value matches .fap .. then (n.1, n.2.1, n.2.2 + 1) else n) k
  | .jp d k => shapeC (shapeC (n.1 + 1, n.2) d.value) k
  | .cases cs => cs.alts.foldl (fun n a => shapeC n (altCode a)) n
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => shapeC n k
  | .jmp .. => (n.1, n.2.1 + 1, n.2.2)
  | _ => n

def prune (root : Name) (ds : Array D) : Array D :=
  let m : Std.HashMap Name D := ds.foldl (fun m d => if m.contains d.name then m else m.insert d.name d) {}
  let r := reach (fun f => match m[f]? with
    | some d => match d.value with
      | .code b => (callees b).eraseDups
      | _ => []
    | none => []) [root] {}
  ds.filter fun d => r.contains d.name

/-- **Nothing has changed that a further round could use**: the sizes and the numbers of functions, join points, jumps and calls are the same. A program of the same shape can still
be another one; then the rounds end early, and nothing else happens. -/
def settled (root : Name) (ds ds' : Array D) : Bool :=
  let shape (ds : Array D) : Nat × Nat × Nat × Nat × Nat :=
    let ds := prune root ds
    (ds.size, progSize ds, ds.foldl (fun n d => match d.value with
      | .code b => shapeC n b
      | _ => n) (0, 0, 0))
  shape ds == shape ds'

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

/-- **The new declarations of the functions that `root` reaches**, by the rules of `o`. The copies of small functions add `100` operations and the size of the program at most. -/
def round (o : Opts) (root : Name) (P : IProg) (ds : Array D) : Array D :=
  let ds := prune root ds
  ((ds.mapM simpDecl).run (mkG o root P ds) |>.run { grow := 100 + progSize ds }).1

end Middle.Inline.Hyd.Opt
