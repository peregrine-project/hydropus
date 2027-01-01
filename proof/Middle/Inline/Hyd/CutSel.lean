import Lean.Util.SCC
import Middle.Inline.Hyd.Cut
import PureVeir.Compiler.RCBorrowEmit

/-!
# Which calls in tail position need not be tail calls: the selection

**Nothing here is trusted**: `Cut.cutDs_num` holds for every selection.

The parameter of a function is owned if its body consumes it: it is returned, stored, given to a closure or a jump, or passed for an owned parameter, or
one of its fields is. Pure-veir adds a rule for tail calls: if `f` ends with `g ys` and owns an argument, the parameter of `g` is owned. The selection
computes the least flags with this rule for the calls that can come back only:

* a tail call of `g` in `f` is **kept** if `g` can come back to `f`, by calls of any kind. The application of a closure counts as a call of every
  function that the program makes a closure of. So the stack of a loop does not grow, also for a loop through closures;
* it is also kept if `g` is no loop (it cannot come back to itself): one update is moved then, and none is saved;
* of the other tail calls those are **selected** where `f` owns an argument that `g` borrows by the least flags and takes apart (`openers`). An argument
  that `g` only passes on costs nothing in a step, borrowed or owned. Then `f` releases it after the call, one
  update for the whole run of `g`, and `g` counts nothing.

A parameter that `g` consumes in any way stays owned, so no function loses the reuse of an object. The entry of a loop and of a block of functions is no
special case: the calls inside of it can come back, and the call from outside cannot.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler

namespace Middle.Inline.Hyd.Cut

abbrev As := Array (Arg .impure)

/-- What the selection reads of a function. -/
structure Fn where
  name : Name
  /-- the parameters, and whether they are objects -/
  ps : Array (FVarId × Bool)
  /-- a field to its object -/
  up : Std.HashMap FVarId FVarId := {}
  /-- the variables that the body consumes -/
  own : Array FVarId := #[]
  /-- the calls of functions -/
  calls : Array (Name × As) := #[]
  paps : Array Name := #[]
  /-- the body applies a closure -/
  app : Bool := false
  tails : Array (Name × As) := #[]
  deriving Inhabited

def addVars (o : Array FVarId) (as : As) : Array FVarId := as.foldl (fun o a => match a with | .fvar x => o.push x | _ => o) o

partial def scan (I : Fn) : Code .impure → Fn
  | .let d k =>
    let I := match d.value with
      | .oproj _ x _ => { I with up := I.up.insert d.fvarId x }
      | .ctor _ as _ => { I with own := addVars I.own as }
      | .pap g as _ => { I with own := addVars I.own as, paps := I.paps.push g }
      | .fvar f as => { I with own := addVars (I.own.push f) as, app := I.app || !as.isEmpty }
      | .fap g as _ => { I with calls := I.calls.push (g, as) }
      | _ => I
    scan I k
  | .jp d k => scan (scan I d.value) k
  | .cases cs => cs.alts.foldl (fun I a => scan I a.getCode) I
  | .jmp _ as => { I with own := addVars I.own as }
  | .return x => { I with own := I.own.push x }
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => scan I k
  | _ => I

def fnOf (d : Decl .impure) : Option Fn := match d.value with
  | .code b => some (scan { name := d.name, ps := d.params.map fun p => (p.fvarId, RCB.isObjParam p), tails := (RCB.tailCalls List.nil b).toArray } b)
  | .extern _ => none

abbrev Tab (α : Type) := Std.HashMap Name α

/-- The object that `x` is a part of. -/
partial def top (I : Fn) (x : FVarId) : FVarId := match I.up[x]? with
  | some y => top I y
  | none => x

/-- `x` is borrowed in `I`, whose parameters have the flags `fl`: it is a part of a borrowed parameter. -/
def borrowed (I : Fn) (fl : Array Bool) (x : FVarId) : Bool :=
  let t := top I x
  (I.ps.zip fl).any fun (p, o) => p.1 == t && p.2 && !o

/-- The arguments for the object parameters of `g` that are borrowed by `fl` and that `f` owns. -/
def wants (I G : Fn) (fI fG : Array Bool) (as : As) : Array Nat :=
  (Array.range G.ps.size).filter fun i => (G.ps[i]!).2 && !fG.getD i true && match as[i]? with
    | some (.fvar y) => !borrowed I fI y
    | _ => false

/-- What `todo` reaches by the edges `next`. -/
partial def closureOf {α : Type} [BEq α] [Hashable α] (next : α → Array α) (todo : List α) (seen : Std.HashSet α) : Std.HashSet α := match todo with
  | [] => seen
  | x :: todo =>
    if seen.contains x then closureOf next todo seen else
    closureOf next ((next x).foldl (fun l y => List.cons y l) todo) (seen.insert x)

/-- The functions that can come back to themselves, each with the number of its component: `f` and `g` can call each other if they have the same number.
`cl`: the functions that a closure can be. The application of a closure is a call of the node `Name.anonymous`, which calls all of `cl`. So there is one
edge for each application, and not one for each closure. -/
def components (T : Tab Fn) (cl : List Name) : Std.HashMap Name Nat :=
  let next (f : Name) : List Name := if f.isAnonymous then cl else match T[f]? with
    | some I => (if I.app then List.cons .anonymous List.nil else List.nil) ++ I.calls.toList.map (·.1)
    | none => List.nil
  let cs := (Lean.SCC.scc (T.toList.map (·.1)) next).filter fun c => match c with
    | [f] => (next f).contains f
    | _ => true
  (cs.zipIdx).foldl (fun M (c, n) => c.foldl (·.insert · n) M) {}

/-- The pairs `(g, i)` where `g` reads a field of its parameter `i`, or passes the parameter to a function that does. -/
def openers (T : Tab Fn) : Std.HashSet (Name × Nat) :=
  -- the pairs that read a field, and for each pair those that pass their parameter to it
  let (reads, back) : List (Name × Nat) × Std.HashMap (Name × Nat) (Array (Name × Nat)) := T.fold (init := (List.nil, {})) fun (R, B) g I =>
    let idx : Std.HashMap FVarId Nat := I.ps.zipIdx.foldl (fun m (p, i) => m.insert p.1 i) {}
    let R := I.up.fold (fun R _ x => match idx[x]? with
      | some i => List.cons (g, i) R
      | none => R) R
    let B := I.calls.foldl (fun B (h, as) => as.zipIdx.foldl (fun B (a, j) => match a with
      | .fvar x => match idx[x]? with
        | some i => B.alter (h, j) fun o => some ((o.getD #[]).push (g, i))
        | none => B
      | _ => B) B) B
    (R, B)
  closureOf (back.getD · #[]) reads {}

/-- The flags of `I` by its body. -/
def bodyFlags (T : Tab Fn) (F : Tab (Array Bool)) (I : Fn) (fl : Array Bool) : Array Bool := Id.run do
  let mut o : Std.HashSet FVarId := {}
  for x in I.own do o := o.insert (top I x)
  for (g, as) in I.calls do
    if let some G := T[g]? then
      let fg := F.getD g #[]
      for i in [0:as.size] do
        if (G.ps.getD i default).2 && fg.getD i false then
          if let .fvar x := as[i]! then o := o.insert (top I x)
  return (I.ps.zip fl).map fun (p, b) => b || o.contains p.1

/-- The least flags. `kept`: the tail calls that the rule for tail calls holds for. The list `todo` has the functions whose step can change something. -/
partial def solve (T : Tab Fn) (kept : Tab (Array (Name × As))) (callers : Tab (Array Name)) (fixed : NameSet) :
    List Name → NameSet → Tab (Array Bool) → Tab (Array Bool)
  | [], _, F => F
  | f :: todo, inTodo, F => Id.run do
    let inTodo := inTodo.erase f
    let some I := T[f]? | return solve T kept callers fixed todo inTodo F
    let mut F := F
    let mut todo := todo
    let mut inTodo := inTodo
    let old := F.getD f #[]
    let new := if fixed.contains f then old else bodyFlags T F I old
    let mut changed : Array Name := if new == old then #[] else #[f]
    F := F.insert f new
    for (g, as) in kept.getD f #[] do
      if let some G := T[g]? then
        let fG := F.getD g #[]
        let ws := wants I G new fG as
        if !ws.isEmpty then
          F := F.insert g (ws.foldl (·.set! · true) fG)
          changed := changed.push g
    for g in changed do
      for h in (callers.getD g #[]).push g do
        unless inTodo.contains h do
          todo := h :: todo
          inTodo := inTodo.insert h
    return solve T kept callers fixed todo inTodo F

/-- The selection of the route as a set of pairs (caller, callee), for the program `ds` with the root `root`. -/
def selSet (root : Name) (ds : Array (Decl .impure)) : Std.HashSet (Name × Name) := Id.run do
  let all := ds.filterMap fnOf
  let A : Tab Fn := all.foldl (fun T I => T.insertIfNew I.name { I with calls := I.calls ++ I.paps.map (·, #[]) }) {}
  -- the inference reads the functions that the root reaches; a closure that only a dead function makes does not count
  let live := closureOf (fun f => (A[f]?.map (·.calls.map (·.1))).getD #[]) (List.cons root List.nil) {}
  let fns := all.filter fun I => live.contains I.name
  let T : Tab Fn := fns.foldl (fun T I => T.insertIfNew I.name I) {}
  -- a function is entered by a call or through a closure
  let cl := (fns.flatMap (·.paps)).foldl (fun s f => s.insert f) ({} : NameSet)
  -- without a tail call of another function there is nothing to select
  let out := fns.filter fun I => I.tails.any fun t => t.1 != I.name && T.contains t.1
  if out.isEmpty then return {}
  -- `f` calls `g`, so `g` can come back to `f` if both are in one component. A function that runs once gains nothing from a borrowed parameter
  let comp := components T cl.toList
  let O := openers T
  let opens (g : Name) (is : Array Nat) : Bool := is.any fun i => O.contains (g, i)
  let keep (f g : Name) : Bool := f == g || !opens g (Array.range ((T[g]?.map (·.ps.size)).getD 0)) || match comp[g]? with
    | none => true
    | some n => comp[f]? == some n
  let kept : Tab (Array (Name × As)) := fns.foldl (fun K I => K.insert I.name (I.tails.filter fun t => keep I.name t.1)) {}
  let callers : Tab (Array Name) := fns.foldl (fun C I => I.calls.foldl (fun C c => C.insert c.1 ((C.getD c.1 #[]).push I.name)) C) {}
  let fixed := cl.insert root
  let F0 : Tab (Array Bool) := fns.foldl (fun F I => F.insert I.name (I.ps.map fun _ => fixed.contains I.name)) {}
  let names := fns.toList.map (·.name)
  let F := solve T kept callers fixed names (names.foldl (·.insert ·) {}) F0
  let sel : Std.HashSet (Name × Name) := out.foldl (fun s I => I.tails.foldl (fun s t =>
    match T[t.1]? with
    | some G => if !keep I.name t.1 && opens t.1 (wants I G (F.getD I.name #[]) (F.getD t.1 #[]) t.2) then s.insert (I.name, t.1) else s
    | none => s) s) {}
  return sel

/-- **The selection of the route.** The compiled function has four arguments: it computes the set at each call (see `cutTailsF`). -/
def selOf (root : Name) (ds : Array (Decl .impure)) (f g : Name) : Bool := (selSet root ds).contains (f, g)

/-- **The pass of the route.** The functions of `K` keep their calls. -/
def cutTails (K : Std.HashSet Name) (root : Name) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let sel := selOf root ds
  cutW (fun f g => !K.contains f && sel f g) ds

/-- `cutTails` with the selection computed once, and not again for each call of the program. -/
def cutTailsF (K : Std.HashSet Name) (root : Name) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let S := selSet root ds
  cutW (fun f g => !K.contains f && S.contains (f, g)) ds

@[csimp] theorem cutTails_csimp : @cutTails = @cutTailsF := rfl

end Middle.Inline.Hyd.Cut
