import NaturalModel.Er.Gen.WalkFix

/-!
# The walk through a source, for `structural := .kernel`

`srcOK` walks through a source term as the traversal does and reads no emitted term. It follows `walkStep` node by node with
the same fuel, and asks at each node what the walk asks of the source. It returns the constants that the eraser keeps, with
the zero patterns of their level arguments, or the construct that is outside the class. `srcClose` runs it for the main term
and for each definition that is kept. The class is `inClass` (`InClass.lean`).

Outside the class, by construct:
* a kept term whose type is at a level that is `0` for the pattern, but not `0` for all values of the parameters: the eraser
  keeps it, the walk takes it for a proof;
* a match or a recursor on a term whose type is at a level that may be `0`: with one constructor the eraser emits the
  alternative at `□`. The recursors of `Eq` and of the types without constructors are in the class;
* a match or a projection on an inductive type in `Prop`, also `Eq.casesOn` (`match h : a = b with | rfl`), though the
  recursor of `Eq` is in the class; an alternative with some abstractions, but fewer than fields (one without any
  abstraction is in the class);
* a recursor with indices, or with a recursive field that is a function or not among the last fields;
* `Quot.mk` of a proof or a type (with other arguments `Quot.mk r a` is emitted as `a`, and `Quot.lift f h q` as `f q`);
* a kept constant without a value; a block of mutual definitions.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open NaturalModel.Struct3.EmitTLP (lbEqB)
open NaturalModel.Struct3.Anon (an)

/-- The answer of the walk through a source: the kept constants, or the construct that is outside the class. The entry
`(T, [])` for an inductive type `T` says that the eraser declares `T`. -/
abbrev Src : Type := Except String (List At)

namespace Src

def need (b : Bool) (m : String) : Except String Unit := if b then .ok () else .error m

/-- The eraser erases the term to `□`. -/
def erased (w : WCtx) (ls : List Local) (e : Expr) : Except String Bool :=
  match Pure.isErasable ⟨w.decls⟩ oracleFuel ls e with
  | .ok b => .ok b
  | .error _ => .error "the oracle has no answer"

/-- The term is no proof, for the walk. -/
def data (w : WCtx) (ls : List Local) (e : Expr) : Except String Unit :=
  need (w.isData ls e) "level that is 0 only at a pattern"

/-- The major premise is no proof at any level, for the eraser and for the walk. -/
def major (w : WCtx) (ls : List Local) (m : Expr) : Except String Unit :=
  match Pure.typeLevel ⟨w.decls⟩ oracleFuel ls m with
  | .ok u => do need u.isNeverZero "match on a term that may be a proof"; data w ls m
  | .error _ => .error "the oracle has no answer"

/-- The block of `iv` is in the declarations; without `prop` no type of the block is a proposition. -/
def ind (w : WCtx) (iv : InductiveVal) (prop : Bool) : Except String Unit :=
  need (iv.all.all fun T => match findConst w.decls T with
    | some (.inductInfo iv') => (prop || (match Pure.isPropFormerType ⟨w.decls⟩ oracleFuel .nil iv'.type with
        | .ok b => !b | .error _ => false)) && iv'.ctors.all fun c => (findConst w.decls c).isSome
    | _ => false) "elimination of an inductive type in Prop"

/-- The entry for the declaration of an inductive type. -/
def natAt (iv : InductiveVal) : List At := (iv.name, .nil) :: .nil

/-- A walk through a source, under locals and a counter. `chk`: the traversal visits the node, and asks whether it is erased.
It does not visit a prefix of a spine, or a spine with the arguments that it adds. -/
abbrev T : Type := Bool → List Local → Nat → Expr → Src

section step

variable (w : WCtx) (rec : T)

def args (ls : List Local) (k : Nat) : List Expr → Src
  | .nil => .ok .nil
  | a :: as => do return (← rec true ls k a) ++ (← args ls k as)

/-- An alternative with `n` fields and an abstraction for each of them. -/
def altLam : Nat → List Local → Nat → Expr → Src
  | 0, ls, k, e => rec true ls k e
  | n + 1, ls, k, .lam x A b _ => altLam n (⟨fv k, x, A, none⟩ :: ls) (k + 1) (b.instantiate1' (.fvar (fv k)))
  | _, _, _, _ => .error "alternative with too few abstractions"

/-- An alternative that is no abstraction, as `Nat.succ` or a variable: the fields are added by `η`. -/
def altEta : Nat → List Local → Nat → Expr → Src
  | 0, ls, k, e => rec true ls k e
  | n + 1, ls, k, e => match Pure.inferType ⟨w.decls⟩ oracleFuel ls .nil e with
    | .ok T => match Pure.whnf ⟨w.decls⟩ oracleFuel ls T with
      | .ok (.forallE x A _ _) => altEta n (⟨fv k, x, A, none⟩ :: ls) (k + 1) (.app e (.fvar (fv k)))
      | _ => .error "the oracle has no answer"
    | .error _ => .error "the oracle has no answer"

/-- An alternative with `n` fields. -/
def alt (n : Nat) (ls : List Local) (k : Nat) (e : Expr) : Src :=
  if e.isLambda then altLam rec n ls k e else altEta w rec n ls k e

def alts (ls : List Local) (k : Nat) : List Expr → List Nat → Src
  | .nil, .nil => .ok .nil
  | a :: as, n :: ns => do return (← alt w rec n ls k a) ++ (← alts ls k as ns)
  | _, _ => .error "alternatives"

/-- All terms are erased. -/
def allErased (ls : List Local) (as : List Expr) : Bool :=
  as.all fun a => match erased w ls a with | .ok b => b | .error _ => false

/-- The number of fields of a constructor. -/
def ctorN (decls : List ConstantInfo) (c : Name) : Nat :=
  match findConst decls c with
  | some (.ctorInfo cv) => cv.numFields
  | _ => 0

/-- The members of the block of a recursor, as the eraser reads them from the declarations; `gi` counts the minor premises. -/
def recMems (decls : List ConstantInfo) (minors : List RecMinor) : List InductiveVal → List (List Name) → Nat → List RecMember
  | iv :: ivs, xs :: ms, gi =>
    let mis := (minors.drop gi).take iv.ctors.length
    ⟨iv.name, xs, WCtx.iid iv, (List.range mis.length).map fun c =>
      (gi + c, mis.getD c default, Array.replicate (ctorN decls (iv.ctors.getD c .anonymous)) .keep)⟩ ::
      recMems decls minors ivs ms (gi + iv.ctors.length)
  | _, _, _ => .nil

/-- **The fixpoint that the eraser emits for the recursor `r`**, from the declarations. The argument says that the major
premise may be a proof. None if the eraser keeps `r` as a constant. -/
def recFixD (decls : List ConstantInfo) (r : RecursorVal) : Option (Bool → LBTerm) :=
  match EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ r with
  | some (ivs, cvs) =>
    if recStaysConstant .peano r ivs cvs then none else
    match recShape r.numParams r.numMotives r.type (cvs.map (·.numFields)), r.all.idxOf? r.getMajorInduct with
    | some (motives, minors), some j =>
      if motives.length = ivs.length then
        some fun d => recFix r.numMinors r.numParams d (recMems decls minors ivs motives 0) j
      else none
    | _, _ => none
  | none => none

/-- The fixpoint is closed below the minor premises. -/
def fixClosed (r : RecursorVal) (t : LBTerm) : Bool := closedn r.numMinors t && NaturalModel.Struct3.EmitDefK.noFV t

/-- A recursor with all its arguments, on data without indices; `F` is the emitted fixpoint. -/
def recD (r : RecursorVal) (ivs : List InductiveVal) (minors : List RecMinor) (j : Nat) (F : Bool → LBTerm) (ls : List Local)
    (k : Nat) (e : Expr) (as : List Expr) (m : Expr) : Src := do
  need (minors.all fieldsLast) "recursor with a function as recursive field, or a field after a recursive one"
  need (ivs.all (·.numIndices == 0) && r.numIndices == 0) "recursor with indices"
  need (fixClosed r (F false) && lbEqB (an (F false)) (recFixG r.numMinors r.numParams ivs minors j)) "fixpoint of a recursor"
  data w ls e
  major w ls m
  need (ivs.all fun iv => (ind w iv false).toBool) "elimination of an inductive type in Prop"
  return ivs.flatMap natAt ++ (← args rec ls k ((as.drop (r.numParams + r.numMotives)).take r.numMinors)) ++
    (← rec true ls k m)

/-- A recursor with all its arguments. -/
def recr (r : RecursorVal) (ls : List Local) (k : Nat) (e : Expr) (as : List Expr) : Src :=
  match recData w.decls r, recFixD w.decls r, as.getLast? with
  | some (ivs, minors, j), some F, some m => do
    need (r.name == mkRecName r.getMajorInduct) "recursor of a nested type"
    need (minors.length == r.numMinors) "recursor"
    if r.numMinors == 0 then
      need (fixClosed r (F false) && fixClosed r (F true)) "fixpoint of a recursor"
      need (allErased w ls (as.drop (r.numParams + r.numMotives))) "recursor of an empty type at data"
      return ivs.flatMap natAt
    match ivs, as with
    | [iv], [_, _, _, m', b, p] =>
      if iv.name == ``Eq then
        need (minors.all fieldsLast && r.numParams + r.numMotives == 3 && r.numMinors == 1 &&
          fixClosed r (F true) && lbEqB (an (F true)) castFix) "fixpoint of a recursor"
        need (allErased w ls (p :: .nil)) "cast without a proof"
        need (match Pure.typeLevel ⟨w.decls⟩ oracleFuel ls p with
          | .ok u => !u.isNeverZero
          | .error _ => false) "cast without a proof"
        return ivs.flatMap natAt ++ (← rec true ls k m') ++ (← rec true ls k b)
      else recD w rec r ivs minors j F ls k e as m
    | _, _ => recD w rec r ivs minors j F ls k e as m
  | _, _, _ => .error "recursor"

/-- A spine whose head has exactly its arguments. -/
def head (h : HeadW) (ls : List Local) (k : Nat) (e : Expr) (as : List Expr) : Src :=
  match h with
  | .cst c us => match findConst w.decls c with
    | some (.defnInfo _) => do data w ls e; return (c, us.map (zAt w.lps w.p)) :: .nil
    | _ => .error "constant without a value"
  | .ctor _ iv => do ind w iv true; return natAt iv ++ (← args rec ls k as)
  | .cases ci iv => match as[ci.discrPos]?, findConst w.decls ci.declName with
    | some m, some (.defnInfo cd) => do
      need (cd.levelParams.length != iv.levelParams.length) "match on an inductive type that eliminates only into Prop"
      ind w iv false
      data w ls e
      major w ls m
      return natAt iv ++ (← rec true ls k m) ++ (← alts w rec ls k (as.drop ci.altsRange.lower) (altNs ci))
    | _, _ => .error "match"
  | .recr r => recr w rec r ls k e as
  | .quotMk => match as with
    | [_, _, a] => do
      -- `Quot.mk r a` is emitted as `a`, which is `□` if `a` is erased
      need (!(← erased w ls a)) "Quot.mk of a term that is erased"
      data w ls a
      rec true ls k a
    | _ => .error "Quot.mk"
  | .quotLift => match as with
    | [_, _, _, f, _, a] => do data w ls e; return (← rec true ls k f) ++ (← rec true ls k a)
    | _ => .error "Quot.lift"
  | .slf .. | .bad | .other => .error "head"

/-- A term with too few arguments. -/
def eta (ls : List Local) (k : Nat) (e : Expr) : Src :=
  match Pure.inferType ⟨w.decls⟩ oracleFuel ls .nil e with
  | .ok T => match Pure.whnf ⟨w.decls⟩ oracleFuel ls T with
    | .ok (.forallE x A _ _) => rec false (⟨fv k, x, A, none⟩ :: ls) (k + 1) (.app e (.fvar (fv k)))
    | _ => .error "the oracle has no answer"
  | .error _ => .error "the oracle has no answer"

/-- The traversal visits a head that is no constant. -/
def visitsHead : Expr → Bool
  | .app .. | .const .. => false
  | _ => true

/-- An application with more arguments than its head needs. -/
def app (ls : List Local) (k : Nat) (e : Expr) : Src :=
  match e with
  | .app f a => do data w ls e; return (← rec (visitsHead f) ls k f) ++ (← rec true ls k a)
  | _ => .error "head"

def spineS (ls : List Local) (k : Nat) (e : Expr) : Src :=
  match headW w (spine e).1 with
  | .bad => .error "head that is not in the fragment"
  | .other => app w rec ls k e
  | hw =>
    if (spine e).2.length < hw.arity then eta w rec ls k e
    else if (spine e).2.length = hw.arity then head w rec hw ls k e (spine e).2
    else app w rec ls k e

/-- One node. -/
def step : T := fun chk ls k e => do
  let er ← erased w ls e
  if chk && er then return .nil
  match e with
  | .mdata _ e => do
    need (!(← erased w ls e)) "metadata on a theorem"
    data w ls e
    rec true ls k e
  | .fvar _ => return .nil
  | .lam x A b _ => rec true (⟨fv k, x, A, none⟩ :: ls) (k + 1) (b.instantiate1' (.fvar (fv k)))
  | .letE x T v b _ => do
    return (← rec true ls k v) ++
      (← rec true (⟨fv k, x, T, some v⟩ :: ls) (k + 1) (b.instantiate1' (.fvar (fv k))))
  | .lit (.natVal _) => match findConst w.decls ``Nat with
    | some (.inductInfo iv) => do
      need (!er) "literal that is erased"
      ind w iv true
      return natAt iv
    | _ => .error "literal without Nat"
  | .lit (.strVal _) => .error "string literal"
  | .proj S i e => match findConst w.decls S with
    | some (.inductInfo iv) => do
      need (match iv.ctors.head?.bind (findConst w.decls) with
        | some (.ctorInfo cv) => decide (i < cv.numFields)
        | _ => false) "projection to a field that is not there"
      ind w iv false
      data w ls (.proj S i e)
      data w ls e
      return natAt iv ++ (← rec true ls k e)
    | _ => .error "projection"
  | e => spineS w rec ls k e

end step

end Src

/-- **The walk through a source.** -/
def srcOK (w : WCtx) : Nat → Src.T
  | 0 => fun _ _ _ _ => .error "fuel"
  | fuel + 1 => Src.step w (srcOK w fuel)

/-- **The kept constants of a program**, with the zero patterns of their level arguments: `srcOK` for the term `val d` through
which each definition `d` is erased, and the members `blk d` of its block. The inductive types that the eraser declares are in
the list too, with no pattern. The fuel counts the entries of the work list. -/
def srcClose (val : DefinitionVal → Expr) (blk : DefinitionVal → List Name) (decls : List ConstantInfo) :
    Nat → List At → List At → Src
  | _, .nil, done => .ok done
  | 0, _ :: _, _ => .error "fuel"
  | f + 1, a :: todo, done =>
    if done.contains a then srcClose val blk decls f todo done else
    match findConst decls a.1 with
    | some (.inductInfo _) => srcClose val blk decls f todo (a :: done)
    | some (.defnInfo d) =>
      if a.2.length != d.levelParams.length then .error s!"level arguments of {a.1}" else
      match srcOK ⟨decls, .nil, .nil, d.levelParams, a.2, none⟩ travFuel true .nil 0 (val d) with
      | .ok as => srcClose val blk decls f (as ++ ((blk d).map fun m => (m, a.2)) ++ todo) (a :: done)
      | .error m => .error s!"{m} (in {a.1})"
    | _ => .error s!"constant without a value ({a.1})"

/-- The name of an inductive type. -/
def isInd (decls : List ConstantInfo) (c : Name) : Bool := match findConst decls c with
  | some (.inductInfo _) => true
  | _ => false

/-- The kept constants of the program with the main term `e`. -/
def srcS (decls : List ConstantInfo) (e : Expr) : Src := do
  srcClose (·.value) (fun _ => .nil) decls (2 ^ 20) (← srcOK ⟨decls, .nil, .nil, .nil, .nil, none⟩ travFuel true .nil 0 e) .nil

/-- The kept constants without the entries for inductive types, or none if a construct is outside the class: a second proposal for the
list `S` of `checkProg`, besides the search `findS`. It reads no output of the eraser. -/
def srcS' (decls : List ConstantInfo) (e : Expr) : List At :=
  match srcS decls e with
  | .ok S => S.filter fun a => !isInd decls a.1
  | .error _ => .nil

end NaturalModel.E4.Gen
