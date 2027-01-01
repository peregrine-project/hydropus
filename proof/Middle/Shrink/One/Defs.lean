import Middle.InstSpec.Prune
import Middle.LBoxNat.Preserve
import Std.Data.HashMap

/-!
# Types with one field that is kept, as a pass from λ□ to λ□

A type of the table `T` is represented by its one kept field: a constructor application is that field, a `match` is a `let`, and the
projection of the field is the value itself. The rule (`table`, checked by `tableOK`) has no list of names. A type is in the table if

* it is no proposition, has one constructor and no parameters left (M1–M9 remove them), and its block is not in the keep set `K`;
* each constructor application of the program has all its `n` arguments, and there is one position `k` that is not `□` in all of them:
  every other argument is `□` in every application, so it carries nothing (a proof, a type, a type former);
* each `match` on it has one branch with `n` variables, and each projection a field below `n`.

What follows from this:

* **A field whose type is a type parameter** is a field as any other: λ□ has no types, and the value of the field may have any shape.
* **Nested use**: all types of the table are replaced in one traversal, so a value of `A` with a field of type `B` becomes the field of `B`.
* **A constructor as a value, or with too few arguments** takes its type out of the table; the type stays an object.
* **Recursive types** (`inductive T | mk : List T → T`) are not excluded: the proof does not need it. Lean's compiler excludes them.
* **Built-in data, and the types of the result and of the arguments of the command**: the keep set. The operations of `Nat` return `Bool` and
  `Decidable`, which `natKeep` has; for λ□ files the set is `LBoxEntry.keepPar`.
* **A `match` on a value that does not end**: the `let` computes the value first, as the `match` did.

The converse is false: a program that is stuck can have a value after the pass. If `mk` has one field and `c := mk 3` is the only use of its type `T`, then a
`match` of the type `T` on a number is stuck, and the `let` has a value. So the theorems speak of programs that have a value.

The table is a proposal: `ofProg` checks it with `tableOK`, and `ofT` fails at each place that does not fit. Then the program stays as it is.

Counterpart: Lean's `trivialStructToMono` (`Lean/Compiler/LCNF/MonoTypes.lean`), on LCNF with types.
-/

open Lean EraseProof

namespace Middle.One

open Middle.LBoxNat (Keep inv0)
open Middle.InstSpec (constsIn nameEnv reachNames closedNames pruneProgram)

/-- The types that are replaced by a field: the inductive, its number of fields and the kept field. -/
abbrev Tab := List (InductiveId × Nat × Nat)

/-- The entry of the inductive `i`. -/
def Tab.get (T : Tab) (i : InductiveId) : Option (Nat × Nat) :=
  (T.find? fun e => e.1.mutualBlockName == i.mutualBlockName && e.1.idx == i.idx).map (·.2)

/-- `□` for the variable of index `j`, `m` times. -/
def boxN : Nat → Nat → LBTerm → LBTerm
  | 0, _, b => b
  | m + 1, j, b => boxN m j (csubst .box j b)

/-- `□` for the variables of a branch with `n` variables, except the one of the field `k`. -/
def boxSub (n k : Nat) (b : LBTerm) : LBTerm := boxN k 1 (boxN (n - 1 - k) 0 b)

/-- All elements except the one at `k` are `□`. -/
def othersBox : Nat → List LBTerm → Bool
  | _, [] => true
  | 0, _ :: as => as.all isBoxT
  | k + 1, a :: as => isBoxT a && othersBox k as

mutual
/-- The term without the constructors of `T`, before the arguments `args`, which are translated already. -/
def ofT (T : Tab) (args : List LBTerm) : LBTerm → Option LBTerm
  | .app f a => match ofT T .nil a with
    | some a' => ofT T (a' :: args) f
    | none => none
  | .construct i c .nil => match T.get i with
    | none => some (mkApps (.construct i c .nil) args)
    | some (n, k) => if c == 0 && args.length == n && othersBox k args then args[k]? else none
  | .construct _ _ (_ :: _) => none
  | .lambda na b => (ofT T .nil b).map fun b' => mkApps (.lambda na b') args
  | .letIn na b c => match ofT T .nil b, ofT T .nil c with
    | some b', some c' => some (mkApps (.letIn na b' c') args)
    | _, _ => none
  | .case (i, p) d bs => match ofT T .nil d, ofB T bs with
    | some d', some bs' => match T.get i with
      | none => some (mkApps (.case (i, p) d' bs') args)
      | some (n, k) => match bs' with
        | [(ns, b')] =>
          if p == 0 && ns.length == n then some (mkApps (.letIn (ns.getD k .anon) d' (boxSub n k b')) args) else none
        | _ => none
    | _, _ => none
  | .proj p d => match ofT T .nil d with
    | some d' => match T.get p.indType with
      | none => some (mkApps (.proj p d') args)
      | some (n, k) =>
        if p.paramCount == 0 && p.fieldIdx < n then
          if p.fieldIdx == k then some (mkApps d' args) else some (mkApps (.letIn .anon d' .box) args)
        else none
    | none => none
  | .fix ds i => (ofD T ds).map fun ds' => mkApps (.fix ds' i) args
  | .box => some (mkApps .box args)
  | .bvar n => some (mkApps (.bvar n) args)
  | .fvar x => some (mkApps (.fvar x) args)
  | .const kn => some (mkApps (.const kn) args)
  | .prim p => some (mkApps (.prim p) args)
/-- `ofT` on case branches. -/
def ofB (T : Tab) : List (List BinderName × LBTerm) → Option (List (List BinderName × LBTerm))
  | [] => some .nil
  | (ns, b) :: bs => match ofT T .nil b, ofB T bs with
    | some b', some bs' => some ((ns, b') :: bs')
    | _, _ => none
/-- `ofT` on fixpoint bodies. -/
def ofD (T : Tab) : List (@FixDef LBTerm) → Option (List (@FixDef LBTerm))
  | [] => some .nil
  | ⟨nm, b, r⟩ :: ds => match ofT T .nil b, ofD T ds with
    | some b', some ds' => some (⟨nm, b', r⟩ :: ds')
    | _, _ => none
end

/-- `ofT` on a declaration. The declarations of the types stay. -/
def ofDecl (T : Tab) : Kername × GlobalDecl → Option (Kername × GlobalDecl)
  | (kn, .constantDecl ⟨some b⟩) => (ofT T .nil b).map fun b' => (kn, .constantDecl ⟨some b'⟩)
  | (kn, .constantDecl ⟨none⟩) => some (kn, .constantDecl ⟨none⟩)
  | (kn, .inductiveDecl mib) => some (kn, .inductiveDecl mib)

/-- The condition on the declaration of a type of the table. -/
def entryOK (K : Keep) (L : GlobalDeclarations) (e : InductiveId × Nat × Nat) : Bool :=
  !K e.1.mutualBlockName && decide (e.2.2 < e.2.1) && match lookupInd L e.1 with
    | some (mib, oib) => mib.npars == 0 && !oib.propositional && match oib.ctors with
      | [cb] => cb.nargs == e.2.1
      | _ => false
    | none => false

/-- The condition on the declarations of the types of the table. -/
def tableOK (K : Keep) (L : GlobalDeclarations) (T : Tab) : Bool := T.all (entryOK K L)

/-! ## The proposal for the table -/

/-- What the program does with a type: the positions with `□` in each constructor application, the numbers of variables of the branches, the fields that are
projected, and whether a place does not fit. -/
structure Use where
  ind : InductiveId
  masks : List (List Bool) := []
  lens : List Nat := []
  flds : List Nat := []
  bad : Bool := false
  deriving Inhabited

/-- `x` in front of `l`, if it is not in `l`. -/
def addNew {α : Type} [BEq α] (x : α) (l : List α) : List α := if l.contains x then l else x :: l

abbrev Uses := Std.HashMap (Kername × Nat) Use

def Uses.upd (U : Uses) (i : InductiveId) (f : Use → Use) : Uses :=
  U.alter (i.mutualBlockName, i.idx) fun u => some (f (u.getD { ind := i }))

mutual
/-- The uses of the types in a term before arguments of which `args` says whether they are `□`. -/
def uses (args : List Bool) : LBTerm → Uses → Uses
  | .app f a, U => uses (isBoxT a :: args) f (uses .nil a U)
  | .construct i c as, U => usesL as (U.upd i fun u => { u with masks := addNew args u.masks, bad := u.bad || c != 0 || !as.isEmpty })
  | .lambda _ b, U => uses .nil b U
  | .letIn _ b c, U => uses .nil c (uses .nil b U)
  | .case (i, p) d bs, U => usesB i bs (uses .nil d (U.upd i fun u => { u with bad := u.bad || p != 0 || bs.length != 1 }))
  | .proj p d, U => uses .nil d (U.upd p.indType fun u => { u with flds := addNew p.fieldIdx u.flds, bad := u.bad || p.paramCount != 0 })
  | .fix ds _, U => usesD ds U
  | .box, U | .bvar _, U | .fvar _, U | .const _, U | .prim _, U => U
def usesL : List LBTerm → Uses → Uses
  | [], U => U
  | a :: as, U => usesL as (uses .nil a U)
def usesB (i : InductiveId) : List (List BinderName × LBTerm) → Uses → Uses
  | [], U => U
  | (ns, b) :: bs, U => usesB i bs (uses .nil b (U.upd i fun u => { u with lens := addNew ns.length u.lens }))
def usesD : List (@FixDef LBTerm) → Uses → Uses
  | [], U => U
  | ⟨_, b, _⟩ :: ds, U => usesD ds (uses .nil b U)
end

/-- The one position that is not `□` in all applications, if all have `n` arguments and every other place fits as well. -/
def keptField (n : Nat) (u : Use) : Option Nat :=
  if u.bad || u.masks.any (·.length != n) || u.lens.any (· != n) || u.flds.any (n ≤ ·) then none else
    match (List.range n).filter fun j => u.masks.any fun m => !m.getD j true with
    | [k] => some k
    | _ => none

/-- **The table of a program.** -/
def table (K : Keep) (p : GlobalDeclarations × LBTerm) : Tab :=
  let U := p.1.foldl (init := uses .nil p.2 {}) fun U d => match d.2 with
    | .constantDecl ⟨some b⟩ => uses .nil b U
    | _ => U
  (U.toList.filterMap fun (_, u) => do
    let (_, oib) ← lookupInd p.1 u.ind
    let cb ← oib.ctors.head?
    let k ← keptField cb.nargs u
    pure (u.ind, cb.nargs, k)).filter (entryOK K p.1)

/-! ## The reached declarations -/

/-- The blocks of the types of data: a caller of the program makes and reads values of these types (`Hydropus.IO.arity`). -/
def dataBlocks : List Kername :=
  .cons ⟨.MPfile .nil, "Bool"⟩ <| .cons ⟨.MPfile .nil, "Prod"⟩ <| .cons ⟨.MPfile .nil, "Sum"⟩ <| .cons ⟨.MPfile .nil, "Option"⟩ <|
    .cons ⟨.MPfile .nil, "List"⟩ .nil

/-- **The keep set of the pass**: `K` and the types of data. The program alone does not show how a caller builds an argument: if its only pairs are
`(□, x)`, the table has `Prod`, and the pair `(2, 3)` of a caller would be read as its second component. -/
def keepData (K : Keep) : Keep := fun kn => K kn || dataBlocks.contains kn

/-- No constant has the name of a type of data. -/
def dataFree (L : GlobalDeclarations) : Bool := dataBlocks.all fun kn => match L.find? (·.1 == kn) with
  | some (_, .constantDecl _) => false
  | _ => true

/-- The constants of the main term and of the reached bodies are reached, and the removal of the others uncovers no type of data. -/
def reachOK (p : GlobalDeclarations × LBTerm) : Bool :=
  constsIn (nameEnv (reachNames p)) p.2 && closedNames p.1 (reachNames p) && dataFree p.1

/-- **The program without the declarations that it does not reach**, where `reachOK` holds. An unreached declaration can take a type out of the table:
instances such as `instAddNat := ⟨Nat.add⟩` stay in nearly every program. -/
def pruneC (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm := if reachOK p then pruneProgram p else p

/-! ## The pass -/

/-- The program for the table `T`, or `none` if a place does not fit. -/
def ofTab (T : Tab) (p : GlobalDeclarations × LBTerm) : Option (GlobalDeclarations × LBTerm) :=
  match p.1.mapM (ofDecl T), ofT T .nil p.2 with
  | some L', some t' => some (L', t')
  | _, _ => none

/-- **The pass**: the types of the table are replaced by their kept field. The program stays as it is if the table is empty or a check fails. -/
def ofProg (K : Keep) (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  let T := table K p
  if !T.isEmpty && inv0 p && tableOK K p.1 T then (ofTab T p).getD p else p

end Middle.One
