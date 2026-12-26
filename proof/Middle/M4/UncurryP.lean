import Middle.Uncurry.Defs
import Middle.M4.Prims

/-!
# Uncurrying and fixpoint specialization with builtins: the pass

`uncurryDsP pr spec ds` translates the declarations `ds`, reading the arities and the wrappers from
`progP pr ds`, the program with builtins `pr`; with `spec = true` it also adds specialized copies
of declarations (table `stabOfP`). A saturated application of a known partial application of a
builtin (`let y := pap Nat.add [a]; let r := y b`) becomes the builtin call `fap Nat.add [a, b]`.

`NoSpecPrims pr`: no builtin has the name of a specialized global (`specName g`), so the names
that the pass adds are free of builtins; `natPrimsB_noSpec` for pass B's `Nat` builtins.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.M4.Uncurry

open LcnfProof.Impure Middle.Uncurry Middle.M4

/-- The specialization table of the program with builtins: the valid entries among the candidates;
empty when `spec` is `false`. -/
def stabOfP (pr : Prims) (spec : Bool) (ds : Array (Decl .impure)) : STab :=
  if spec then
    let P := progP pr ds
    (closeCands P ds.size (ds.toList.filterMap candOf)).filter (validEntry P)
  else []

/-- **The pass with builtins**: the translated declarations, followed by the translated specialized
declarations of the table. -/
def uncurryDsP (pr : Prims) (spec : Bool) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let P := progP pr ds
  let S := stabOfP pr spec ds
  ds.map (trDecl P S) ++ ((specDecls P S).map (trDecl P S)).toArray

theorem stabOfP_none (spec : Bool) (ds : Array (Decl .impure)) :
    stabOfP (fun _ => none) spec ds = stabOf spec ds := rfl

theorem uncurryDsP_none (spec : Bool) (ds : Array (Decl .impure)) :
    uncurryDsP (fun _ => none) spec ds = uncurryDs spec ds := rfl

/-- No builtin has the name of a specialized global. -/
def NoSpecPrims (pr : Prims) : Prop := ∀ g, pr (specName g) = none

theorem noPrims_noSpec : NoSpecPrims (fun _ => none) := fun _ => rfl

theorem natOps_names :
    (AsmNat.natOps.map (·.name)).all (fun n => match n with
      | .str _ s => s != "_spec"
      | _ => true) = true := by decide

theorem natPrimsB_noSpec : NoSpecPrims LcnfProof.PassB.N.natPrimsB := by
  intro g
  simp only [LcnfProof.PassB.N.natPrimsB, Option.map_eq_none_iff]
  apply List.find?_eq_none.mpr
  intro op hop
  have h := natOps_names
  simp only [List.all_map, List.all_eq_true, Function.comp_apply] at h
  have h1 := h op hop
  simp only [beq_iff_eq, specName]
  intro e
  rw [e] at h1
  simp at h1

end Middle.M4.Uncurry

namespace Middle.M4.Uncurry

open Middle.M4

/-- The builtins of the uncurrying pass: they read and return numbers, and no builtin has the name
of a specialized global. -/
structure UPrims (pr : Prims) : Prop where
  num : NumPrims pr
  noSpec : NoSpecPrims pr

theorem natPrimsB_uprims : UPrims LcnfProof.PassB.N.natPrimsB :=
  ⟨natPrimsB_num, natPrimsB_noSpec⟩

end Middle.M4.Uncurry
