import NaturalModel.Struct3.PropAx
import NaturalModel.Struct3.SK.GenPropCyc

/-!
# An environment with `propext`: `B`, `Dec`, `Eq`, `Iff`, `propext`

The environment of the non-vacuity instance of `vdecide_structX_propext`:

* `B` (NV-1's `inductive B | f | t`);
* `Dec (p : Prop) : Type | isFalse (h : p → ∀ q : Prop, q) | isTrue (h : p)`: Lean's
  `Decidable` with `False` replaced by its impredicative encoding `∀ q : Prop, q` (the environment
  of `OCB_gen` admits one block after `B`, so `False` is not declared);
* `Eq`, `Iff` (Metalean's blocks), `propext`.

The model is that of `OCB_gen` for `B` and `Dec` (`HB1I`, relation family `WB1`), extended by the
interpretation of `Eq` and `Iff` through the same small types (`structInterpK (SmB1 …)`) and by
the value `none` for `propext` (`models_snoc_propext`).

* `headOC_BD`: certificates of the heads of `B` and `Dec` (the two certificates of `OCB_gen`);
* `headOCc_E4`: certificates of all heads of `B`, `Dec`, `Eq`, `Iff` (`headOC_sub` for `Eq` and
  `Iff`, erased recursor `RSv`);
* `mE4`: a model of `B`, `Dec`, `Eq`, `Iff`.
-/

namespace NaturalModel.Struct3.PropAxRun

open Metalean Metalean.StructSemantics Metalean.ClassicalEnv EraseProof EraseProof.Test.NV1
open CategoryTheory
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (HeadOC ErExtendsP headOC_there)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK (structInterpK structInterpK_classical)
open NaturalModel.Struct3.SK.IB (EB ζB wfB hbB)
open NaturalModel.Struct3.SK.GRI (fl1 law1)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.PropAx

universe u

/-! ## The block `Dec` -/

/-- The signature of `Dec`: no levels, one parameter, one sort, two constructors with one
ordinary field each. -/
abbrev decSig : IndSig :=
  genSigX 0 1 1 (fun _ => 2) (fun _ => 0) 2 (fl1 2) (fun _ => 1) (fun _ => 0)
    (fun _ f => f.elim0) (fun _ f => f.elim0)

/-- `Dec (p : Prop) : Type | isFalse (h : p → ∀ q : Prop, q) | isTrue (h : p)`. -/
@[reducible] def decBlock {ζ : Sigs} : Inductive ζ decSig where
  params := #t[.prop]
  indices _ := .nil
  level := .succ .zero
  ctors _ c := {
    ordinary := fun _ => match c with
      | ⟨0, _⟩ => ⟨.forallE (.var ⟨0, by simp⟩) (.forallE .prop (.var ⟨2, by simp⟩)), .zero⟩
      | ⟨_ + 1, _⟩ => ⟨.var ⟨0, by simp⟩, .zero⟩
    recursive f := Fin.elim0 f
    targetIndices i := Fin.elim0 i }

theorem decBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E decBlock :=
  ⟨.snoc .nil ⟨_, trivial, .sortDF⟩,
    fun _ => .nil,
    fun _ c => match c with
      | ⟨0, _⟩ => {
        ordinary := fun f => match f with
          | ⟨0, _⟩ => ⟨by
              refine .defeqDF (l := .succ .zero) ?_ (.forallEDF (.var .sortDF)
                (.forallEDF .sortDF (.var .sortDF) (.var .sortDF))
                (.forallEDF .sortDF (.var .sortDF) (.var .sortDF)))
              rw [Level.imax_zero, Level.imax_zero]
              exact .sortDF,
            (by first | exact Or.inl rfl | exact Or.inr fun ν => by simp [Nat.imax])⟩
        recursive f := Fin.elim0 f
        targetIndices i := Fin.elim0 i }
      | ⟨1, _⟩ => {
        ordinary := fun f => match f with
          | ⟨0, _⟩ => ⟨.var .sortDF, (by first | exact Or.inl rfl | exact Or.inr fun ν => by simp [Nat.imax])⟩
        recursive f := Fin.elim0 f
        targetIndices i := Fin.elim0 i }⟩

theorem decSig_ne : decSig ≠ bSig := fun h => by have := congrArg IndSig.nparams h; simp at this

/-! ## The environment -/

abbrev ζ2 : Sigs := ζB.snoc (.inductive decSig)
abbrev ζ3 : Sigs := ζ2.snoc (.inductive Eq.sig)
abbrev ζ4 : Sigs := ζ3.snoc (.inductive Iff.sig)
abbrev ζ5 : Sigs := ζ4.snoc (.const .axiom 0)

def E2 : Env ζ2 := EB.snoc (.inductive decBlock)
def E3 : Env ζ3 := E2.snoc (.inductive Eq.block)
def E4 : Env ζ4 := E3.snoc (.inductive Iff.block)

abbrev ηeq4 : Head ζ4 (.inductive Eq.sig) := .there .here
abbrev ηiff4 : Head ζ4 (.inductive Iff.sig) := .here

/-- `B`, `Dec`, `Eq`, `Iff`, `propext`. -/
def E5 : Env ζ5 := E4.snoc (.axiom (propextType ηeq4 ηiff4))

theorem heq4 : (E4.get ηeq4).block = Eq.block := by simp! [E4, E3, Env.get, Entry.block]
theorem hiff4 : (E4.get ηiff4).block = Iff.block := by simp! [E4, Env.get, Entry.block]

theorem wf2 : EnvWF E2 := .snoc wfB (.inductive (decBlock_wf _))
theorem wf3 : EnvWF E3 := .snoc wf2 (.inductive (Eq.wf _))
theorem wf4 : EnvWF E4 := .snoc wf3 (.inductive (Iff.wf _))
theorem wf5 : EnvWF E5 := .snoc wf4 (.axiom (propextType_isType heq4 hiff4))

/-! ## The model -/

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- The λ□ environment: `B` and the generic block `G` with two constructors of arity `1`. -/
abbrev ρD : RParams := ρG 2 (fun c => (fun _ => 1) c + (fun _ => 0) c)

/-- The small types: those of `OCB_gen` for `Dec`. -/
noncomputable abbrev SmD := SmB1 hm hi (rfl : decSig = decSig) decBlock

noncomputable abbrev IndD : IndInterp (MR hm hi ρD) := structInterpK (SmD hm hi)

noncomputable abbrev QD := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρD)

noncomputable abbrev H2 : HeadSem ζ2 (MR hm hi ρD) := HB1I hm hi (rfl : decSig = decSig) decBlock

noncomputable abbrev H3 : HeadSem ζ3 (MR hm hi ρD) :=
  (H2 hm hi).snoc (sig := .inductive Eq.sig) ((IndD hm hi).sem E2 (H2 hm hi) Eq.block)

noncomputable abbrev H4 : HeadSem ζ4 (MR hm hi ρD) :=
  (H3 hm hi).snoc (sig := .inductive Iff.sig) ((IndD hm hi).sem E3 (H3 hm hi) Iff.block)

theorem mE2 : Models (QD hm hi) (IndD hm hi) E2 (H2 hm hi) := Models.nil.ind.ind

theorem mE3 : Models (QD hm hi) (IndD hm hi) E3 (H3 hm hi) := (mE2 hm hi).ind

theorem mE4 : Models (QD hm hi) (IndD hm hi) E4 (H4 hm hi) := (mE3 hm hi).ind

theorem HS2 {ℓ : Nat} (ν : Param ℓ → Nat) : HeadSound E2 (MR hm hi ρD) (H2 hm hi) ν :=
  headSound_of_ok wf2 ((mE2 hm hi).ok wf2) ν

theorem HS3 {ℓ : Nat} (ν : Param ℓ → Nat) : HeadSound E3 (MR hm hi ρD) (H3 hm hi) ν :=
  headSound_of_ok wf3 ((mE3 hm hi).ok wf3) ν

/-! ## The erasure -/

/-- `B` to NV-0's `B`, the constructors of `Dec` to `construct iidG c`, its recursor to `recGP`. -/
abbrev Ep2 : ErParams ζ2 :=
  EpB1 (ι := decSig) 2 (fun _ => 1) (fun _ => 0) (fun _ f => f.elim0) (fun _ c => c)

/-- The erased recursor of a subsingleton block (as `EpSub`). -/
def recSub (ι : IndSig) (s : Nat) (ms : List LBTerm) (m : LBTerm) : LBTerm :=
  (EpSub ι).recr Head.here s ms m

theorem recSub_closed (ι : IndSig) : ∀ s k ms m, (∀ a ∈ ms, closedn k a = true) →
    closedn k m = true → closedn k (recSub ι s ms m) = true :=
  fun s k ms m h₁ h₂ => (EpSub_closed ι).recr Head.here s k ms m h₁ h₂

abbrev Ep3 : ErParams ζ3 := EpSnoc (Ep2) .box (recSub Eq.sig)
abbrev Ep4 : ErParams ζ4 := EpSnoc (Ep3) .box (recSub Iff.sig)

theorem hc2 : (Ep2).Closed := hcB1 _
theorem hc4 : (Ep4).Closed :=
  EpSnoc_closed (EpSnoc_closed hc2 rfl (recSub_closed _)) rfl (recSub_closed _)

/-! ## Certificates -/

/-- **The certificates of `B` and `Dec`**, as in `OCB_gen`. -/
theorem headOC_BD : ∀ {sig : Sig} (θ : Head ζ2 sig),
    HeadOC (SR hm hi ρD) E2 (H2 hm hi) (Ep2) θ
  | _, .here =>
    headOC_genX_eq hm hi (WB1 hm hi rfl decBlock) rfl decBlock (fun _ => 0) (fun _ => rfl)
      (fun _ _ _ t v => hWB1I hm hi rfl decBlock decSig_ne t v)
      (fun us pv x => NaturalModel.Struct3.SK.small_tree_of_wf (SmD hm hi) wfB (castI_wf rfl (decBlock_wf _))
        (HSB1 hm hi rfl decBlock _ us) rfl pv x)
      wf2 (fun ν => HSB1 hm hi rfl decBlock _ ν) (law1 2) (fun _ c => c) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  | _, .there .here =>
    headOC_there _ (HeadSem.extends_snoc _ _) (Ep := EpB0)
      ⟨(fun η => nomatch η), fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
      (headOC_BX hm hi ⟨rfl, rfl, by exact rfl⟩ (WB1 hm hi rfl decBlock) (E₀ := Env.nil)
        (H₀ := HeadSem.trivial .nil _) (hWB1B hm hi rfl decBlock decSig_ne _ _) (fun _ _ => rfl)
        (fun _ _ _ => rfl))

theorem hEpSub (ι : IndSig) {ζ₀ : Sigs} {Ep : ErParams ζ₀} (s : Fin ι.nsorts) (xs : List LBTerm)
    (t : LBTerm) :
    (EpSnoc (sig := .inductive ι) Ep .box (recSub ι)).recr Head.here s xs t =
      RSv ι.nctors (flT ι.nctors) (fun i => (ctorT ι i).nfields)
        (fun i => (ctorT ι i).nrecFields) (fun i => (ctorT ι i).recursiveArity)
        (fun i => (ctorT ι i).recursiveTarget) (ι.nsorts + 1) s xs := by
  show (if h : s.val < ι.nsorts then _ else _) = _
  rw [dite_eq_left s.isLt]

theorem eq_subsingleton {ζ : Sigs} : (Eq.block (ζ := ζ)).Subsingleton :=
  ⟨rfl, fun _ _ _ => Subsingleton.elim _ _, fun _ _ => rfl, fun _ _ => .inr ⟨rfl, rfl⟩,
    fun _ _ f => Fin.elim0 f⟩

theorem iff_subsingleton {ζ : Sigs} : (Iff.block (ζ := ζ)).Subsingleton :=
  ⟨rfl, fun _ _ _ => Subsingleton.elim _ _, fun _ _ => rfl, fun _ _ => .inl rfl, fun s c f => by
    fin_cases s; fin_cases c; fin_cases f <;> exact fun ν => by simp⟩

/-- **The certificates of all heads of `B`, `Dec`, `Eq`, `Iff`.** -/
theorem headOCc_E4 : ∀ {sig : Sig} (θ : Head ζ4 sig),
    HeadOCc (SR hm hi ρD) E4 (H4 hm hi) (Ep4) θ
  | _, .here =>
    headOC_sub (SR hm hi ρD) (SmD hm hi) (Iff.block (ζ := ζ3)) iff_subsingleton rfl
      (fun _ c f => by fin_cases c; fin_cases f <;> rfl) wf4 (fun ν => HS3 hm hi ν)
      (hEpSub Iff.sig)
  | _, .there .here =>
    headOCc_there (HeadSem.extends_snoc _ _) (erExtendsP_EpSnoc _ _ _)
      (headOC_sub (SR hm hi ρD) (SmD hm hi) (Eq.block (ζ := ζ2)) eq_subsingleton rfl
        (fun _ _ f => Fin.elim0 f) wf3 (fun ν => HS2 hm hi ν) (hEpSub Eq.sig))
  | _, .there (.there θ) =>
    headOCc_there (HeadSem.extends_snoc _ _) (erExtendsP_EpSnoc _ _ _)
      (headOCc_there (HeadSem.extends_snoc _ _) (erExtendsP_EpSnoc _ _ _)
        (headOCc_of_headOC (headOC_BD hm hi θ)))

end NaturalModel.Struct3.PropAxRun
