import Middle.LBoxNat.RealizerRoute
import LcnfProof.Init.Bridge

/-!
# The source side of the λ□ entry

A λ□ program read from a file (MetaRocq's erasure, Peregrine's Rocq plugin) is evaluated by
`LBEval defaultFlags`, the transcription of MetaRocq's `EWcbvEval.eval` on `LBTerm`
(`EraseProof.Boundary.eeval_emb_iff`). The route's λ□ passes and pass B are stated for the
strict semantics `LBEvalS RNatS` (the `Nat` axioms realised, β not applied to a limb encoding).
This file relates the two for programs without axioms and without the binder `limbs`:

* `lbeval_toPD`: `LBEval defaultFlags` is included in `LBEvalPD (fun _ => none) defaultFlags`
  (no realised axiom; the constructor-block rules are off under the default flags).
* `lbeval_toS`: under `srcOK` (no axiom in the environment, every body and the main term with small
  integers and without the binder `limbs`), a run of `LBEval defaultFlags` from the main term to a
  first-order value `v` is a run of `LBEvalS RNatS defaultFlags` to `v`
  (by `LcnfProof.Init.bridge` with the realizer correspondence `RealCorr`).

First-order values (`FoVal`): constructor spines over first-order values and `□` (the erased
parameters and proofs inside a value); every inductive type, not only `Nat`.
-/

open Lean EraseProof LcnfProof LcnfProof.Sim AsmNat
open LcnfProof.PassB.N (LBEvalS RNatS)

namespace LBoxEntry

/-! ## First-order values -/

/-- **First-order λ□ values**: constructor spines (`mkApps (construct i c []) xs`) over first-order
values, and `□`. -/
inductive FoVal : LBTerm → Prop
  | box : FoVal .box
  | ctor {i : InductiveId} {c : Nat} {xs : List LBTerm} : (∀ x ∈ xs, FoVal x) →
      FoVal (mkApps (.construct i c List.nil) xs)

theorem FoVal.encT_eq {v : LBTerm} (h : FoVal v) : Init.encT v = v := by
  induction h with
  | box => rfl
  | @ctor i c xs _ ih =>
    rw [Init.encT_mkApps]
    have e : xs.map Init.encT = xs := by
      conv => rhs; rw [← List.map_id xs]
      exact List.map_congr_left ih
    rw [e]; rfl

/-- A first-order value is an argument value of every realizer for the inductives `I` that contain
its constructors (here: all). -/
theorem FoVal.rarg {v : LBTerm} (h : FoVal v) : Middle.LBoxNat.RArg (fun _ => true) v := by
  induction h with
  | box => exact .box
  | ctor _ ih => exact .ctor rfl ih

/-! ## `LBEval` without realised axioms -/

/-- **`LBEval` under flags without constructor blocks is `LBEvalPD` without realised axioms.** -/
theorem lbeval_toPD {fl : WcbvFlags} (hb : fl.with_constructor_as_block = false)
    {lenv : GlobalDeclarations} {t v : LBTerm} (h : LBEval fl lenv t v) :
    LBEvalPD (fun _ => none) fl lenv t v := by
  induction h using LBEval.ind with
  | box _ _ ih1 ih2 => exact .box ih1 ih2
  | beta _ _ _ ih1 ih2 ih3 => exact .beta ih1 ih2 ih3
  | zeta _ _ ih1 ih2 => exact .zeta ih1 ih2
  | iota a _ c d e f _ ih1 ih2 => exact .iota a ih1 c d e f ih2
  | iotaBlock a => rw [hb] at a; cases a
  | iotaSing a _ c d _ ih1 ih2 => exact .iotaSing a ih1 c d ih2
  | fix a _ _ d _ ih1 ih2 ih3 => exact .fix a ih1 ih2 d ih3
  | fixValue a _ _ d e ih1 ih2 => exact .fixValue a ih1 ih2 d e
  | fix' a _ c _ _ ih1 ih2 ih3 => exact .fix' a ih1 c ih2 ih3
  | delta a b _ ih => exact .delta a b ih
  | proj a _ c d e _ ih1 ih2 => exact .proj a ih1 c d e ih2
  | projBlock a => rw [hb] at a; cases a
  | projProp a _ c ih => exact .projProp a ih c
  | construct a b _ d _ ih1 ih2 => exact .construct a b ih1 d ih2
  | constructBlock a => rw [hb] at a; cases a
  | appCong _ b _ ih1 ih2 =>
    refine .appCong ih1 ?_ ih2
    have hr : ∀ t, isRAxAppP (fun _ => none) lenv t = false := by
      intro t
      unfold isRAxAppP
      split <;> simp
    simp only [hr, Bool.or_false]
    exact b
  | prim => exact .prim
  | atom a => exact .atom a

/-! ## Checks on the environment -/

/-- Every constant body of the environment satisfies `f`. -/
def bodiesAll (f : LBTerm → Bool) (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun e => match e.2 with
    | .constantDecl ⟨some b⟩ => f b
    | _ => true

/-- Every constant of the environment has a body: the program has no axiom. -/
def axFree (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun e => match e.2 with
    | .constantDecl ⟨none⟩ => false
    | _ => true

theorem lookupConst_mem {lenv : GlobalDeclarations} {c : Kername} {d : ConstantBody}
    (h : lookupConst lenv c = some d) : ∃ k, (k, GlobalDecl.constantDecl d) ∈ lenv := by
  unfold lookupConst at h
  split at h
  · rename_i k cb hf
    cases h
    exact ⟨k, List.mem_of_find?_eq_some hf⟩
  · cases h

theorem bodiesAll_spec {f : LBTerm → Bool} {lenv : GlobalDeclarations}
    (h : bodiesAll f lenv = true) {c : Kername} {d : ConstantBody} {b : LBTerm}
    (hc : lookupConst lenv c = some d) (hb : d.cst_body = some b) : f b = true := by
  obtain ⟨k, hm⟩ := lookupConst_mem hc
  have := List.all_eq_true.mp h _ hm
  obtain ⟨b'⟩ := d
  cases hb
  simpa using this

theorem axFree_spec {lenv : GlobalDeclarations} (h : axFree lenv = true) {c : Kername}
    {d : ConstantBody} (hc : lookupConst lenv c = some d) : d.cst_body.isSome = true := by
  obtain ⟨k, hm⟩ := lookupConst_mem hc
  have := List.all_eq_true.mp h _ hm
  obtain ⟨b⟩ := d
  cases b with
  | none => simp at this
  | some _ => rfl

/-- **The condition of the source side**: no axiom; every body and the main term with integers at
most `smallMax` and without a λ that binds `limbs`. -/
def srcOK (lenv : GlobalDeclarations) (t : LBTerm) : Bool :=
  axFree lenv && bodiesAll (fun b => Init.smallLits b && Init.noLimbs b) lenv &&
    Init.smallLits t && Init.noLimbs t

theorem realCorr_none {lenv : GlobalDeclarations} (h : axFree lenv = true) :
    Init.RealCorr (fun _ => none) RNatS lenv where
  ax _ _ _ _ hR := by cases hR
  head _ _ _ _ _ hR := by cases hR

theorem envOK_of {lenv : GlobalDeclarations}
    (h : bodiesAll (fun b => Init.smallLits b && Init.noLimbs b) lenv = true) : Init.EnvOK lenv := by
  intro c d b hc hb
  have := bodiesAll_spec h hc hb
  simpa only [Bool.and_eq_true] using this

/-- **`LBEval` to a first-order value is `LBEvalS RNatS`** on a program with `srcOK`. -/
theorem lbeval_toS {lenv : GlobalDeclarations} {t v : LBTerm} (hk : srcOK lenv t = true)
    (h : LBEval defaultFlags lenv t v) (hv : FoVal v) :
    LBEvalS RNatS defaultFlags lenv t v := by
  simp only [srcOK, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨hax, hb⟩, hs⟩, hn⟩ := hk
  have h1 := (Init.bridge (realCorr_none hax) (envOK_of hb) (lbeval_toPD rfl h) hn).1
  rwa [Init.encT_of_small hs, hv.encT_eq] at h1

end LBoxEntry
