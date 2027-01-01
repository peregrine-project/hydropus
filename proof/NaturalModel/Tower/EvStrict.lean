import LcnfProof.PassBN.EvalS
import LcnfProof.Sim.Basic
import NaturalModel.RealDisp

/-!
# The evaluation with the run-time numbers as an evaluation system

`EvSys.strict R fl lenv`: `LBEvalS R fl lenv`, the evaluation of λ□ that the compiler passes start
from, as an `EvSys`. The computed constants are the λ□ axioms that `R` realises. It needs flags
without constructor blocks, and `StrictGood`: every result of `R` at a constant of `lenv` evaluates
to itself.
-/

set_option autoImplicit false

open EraseProof AsmNat LcnfProof.Sim LcnfProof.PassB.N

namespace NaturalModel.Tower

/-- The results of the realised axioms of `lenv` evaluate to themselves. -/
def StrictGood (R : Realizer) (fl : WcbvFlags) (lenv : GlobalDeclarations) : Prop :=
  ∀ c ar g vs r, lookupConst lenv c = some ⟨none⟩ → R c = some (ar, g) → g vs = some r →
    LBEvalS R fl lenv r r

variable {R : Realizer} {fl : WcbvFlags} {lenv : GlobalDeclarations}

theorem evalS_idem (hR : StrictGood R fl lenv) {s t : LBTerm} (h : LBEvalS R fl lenv s t) :
    LBEvalS R fl lenv t t := by
  induction h with
  | box => exact .atom rfl
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue h₁ _ _ h₄ h₅ ihf iha => exact .fixValue h₁ ihf iha h₄ h₅
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projProp => exact .atom rfl
  | construct h₁ h₂ _ h₄ _ ihf iha => exact .construct h₁ h₂ ihf h₄ iha
  | appCong _ h₂ _ ihf iha => exact .appCong ihf h₂ iha
  | prim => exact .prim
  | atom ha => exact .atom ha
  | axConst a b c => exact .axConst a b c
  | axPartial _ hl hR' hlt _ ihf iha =>
    have h := LBEvalS.axPartial ihf hl hR' hlt iha
    rw [LcnfProof.Sim.mkApps_snoc] at h ⊢
    exact h
  | axFull _ hl hR' _ _ hg _ _ => exact hR _ _ _ _ _ hl hR' hg

theorem headOf_of_spine : ∀ (b : LBTerm) (ds : List Nat), spine b = some ds → headOf b = .bvar 0
  | .bvar 0, _, _ => rfl
  | .bvar (_ + 1), _, h => by simp [spine] at h
  | .app f a, ds, h => by
    simp only [spine] at h
    split at h
    · rename_i ds' _ hf _
      exact headOf_of_spine f ds' hf
    · cases h
  | .box, _, h | .fvar _, _, h | .lambda _ _, _, h | .letIn _ _ _, _, h | .const _, _, h
  | .construct _ _ _, _, h | .case _ _ _, _, h | .proj _ _, _, h | .fix _ _, _, h
  | .prim _, _, h => by simp [spine] at h

/-- One more argument `v` for a realised axiom `c` of `lenv` applied to `vs`. -/
inductive AxStepS (R : Realizer) (lenv : GlobalDeclarations) : LBTerm → LBTerm → LBTerm → Prop
  | partialApp {c : Kername} {vs : List LBTerm} {ar : Nat} {g : List LBTerm → Option LBTerm}
      {v : LBTerm} : lookupConst lenv c = some ⟨none⟩ → R c = some (ar, g) → vs.length + 1 < ar →
      AxStepS R lenv (mkApps (.const c) vs) v (mkApps (.const c) (vs ++ [v]))
  | full {c : Kername} {vs : List LBTerm} {ar : Nat} {g : List LBTerm → Option LBTerm}
      {v r : LBTerm} : lookupConst lenv c = some ⟨none⟩ → R c = some (ar, g) → vs.length + 1 = ar →
      g (vs ++ [v]) = some r → AxStepS R lenv (mkApps (.const c) vs) v r

/-- **The evaluation of the compiler passes**, as an evaluation system. -/
@[reducible] def _root_.EraseProof.EvSys.strict (R : Realizer) (fl : WcbvFlags) (lenv : GlobalDeclarations)
    (hfl : fl.with_constructor_as_block = false) (hR : StrictGood R fl lenv) : EvSys fl lenv where
  Ev := LBEvalS R fl lenv
  ax t := isRAxApp R lenv t = true
  axK c := lookupConst lenv c = some ⟨none⟩ ∧ ∃ ar g, R c = some (ar, g) ∧ 0 < ar
  axStep := AxStepS R lenv
  betaOK na b := encLit? (.lambda na b) = none
  betaOK_anon _ := rfl
  betaOK_head na b h := by
    cases na with
    | anon => rfl
    | named s =>
      have hs : spine b = none := by
        cases e : spine b with
        | none => rfl
        | some ds => exact absurd (headOf_of_spine b ds e) h
      simp [encLit?, hs]
  ax_head := by
    intro t h
    unfold isRAxApp at h
    split at h
    · rename_i c hc
      refine ⟨c, hc, ?_⟩
      cases hl : lookupConst lenv c with
      | none => simp [hl] at h
      | some d =>
        obtain ⟨b⟩ := d
        cases b with
        | none => rfl
        | some b => simp [hl] at h
    · cases h
  axK_none h := h.1
  step := by
    intro t v
    constructor
    · intro h
      cases h with
      | box a b => exact .box a b
      | beta a o b c => exact .beta a b c o
      | zeta a b => exact .zeta a b
      | iota a b c d e f g => exact .iota a b c d e f g
      | iotaSing a b c d e => exact .iotaSing a b c d e
      | fix a b c d e => exact .fix a b c d e
      | fixValue a b c d e => exact .fixValue a b c d e
      | fix' a b c d e => exact .fix' a b c d e
      | delta a b c => exact .delta a b c
      | proj a b c d e f => exact .proj a b c d e f
      | projProp a b c => exact .projProp a b c
      | construct a b c d e => exact .construct a b c d e
      | appCong a b c =>
        simp only [Bool.or_eq_false_iff] at b
        exact .appCong a (by simp only [Bool.or_eq_false_iff]; exact b.1) c (by simp [b.2])
      | prim => exact .prim
      | atom a => exact .atom a
      | axConst a b c => exact .axConst ⟨a, _, _, b, c⟩
      | axPartial a b c d e =>
        exact .axApp a (isRAxApp_mkApps b c) e (.partialApp b c d)
      | axFull a b c d e f => exact .axApp a (isRAxApp_mkApps b c) e (.full b c d f)
    · intro h
      cases h with
      | box a b => exact .box a b
      | beta a b c o => exact .beta a o b c
      | zeta a b => exact .zeta a b
      | iota a b c d e f g => exact .iota a b c d e f g
      | iotaBlock a => simp [hfl] at a
      | iotaSing a b c d e => exact .iotaSing a b c d e
      | fix a b c d e => exact .fix a b c d e
      | fixValue a b c d e => exact .fixValue a b c d e
      | fix' a b c d e => exact .fix' a b c d e
      | delta a b c => exact .delta a b c
      | proj a b c d e f => exact .proj a b c d e f
      | projBlock a => simp [hfl] at a
      | projProp a b c => exact .projProp a b c
      | construct a b c d e => exact .construct a b c d e
      | constructBlock a => simp [hfl] at a
      | appCong a b c d =>
        exact .appCong a (by rw [b, Bool.false_or]; simpa using d) c
      | prim => exact .prim
      | atom a => exact .atom a
      | axConst a => obtain ⟨a, _, _, b, c⟩ := a; exact .axConst a b c
      | axApp a _ e s =>
        cases s with
        | partialApp b c d => exact .axPartial a b c d e
        | full b c d f => exact .axFull a b c d e f
  idem h := evalS_idem hR h
  det h h' := h.toD.deterministic h'.toD

end NaturalModel.Tower
