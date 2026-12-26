import NaturalModel.HRelSound
import NaturalModel.ZSet
import NaturalModel.AsmZ

open Metalean.OldSet

/-!
# The parametric pair of ZF-presented models; the pair (assemblies, sets)

* `parH Z₁ Z₂`: the pair whose admissible relations at level `l` are all relations between the
  carriers with witness sets in `S_ l` (`relSet`). Its laws hold when the carriers of
  the codes of level `l` lie in `S_ l` (`Small`): `parH_laws`.
* `Small setZ`, `Small (asmZ rp)`; the pair `asmSetH rp := parH (asmZ rp) setZ` and its laws.
* Identity extension: `HEqRel C₁ C₂ R` (equal carriers, related iff equal); `heqRel_piW`: the
  witness of `∀` of identity relations is an identity relation (function extensionality of
  Aczel's functions).
* `hrel_closed_eq`: a closed term whose type has an identity relation has equal denotations in
  the two models.
-/

namespace NaturalModel.SetModel

open Metalean ZFSet NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

/-- The carriers of the codes of level `l` lie in `S_ l`. -/
def Small (Z : ZModel.{u}) : Prop := ∀ l a, a ∈ Z.car (Z.sort l) → Z.car a ∈ S_ l

/-- The parametric pair: all relations between carriers, with witness sets in `S_ l`. -/
noncomputable def parH (Z₁ Z₂ : ZModel.{u}) : HModel.{u} where
  Z₁ := Z₁
  Z₂ := Z₂
  U l a₁ a₂ := relSet l (Z₁.car a₁) (Z₂.car a₂)

theorem parH_laws {Z₁ Z₂ : ZModel.{u}} (h₁ : Small Z₁) (h₂ : Small Z₂) : HLaws (parH Z₁ Z₂) where
  sort l := by
    show Aczel.lam _ _ ∈ relSet (l + 1) _ _
    exact aczel_lam_mem_pi fun a₁ ha₁ => aczel_lam_mem_pi fun a₂ ha₂ =>
      relSet_mem_sort l (h₁ l a₁ ha₁) (h₂ l a₂ ha₂)
  prop p₁ p₂ R hp₁ hp₂ hR x₁ hx₁ x₂ hx₂ w hw w' hw' :=
    eq_of_mem_truth (app_app_mem_relSet (l := 0) hR hx₁ hx₂) hw hw'
  pi l₁ l₂ A₁ A₂ F₁ F₂ RA RF hA₁ hA₂ hF₁ hF₂ hRA hRF := by
    dsimp only [parH, HModel.piW] at hA₁ hA₂ hF₁ hF₂ hRA hRF ⊢
    unfold relSet
    rw [Z₁.car_pi l₁ l₂ A₁ F₁ hA₁ hF₁, Z₂.car_pi l₁ l₂ A₂ F₂ hA₂ hF₂]
    refine aczel_lam_mem_pi fun f₁ hf₁ => aczel_lam_mem_pi fun f₂ hf₂ => ?_
    rw [← imax_three l₁ l₂]
    refine aczel_pi_mem_sort (h₁ l₁ A₁ hA₁) fun x₁ hx₁ =>
      aczel_pi_mem_sort (h₂ l₁ A₂ hA₂) fun x₂ hx₂ =>
      aczel_pi_mem_sort (app_app_mem_relSet hRA hx₁ hx₂) fun r hr => ?_
    exact app_app_mem_relSet (hRF x₁ hx₁ x₂ hx₂ r hr) (aczel_app_mem_pi hf₁ hx₁)
      (aczel_app_mem_pi hf₂ hx₂)

theorem small_setZ : Small setZ.{u} := fun _ _ h => h

theorem small_asmZ (rp : Real.RParams) : Small (NaturalModel.Asm.asmZ.{u} rp) := by
  intro l a h
  have h' : a ∈ NaturalModel.Asm.V.{u} l := by
    have := h
    simp only [NaturalModel.Asm.asmZ, NaturalModel.Asm.zsort,
      NaturalModel.Asm.fst_mkCode] at this
    exact this
  exact NaturalModel.Asm.fst_mem_of_mem_V h'

/-- The pair (assembly model, Metalean's set model) with all relations at universes. -/
noncomputable abbrev asmSetH (rp : Real.RParams) : HModel.{u} :=
  parH (NaturalModel.Asm.asmZ.{u} rp) setZ.{u}

theorem asmSetH_laws (rp : Real.RParams) : HLaws (asmSetH.{u} rp) :=
  parH_laws (small_asmZ rp) small_setZ

/-! ## Identity extension -/

/-- `R` is an identity relation between `C₁` and `C₂`: the carriers are equal and two elements
are related (have a witness) exactly when they are equal. -/
def HEqRel (C₁ C₂ R : ZFSet.{u}) : Prop :=
  C₁ = C₂ ∧ ∀ x₁ ∈ C₁, ∀ x₂ ∈ C₂, (∃ w, w ∈ Aczel.app (Aczel.app R x₁) x₂) ↔ x₁ = x₂

/-- **Identity extension at `∀`.** -/
theorem heqRel_piW (M : HModel.{u}) {l₁ l₂ : Nat} {A₁ A₂ : ZFSet.{u}}
    {F₁ F₂ : ZFSet.{u} → ZFSet.{u}} {RA : ZFSet.{u}}
    {RF : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hA₁ : A₁ ∈ M.Z₁.car (M.Z₁.sort l₁)) (hA₂ : A₂ ∈ M.Z₂.car (M.Z₂.sort l₁))
    (hF₁ : ∀ x₁ ∈ M.Z₁.car A₁, F₁ x₁ ∈ M.Z₁.car (M.Z₁.sort l₂))
    (hF₂ : ∀ x₂ ∈ M.Z₂.car A₂, F₂ x₂ ∈ M.Z₂.car (M.Z₂.sort l₂))
    (hRA : HEqRel (M.Z₁.car A₁) (M.Z₂.car A₂) RA)
    (hRF : ∀ x ∈ M.Z₁.car A₁, ∀ r ∈ Aczel.app (Aczel.app RA x) x,
      HEqRel (M.Z₁.car (F₁ x)) (M.Z₂.car (F₂ x)) (RF x x r)) :
    HEqRel (M.Z₁.car (M.Z₁.pi A₁ F₁)) (M.Z₂.car (M.Z₂.pi A₂ F₂)) (M.piW A₁ A₂ F₁ F₂ RA RF) := by
  obtain ⟨hC, hR⟩ := hRA
  have hrefl : ∀ x ∈ M.Z₁.car A₁, ∃ r, r ∈ Aczel.app (Aczel.app RA x) x := by
    intro x hx
    have hx' : x ∈ M.Z₂.car A₂ := by rw [← hC]; exact hx
    exact (hR x hx x hx').mpr rfl
  have hCF : ∀ x ∈ M.Z₁.car A₁, M.Z₁.car (F₁ x) = M.Z₂.car (F₂ x) := fun x hx => by
    obtain ⟨r, hr⟩ := hrefl x hx
    exact (hRF x hx r hr).1
  have e₁ := M.Z₁.car_pi l₁ l₂ A₁ F₁ hA₁ hF₁
  have e₂ := M.Z₂.car_pi l₁ l₂ A₂ F₂ hA₂ hF₂
  have hPi : M.Z₁.car (M.Z₁.pi A₁ F₁) = M.Z₂.car (M.Z₂.pi A₂ F₂) := by
    rw [e₁, e₂, ← hC]
    exact Aczel.pi_congr hCF
  refine ⟨hPi, fun f₁ hf₁ f₂ hf₂ => ?_⟩
  have hf₂₁ : f₂ ∈ M.Z₁.car (M.Z₁.pi A₁ F₁) := by rw [hPi]; exact hf₂
  have hw : Aczel.app (Aczel.app (M.piW A₁ A₂ F₁ F₂ RA RF) f₁) f₂ =
      Aczel.pi (M.Z₁.car A₁) fun x₁ => Aczel.pi (M.Z₂.car A₂) fun x₂ =>
        Aczel.pi (Aczel.app (Aczel.app RA x₁) x₂) fun r =>
          Aczel.app (Aczel.app (RF x₁ x₂ r) (Aczel.app f₁ x₁)) (Aczel.app f₂ x₂) := by
    unfold HModel.piW
    rw [Aczel.app_lam hf₁, Aczel.app_lam hf₂]
  rw [hw]
  have pf₁ : f₁ ∈ Aczel.pi (M.Z₁.car A₁) fun x => M.Z₁.car (F₁ x) := by rw [← e₁]; exact hf₁
  have pf₂ : f₂ ∈ Aczel.pi (M.Z₁.car A₁) fun x => M.Z₁.car (F₁ x) := by rw [← e₁]; exact hf₂₁
  have app₂ : ∀ x ∈ M.Z₁.car A₁, ∀ f ∈ Aczel.pi (M.Z₁.car A₁) (fun x => M.Z₁.car (F₁ x)),
      Aczel.app f x ∈ M.Z₂.car (F₂ x) := fun x hx f hf => by
    rw [← hCF x hx]; exact aczel_app_mem_pi hf hx
  constructor
  · rintro ⟨w, hw⟩
    rw [← aczel_lam_app pf₁, ← aczel_lam_app pf₂]
    refine Aczel.lam_congr fun x hx => ?_
    obtain ⟨r, hr⟩ := hrefl x hx
    have hx' : x ∈ M.Z₂.car A₂ := by rw [← hC]; exact hx
    have h1 := aczel_app_mem_pi hw hx
    beta_reduce at h1
    have h2 := aczel_app_mem_pi h1 hx'
    beta_reduce at h2
    have h3 : Aczel.app (Aczel.app (Aczel.app w x) x) r ∈
        Aczel.app (Aczel.app (RF x x r) (Aczel.app f₁ x)) (Aczel.app f₂ x) :=
      aczel_app_mem_pi h2 hr
    have hm₁ : Aczel.app f₁ x ∈ M.Z₁.car (F₁ x) := aczel_app_mem_pi pf₁ hx
    have hm₂ : Aczel.app f₂ x ∈ M.Z₂.car (F₂ x) := app₂ x hx f₂ pf₂
    exact ((hRF x hx r hr).2 (Aczel.app f₁ x) hm₁ (Aczel.app f₂ x) hm₂).mp ⟨_, h3⟩
  · rintro rfl
    classical
    refine ⟨Aczel.lam (M.Z₁.car A₁) fun x₁ => Aczel.lam (M.Z₂.car A₂) fun x₂ =>
      Aczel.lam (Aczel.app (Aczel.app RA x₁) x₂) fun r =>
        if h : ∃ w, w ∈ Aczel.app (Aczel.app (RF x₁ x₂ r) (Aczel.app f₁ x₁))
          (Aczel.app f₁ x₂) then h.choose else ∅, ?_⟩
    refine aczel_lam_mem_pi fun x₁ hx₁ => aczel_lam_mem_pi fun x₂ hx₂ =>
      aczel_lam_mem_pi fun r hr => ?_
    obtain rfl : x₁ = x₂ := (hR x₁ hx₁ x₂ hx₂).mp ⟨r, hr⟩
    have hex : ∃ w, w ∈ Aczel.app (Aczel.app (RF x₁ x₁ r) (Aczel.app f₁ x₁))
        (Aczel.app f₁ x₁) :=
      ((hRF x₁ hx₁ r hr).2 (Aczel.app f₁ x₁) (aczel_app_mem_pi pf₁ hx₁) (Aczel.app f₁ x₁)
        (app₂ x₁ hx₁ f₁ pf₁)).mpr rfl
    simp only [dif_pos hex]
    exact hex.choose_spec

/-! ## Closed terms at a type with an identity relation -/

section Closed

variable {M : HModel.{u}} {E : Env ζ} {ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}}

/-- **Closed terms at an identity type have equal denotations in the two models.** -/
theorem hrel_closed_eq (L : HLaws M) (hrule₁ : ZRules M.Z₁ E ε₁ ![])
    (hrule₂ : ZRules M.Z₂ E ε₂ ![]) (hE : EnvWF E) (hA : HRelAtomRulesS M ε₁ ε₂ εR E)
    {t A : Expr ζ 0 0} (ht : E[.nil] ⊢ t : A)
    (hid : HEqRel (M.Z₁.car (zden M.Z₁ ε₁ ![] ![] A)) (M.Z₂.car (zden M.Z₂ ε₂ ![] ![] A))
      (tmH M ε₁ ε₂ εR ![] ![] ![] A)) :
    zden M.Z₁ ε₁ ![] ![] t = zden M.Z₂ ε₂ ![] ![] t := by
  have hc₁ : ZCtx M.Z₁ ε₁ ![] ![] (.nil : Ctx ζ 0 0 0) := fun v => v.elim0
  have hc₂ : ZCtx M.Z₂ ε₂ ![] ![] (.nil : Ctx ζ 0 0 0) := fun v => v.elim0
  have hρ : HRelCtx M ε₁ ε₂ εR (.nil : Ctx ζ 0 0 0) ![] ![] ![] := fun v => v.elim0
  have H := hrelSoundness M ε₁ ε₂ L hrule₁ hrule₂ hE hA ht ![] ![] ![] hc₁ hc₂ hρ
  exact (hid.2 _ (zsoundness _ hrule₁ hE ht ![] hc₁).mem _
    (zsoundness _ hrule₂ hE ht ![] hc₂).mem).mp ⟨_, H.2⟩

end Closed

end NaturalModel.SetModel
