import Hydropus.Univ.PartialEnv
import NaturalModel.Er.Gen.Cert

/-!
# Realizers over a set of judgements

The realizability judgement of the general erasure relation (`RealP`, `RSubG`), copied to the models with universes at some levels only
(`PartialCore.lean`). There soundness holds for the derivations at good levels only. So the lemmas here take a set `J` of judgements that are
sound in the model (`JSound`), and use soundness for the members of `J` alone.

* `ty_unique`: a value has one type in the model. It replaces the uniqueness of types of the typing rules, which gives no judgement of `J`.
* `realJ_app`, `realJ_let`: the cases of an application and of a kept `let`. Both use one judgement of `J`, that of the term at the expected type.
-/

set_option autoImplicit false
set_option Elab.async false

universe u

open Metalean EraseProof
open NaturalModel.Struct3 (Val ν0 kleene CompR compR_app compR_mono compR_val)
open NaturalModel.SetModel.Real (RParams Ev substl_app)

namespace Pm.NaturalModel.E4.Gen

open Pm.Metalean.StructSemantics

/-- **A value has one type** in the model. -/
theorem ty_unique {M : StructModel.{u}} {A B : M.Ty} {o : M.Obj} (hA : M.Mem o A) (hB : M.Mem o B) : A = B := by
  obtain ⟨x, rfl⟩ := hA
  obtain ⟨y, hy⟩ := hB
  obtain ⟨a, A⟩ := A
  obtain ⟨b, B⟩ := B
  by_cases h : a = 0 <;> by_cases hB : b = 0
  · subst h hB
    exact congrArg (Sigma.mk 0) (M.propEquiv.injective (ULift.down_injective (propext
      (iff_of_true ((M.prop_nonempty_iff _).1 ⟨x⟩) ((M.prop_nonempty_iff _).1 ⟨y⟩)))))
  · rw [M.enc_zero (A := ⟨a, A⟩) h, M.enc_ne_zero (A := ⟨b, B⟩) hB] at hy; cases hy
  · rw [M.enc_zero (A := ⟨b, B⟩) hB, M.enc_ne_zero (A := ⟨a, A⟩) h] at hy; cases hy
  · rw [M.enc_ne_zero (A := ⟨b, B⟩) hB, M.enc_ne_zero (A := ⟨a, A⟩) h] at hy
    grind

end Pm.NaturalModel.E4.Gen

partial_transport NaturalModel.Struct3.AsmStruct.relO_mem NaturalModel.Struct3.AsmStruct.relO_enc NaturalModel.Struct3.AsmStruct.relO_zero
  NaturalModel.Struct3.AsmStruct.relO_univ NaturalModel.Struct3.Comp NaturalModel.E4.RealP NaturalModel.E4.EnvOK.val NaturalModel.E4.EnvOK.closed
  NaturalModel.Struct3.AsmStruct.rel_pi NaturalModel.E4.realP_let NaturalModel.E4.Gen.apL_tele

namespace Pm.NaturalModel.E4.Gen

open Pm.Metalean.StructSemantics Pm.NaturalModel.Struct3 Pm.NaturalModel.E4
open _root_.NaturalModel.E4.Gen (Cx CxWF cxWF_letv rl rl_snoc)
open _root_.NaturalModel.E4 (subst_extend_eq)

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}

/-- A set of judgements on closed level arguments. -/
abbrev Judg (ζ : Sigs) : Type := ∀ {n : ℕ}, Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop

variable (E H) in
/-- **The judgements of `J` are derivable, and sound in the model.** -/
structure JSound (J : Judg ζ) : Prop where
  defeq : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {a b t : Expr ζ 0 n}, J Γ a b t → E[Γ] ⊢ a ≡ b : t
  snd : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {a b t : Expr ζ 0 n}, J Γ a b t → E[Γ] ⊢ ok → Sound E M H ν0 Γ a b t

section
variable {J : Judg ζ} (HJ : JSound E H J) {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ)
include HJ hΓ hγ

/-- The semantic type of a type of `J`. -/
theorem JSound.decode {T : Expr ζ 0 n} {l : Level 0} (hT : J Γ T T (.sort l)) :
    M.decode (den E M H ν0 Γ T γ) = ⟨l.eval ν0, M.decodeAt (l.eval ν0) (den E M H ν0 Γ T γ)⟩ :=
  decode_of_mem_sortVal (den_sort (E := E) (H := H) (Γ := Γ) .. ▸ (HJ.snd hT hΓ γ hγ).2)

/-- A computation at one type is one at each type that `J` gives to the term. -/
theorem JSound.retype {S : AsmStruct M (kleene.{u} ρ)} {e T : Expr ζ 0 n} {A : M.Ty} {t : LBTerm} (he : J Γ e e T)
    (h : Comp S A (den E M H ν0 Γ e γ) t) : Comp S (M.decode (den E M H ν0 Γ T γ)) (den E M H ν0 Γ e γ) t := by
  obtain ⟨w, hw⟩ := h.1
  rw [ty_unique (HJ.snd he hΓ γ hγ).2 (S.relO_mem (h.2 w hw).2)]
  exact h

end

variable {S : AsmStruct M (kleene.{u} ρ)} {J : Judg ζ}

/-- **The case of an application.** From `J`: the judgement of the application at the expected type `T`. The type of the result of the function
needs only a derivation without a bound: that `T` has the same value follows since the value of the application has one type. -/
theorem realJ_app (hE : EnvWF E) (HJ : JSound E H J) {n : ℕ} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop}
    (hP : EnvOK E H P Γ) (hΓ : E[Γ] ⊢ ok) {f a t T : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0} {tf ta : LBTerm}
    (ht : E[Γ] ⊢ t : .sort l₁) (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) (hT : J Γ (.app f a) (.app f a) T)
    (hl : l₂.eval ν0 ≠ 0) (ihf : RealP E H S P Γ f (.forallE t t') tf) (iha : RealP E H S P Γ a t ta) :
    RealP E H S P Γ (.app f a) T (.app tf ta) := by
  intro γ σ hσ
  have hm := (HJ.snd hT hΓ γ (hP.val γ σ hσ)).2
  rw [substl_app]
  have CF := ihf γ σ hσ
  have CA := iha γ σ hσ
  refine compR_app ρ CF.1 CA.1 fun wf wa hwf hwa => ?_
  obtain ⟨_, hrf⟩ := CF.2 wf hwf
  obtain ⟨hva, x, hx, hrx⟩ := CA.2 wa hwa
  rw [den_forallE_eq hE (hΓ.snoc ⟨_, ht⟩) ht', M.decode_tyVal] at hrf
  obtain ⟨y, hy, hry⟩ := hrf
  refine compR_mono ρ (fun w hw => ?_) (((S.rel_pi _ _ hl y wf).1 hry).2 x wa hva hrx)
  have hy' : M.piElt _ _ _ (M.piEquiv _ _ y) = y := (M.piEquiv _ _).symm_apply_apply y
  have hr := (S.relO_enc (A := ⟨l₂.eval ν0, M.decodeAt (l₂.eval ν0) (den E M H ν0 (Γ.snoc t) t'
    (Fin.snoc (α := fun _ => M.Obj) γ (M.enc _ x)))⟩)).2 hw
  rw [den_app, ← hy, ← hx, ← hy', M.app_enc _ hl _ _ x] at hm ⊢
  rwa [ty_unique hm (S.relO_mem hr)]

/-- **The case of a kept `let`.** From `J`: the judgement of the `let` at the expected type `T`. The type `r` of the instance of the body is any
type. -/
theorem realJ_let (HJ : JSound E H J) {n : ℕ} {Γ : Ctx ζ 0 0 n} {P P' : (Fin n → M.Obj) → List LBTerm → Prop} (hP : EnvOK E H P Γ)
    (hΓ : E[Γ] ⊢ ok) {t t₀ v r T : Expr ζ 0 n} {b : Expr ζ 0 (n + 1)} {va tb : LBTerm}
    (hP' : ∀ γ σ w, P γ σ → Val ρ w → S.RelO (M.decode (den E M H ν0 Γ t γ)) (den E M H ν0 Γ v γ) w → P' γ (w :: σ))
    (hT : J Γ (.letE t₀ v b) (.letE t₀ v b) T) (ihv : RealP E H S P Γ v t va) (ihb : RealP E H S P' Γ (b.inst v) r tb) :
    RealP E H S P Γ (.letE t₀ v b) T (.letIn .anon va tb) := fun γ σ hσ =>
  HJ.retype hΓ (hP.val γ σ hσ) hT (realP_let hP hP' ihv ihb γ σ hσ)

end Pm.NaturalModel.E4.Gen
