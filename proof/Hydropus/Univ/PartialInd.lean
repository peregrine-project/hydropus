import Hydropus.Univ.PartialBlock
import MetaleanExt.StructSemantics.BlockInterp

/-!
# The rules of the quotients and of the blocks, at one instance

`BlockOK S R E H η us` is `BlockOK` for one instance `us` of the block: the parts of the block are sound there (`BlockSnd`). `EqValid` is for
one level, and has the premise that the level is good: at another level the parameters of the constructor are in no sort.
-/

set_option autoImplicit false
set_option Elab.async false

universe w

open Metalean

namespace Pm.Metalean.StructSemantics

/-- A sort with a member is at a good level. -/
theorem good_of_mem_sortVal {ℓ : ℕ} {M : StructModel.{w}} {ν : Param ℓ → ℕ} {l : Level ℓ} {o : M.Obj}
    (h : M.Mem o (M.decode (sortVal M ν l))) : M.Good (l.eval ν) := by
  by_contra hg
  rw [sortVal, M.decode_tyVal] at h
  exact M.not_mem_univ hg o h

/-- `Eq` at the level `us 0` is equality of values, if the level is good. -/
def EqValid {ζ : Sigs} {M : StructModel.{w}} (H : HeadSem ζ M) (ηeq : Head ζ (.inductive Eq.sig)) (us : Fin 1 → ℕ) : Prop :=
  M.Good (us 0) → ∀ (ps : Fin 2 → M.Obj) (is : Fin 1 → M.Obj), (∃ c : M.U (us 0), ps 0 = M.tyVal ⟨us 0, c⟩) → M.Mem (ps 1) (M.decode (ps 0)) →
    M.Mem (is 0) (M.decode (ps 0)) → ∃ c : M.U 0, H.ind ηeq 0 us ps is = M.tyVal ⟨0, c⟩ ∧ (Nonempty (M.El c) ↔ ps 1 = is 0)

end Pm.Metalean.StructSemantics

partial_module MetaleanExt.StructSemantics.QuotSound

partial_source MetaleanExt.StructSemantics.QuotSound with
  "(ihr : Sound E M H ν Γ r₁ r₂ (Quot.relType α₁)) :\n    Sound E M H ν Γ (.quot η l α₁ r₁) (.quot η l α₂ r₂)" =>
    "(ihr : Sound E M H ν Γ r₁ r₂ (Quot.relType α₁)) (hg : M.Good ((Level.max .one l).eval ν)) :\n    Sound E M H ν Γ (.quot η l α₁ r₁) (.quot η l α₂ r₂)"
  "tyVal_mem_sortVal (Q.quotTy _ _ _) (by" => "tyVal_mem_sortVal (Q.quotTy _ _ _) hg (by"
  "M.mem_univ_iff.1" => "ModelCore.mem_univ_iff.mp M"
  "mem_sortVal_iff.1" => "mem_sortVal_iff.mp"
  "(hEq : EqValid H (E.get η).eqHead)\n    {l₁ l₂ : Level ℓ}" => "{l₁ l₂ : Level ℓ}\n    (hEq : EqValid H (E.get η).eqHead fun i => (![l₂] i).eval ν)"
  "(hEq : EqValid H (E.get η).eqHead) {l₁ l₂ : Level ℓ}" => "{l₁ l₂ : Level ℓ} (hEq : EqValid H (E.get η).eqHead fun i => (![l₂] i).eval ν)"
  "hEq (fun i => (![l₂] i).eval ν)\n" => "hEq (good_of_mem_sortVal (ν := ν) (l := l₂) (by have hm := (ihβ γ hγ).2; rwa [den_sort] at hm))\n"

/-! ## Blocks -/

partial_transport Metalean.StructSemantics.blockSem

namespace Pm.Metalean.StructSemantics

variable {M : StructModel.{w}} (S : SmallModel M) (R : RecrSem M)

/-- The validity of the head of a block at the instance `us`. -/
def BlockOK {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ M) {ι : IndSig} (η : Head ζ (.inductive ι)) (us : Fin ι.nlevels → ℕ) : Prop :=
  ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ M) (I₀ : Inductive ζ₀ ι) (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as),
    η = Head.here.map pre.sigs ∧ (H₀.snoc (sig := .inductive ι) (blockSem S R E₀ H₀ I₀)).ExtendsP pre.sigs H ∧
      EnvWF (E₀.snoc (.inductive I₀)) ∧ BlockSnd E₀ M H₀ I₀ us

theorem BlockOK.there {ζ : Sigs} {sig : Sig} {E : Env ζ} {entry : Entry ζ sig} {H : HeadSem ζ M} {H₂ : HeadSem (ζ.snoc sig) M}
    (X : H.Extends H₂) {ι : IndSig} {η : Head ζ (.inductive ι)} {us : Fin ι.nlevels → ℕ} (h : BlockOK S R E H η us) :
    BlockOK S R (E.snoc entry) H₂ η.there us := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, hη, hX, hE₀, HS⟩ := h
  exact ⟨ζ₀, E₀, H₀, I₀, Env.Prefix.step pre, by subst hη; rfl, hX.step X, hE₀, HS⟩

theorem BlockOK.here {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ι : IndSig} {I : Inductive ζ ι} {us : Fin ι.nlevels → ℕ}
    (hE : EnvWF (E.snoc (.inductive I))) (HS : BlockSnd E M H I us) :
    BlockOK S R (E.snoc (.inductive I)) (H.snoc (sig := .inductive ι) (blockSem S R E H I)) .here us :=
  ⟨_, E, H, I, Env.Prefix.refl, rfl, HeadSem.ExtendsP.refl _, hE, HS⟩

end Pm.Metalean.StructSemantics

partial_module MetaleanExt.StructSemantics.IndInterp

partial_source MetaleanExt.StructSemantics.IndInterp with
  "is₁ i)) :\n    Sound E M H ν Γ (.ind η s ls" => "is₁ i)) (hg : M.Good ((E.get η).block.level{ls}.eval ν)) :\n    Sound E M H ν Γ (.ind η s ls"
  "tyVal_mem_sortVal _ (by rw [Level.eval_inst]; rfl)" => "tyVal_mem_sortVal _ (hlev ▸ hg) (by rw [Level.eval_inst]; rfl)"

partial_transport Metalean.StructSemantics.ctxVal_map Metalean.StructSemantics.den_block Metalean.StructSemantics.ctxVal_block
  Metalean.StructSemantics.indVal_zero Metalean.StructSemantics.SemTele

partial_source MetaleanExt.StructSemantics.IndClassical skip nonemptyValid_of_blockOK mem_den_imp iffValid_of_blockOK with
  "(hok : BlockOK S R E H η)\n    (heq : (E.get η).block = Eq.block) : EqValid H η" =>
    "{us : Fin 1 → Nat} (hok : BlockOK S R E H η us)\n    (heq : (E.get η).block = Eq.block) : EqValid H η us"
  "intro us ps is h0 h1 h2" => "intro hg ps is h0 h1 h2"
  "exact tyVal_mem_sortVal _ rfl\n    · rw [den_var]\n      exact h1" => "exact tyVal_mem_sortVal _ hg rfl\n    · rw [den_var]\n      exact h1"

namespace Pm

/-- Semantic typing of a typed telescope that is sound. -/
theorem Metalean.StructSemantics.semTele_of_sound {ζ : Sigs} {E : Env ζ} {M : StructSemantics.StructModel.{w}} {H : StructSemantics.HeadSem ζ M}
    {ℓ : ℕ} {ν : Param ℓ → ℕ} (_ : EnvWF E) {P : Level ℓ → Prop} {a : ℕ} {Γ₀ : Ctx ζ ℓ 0 a} {b : ℕ} {Δ : Ctx ζ ℓ a b}
    (HS : StructSemantics.TeleSnd E M H ν Γ₀ Δ) (_ : E[Γ₀] ⊢ ok) (hWF : TeleWF E P Γ₀ Δ) : StructSemantics.SemTele E M H ν Γ₀ Δ := by
  induction hWF with
  | nil => trivial
  | snoc hΔ ht ih =>
    obtain ⟨u, -, ht⟩ := ht
    refine ⟨ih HS.1, u, ht, fun δ hδ => ?_⟩
    have hm := (HS.2 u ht δ hδ).2
    rw [StructSemantics.den_sort] at hm
    exact StructSemantics.mem_sortVal_iff.mp hm

end Pm

partial_both MetaleanExt.StructSemantics.TeleSem MetaleanExt.StructSemantics.IndCtor
