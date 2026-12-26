import NaturalModel.CanZ
import MetaleanExt.StructSemantics.Compat
import MetaleanExt.Compat.Typing.TypeEq
import MetaleanExt.Compat.Metatheory.Injectivity

open Metalean.OldSet

/-!
# The gluing judgement

At every valuation `γ` of `Γ` in the glued model and every closed substitution `σ` of `Γ` whose
values realise `γ` (`CtxC`), the pair `(A[σ], t[σ])` realises `⟦t⟧γ` at `⟦A⟧γ`:
```
CJ Γ t A := ∀ γ σ, ZCtx (canZ E) ε ![] γ Γ → E[.nil] ⊢ σ ⊣ Γ → CtxC Γ γ σ →
  RelC (⟦A⟧γ) (⟦t⟧γ) (A[σ], t[σ])
```
Case lemmas (`cr_*`) follow `ar_*`: saturation of the relations replaces `CompF`
(conversion and expansion along `≡`, `cr_conv`, `cr_expand`), congruence of `≡` and the
relation of `∀` give application (`cr_app`), β and saturation give `λ` (`cr_lam`).
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{u})

/-- The denotation in the glued model at universe parameters `![]`. -/
noncomputable abbrev cden {n : Nat} (γ : Fin n → ZFSet.{u}) (e : Expr ζ 0 n) : ZFSet.{u} :=
  zden (canZ E) ε ![] γ e

/-- Realizers of a valuation: the values of a closed substitution. -/
def CtxC {n : Nat} (Γ : Ctx ζ 0 0 n) (γ : Fin n → ZFSet.{u}) (σ : Subst ζ 0 n 0) : Prop :=
  ∀ v, RelC (cden E ε γ (Γ.get v)) (γ v) ((Γ.get v).subst σ, σ v)

/-- **The gluing judgement** (D5). -/
def CJ {n : Nat} (Γ : Ctx ζ 0 0 n) (t A : Expr ζ 0 n) : Prop :=
  ∀ (γ : Fin n → ZFSet.{u}) (σ : Subst ζ 0 n 0), ZCtx (canZ E) ε ![] γ Γ →
    E[.nil] ⊢ σ ⊣ Γ → CtxC E ε Γ γ σ →
      RelC (cden E ε γ A) (cden E ε γ t) (A.subst σ, t.subst σ)

variable {E ε}

theorem CtxC.snoc {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → ZFSet.{u}} {σ : Subst ζ 0 n 0}
    {A : Expr ζ 0 n} {x : ZFSet.{u}} {a : Expr ζ 0 0} (h : CtxC E ε Γ γ σ)
    (hx : RelC (cden E ε γ A) x (A.subst σ, a)) :
    CtxC E ε (Γ.snoc A) (Fin.snoc γ x) (σ.extend a) := by
  intro v
  cases v using Fin.lastCases with
  | last => simpa [Expr.wk_subst_extend] using hx
  | cast v => simpa [Expr.wk_subst_extend] using h v

theorem ctxWF_nil : E[(.nil : Ctx ζ 0 0 0)] ⊢ ok := Tele.Forall.nil

section Sound

variable (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E)
include hrule hE

/-- The denotation of a type is a saturated code. -/
theorem den_mem_VC {n : Nat} {Γ : Ctx ζ 0 0 n} {A : Expr ζ 0 n} {l : Level 0}
    (hA : E[Γ] ⊢ A : .sort l) {γ : Fin n → ZFSet.{u}} (hγ : ZCtx (canZ E) ε ![] γ Γ) :
    cden E ε γ A ∈ VC E (l.eval ![]) := by
  have h := (zsoundness (canZ E) hrule hE hA γ hγ).mem
  change cden E ε γ A ∈ fst (csort E _) at h
  rwa [csort, fst_mkCodeC] at h

theorem cmem {n : Nat} {Γ : Ctx ζ 0 0 n} {t A : Expr ζ 0 n} (h : E[Γ] ⊢ t : A) :
    ∀ γ, ZCtx (canZ E) ε ![] γ Γ → cden E ε γ t ∈ fst (cden E ε γ A) :=
  fun γ hγ => (zsoundness (canZ E) hrule hE h γ hγ).mem

theorem ceq {n : Nat} {Γ : Ctx ζ 0 0 n} {A B T : Expr ζ 0 n} (h : E[Γ] ⊢ A ≡ B : T) :
    ∀ γ, ZCtx (canZ E) ε ![] γ Γ → cden E ε γ A = cden E ε γ B :=
  fun γ hγ => (zsoundness (canZ E) hrule hE h γ hγ).eq

/-- **Expansion**: the judgement is closed under `≡` of terms. -/
theorem cr_expand {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ T : Expr ζ 0 n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : T) (ih : CJ E ε Γ e₂ T) : CJ E ε Γ e₁ T := by
  intro γ σ hγ hσ hC
  obtain ⟨l, hT⟩ := h.regular
  have hV := den_mem_VC hrule hE hT hγ
  have r := ih γ σ hγ hσ hC
  rw [ceq hrule hE h γ hγ]
  have hs := Defeq.substitution hσ h
  have hTs : E[.nil] ⊢ T.subst σ : .sort l := Defeq.substitution hσ hT
  exact ((sat_of_mem_VC E hV) _ _ _ r).2 _ _ (TypeEq.ofDefEq hTs) hs.symm

/-- **Conversion** of the type. -/
theorem cr_conv {n : Nat} {Γ : Ctx ζ 0 0 n} {t A B : Expr ζ 0 n} {l : Level 0}
    (hAB : E[Γ] ⊢ A ≡ B : .sort l) (ih : CJ E ε Γ t A) : CJ E ε Γ t B := by
  intro γ σ hγ hσ hC
  have hV := den_mem_VC hrule hE hAB.left hγ
  have r := ih γ σ hγ hσ hC
  obtain ⟨hty, hcl⟩ := (sat_of_mem_VC E hV) _ _ _ r
  rw [← ceq hrule hE hAB γ hγ]
  exact hcl _ _ (TypeEq.ofDefEq (Defeq.substitution hσ hAB)) hty

omit hrule hE in
/-- **Variables.** -/
theorem cr_var {n : Nat} (Γ : Ctx ζ 0 0 n) (v : Fin n) : CJ E ε Γ (.var v) (Γ.get v) :=
  fun _ _ _ _ hC => hC v

/-- **Types**: a term of a sort. -/
theorem cr_sort {n : Nat} {Γ : Ctx ζ 0 0 n} {t : Expr ζ 0 n} {l : Level 0}
    (ht : E[Γ] ⊢ t : .sort l) : CJ E ε Γ t (.sort l) := by
  intro γ σ hγ hσ _
  change RelC (csort E _) _ _
  rw [csort, relC_mkCodeC]
  exact ⟨den_mem_VC hrule hE ht hγ, Defeq.substitution hσ ht⟩

/-- **Application.** -/
theorem cr_app {n : Nat} {Γ : Ctx ζ 0 0 n} {A f a : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)}
    {l₁ l₂ : Level 0} (hA : E[Γ] ⊢ A : .sort l₁) (hB : E[Γ.snoc A] ⊢ B : .sort l₂)
    (ihf : CJ E ε Γ f (.forallE A B)) (iha : CJ E ε Γ a A) :
    CJ E ε Γ (.app f a) (B.inst a) := by
  intro γ σ hγ hσ hC
  have rf := ihf γ σ hγ hσ hC
  change RelC (cpi E _ _) _ _ at rf
  rw [cpi, relC_mkCodeC] at rf
  obtain ⟨-, -, A₀, B₀, k₁, k₂, hA₀, hB₀, hT, hrel⟩ := rf
  simp only [Expr.subst] at hT
  obtain ⟨hAA, hBB, -⟩ := TypeEq.forallE_inj hE ctxWF_nil hT
  have hVA := den_mem_VC hrule hE hA hγ
  have ra := iha γ σ hγ hσ hC
  obtain ⟨hty, hcl⟩ := (sat_of_mem_VC E hVA) _ _ _ ra
  have ra' := hcl _ _ hAA hty
  have hx := mem_of_relC E hVA ra
  have r := hrel _ hx _ ra'
  have hVB := den_mem_VC hrule hE hB (ZCtx.snoc hγ hx)
  obtain ⟨hty', hcl'⟩ := (sat_of_mem_VC E hVB) _ _ _ r
  have hinst := TypeEq.substitution (SubstWF.inst ctxWF_nil hty) hBB
  change RelC (zden (canZ E) ε ![] γ (B.inst a)) (Aczel.app (cden E ε γ f) (cden E ε γ a))
    ((B.inst a).subst σ, .app (f.subst σ) (a.subst σ))
  rw [zden_inst, Expr.inst_subst]
  exact hcl' _ _ hinst.symm hty'

/-- **`λ`.** -/
theorem cr_lam {n : Nat} {Γ : Ctx ζ 0 0 n} {A : Expr ζ 0 n} {b B : Expr ζ 0 (n + 1)}
    {l₁ l₂ : Level 0} (hA : E[Γ] ⊢ A : .sort l₁) (hB : E[Γ.snoc A] ⊢ B : .sort l₂)
    (hb : E[Γ.snoc A] ⊢ b : B) (ih : CJ E ε (Γ.snoc A) b B) :
    CJ E ε Γ (.lam A b) (.forallE A B) := by
  intro γ σ hγ hσ hC
  have hlam : E[Γ] ⊢ .lam A b : .forallE A B := .lamDF hA hB hB hb hb
  have hm := cmem hrule hE hlam γ hγ
  change RelC (cpi E _ _) _ _
  change _ ∈ fst (cpi E _ _) at hm
  rw [cpi, fst_mkCodeC] at hm
  rw [cpi, relC_mkCodeC]
  have hσ' := SubstWF.lift ⟨l₁, hA⟩ hσ
  have hA₀ : E[.nil] ⊢ A.subst σ : .sort l₁ := Defeq.substitution hσ hA
  have hB₀ : E[Tele.nil.snoc (A.subst σ)] ⊢ B.subst σ.lift : .sort l₂ :=
    Defeq.substitution hσ' hB
  have hb₀ : E[Tele.nil.snoc (A.subst σ)] ⊢ b.subst σ.lift : B.subst σ.lift :=
    Defeq.substitution hσ' hb
  have hF : E[.nil] ⊢ (Expr.forallE A B).subst σ ≡ .forallE (A.subst σ) (B.subst σ.lift) typ :=
    TypeEq.ofDefEq (Defeq.substitution hσ (.forallEDF hA hB hB))
  refine ⟨hm, Defeq.substitution hσ hlam, A.subst σ, B.subst σ.lift, l₁, l₂, hA₀, hB₀, hF,
    fun x hx a ha => ?_⟩
  have hVA := den_mem_VC hrule hE hA hγ
  have ha' : E[.nil] ⊢ a : A.subst σ := ((sat_of_mem_VC E hVA) _ _ _ ha).1
  have happ : Aczel.app (cden E ε γ (.lam A b)) x = cden E ε (Fin.snoc γ x) b :=
    Aczel.app_lam hx
  rw [happ]
  have r := ih (Fin.snoc γ x) (σ.extend a) (ZCtx.snoc hγ hx) (SubstEq.extend ha' hσ)
    (CtxC.snoc hC ha)
  rw [← Expr.inst_subst_lift, ← Expr.inst_subst_lift] at r
  have hVB := den_mem_VC hrule hE hB (ZCtx.snoc hγ hx)
  obtain ⟨hty, hcl⟩ := (sat_of_mem_VC E hVB) _ _ _ r
  have hBa := Defeq.inst_congr hB₀ ha'
  have hbeta := Defeq.beta hA₀ hB₀ hb₀ ha' hBa (Defeq.inst_congr hb₀ ha')
  exact hcl _ _ (TypeEq.ofDefEq hBa) hbeta.symm

end Sound

end NaturalModel.Can
