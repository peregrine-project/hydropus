import CLAccept.Carve.TransLemmas
import MetaleanExt.Compat.Typing.TypeEq
import MetaleanExt.Compat.Typing.Inversion
import Metalean.Typing.Structure
import MetaleanExt.Compat.Metatheory.SubjectReduction
import CLAccept.Carve.MathlibBase

/-!
# The translation up to the parameters of projections

The projection clause of `TrX` (`TrX.proj`) reads `.proj S i e` as the recursor of the bound
structure (`Inductive.IsStructure.projTerm η ls ps f m`) with the levels `ls` and the parameters
`ps` as data: `TrX` is a function only on terms without projections (`TrX.det_np`). Two
translations of one term are related by `PEq` (equal up to the levels and parameters of their
projection terms, `TrX.peq`), and two typed `PEq`-related terms are definitionally equal at the
type of the first (`PEq.defeq`): the typing of a projection term fixes its levels and fixes its
parameters up to conversion (`recr_inv`, `Defeq.ind_inj`), and `IsStructure.projTerm_congr`
compares the two. `defeq_refl` uses this where two translations of one term meet.

`ProjB E B`: every bound structure head's block is the environment's; it is a field of `Open`, as `natLits` is.
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head Expr Defeq TypeEq IsType Subst Ren)

variable {ζ : Sigs}

/-- Every bound structure head's block is the environment's block at its head. -/
def ProjB (E : Env ζ) (B : CBinds ζ) : Prop :=
  ∀ {S : CName} {h : SHead ζ}, B.proj S = some h → (E.get h.η).block = h.I

/-- `PEq B x y`: `x` and `y` are equal up to the levels and parameters of the projection terms of
structures bound by `B`. Its `letE` case has the form of `TrX`'s inlined `let` (the body is a
weakened term), which keeps it closed under substitution. -/
inductive PEq (B : CBinds ζ) {ℓ : Nat} : {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n → Prop
  | var {n : Nat} (v : Fin n) : PEq B (.var v) (.var v)
  | sort {n : Nat} (l : Metalean.Level ℓ) : PEq B (.sort l : Expr ζ ℓ n) (.sort l)
  | closed {n : Nat} (t : Expr ζ ℓ 0) : PEq B (t.wkClosed : Expr ζ ℓ n) t.wkClosed
  | app {n : Nat} {f₁ f₂ a₁ a₂ : Expr ζ ℓ n} :
      PEq B f₁ f₂ → PEq B a₁ a₂ → PEq B (.app f₁ a₁) (.app f₂ a₂)
  | lam {n : Nat} {A₁ A₂ : Expr ζ ℓ n} {b₁ b₂ : Expr ζ ℓ (n + 1)} :
      PEq B A₁ A₂ → PEq B b₁ b₂ → PEq B (.lam A₁ b₁) (.lam A₂ b₂)
  | forallE {n : Nat} {A₁ A₂ : Expr ζ ℓ n} {b₁ b₂ : Expr ζ ℓ (n + 1)} :
      PEq B A₁ A₂ → PEq B b₁ b₂ → PEq B (.forallE A₁ b₁) (.forallE A₂ b₂)
  | letE {n : Nat} {T₁ T₂ v₁ v₂ c₁ c₂ : Expr ζ ℓ n} :
      PEq B c₁ c₂ → PEq B (.letE T₁ v₁ c₁.wk) (.letE T₂ v₂ c₂.wk)
  | proj {n : Nat} {S : CName} {h : SHead ζ} (hB : B.proj S = some h)
      {f : Fin (h.ι.ctors h.s h.c).nfields}
      {ls₁ ls₂ : Fin h.ι.nlevels → Metalean.Level ℓ} {ps₁ ps₂ : Fin h.ι.nparams → Expr ζ ℓ n}
      {m₁ m₂ : Expr ζ ℓ n} :
      PEq B m₁ m₂ → PEq B (h.hst.projTerm h.η ls₁ ps₁ f m₁) (h.hst.projTerm h.η ls₂ ps₂ f m₂)

theorem wk_rename_lift {ℓ n m : Nat} (ρ : Ren n m) (c : Expr ζ ℓ n) :
    c.wk.rename ρ.lift = (c.rename ρ).wk := by
  rw [← Expr.subst_vars, TrX.vars_lift, Expr.wk_subst_lift, Expr.subst_vars]

namespace PEq

variable {B : CBinds ζ} {ℓ : Nat}

theorem rename {n : Nat} {x y : Expr ζ ℓ n} (h : PEq B x y) {m : Nat} (ρ : Ren n m) :
    PEq B (x.rename ρ) (y.rename ρ) := by
  induction h generalizing m with
  | var v => exact .var _
  | sort l => exact .sort _
  | closed t => rw [← Expr.subst_vars, Expr.wkClosed_subst]; exact .closed _
  | app _ _ ihf iha => exact .app (ihf ρ) (iha ρ)
  | lam _ _ ihA ihb => exact .lam (ihA ρ) (ihb ρ.lift)
  | forallE _ _ ihA ihb => exact .forallE (ihA ρ) (ihb ρ.lift)
  | letE _ ihc =>
    show PEq B (.letE _ _ (Expr.rename ρ.lift (Expr.wk _)))
      (.letE _ _ (Expr.rename ρ.lift (Expr.wk _)))
    rw [wk_rename_lift, wk_rename_lift]
    exact .letE (ihc ρ)
  | proj hB _ ihm =>
    rw [← Expr.subst_vars, ← Expr.subst_vars]
    simp only [Metalean.Inductive.IsStructure.projTerm_subst]
    refine .proj hB ?_
    rw [Expr.subst_vars, Expr.subst_vars]
    exact ihm ρ

theorem lift_peq {n m : Nat} {σ₁ σ₂ : Subst ζ ℓ n m} (hσ : ∀ v, PEq B (σ₁ v) (σ₂ v)) :
    ∀ v, PEq B (σ₁.lift v) (σ₂.lift v) := by
  intro v
  cases v using Fin.lastCases with
  | last => rw [Subst.lift_last, Subst.lift_last]; exact .var _
  | cast v => rw [Subst.lift_castSucc, Subst.lift_castSucc]; exact (hσ v).rename _

theorem subst {n : Nat} {x y : Expr ζ ℓ n} (h : PEq B x y) {m : Nat} {σ₁ σ₂ : Subst ζ ℓ n m}
    (hσ : ∀ v, PEq B (σ₁ v) (σ₂ v)) : PEq B (x.subst σ₁) (y.subst σ₂) := by
  induction h generalizing m with
  | var v => exact hσ v
  | sort l => exact .sort _
  | closed t => rw [Expr.wkClosed_subst, Expr.wkClosed_subst]; exact .closed _
  | app _ _ ihf iha => exact .app (ihf hσ) (iha hσ)
  | lam _ _ ihA ihb => exact .lam (ihA hσ) (ihb (lift_peq hσ))
  | forallE _ _ ihA ihb => exact .forallE (ihA hσ) (ihb (lift_peq hσ))
  | letE _ ihc =>
    show PEq B (.letE _ _ (Expr.subst σ₁.lift (Expr.wk _)))
      (.letE _ _ (Expr.subst σ₂.lift (Expr.wk _)))
    rw [Expr.wk_subst_lift, Expr.wk_subst_lift]
    exact .letE (ihc hσ)
  | proj hB _ ihm =>
    simp only [Metalean.Inductive.IsStructure.projTerm_subst]
    exact .proj hB (ihm hσ)

theorem inst {n : Nat} {x y : Expr ζ ℓ (n + 1)} (h : PEq B x y) {a₁ a₂ : Expr ζ ℓ n}
    (ha : PEq B a₁ a₂) : PEq B (x.inst a₁) (y.inst a₂) := by
  refine h.subst fun v => ?_
  cases v using Fin.lastCases with
  | last => rw [Subst.extend_last, Subst.extend_last]; exact ha
  | cast v => rw [Subst.extend_castSucc, Subst.extend_castSucc]; exact .var _

end PEq

/-- A typed projection term: the major is typed at the structure applied to parameters that are
convertible to the term's. -/
theorem projTerm_inv {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : Metalean.IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (hst : (E.get η).block.IsStructure s c) {ls : Fin ι.nlevels → Metalean.Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {f : Fin (ι.ctors s c).nfields} {m A : Expr ζ ℓ n}
    (hx : E[Γ] ⊢ hst.projTerm η ls ps f m : A) :
    ∃ ps' : Fin ι.nparams → Expr ζ ℓ n,
      (∀ p, E[Γ] ⊢ ps' p ≡ ps p : (E.get η).block.paramType ls ps' p) ∧
      E[Γ] ⊢ m : .ind η s ls ps' hst.indices := by
  rw [Metalean.Inductive.IsStructure.projTerm_eq_recr] at hx
  obtain ⟨ps', -, -, is', maj', -, hps, -, -, -, hmaj, -, -⟩ := hx.recr_inv
  rw [hst.indices_eq is'] at hmaj
  exact ⟨ps', hps, hmaj.right⟩

/-- **Two typed projection terms of one field with definitionally equal majors are
definitionally equal**: the majors' types fix the levels and the parameters up to conversion
(`projTerm_inv`, `Defeq.ind_inj`), and `IsStructure.projTerm_congr` compares the terms. -/
theorem projTerm_defeq {E : Env ζ} (hE : Metalean.EnvWF E) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} (hst : (E.get η).block.IsStructure s c)
    {ls₁ ls₂ : Fin ι.nlevels → Metalean.Level ℓ} {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {f : Fin (ι.ctors s c).nfields} {m₁ m₂ A A' : Expr ζ ℓ n}
    (hx : E[Γ] ⊢ hst.projTerm η ls₁ ps₁ f m₁ : A) (hy : E[Γ] ⊢ hst.projTerm η ls₂ ps₂ f m₂ : A')
    (hmm : ∀ {T T' : Expr ζ ℓ n}, E[Γ] ⊢ m₁ : T → E[Γ] ⊢ m₂ : T' → E[Γ] ⊢ m₁ ≡ m₂ : T) :
    E[Γ] ⊢ hst.projTerm η ls₁ ps₁ f m₁ ≡ hst.projTerm η ls₂ ps₂ f m₂ : A := by
  obtain ⟨q₁, hq₁, hm₁⟩ := projTerm_inv hst hx
  obtain ⟨q₂, hq₂, hm₂⟩ := projTerm_inv hst hy
  have hmm := hmm hm₁ hm₂
  obtain ⟨u, hu⟩ := TypeEq.sort_uniq hE hΓ (Defeq.uniqTy hE hΓ hmm.right hm₂)
  have hind₁ : E[Γ] ⊢ .ind η s ls₁ q₁ hst.indices : .sort (E.get η).block.level{ls₁} :=
    hst.indType fun p => (hq₁ p).left
  obtain ⟨rfl, hqq, -⟩ := Defeq.ind_inj hE hΓ (Defeq.retype hE hΓ hu hind₁)
  have hBwf := (hE.entryWF η).block
  have hq12 : ∀ p, E[Γ] ⊢ q₁ p ≡ q₂ p : (E.get η).block.paramType ls₁ q₁ p := hqq
  have hq1ps2 : ∀ p, E[Γ] ⊢ q₁ p ≡ ps₂ p : (E.get η).block.paramType ls₁ q₁ p := fun p =>
    (hq12 p).trans (Defeq.retype hE hΓ (hq₂ p) (hq12 p).right)
  have X1 := hst.projTerm_congr hBwf f hq₁ hm₁
  have X2 := hst.projTerm_congr hBwf f hq1ps2 hmm
  exact Defeq.retype hE hΓ (X1.symm.trans X2) hx

/-- **Two typed `PEq`-related terms are definitionally equal** at the type of the first. -/
theorem PEq.defeq {E : Env ζ} {B : CBinds ζ} (hE : Metalean.EnvWF E) (hPB : ProjB E B)
    {ℓ n : Nat} {x y : Expr ζ ℓ n} (h : PEq B x y) {Γ : Ctx ζ ℓ 0 n} {A A' : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok) (hx : E[Γ] ⊢ x : A) (hy : E[Γ] ⊢ y : A') : E[Γ] ⊢ x ≡ y : A := by
  induction h with
  | var => exact hx
  | sort => exact hx
  | closed => exact hx
  | app _ _ ihf iha =>
    obtain ⟨t₁, t', hf, ha, hT⟩ := hx.app_inv
    obtain ⟨u₁, u', hf', ha', -⟩ := hy.app_inv
    have hff := ihf hΓ hf hf'
    have haa := iha hΓ ha ha'
    obtain ⟨k, hk⟩ := hf.regular
    obtain ⟨l₁, l₂, ht₁, ht', -⟩ := hk.forallE_ty_inv
    have hres := Defeq.inst_congr ht' haa
    exact hT.symm.conv (.appDF ht₁ ht' hff haa hres)
  | lam _ _ ihA ihb =>
    obtain ⟨s₁, -, hb₁, hAx⟩ := hx.lam_inv
    obtain ⟨s₂, -, hb₂, hAy⟩ := hy.lam_inv
    obtain ⟨k₁, hk₁⟩ := hAx.right
    obtain ⟨l₁, -, hA₁, -, -⟩ := hk₁.forallE_ty_inv
    obtain ⟨k₂, hk₂⟩ := hAy.right
    obtain ⟨m₁, -, hA₂, -, -⟩ := hk₂.forallE_ty_inv
    have h12 := ihA hΓ hA₁ hA₂
    have hΓ₂ := hΓ.snoc ⟨_, hA₂⟩
    have hb₁' := h12.snocConv hb₁
    have hbb := ihb hΓ₂ hb₁' hb₂
    obtain ⟨k, hk⟩ := hb₁'.regular
    exact hAx.symm.conv (Defeq.lamDF h12 (h12.symm.snocConv hk) hk (h12.symm.snocConv hbb) hbb)
  | forallE _ _ ihA ihb =>
    obtain ⟨l₁, l₂, hA₁, hb₁, hAx⟩ := hx.forallE_ty_inv
    obtain ⟨m₁, m₂, hA₂, hb₂, -⟩ := hy.forallE_ty_inv
    have h12 := ihA hΓ hA₁ hA₂
    have hΓ₂ := hΓ.snoc ⟨_, hA₂⟩
    have hbb := ihb hΓ₂ (h12.snocConv hb₁) hb₂
    exact hAx.symm.conv (Defeq.forallEDF h12 (h12.symm.snocConv hbb) hbb)
  | @letE n T₁ T₂ v₁ v₂ c₁ c₂ _ ihc =>
    obtain ⟨r₁, ⟨k₁, hk₁⟩, hv₁, hc₁, hAr⟩ := hx.letE_inv
    obtain ⟨r₂, ⟨k₂, hk₂⟩, hv₂, hc₂, -⟩ := hy.letE_inv
    obtain ⟨j₁, hj₁⟩ := hc₁.regular
    obtain ⟨j₂, hj₂⟩ := hc₂.regular
    have hz₁ := Defeq.zeta hk₁ hv₁ hj₁ hc₁
    have hz₂ := Defeq.zeta hk₂ hv₂ hj₂ hc₂
    rw [Expr.inst_wk] at hc₁ hc₂ hz₁ hz₂
    have hcc := ihc hΓ hc₁ hc₂
    exact hAr.symm.conv (hz₁.trans (hcc.trans (Defeq.retype hE hΓ hz₂.symm hcc.right)))
  | @proj n S h hB f ls₁ ls₂ ps₁ ps₂ m₁ m₂ _ ihm =>
    obtain ⟨ι, η, I, s, c, hst⟩ := h
    have hI : (E.get η).block = I := hPB hB
    subst hI
    exact projTerm_defeq hE hΓ hst hx hy fun h₁ h₂ => ihm hΓ h₁ h₂

/-- **Two translations of one term are `PEq`.** -/
theorem TrX.peq {B : CBinds ζ} {lps : LvCtx} {d n : Nat} {e : CExpr}
    {x y : Expr ζ lps.ℓ n} (hx : TrX B lps d n e x) (hy : TrX B lps d n e y) : PEq B x y := by
  induction hx with
  | fvar => cases hy; exact .var _
  | bvar => cases hy; exact .var _
  | sort _ hl => cases hy with | sort _ hl' => rw [hl] at hl'; cases hl'; exact .sort _
  | const _ hB hls =>
    cases hy with
    | const _ hB' hls' =>
      rw [hB] at hB'; cases hB'; rw [hls] at hls'; cases hls'; exact .closed _
  | lit _ hB => cases hy with | lit _ hB' => rw [hB] at hB'; cases hB'; exact .closed _
  | app _ _ ihf iha => cases hy with | app hf ha => exact .app (ihf hf) (iha ha)
  | lam _ _ ihA ihb => cases hy with | lam hA hb => exact .lam (ihA hA) (ihb hb)
  | forallE _ _ ihA ihb => cases hy with | forallE hA hb => exact .forallE (ihA hA) (ihb hb)
  | letE _ _ _ ihT ihv ihb =>
    cases hy with | letE hT hv hb => exact .letE ((ihb hb).inst (ihv hv))
  | proj hi hB _ ihm =>
    cases hy with
    | proj hi' hB' hm =>
      rw [hB] at hB'; cases hB'
      exact .proj hB (ihm hm)

end CLAccept
