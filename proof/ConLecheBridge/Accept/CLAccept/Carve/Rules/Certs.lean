import CLAccept.Carve.Rules.DefEq
import CLAccept.Carve.MathlibBase

/-!
# The telescope certificate and the argument lists (`CertsF`, `DefEqList`)
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Subst Ren Expr Defeq TypeEq IsType CtxWF SubstWF)
open ConLeche.RulesG

variable {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {lps : LvCtx}

theorem certsF_nil {d : Nat} {T : CExpr} : CertsFML E B lps d T [] := by
  intro Γ tys hΓ hT hargs T' args' hT' hty hall _
  cases hall; trivial

theorem certsF_cert (hE : Metalean.EnvWF E) {d : Nat} {ty body arg ta : CExpr}
    {rest : List CExpr} (harg : InferML E B lps .full d arg ta) (hta : DefEqML E B lps d ta ty)
    (hrest : CertsFML E B lps d (body.instantiate1 arg) rest) :
    CertsFML E B lps d (.forallE ty body) (arg :: rest) := by
  intro Γ tys hΓ hT hargs T' args' hT' hty hall hwall
  obtain ⟨ty', body', hty', hbody', rfl⟩ := hT'.forallE_inv
  cases hall with
  | cons ha hrest' =>
    rename_i arg' rest'
    obtain ⟨hwa, hwrest⟩ := List.forall₂_cons.mp hwall
    obtain ⟨k, hk⟩ := hty
    obtain ⟨l₁, l₂, hty'l, hbody'l, -⟩ := hk.forallE_ty_inv
    obtain ⟨ta', hta', htafv, hata⟩ := harg Γ tys hΓ (hargs arg (by simp)) arg' ha
      (fun h => nomatch h) (fun _ => hwa)
    obtain ⟨k', hk'⟩ := hata.regular
    have heq : E[Γ] ⊢ ta' ≡ ty' : .sort k' :=
      ConvOK.ofSort hE hΓ.wf (hta Γ tys hΓ htafv hT.1 ta' ty' _ _ hta' hty' hk' hty'l) hk'
    have harg' : E[Γ] ⊢ arg' : ty' := .defeqDF heq hata
    have hinst : E[Γ] ⊢ body'.inst arg' : .sort l₂ := by
      have := hbody'l.substitution (SubstWF.inst hΓ.wf harg'); simpa [Expr.inst] using this
    refine ⟨ty', body', rfl, harg', ?_⟩
    exact hrest Γ tys hΓ (FvTys.instantiate1 (hargs arg (by simp)) hT.2 0)
      (fun a ha => hargs a (by simp [ha])) _ rest' (hbody'.inst ha) ⟨l₂, hinst⟩ hrest'
      hwrest

theorem defEqList_nil {d : Nat} : DefEqListML E B lps d [] [] := by
  intro Γ tys hΓ ha hb xs ys hxs hys
  cases hxs; cases hys; exact .nil

theorem defEqList_cons {d : Nat} {a b : CExpr} {as bs : List CExpr}
    (h : DefEqML E B lps d a b) (hs : DefEqListML E B lps d as bs) :
    DefEqListML E B lps d (a :: as) (b :: bs) := by
  intro Γ tys hΓ ha hb xs ys hxs hys
  cases hxs with
  | cons hx hxs' =>
  cases hys with
  | cons hy hys' =>
  exact .cons (fun A A' hxA hyA' => h Γ tys hΓ (ha a (by simp)) (hb b (by simp)) _ _ A A'
      hx hy hxA hyA')
    (hs Γ tys hΓ (fun a h => ha a (by simp [h])) (fun b h => hb b (by simp [h])) _ _ hxs' hys')

end CLAccept
