import CLAccept.Carve.Statement
import CLAccept.Carve.Proj.PEq
import CLAccept.Carve.MathlibBase

/-!
# The lemmas the rule modules share

The context correspondence under a new binder (`CtxOK.snoc`), the translation of closed terms at
any depth (`TrX.closed`), and the elimination of the proof disjunct of `ConvOK`: at a known type
equality by Metalean's proof irrelevance (`ConvOK.typed`), and for types, which are never proofs
(`ConvOK.ofSort`). Every Metalean fact is a lemma of Metalean's metatheory (`Defeq.uniqTy`,
`TypeEq.sort_uniq`, `TypeEq.sort_inj`).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Subst Ren Expr Defeq TypeEq IsType CtxWF)

variable {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {lps : LvCtx}

theorem TrX.closed {e : CExpr} {x : Expr ζ lps.ℓ 0} (h : TrX B lps 0 0 e x) (d : Nat) :
    TrX B lps d d e (x.wkClosed (n := d)) := by
  have := h.rename (d' := d) (m := d) (Fin.castLE (Nat.zero_le d))
    (fun i _ => absurd i.isLt (by omega)) (fun i _ => absurd i.isLt (by omega))
    (Nat.zero_le d) (by omega)
  have e2 := wkClosed_rename x (n := 0) (m := d) (Fin.castLE (Nat.zero_le d))
  rw [show x.wkClosed (n := 0) = x from rfl] at e2
  rwa [e2] at this

theorem CtxOK.snoc {d : Nat} {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr}
    (hΓ : CtxOK E B lps Γ tys) {ty : CExpr} {A : Expr ζ lps.ℓ d}
    (hA : TrX B lps d d ty A) (hfv : FvTys tys d ty) (hty : E[Γ] ⊢ A typ) :
    CtxOK E B lps (Γ.snoc A) (extendTys tys d ty) where
  wf := hΓ.wf.snoc hty
  ty i hi := by
    by_cases hid : i = d
    · subst hid
      have : (⟨i, hi⟩ : Fin (i + 1)) = Fin.last i := rfl
      rw [this, Metalean.Ctx.get_last]
      simp only [extendTys, ite_true]
      exact hA.wk
    · have hi' : i < d := by omega
      rw [Metalean.Ctx.get_snoc Γ A ⟨i, hi⟩ (by simpa using hid)]
      rw [extendTys_lt hi']
      exact (hΓ.ty i hi').wk
  fv i hi := by
    have h1 : FvTys (extendTys tys d ty) d (extendTys tys d ty i) := by
      by_cases hid : i = d
      · subst hid; simp only [extendTys, ite_true]
        exact hfv.congr fun _ hj => extendTys_lt hj
      · rw [extendTys_lt (by omega)]
        exact (hΓ.fv i (by omega)).congr fun _ hj => extendTys_lt hj
    exact h1.mono (Nat.le_succ d)

/-! ## The proof disjunct -/

/-- At a known type equality the proof disjunct gives the typed equality (Metalean's
`proofIrrel`). -/
theorem ConvOK.typed (hE : Metalean.EnvWF E) {n : Nat} {Γ : Ctx ζ lps.ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {x y A : Expr ζ lps.ℓ n}
    (h : ConvOK E lps Γ x y A) (hx : E[Γ] ⊢ x : A) (hy : E[Γ] ⊢ y : A) :
    E[Γ] ⊢ x ≡ y : A := by
  rcases h with h | ⟨⟨P, hxP, hP⟩, _⟩
  · exact h
  · have hAP : E[Γ] ⊢ A ≡ P typ := Defeq.uniqTy hE hΓ hx hxP
    have hyP : E[Γ] ⊢ y : P := hAP.conv hy
    exact hAP.symm.conv (Defeq.proofIrrel hP hxP hyP)

/-- A type is not a proof. -/
theorem not_isProof_of_sort (hE : Metalean.EnvWF E) {n : Nat} {Γ : Ctx ζ lps.ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {x : Expr ζ lps.ℓ n} {u : Metalean.Level lps.ℓ}
    (hx : E[Γ] ⊢ x : .sort u) : ¬ IsProof E lps Γ x := by
  rintro ⟨P, hxP, hP⟩
  have ⟨l, hl⟩ := TypeEq.sort_uniq hE hΓ (Defeq.uniqTy hE hΓ hxP hx)
  -- `P ≡ sort u : sort l`, `P : prop`: so `l = 0`, and `sort u : prop`
  have h0 : l = .zero :=
    TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hl.left hP)
  subst h0
  have hsu : E[Γ] ⊢ .sort u : .prop := hl.right
  have := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hsu Defeq.sortDF)
  exact Metalean.Level.succ_ne_zero u this.symm

/-- Conversion of two types is their typed equality. -/
theorem ConvOK.ofSort (hE : Metalean.EnvWF E) {n : Nat} {Γ : Ctx ζ lps.ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {x y A : Expr ζ lps.ℓ n} {u : Metalean.Level lps.ℓ}
    (h : ConvOK E lps Γ x y A) (hx : E[Γ] ⊢ x : .sort u) : E[Γ] ⊢ x ≡ y : A := by
  rcases h with h | ⟨hp, _⟩
  · exact h
  · exact absurd hp (not_isProof_of_sort hE hΓ hx)

/-- A proof stays a proof along a typed equality of its type. -/
theorem IsProof.of_type (hE : Metalean.EnvWF E) {n : Nat} {Γ : Ctx ζ lps.ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {x : Expr ζ lps.ℓ n} {A : Expr ζ lps.ℓ n}
    (hp : IsProof E lps Γ x) (hx : E[Γ] ⊢ x : A) : E[Γ] ⊢ A : .prop := by
  obtain ⟨P, hxP, hP⟩ := hp
  have ⟨l, hl⟩ := TypeEq.sort_uniq hE hΓ (Defeq.uniqTy hE hΓ hxP hx)
  have h0 : l = .zero := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hl.left hP)
  subst h0
  exact hl.right

end CLAccept
