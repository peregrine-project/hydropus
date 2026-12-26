import CLAccept.Carve.Trans
import CLAccept.Carve.MathlibBase

/-!
# The syntactic lemmas of the translation

The translation commutes with the operations the checker applies to terms:

* `TrX.rename`: a renaming that fixes the `fvar` region and moves the bound region rigidly
  (weakening at the end of the context, `TrX.wk`; extending the bound region, `TrX.extend`);
* `TrX.open`: opening a binder with `.fvar d ty` (`instantiate1`) does not change the
  translation, it only moves the boundary between the two regions;
* `TrX.abstract`: closing it again (`abstract1`), the inverse;
* `TrX.inst`: instantiating a binder with a bvar-free term is Metalean's substitution
  (`Expr.inst` at the top).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Subst Ren Expr)

variable {ζ : Sigs} {B : CBinds ζ} {lps : LvCtx}

theorem wkClosed_rename (e : Expr ζ lps.ℓ 0) {n m : Nat} (ρ : Ren n m) :
    (e.wkClosed (n := n)).rename ρ = e.wkClosed := by
  rw [← Expr.subst_vars]; exact Expr.wkClosed_subst e _

namespace TrX

theorem lift_ok {d n m : Nat} (ρ : Ren n m)
    (hfv : ∀ i : Fin n, i.val < d → (ρ i).val = i.val)
    (hbv : ∀ i : Fin n, d ≤ i.val → (ρ i).val + n = i.val + m) (hdn : d ≤ n) :
    (∀ i : Fin (n + 1), i.val < d → (ρ.lift i).val = i.val) ∧
      (∀ i : Fin (n + 1), d ≤ i.val → (ρ.lift i).val + (n + 1) = i.val + (m + 1)) := by
  constructor
  · intro i hi
    have hlt : i.val < n := by omega
    simp only [Ren.lift, hlt, dite_true, Fin.val_castSucc]
    exact hfv _ hi
  · intro i hi
    by_cases hlt : i.val < n
    · simp only [Ren.lift, hlt, dite_true, Fin.val_castSucc]
      have := hbv ⟨i.val, hlt⟩ hi; simp only at this; omega
    · simp only [Ren.lift, hlt, dite_false, Fin.val_last]; omega

theorem vars_lift {ℓ n m : Nat} (ρ : Ren n m) :
    (fun v => (Expr.var (ρ.lift v) : Expr ζ ℓ (m + 1))) = Subst.lift fun v => .var (ρ v) := by
  funext v
  by_cases hv : v.val < n
  · simp only [Ren.lift, Subst.lift, hv, dite_true, Expr.wk, Expr.wkFrom_var, (ρ _).isLt,
      ite_true]
  · simp only [Ren.lift, Subst.lift, hv, dite_false]

/-- The renaming of an inlined `let`. -/
theorem letE_inl_rename {ℓ n m : Nat} (ρ : Ren n m) (T v : Expr ζ ℓ n) (b : Expr ζ ℓ (n + 1)) :
    (Expr.letE T v (b.inst v).wk).rename ρ =
      .letE (T.rename ρ) (v.rename ρ) ((b.rename ρ.lift).inst (v.rename ρ)).wk := by
  show Expr.letE (T.rename ρ) (v.rename ρ) (((b.inst v).wk).rename ρ.lift) = _
  congr 1
  rw [← Expr.subst_vars, vars_lift, Expr.wk_subst_lift, Expr.inst_subst, ← vars_lift,
    Expr.subst_vars, Expr.subst_vars]

/-- Renaming: `ρ` fixes the `fvar` region and sends the bound region of `n` rigidly onto the top
of `m`. -/
theorem rename {d n : Nat} {e : CExpr} {x : Expr ζ lps.ℓ n}
    (h : TrX B lps d n e x) {d' m : Nat} (ρ : Ren n m)
    (hfv : ∀ i : Fin n, i.val < d → (ρ i).val = i.val)
    (hbv : ∀ i : Fin n, d ≤ i.val → (ρ i).val + n = i.val + m)
    (hd : d ≤ d') (hreg : d' + n ≤ m + d) :
    TrX B lps d' m e (x.rename ρ) := by
  induction h generalizing d' m with
  | @fvar n i ty hi hn =>
    have h1 := hfv ⟨i, by omega⟩ hi
    have : (ρ ⟨i, by omega⟩) = ⟨i, by omega⟩ := Fin.ext h1
    change TrX B lps d' m (.fvar i ty) (.var (ρ ⟨i, by omega⟩))
    rw [this]; exact .fvar (by omega) (by omega)
  | @bvar n j hj =>
    have h1 := hbv ⟨n - 1 - j, by omega⟩ (by simp; omega)
    have : (ρ ⟨n - 1 - j, by omega⟩) = ⟨m - 1 - j, by omega⟩ := Fin.ext (by simp at h1 ⊢; omega)
    change TrX B lps d' m (.bvar j) (.var (ρ ⟨n - 1 - j, by omega⟩))
    rw [this]; exact .bvar (by omega)
  | sort hn hl => exact .sort (by omega) hl
  | const hn hB hls =>
    rw [wkClosed_rename]; exact .const (by omega) hB hls
  | lit hn hB => rw [wkClosed_rename]; exact .lit (by omega) hB
  | app _ _ ihf iha => exact .app (ihf ρ hfv hbv hd hreg) (iha ρ hfv hbv hd hreg)
  | @lam n A b A' b' hA hb ihA ihb =>
    have hdn := hA.le
    refine .lam (ihA ρ hfv hbv hd hreg) (ihb ρ.lift ?_ ?_ hd (by omega))
    · exact (lift_ok ρ hfv hbv hdn).1
    · exact (lift_ok ρ hfv hbv hdn).2
  | @forallE n A b A' b' hA hb ihA ihb =>
    have hdn := hA.le
    refine .forallE (ihA ρ hfv hbv hd hreg) (ihb ρ.lift ?_ ?_ hd (by omega))
    · exact (lift_ok ρ hfv hbv hdn).1
    · exact (lift_ok ρ hfv hbv hdn).2
  | @letE n T v b T' v' b' hT hv hb ihT ihv ihb =>
    have hdn := hT.le
    rw [letE_inl_rename]
    refine .letE (ihT ρ hfv hbv hd hreg) (ihv ρ hfv hbv hd hreg)
      (ihb ρ.lift ?_ ?_ hd (by omega))
    · exact (lift_ok ρ hfv hbv hdn).1
    · exact (lift_ok ρ hfv hbv hdn).2
  | proj hi hB _ ihm =>
    rw [← Expr.subst_vars, Metalean.Inductive.IsStructure.projTerm_subst, Expr.subst_vars]
    exact .proj hi hB (ihm ρ hfv hbv hd hreg)

/-- Weakening at the end of the context: a new variable at level `d`. -/
theorem wkAt {d n : Nat} {e : CExpr} {x : Expr ζ lps.ℓ n}
    (h : TrX B lps d n e x) : TrX B lps (d + 1) (n + 1) e (x.wkFrom d) := by
  refine h.rename (Ren.wkFrom d) ?_ ?_ (by omega) (by omega)
  · intro i hi; simp [Ren.wkFrom, hi]
  · intro i hi; simp [Ren.wkFrom, show ¬ i.val < d by omega]; omega

theorem wk {d : Nat} {e : CExpr} {x : Expr ζ lps.ℓ d}
    (h : TrX B lps d d e x) : TrX B lps (d + 1) (d + 1) e x.wk := h.wkAt

/-- Extending the bound region of a term without one (a term at depth `d`, read at `n ≥ d`). -/
theorem extend {d : Nat} {e : CExpr} {x : Expr ζ lps.ℓ d}
    (h : TrX B lps d d e x) {n : Nat} (hdn : d ≤ n) :
    TrX B lps d n e (x.rename (Fin.castLE hdn)) := by
  refine h.rename (Fin.castLE hdn) ?_ ?_ (Nat.le_refl d) (by omega)
  · intro i _; rfl
  · intro i hi; exact absurd i.isLt (by omega)

/-- Opening the outermost bound variable of the bound region with `fvar d ty`. -/
theorem open_ {d n : Nat} {e : CExpr} {x : Expr ζ lps.ℓ n}
    (h : TrX B lps d n e x) (hdn : d < n) (ty : CExpr) :
    TrX B lps (d + 1) n (e.instantiate1 (.fvar d ty) (n - 1 - d)) x := by
  induction h with
  | fvar hi hn => exact .fvar (by omega) (by omega)
  | @bvar n j hj =>
    simp only [ConLeche.Expr.instantiate1]
    by_cases hjk : j = n - 1 - d
    · rw [ite_eq_left hjk]
      have : (⟨n - 1 - j, by omega⟩ : Fin n) = ⟨d, by omega⟩ := Fin.ext (by simp; omega)
      rw [this]; exact .fvar (by omega) (by omega)
    · rw [ite_eq_right hjk, ite_eq_right (by omega)]; exact .bvar (by omega)
  | sort hn hl => exact .sort (by omega) hl
  | const hn hB hls => exact .const (by omega) hB hls
  | lit hn hB => exact .lit (by omega) hB
  | app _ _ ihf iha => exact .app (ihf hdn) (iha hdn)
  | @lam n A b A' b' hA hb ihA ihb =>
    have := ihb (by omega)
    rw [show n + 1 - 1 - d = n - 1 - d + 1 by omega] at this
    exact .lam (ihA hdn) this
  | @forallE n A b A' b' hA hb ihA ihb =>
    have := ihb (by omega)
    rw [show n + 1 - 1 - d = n - 1 - d + 1 by omega] at this
    exact .forallE (ihA hdn) this
  | @letE n T v b T' v' b' hT hv hb ihT ihv ihb =>
    have := ihb (by omega)
    rw [show n + 1 - 1 - d = n - 1 - d + 1 by omega] at this
    exact .letE (ihT hdn) (ihv hdn) this
  | proj hi hB _ ihm => exact .proj hi hB (ihm hdn)

/-- Opening a binder body at the top: the translation does not change. -/
theorem open1 {d : Nat} {e : CExpr} {x : Expr ζ lps.ℓ (d + 1)}
    (h : TrX B lps d (d + 1) e x) (ty : CExpr) :
    TrX B lps (d + 1) (d + 1) (e.instantiate1 (.fvar d ty)) x := by
  have := h.open_ (by omega) ty
  rwa [show d + 1 - 1 - d = 0 by omega] at this

/-- Closing `fvar d` into the outermost bound variable of the bound region. -/
theorem abstract {d n : Nat} {e : CExpr} {x : Expr ζ lps.ℓ n}
    (h : TrX B lps (d + 1) n e x) :
    TrX B lps d n (e.abstract1 d (n - 1 - d)) x := by
  induction h with
  | @fvar n i ty hi hn =>
    simp only [ConLeche.Expr.abstract1]
    by_cases hid : i = d
    · rw [ite_eq_left hid]; subst hid
      have : (⟨i, by omega⟩ : Fin n) = ⟨n - 1 - (n - 1 - i), by omega⟩ := Fin.ext (by simp; omega)
      rw [this]; exact .bvar (by omega)
    · rw [ite_eq_right hid]; exact .fvar (by omega) (by omega)
  | @bvar n j hj => exact .bvar (by omega)
  | sort hn hl => exact .sort (by omega) hl
  | const hn hB hls => exact .const (by omega) hB hls
  | lit hn hB => exact .lit (by omega) hB
  | app _ _ ihf iha => exact .app ihf iha
  | @lam n A b A' b' hA hb ihA ihb =>
    have hdn := hA.le
    rw [show n + 1 - 1 - d = n - 1 - d + 1 by omega] at ihb
    exact .lam ihA ihb
  | @forallE n A b A' b' hA hb ihA ihb =>
    have hdn := hA.le
    rw [show n + 1 - 1 - d = n - 1 - d + 1 by omega] at ihb
    exact .forallE ihA ihb
  | @letE n T v b T' v' b' hT hv hb ihT ihv ihb =>
    have hdn := hT.le
    rw [show n + 1 - 1 - d = n - 1 - d + 1 by omega] at ihb
    exact .letE ihT ihv ihb
  | proj hi hB _ ihm => exact .proj hi hB ihm

/-- Closing a body opened at the top. -/
theorem abstract1 {d : Nat} {e : CExpr} {x : Expr ζ lps.ℓ (d + 1)}
    (h : TrX B lps (d + 1) (d + 1) e x) :
    TrX B lps d (d + 1) (e.abstract1 d) x := by
  have := h.abstract
  rwa [show d + 1 - 1 - d = 0 by omega] at this

end TrX

/-- The substitution of `instantiate1` at the outermost bound variable of the region of `n + 1`
(Metalean variable `d`) by a term `a` at depth `d`. -/
def substAt {ℓ : Nat} (d n : Nat) (a : Expr ζ ℓ d) (hdn : d ≤ n) : Subst ζ ℓ (n + 1) n :=
  fun v => if h : v.val < d then .var ⟨v.val, by omega⟩
    else if h' : v.val = d then a.rename (Fin.castLE hdn)
    else .var ⟨v.val - 1, by have := v.isLt; omega⟩

theorem substAt_lift {ℓ : Nat} (d n : Nat) (a : Expr ζ ℓ d) (hdn : d ≤ n) :
    (substAt d n a hdn).lift = substAt d (n + 1) a (by omega) := by
  funext v
  unfold Subst.lift substAt
  by_cases hv : v.val < n + 1
  · rw [dite_eq_left hv]
    by_cases h1 : v.val < d
    · rw [dite_eq_left (show ((⟨v.val, hv⟩ : Fin (n + 1)).val < d) from h1), dite_eq_left h1]
      show (Expr.var _).wkFrom n = _
      rw [Expr.wkFrom_var, ite_eq_left (show _ < n by simp; omega)]; rfl
    · rw [dite_eq_right (show ¬ ((⟨v.val, hv⟩ : Fin (n + 1)).val < d) from h1), dite_eq_right h1]
      by_cases h2 : v.val = d
      · rw [dite_eq_left (show ((⟨v.val, hv⟩ : Fin (n + 1)).val = d) from h2), dite_eq_left h2]
        show (Expr.rename _ a).wkFrom n = _
        simp only [Expr.wkFrom, Expr.rename_rename]; congr 1; funext i; apply Fin.ext
        have := i.isLt
        simp [Ren.comp, Ren.wkFrom, show i.val < n by omega]
      · rw [dite_eq_right (show ¬ ((⟨v.val, hv⟩ : Fin (n + 1)).val = d) from h2), dite_eq_right h2]
        show (Expr.var _).wkFrom n = _
        rw [Expr.wkFrom_var, ite_eq_left (show _ < n by simp; omega)]; rfl
  · rw [dite_eq_right hv, dite_eq_right (by omega), dite_eq_right (by omega)]
    congr 1; apply Fin.ext; simp; omega

theorem substAt_top {ℓ : Nat} (d : Nat) (a : Expr ζ ℓ d) :
    substAt d d a (Nat.le_refl d) = Subst.id.extend a := by
  funext v
  by_cases h1 : v.val < d
  · unfold substAt; rw [dite_eq_left h1]
    have : v = (⟨v.val, h1⟩ : Fin d).castSucc := Fin.ext rfl
    conv_rhs => rw [this]
    rw [Subst.extend_castSucc]; rfl
  · have : v = Fin.last d := Fin.ext (by rw [Fin.val_last]; have := v.isLt; omega)
    subst this
    unfold substAt
    rw [dite_eq_right (by rw [Fin.val_last]; exact lt_irrefl d), dite_eq_left (Fin.val_last d),
      Subst.extend_last]
    exact (congrArg (fun ρ => a.rename ρ) (by funext i; rfl)).trans (Expr.rename_id a)

namespace TrX

/-- Instantiating the outermost bound variable of the region of `n + 1` with a bvar-free term. -/
theorem instAt {d m : Nat} {e : CExpr} {x : Expr ζ lps.ℓ m}
    (h : TrX B lps d m e x) {a : CExpr} {a' : Expr ζ lps.ℓ d} (ha : TrX B lps d d a a')
    (n : Nat) (hm : m = n + 1) (hdn : d ≤ n) :
    TrX B lps d n (e.instantiate1 a (n - d)) (x.subst (substAt d n a' hdn ∘ Fin.cast hm)) := by
  induction h generalizing n with
  | @fvar m i ty hi hn =>
    subst hm
    show TrX B lps d n (.fvar i ty) (substAt d n a' hdn ⟨i, _⟩)
    unfold substAt; rw [dite_eq_left hi]
    exact .fvar hi hdn
  | @bvar m j hj =>
    subst hm
    show TrX B lps d n (ConLeche.Expr.instantiate1 (.bvar j) a (n - d))
      (substAt d n a' hdn ⟨n + 1 - 1 - j, _⟩)
    simp only [ConLeche.Expr.instantiate1]
    unfold substAt
    rw [dite_eq_right (by simp; omega)]
    by_cases hjk : j = n - d
    · rw [ite_eq_left hjk, dite_eq_left (by simp; omega)]
      exact ha.extend hdn
    · rw [ite_eq_right hjk, ite_eq_right (by omega), dite_eq_right (by simp; omega)]
      have : (⟨n + 1 - 1 - j - 1, by omega⟩ : Fin n) = ⟨n - 1 - j, by omega⟩ :=
        Fin.ext (by simp; omega)
      simp only [this]; exact .bvar (by omega)
  | sort hn hl => subst hm; exact .sort hdn hl
  | const hn hB hls =>
    subst hm; rw [Expr.wkClosed_subst]; exact .const hdn hB hls
  | lit hn hB => subst hm; rw [Expr.wkClosed_subst]; exact .lit hdn hB
  | app _ _ ihf iha => exact .app (ihf n hm hdn) (iha n hm hdn)
  | @lam m A b A' b' hA hb ihA ihb =>
    subst hm
    have := ihb (n + 1) rfl (by omega)
    rw [show n + 1 - d = n - d + 1 by omega] at this
    show TrX B lps d n _ ((Expr.lam A' b').subst (substAt d n a' hdn))
    simp only [Expr.subst]
    rw [substAt_lift]
    exact .lam (ihA n rfl hdn) this
  | @forallE m A b A' b' hA hb ihA ihb =>
    subst hm
    have := ihb (n + 1) rfl (by omega)
    rw [show n + 1 - d = n - d + 1 by omega] at this
    show TrX B lps d n _ ((Expr.forallE A' b').subst (substAt d n a' hdn))
    simp only [Expr.subst]
    rw [substAt_lift]
    exact .forallE (ihA n rfl hdn) this
  | @letE m T v b T' v' b' hT hv hb ihT ihv ihb =>
    subst hm
    have := ihb (n + 1) rfl (by omega)
    rw [show n + 1 - d = n - d + 1 by omega] at this
    show TrX B lps d n _ ((Expr.letE T' v' (b'.inst v').wk).subst (substAt d n a' hdn))
    simp only [Expr.subst]
    rw [Expr.wk_subst_lift, Expr.inst_subst, substAt_lift]
    exact .letE (ihT n rfl hdn) (ihv n rfl hdn) this
  | proj hi hB _ ihm =>
    rw [Metalean.Inductive.IsStructure.projTerm_subst]
    exact .proj hi hB (ihm n hm hdn)

/-- Instantiating a binder body at the top is Metalean's `inst`. -/
theorem inst {d : Nat} {e : CExpr} {x : Expr ζ lps.ℓ (d + 1)}
    (h : TrX B lps d (d + 1) e x) {a : CExpr} {a' : Expr ζ lps.ℓ d}
    (ha : TrX B lps d d a a') :
    TrX B lps d d (e.instantiate1 a) (x.inst a') := by
  have := h.instAt ha d rfl (Nat.le_refl d)
  rw [Nat.sub_self] at this
  change TrX B lps d d _ (x.subst (substAt d d a' (Nat.le_refl d))) at this
  rwa [substAt_top] at this

end TrX

end CLAccept
