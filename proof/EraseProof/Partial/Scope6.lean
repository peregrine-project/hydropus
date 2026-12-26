import EraseProof.Partial.LogRel6

/-!
# Bounds on the loose bound variables of Lean terms

`LBnd k e`: every loose bound variable of the Lean term `e` is below `k`. A term with bound `0` is
closed: instantiation and lifting leave it unchanged (`lbnd_closed`).

Counterpart: MetaRocq's `closedn` on PCUIC terms (`MR P/PCUICClosedTyp.v`); lean4lean's `TrExprS`
keeps `looseBVarRange` bounds.
-/

open Lean Erasure

namespace EraseProof.Partial

/-- **Every loose bound variable of `e` is below `k`.** -/
def LBnd : Nat → Lean.Expr → Prop
  | k, .bvar i => i < k
  | k, .app f a => LBnd k f ∧ LBnd k a
  | k, .lam _ t b _ => LBnd k t ∧ LBnd (k + 1) b
  | k, .forallE _ t b _ => LBnd k t ∧ LBnd (k + 1) b
  | k, .letE _ t v b _ => LBnd k t ∧ LBnd k v ∧ LBnd (k + 1) b
  | k, .mdata _ e => LBnd k e
  | k, .proj _ _ e => LBnd k e
  | _, _ => True

/-- **A term bounded by `k` is fixed by instantiation and lifting at or above `k`.** -/
theorem lbnd_fix (e : Lean.Expr) : ∀ (k : Nat), LBnd k e →
    (∀ (a : Lean.Expr) (d : Nat), k ≤ d → e.instantiate1' a d = e) ∧
    (∀ (s d : Nat), k ≤ s → e.liftLooseBVars' s d = e) := by
  induction e with
  | bvar i =>
    intro k h
    simp only [LBnd] at h
    refine ⟨fun a d hd => ?_, fun s d hs => ?_⟩
    · simp [Lean.Expr.instantiate1', show i < d by omega]
    · simp [Lean.Expr.liftLooseBVars', show i < s by omega]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro k _; exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | app f g ihf ihg =>
    intro k h
    simp only [LBnd] at h
    obtain ⟨f1, f2⟩ := ihf k h.1
    obtain ⟨g1, g2⟩ := ihg k h.2
    exact ⟨fun a d hd => by simp only [Lean.Expr.instantiate1', f1 a d hd, g1 a d hd],
      fun s d hs => by simp only [Lean.Expr.liftLooseBVars', f2 s d hs, g2 s d hs]⟩
  | lam n t b bi iht ihb =>
    intro k h
    simp only [LBnd] at h
    obtain ⟨t1, t2⟩ := iht k h.1
    obtain ⟨b1, b2⟩ := ihb (k + 1) h.2
    exact ⟨fun a d hd => by
        simp only [Lean.Expr.instantiate1', t1 a d hd, b1 a (d + 1) (by omega)],
      fun s d hs => by
        simp only [Lean.Expr.liftLooseBVars', t2 s d hs, b2 (s + 1) d (by omega)]⟩
  | forallE n t b bi iht ihb =>
    intro k h
    simp only [LBnd] at h
    obtain ⟨t1, t2⟩ := iht k h.1
    obtain ⟨b1, b2⟩ := ihb (k + 1) h.2
    exact ⟨fun a d hd => by
        simp only [Lean.Expr.instantiate1', t1 a d hd, b1 a (d + 1) (by omega)],
      fun s d hs => by
        simp only [Lean.Expr.liftLooseBVars', t2 s d hs, b2 (s + 1) d (by omega)]⟩
  | letE n t v b nd iht ihv ihb =>
    intro k h
    simp only [LBnd] at h
    obtain ⟨t1, t2⟩ := iht k h.1
    obtain ⟨v1, v2⟩ := ihv k h.2.1
    obtain ⟨b1, b2⟩ := ihb (k + 1) h.2.2
    exact ⟨fun a d hd => by
        simp only [Lean.Expr.instantiate1', t1 a d hd, v1 a d hd, b1 a (d + 1) (by omega)],
      fun s d hs => by
        simp only [Lean.Expr.liftLooseBVars', t2 s d hs, v2 s d hs, b2 (s + 1) d (by omega)]⟩
  | mdata m e ih =>
    intro k h
    simp only [LBnd] at h
    obtain ⟨e1, e2⟩ := ih k h
    exact ⟨fun a d hd => by simp only [Lean.Expr.instantiate1', e1 a d hd],
      fun s d hs => by simp only [Lean.Expr.liftLooseBVars', e2 s d hs]⟩
  | proj s i e ih =>
    intro k h
    simp only [LBnd] at h
    obtain ⟨e1, e2⟩ := ih k h
    exact ⟨fun a d hd => by simp only [Lean.Expr.instantiate1', e1 a d hd],
      fun s' d hs => by simp only [Lean.Expr.liftLooseBVars', e2 s' d hs]⟩

/-- **A term without loose bound variables is closed.** -/
theorem lbnd_closed {e : Lean.Expr} (h : LBnd 0 e) : ClosedE6 e :=
  ⟨fun a d => (lbnd_fix e 0 h).1 a d (Nat.zero_le _),
    fun s d => (lbnd_fix e 0 h).2 s d (Nat.zero_le _)⟩

theorem lbnd_foldl {k : Nat} : ∀ (as : List Lean.Expr) (f : Lean.Expr), LBnd k f →
    (∀ a ∈ as, LBnd k a) → LBnd k (as.foldl .app f)
  | [], _, hf, _ => hf
  | a :: as, f, hf, has =>
    lbnd_foldl as (.app f a) (by simp only [LBnd]; exact ⟨hf, has a List.mem_cons_self⟩)
      (fun b hb => has b (List.mem_cons_of_mem _ hb))

section
variable {ζ : Metalean.Sigs} {ℓ : Nat}

/-- The index of a bound local is below the number of bound locals. -/
theorem findB_lt {n : Nat} : ∀ {Δ : MLCtx ζ ℓ n} {i : Nat} {t : Metalean.Expr ζ ℓ n},
    Δ.findB i = some t → i < Δ.countP (·.1.isNone)
  | [], _, _, h => by simp [MLCtx.findB] at h
  | (none, _) :: _, 0, _, _ => by simp
  | (none, _) :: Δ, i + 1, t, h => by
    simp only [MLCtx.findB] at h
    have := findB_lt (Δ := Δ) h
    simp; omega
  | (some _, _) :: Δ, i, t, h => by
    simp only [MLCtx.findB] at h
    have := findB_lt (Δ := Δ) h
    simp; omega

theorem countP_map_wk {n : Nat} : ∀ (Δ : MLCtx ζ ℓ n),
    (Δ.map fun (y, d) => (y, d.wk)).countP (·.1.isNone) = Δ.countP (·.1.isNone)
  | [] => rfl
  | (y, d) :: Δ => by
    simp only [List.map_cons, List.countP_cons]
    rw [countP_map_wk Δ]

theorem countP_pushLam {n : Nat} (Δ : MLCtx ζ ℓ n) :
    (Δ.pushLam none).countP (·.1.isNone) = Δ.countP (·.1.isNone) + 1 := by
  simp only [MLCtx.pushLam, List.countP_cons, countP_map_wk]
  simp
end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

/-- **A translated term has its loose bound variables below the bound locals of its context.** -/
theorem trM_lbnd {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {e : Lean.Expr} {t : Metalean.Expr ζ lps.length n} (h : TrM E B lps Γ Δ e t) :
    LBnd (Δ.countP (·.1.isNone)) e := by
  induction h with
  | bvar h => simp only [LBnd]; exact findB_lt h
  | fvar _ | sort _ | const _ _ | lit _ _ _ => simp [LBnd]
  | special _ _ hlen _ _ ih =>
    rw [mkAppN_eq_foldl]
    refine lbnd_foldl _ _ (by simp [LBnd]) fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact ih i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (hlen ▸ hi))
  | app _ _ _ ihf iha => simp only [LBnd]; exact ⟨ihf, iha⟩
  | lam _ _ ihA ihb =>
    simp only [LBnd]; rw [countP_pushLam] at ihb; exact ⟨ihA, ihb⟩
  | forallE _ _ ihA ihb =>
    simp only [LBnd]; rw [countP_pushLam] at ihb; exact ⟨ihA, ihb⟩
  | letE _ _ _ ihT ihv ihb =>
    simp only [LBnd]
    simp only [List.countP_cons, Option.isNone_none, ite_true] at ihb
    exact ⟨ihT, ihv, ihb⟩
  | mdata _ ih => simp only [LBnd]; exact ih
  | projStruct _ _ _ _ _ ih => simp only [LBnd]; exact ih
  | projProof _ _ _ _ _ _ _ _ _ ih => simp only [LBnd]; exact ih

/-- **A term translated in the empty context is closed.** -/
theorem trM_closed {e : Lean.Expr} {t : Metalean.Expr ζ lps.length 0}
    (h : TrM E B lps .nil [] e t) : ClosedE6 e :=
  lbnd_closed (by simpa using trM_lbnd h)

end

end EraseProof.Partial
