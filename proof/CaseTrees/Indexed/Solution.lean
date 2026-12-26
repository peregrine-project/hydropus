import CaseTrees.Indexed.Motive

/-!
# The solution step

* `Unifier.liftTele`: a unifier `U : Δ ⇝ Δ'` extends to `Δ ++ Θ ⇝ Δ' ++ Θ[g]` for every telescope
  `Θ` over `Δ`, with `g ↑ Θ` and the eliminator `(U.elim (Π Θ. T) (λ Θ[g]. b)) Θ`
  (`Unifier.liftTele_ok`).
* `JPkg`: Lean's `Eq.rec` (J) with its ι rule, as a package of hypotheses.
* `solBasic_ok`: the basic solution step `Γ, x : A, e : t = x ⇝ Γ`, `g = (x ↦ t, e ↦ refl t)`,
  eliminator `J`; `solution_ok`: the step with a dependent telescope `Θ(x, e)` after the
  equation.
-/

namespace CaseTrees.Indexed

open Metalean

variable {ζ : Sigs} {ℓ : Nat} {E : Env ζ}

/-- Application to the variables of a telescope is a congruence (`Ctx.pi_applyBound` for
definitional equality). -/
theorem applyBound_congr {n k : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n (n + k)}
    {e₁ e₂ : Expr ζ ℓ n} {t : Expr ζ ℓ (n + k)} {l : Level ℓ} :
    E[Γ ++ Δ] ⊢ ok → E[Γ ++ Δ] ⊢ t : .sort l → E[Γ] ⊢ e₁ ≡ e₂ : Δ.pi t →
    E[Γ ++ Δ] ⊢ e₁.applyBound k ≡ e₂.applyBound k : t := by
  intro hΓΔ ht he
  induction Δ using Tele.addInduction generalizing l with
  | nil => exact he
  | snoc k Δ t₁ ih =>
    have .snoc (hΓΔ : E[Γ ++ Δ] ⊢ ok) ⟨v, (ht' : E[Γ ++ Δ] ⊢ t₁ : .sort v)⟩ := hΓΔ
    simpa! [Expr.inst_wkFrom_last] using
      Defeq.appDF (ht'.wk t₁) (ht.wkFrom (Γ ++ Δ) #t[t₁] t₁)
        (by simpa [Expr.wk] using (ih hΓΔ (.forallEDF ht' ht ht) he).wk t₁)
        (by simpa using CtxWF.var (Fin.last (n + k)) (hΓΔ.snoc ⟨v, ht'⟩))
        (show E[(Γ ++ Δ).snoc t₁] ⊢ (t.wkFrom (n + k)).inst (.var (Fin.last (n + k))) : .sort l by
          simpa [Expr.inst_wkFrom_last])

/-- A λ over a telescope applied to its own variables is its body (β). -/
theorem lam_applyBound {n k : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n (n + k)}
    {e t : Expr ζ ℓ (n + k)} :
    E[Γ ++ Δ] ⊢ ok → E[Γ ++ Δ] ⊢ e : t → E[Γ ++ Δ] ⊢ (Δ.lam e).applyBound k ≡ e : t := by
  intro hΓΔ he
  induction Δ using Tele.addInduction with
  | nil => exact he
  | snoc k Δ t₁ ih =>
    have .snoc (hΓΔ : E[Γ ++ Δ] ⊢ ok) ⟨v, (ht' : E[Γ ++ Δ] ⊢ t₁ : .sort v)⟩ := hΓΔ
    have ⟨l, ht⟩ := he.regular
    have hlam : E[Γ ++ Δ] ⊢ .lam t₁ e : .forallE t₁ t := .lamDF ht' ht ht he he
    have hih := ih hΓΔ hlam
    have hΓΔ' : E[(Γ ++ Δ).snoc t₁] ⊢ ok := hΓΔ.snoc ⟨v, ht'⟩
    have hvar : E[(Γ ++ Δ).snoc t₁] ⊢ .var (Fin.last (n + k)) : t₁.wk := CtxWF.varLast hΓΔ'
    have htw := ht.wkFrom (Γ ++ Δ) #t[t₁] t₁
    have hew := he.wkFrom (Γ ++ Δ) #t[t₁] t₁
    have hinst : E[(Γ ++ Δ).snoc t₁] ⊢ (t.wkFrom (n + k)).inst (.var (Fin.last (n + k))) :
        .sort l := by simpa [Expr.inst_wkFrom_last] using ht
    have heinst : E[(Γ ++ Δ).snoc t₁] ⊢ (e.wkFrom (n + k)).inst (.var (Fin.last (n + k))) :
        (t.wkFrom (n + k)).inst (.var (Fin.last (n + k))) := by
      simpa [Expr.inst_wkFrom_last] using he
    have hβ := Defeq.beta (ht'.wk t₁) htw hew hvar hinst heinst
    have happ := Defeq.appDF (ht'.wk t₁) htw
      (by simpa [Expr.wk] using hih.wk t₁) hvar hinst
    have h := happ.trans (by simpa [Expr.wk] using hβ)
    simp only [Expr.inst_wkFrom_last] at h
    exact h

/-- A unifier extended by a telescope `Θ` over its source. -/
def Unifier.liftTele {n m k : Nat} (U : Unifier ζ ℓ n m) (Θ : Ctx ζ ℓ n (n + k))
    (L : Level ℓ → Level ℓ) : Unifier ζ ℓ (n + k) (m + k) :=
  ⟨U.g.liftN k, fun u T b => (U.elim (L u) (Θ.pi T) ((Θ.substN U.g k).lam b)).applyBound k⟩

theorem Unifier.liftTele_ok {n m k : Nat} {Δ : Ctx ζ ℓ 0 n} {Δ' : Ctx ζ ℓ 0 m}
    {U : Unifier ζ ℓ n m} (hU : U.OK E Δ Δ') {Θ : Ctx ζ ℓ n (n + k)}
    (hΘ : E[Δ ++ Θ] ⊢ ok → E[Δ] ⊢ ok ∧ TeleWF E (fun _ => True) Δ Θ)
    {L : Level ℓ → Level ℓ}
    (hL : ∀ {T : Expr ζ ℓ (n + k)} {u : Level ℓ}, E[Δ ++ Θ] ⊢ T : .sort u →
      E[Δ] ⊢ Θ.pi T : .sort (L u)) :
    (U.liftTele Θ L).OK E (Δ ++ Θ) (Δ' ++ Θ.substN U.g k) where
  okT h := by
    have ⟨hΔ, hΘ⟩ := hΘ h
    exact (TeleWF.substitution (hU.g_wf hΔ) hΘ).appendCtxWF (hU.okT hΔ)
  g_wf h := by
    have ⟨hΔ, hΘ⟩ := hΘ h
    exact SubstEq.liftN hΘ (hU.g_wf hΔ)
  elim_typed := by
    intro T b v hΔΘ hT hb
    have ⟨hΔ, hΘ'⟩ := hΘ hΔΘ
    have hΔ'Θ := (TeleWF.substitution (hU.g_wf hΔ) hΘ').appendCtxWF (hU.okT hΔ)
    have hpi := hL hT
    have hlam : E[Δ'] ⊢ (Θ.substN U.g k).lam b : (Θ.pi T).subst U.g := by
      rw [Ctx.pi_subst]
      exact Ctx.lam_congr hΔ'Θ hb
    exact Ctx.pi_applyBound hΔΘ (hU.elim_typed hΔ hpi hlam)
  elim_beta := by
    intro T b v hΔΘ hT hb
    have ⟨hΔ, hΘ'⟩ := hΘ hΔΘ
    have hΔ'Θ := (TeleWF.substitution (hU.g_wf hΔ) hΘ').appendCtxWF (hU.okT hΔ)
    have hpi := hL hT
    have hlam : E[Δ'] ⊢ (Θ.substN U.g k).lam b : (Θ.pi T).subst U.g := by
      rw [Ctx.pi_subst]
      exact Ctx.lam_congr hΔ'Θ hb
    have hβ := hU.elim_beta hΔ hpi hlam
    rw [Ctx.pi_subst] at hβ
    have hTg := hT.substitution (SubstEq.liftN hΘ' (hU.g_wf hΔ))
    have h1 := applyBound_congr hΔ'Θ hTg hβ
    have h2 := lam_applyBound hΔ'Θ hb
    change E[Δ' ++ Θ.substN U.g k] ⊢
      ((U.elim (L v) (Θ.pi T) ((Θ.substN U.g k).lam b)).applyBound k).subst (U.g.liftN k) ≡ b :
      T.subst (U.g.liftN k)
    rw [Expr.applyBound_subst]
    exact h1.trans h2

/-! ## The basic solution step from `J` -/

/-- Lean's `Eq.rec` (J) for the equality package: for `a : A`, a motive `P` over
`y : A, h : a = y` (given as an expression over the two extra variables), a term
`r : P[a, refl a]`, `b : A` and `h : a = b`, a term `J … : P[b, h]`, with the ι rule on
`refl`. A hypothesis of the theorems that use it, as `EqPkg`. -/
structure JPkg {E : Env ζ} (Q : EqPkg E ℓ) where
  J : {n : Nat} → Level ℓ → Level ℓ → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ (n + 2) →
    Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n
  J_subst : ∀ {n m : Nat} (σ : Subst ζ ℓ n m) (u v : Level ℓ) (A a : Expr ζ ℓ n)
    (P : Expr ζ ℓ (n + 2)) (r b h : Expr ζ ℓ n),
    (J u v A a P r b h).subst σ =
      J u v (A.subst σ) (a.subst σ) (P.subst (σ.liftN 2)) (r.subst σ) (b.subst σ) (h.subst σ)
  J_typed : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u v : Level ℓ} {A a P r b h : Expr ζ ℓ _},
    E[Γ] ⊢ ok → E[Γ] ⊢ A : .sort u → E[Γ] ⊢ a : A →
    E[(Γ.snoc A).snoc (Q.eq u A.wk a.wk (.var (Fin.last n)))] ⊢ P : .sort v →
    E[Γ] ⊢ r : P.subst ((Subst.id.extend a).extend (Q.refl u A a)) →
    E[Γ] ⊢ b : A → E[Γ] ⊢ h : Q.eq u A a b →
    E[Γ] ⊢ J u v A a P r b h : P.subst ((Subst.id.extend b).extend h)
  J_iota : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u v : Level ℓ} {A a P r : Expr ζ ℓ _},
    E[Γ] ⊢ ok → E[Γ] ⊢ A : .sort u → E[Γ] ⊢ a : A →
    E[(Γ.snoc A).snoc (Q.eq u A.wk a.wk (.var (Fin.last n)))] ⊢ P : .sort v →
    E[Γ] ⊢ r : P.subst ((Subst.id.extend a).extend (Q.refl u A a)) →
    E[Γ] ⊢ J u v A a P r a (Q.refl u A a) ≡ r : P.subst ((Subst.id.extend a).extend (Q.refl u A a))

/-- The context of the basic solution step: `Γ, x : A, e : t = x`. -/
def solCtx (Q : EqPkg E ℓ) {n : Nat} (Γ : Ctx ζ ℓ 0 n) (u : Level ℓ) (A t : Expr ζ ℓ n) :
    Ctx ζ ℓ 0 (n + 2) :=
  (Γ.snoc A).snoc (Q.eq u A.wk t.wk (.var (Fin.last n)))

/-- The renaming of `Γ, x, e` into `Γ, x, e, y, h` that sends `x, e` to `y, h`. -/
def solRen (n : Nat) : Subst ζ ℓ (n + 2) (n + 2 + 2) :=
  Subst.extend (Subst.extend
    (fun w : Fin n => (.var ((w.castAdd 2).castAdd 2) : Expr ζ ℓ (n + 2 + 2)))
    (.var ⟨n + 2, by omega⟩)) (.var ⟨n + 3, by omega⟩)

/-- The basic solution step: `g = (x ↦ t, e ↦ refl t)`, `elim T b = J (motive T) b x e`. -/
def solBasic (Q : EqPkg E ℓ) (JP : JPkg Q) {n : Nat} (u : Level ℓ) (A t : Expr ζ ℓ n) :
    Unifier ζ ℓ (n + 2) n :=
  ⟨(Subst.id.extend t).extend (Q.refl u A t),
   fun v T b => JP.J u v A.wk.wk t.wk.wk (T.subst (solRen n)) b.wk.wk
     (.var ⟨n, by omega⟩) (.var ⟨n + 1, by omega⟩)⟩

theorem solRen_comp_vars (n : Nat) :
    (solRen (ζ := ζ) (ℓ := ℓ) n).comp
      ((Subst.id.extend (.var ⟨n, by omega⟩)).extend (.var ⟨n + 1, by omega⟩)) = Subst.id := by
  funext v
  cases v using Fin.lastCases with
  | last =>
    simp only [solRen, Subst.comp, Subst.extend_last, Expr.subst, Subst.id]
    simp [Subst.extend, Fin.snoc, Fin.last]
  | cast v =>
    cases v using Fin.lastCases with
    | last =>
      simp only [solRen, Subst.comp, Subst.extend_last, Subst.extend_castSucc, Expr.subst,
        Subst.id]
      simp [Subst.extend, Fin.snoc, Fin.last]
    | cast v =>
      simp only [solRen, Subst.comp, Subst.extend_castSucc, Expr.subst, Subst.id]
      simp only [Subst.extend, Fin.snoc]
      rw [dite_eq_left_of_eq_true (eq_true (by simp; omega)), dite_eq_left_of_eq_true (eq_true (by simp; omega))]
      congr 1

theorem solRen_comp_liftN {n : Nat} (σ : Subst ζ ℓ (n + 2) n)
    (hσ : ∀ w : Fin n, σ ((w.castAdd 1).castAdd 1) = .var w) :
    (solRen n).comp (σ.liftN 2) = Subst.id := by
  funext v
  cases v using Fin.lastCases with
  | last =>
    simp only [solRen, Subst.comp, Subst.extend_last, Expr.subst, Subst.id]
    have h := Subst.liftN_var σ (k := 2) ⟨1, by omega⟩
    simpa [Fin.natAdd, Fin.last] using h
  | cast v =>
    cases v using Fin.lastCases with
    | last =>
      simp only [solRen, Subst.comp, Subst.extend_last, Subst.extend_castSucc, Expr.subst,
        Subst.id]
      have h := Subst.liftN_var σ (k := 2) ⟨0, by omega⟩
      simpa [Fin.natAdd, Fin.last] using h
    | cast v =>
      simp only [solRen, Subst.comp, Subst.extend_castSucc, Expr.subst, Subst.id]
      have h := Subst.liftN_castLE (σ := σ) ((v.castAdd 1).castAdd 1) 2
      rw [hσ] at h
      have e : ((v.castAdd 2).castAdd 2 : Fin (n + 2 + 2)) =
          ((v.castAdd 1).castAdd 1).castLE (by omega) := Fin.ext rfl
      rw [e, h]
      simp [Expr.var_wkN]
      rfl

theorem solRen_comp_g (Q : EqPkg E ℓ) {n : Nat} (u : Level ℓ) (A t : Expr ζ ℓ n) :
    (solRen n).comp ((Subst.id.extend t.wk.wk).extend (Q.refl u A.wk.wk t.wk.wk)) =
      ((Subst.id.extend t).extend (Q.refl u A t)).comp (Subst.wk.comp Subst.wk) := by
  have hw : ∀ e : Expr ζ ℓ n, e.subst (Subst.wk.comp Subst.wk) = e.wk.wk := fun e => by
    rw [← Expr.subst_subst, Expr.subst_wk, Expr.subst_wk]
  funext v
  cases v using Fin.lastCases with
  | last =>
    simp only [solRen, Subst.comp, Subst.extend_last, Expr.subst]
    rw [Q.refl_subst, hw, hw]
    simp only [Subst.extend, Fin.snoc]
    simp
  | cast v =>
    cases v using Fin.lastCases with
    | last =>
      simp only [solRen, Subst.comp, Subst.extend_last, Subst.extend_castSucc, Expr.subst]
      rw [hw]
      simp only [Subst.extend, Fin.snoc]
      simp
    | cast v =>
      simp only [solRen, Subst.comp, Subst.extend_castSucc, Expr.subst, Subst.id]
      simp only [Subst.extend, Fin.snoc]
      rw [dite_eq_left_of_eq_true (eq_true (by simp; omega)),
        dite_eq_left_of_eq_true (eq_true (by simp; omega))]
      simp [Subst.wk]
      rfl

theorem wk4_eq {n : Nat} :
    (Subst.wk.comp (Subst.wk.comp (Subst.wk.comp Subst.wk)) : Subst ζ ℓ n (n + 4)) =
      fun w : Fin n => .var ((w.castAdd 2).castAdd 2) := by
  funext w; simp [Subst.comp, Subst.wk, Expr.subst]; rfl

theorem subst_wk4 {n : Nat} (e : Expr ζ ℓ n) :
    e.subst (fun w : Fin n => (.var ((w.castAdd 2).castAdd 2) : Expr ζ ℓ (n + 2 + 2))) =
      e.wk.wk.wk.wk := by
  rw [← wk4_eq]; simp only [← Expr.subst_subst, Expr.subst_wk]

/-- **Solution (basic step).** `Γ, x : A, e : t = x ⇝ Γ` with `g = (x ↦ t, e ↦ refl t)` and the
eliminator `J`; the eliminator computes on `refl` (definitional `g`-composite), the other
composite is the identity only up to the equation. -/
theorem solBasic_ok (Q : EqPkg E ℓ) (JP : JPkg Q) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ}
    {A t : Expr ζ ℓ n} (hΓ : E[Γ] ⊢ ok) (hA : E[Γ] ⊢ A : .sort u) (ht : E[Γ] ⊢ t : A) :
    (solBasic Q JP u A t).OK E (solCtx Q Γ u A t) Γ := by
  have hΓA : E[Γ.snoc A] ⊢ ok := hΓ.snoc ⟨_, hA⟩
  have hvx := CtxWF.varLast hΓA
  have hPx := Q.eq_typed (hA.wk A) (ht.wk A) hvx
  have hΔ₀ : E[solCtx Q Γ u A t] ⊢ ok := hΓA.snoc ⟨_, hPx⟩
  have hgwf : E[Γ] ⊢ (Subst.id.extend t).extend (Q.refl u A t) ⊣ solCtx Q Γ u A t := by
    refine SubstEq.extend ?_ (SubstEq.extend (by rw [Expr.subst_id]; exact ht) (SubstWF.id hΓ))
    rw [Q.eq_subst, Expr.wk_subst_extend, Expr.wk_subst_extend, Expr.subst_id, Expr.subst_id]
    simpa using Q.refl_typed hA ht
  -- the context of the motive and the renaming into it
  have hA₂ : E[solCtx Q Γ u A t] ⊢ A.wk.wk : .sort u := (hA.wk A).wk _
  have ht₂ : E[solCtx Q Γ u A t] ⊢ t.wk.wk : A.wk.wk := (ht.wk A).wk _
  have hΔA : E[(solCtx Q Γ u A t).snoc A.wk.wk] ⊢ ok := hΔ₀.snoc ⟨_, hA₂⟩
  have hvy := CtxWF.varLast hΔA
  have hPy := Q.eq_typed (hA₂.wk A.wk.wk) (ht₂.wk A.wk.wk) hvy
  have hΓ₄ : E[((solCtx Q Γ u A t).snoc A.wk.wk).snoc
      (Q.eq u A.wk.wk.wk t.wk.wk.wk (.var (Fin.last (n + 2))))] ⊢ ok := hΔA.snoc ⟨_, hPy⟩
  have hρ : E[((solCtx Q Γ u A t).snoc A.wk.wk).snoc
      (Q.eq u A.wk.wk.wk t.wk.wk.wk (.var (Fin.last (n + 2))))] ⊢ solRen n ⊣
      solCtx Q Γ u A t := by
    have hbase := SubstWF.comp (SubstWF.wk A hΓ) (SubstWF.comp (SubstWF.wk _ hΓA)
      (SubstWF.comp (SubstWF.wk _ hΔ₀)
        (SubstWF.wk (Q.eq u A.wk.wk.wk t.wk.wk.wk (.var (Fin.last (n + 2)))) hΔA)))
    rw [wk4_eq] at hbase
    refine SubstEq.extend ?_ (SubstEq.extend ?_ hbase)
    · have h := CtxWF.varLast hΓ₄
      rw [Q.eq_subst]
      simp only [Expr.wk_subst_extend, subst_wk4, Q.eq_wk, Expr.var_wk] at h ⊢
      simpa [Subst.extend, Fin.snoc, Fin.last] using h
    · have h := (CtxWF.varLast hΔA).wk (Q.eq u A.wk.wk.wk t.wk.wk.wk (.var (Fin.last (n + 2))))
      rw [subst_wk4]
      simpa [Expr.var_wk, Fin.last] using h
  have hw : ∀ e : Expr ζ ℓ n, e.subst (Subst.wk.comp Subst.wk) = e.wk.wk := fun e => by
    rw [← Expr.subst_subst, Expr.subst_wk, Expr.subst_wk]
  have hgx : ∀ w : Fin n, ((Subst.id.extend t).extend (Q.refl u A t) :
      Subst ζ ℓ (n + 2) n) ((w.castAdd 1).castAdd 1) = .var w := by
    intro w
    simp only [Subst.extend, Fin.snoc]
    rw [dite_eq_left_of_eq_true (eq_true (by simp)), dite_eq_left_of_eq_true (eq_true (by simp))]
    rfl
  refine ⟨fun _ => hΓ, fun _ => hgwf, ?_, ?_⟩
  · intro T b v _ hT hb
    have hP := hT.substitution hρ
    have hr : E[solCtx Q Γ u A t] ⊢ b.wk.wk : (T.subst (solRen n)).subst
        ((Subst.id.extend t.wk.wk).extend (Q.refl u A.wk.wk t.wk.wk)) := by
      rw [Expr.subst_subst, solRen_comp_g, ← Expr.subst_subst, hw]
      exact (hb.wk A).wk _
    have hx : E[solCtx Q Γ u A t] ⊢ .var ⟨n, by omega⟩ : A.wk.wk := by
      have h := (CtxWF.varLast hΓA).wk (Q.eq u A.wk t.wk (.var (Fin.last n)))
      simp only [Expr.var_wk, Fin.last, Fin.castSucc_mk] at h
      exact h
    have he : E[solCtx Q Γ u A t] ⊢ .var ⟨n + 1, by omega⟩ :
        Q.eq u A.wk.wk t.wk.wk (.var ⟨n, by omega⟩) := by
      have h := CtxWF.varLast hΔ₀
      simp only [Q.eq_wk, Expr.var_wk, Fin.last, Fin.castSucc_mk] at h
      exact h
    have hJ := JP.J_typed hΔ₀ hA₂ ht₂ hP hr hx he
    rw [Expr.subst_subst, solRen_comp_vars, Expr.subst_id] at hJ
    exact hJ
  · intro T b v _ hT hb
    change E[Γ] ⊢ (JP.J u v A.wk.wk t.wk.wk (T.subst (solRen n)) b.wk.wk
      (.var ⟨n, by omega⟩) (.var ⟨n + 1, by omega⟩)).subst
        ((Subst.id.extend t).extend (Q.refl u A t)) ≡ b :
        T.subst ((Subst.id.extend t).extend (Q.refl u A t))
    rw [JP.J_subst, Expr.subst_subst, solRen_comp_liftN _ hgx, Expr.subst_id]
    simp only [Expr.wk_subst_extend, Expr.subst_id, Expr.subst]
    have h1 : ((Subst.id.extend t).extend (Q.refl u A t) : Subst ζ ℓ (n + 2) n)
        ⟨n, by omega⟩ = t := by
      simp only [Subst.extend, Fin.snoc]; simp
    have h2 : ((Subst.id.extend t).extend (Q.refl u A t) : Subst ζ ℓ (n + 2) n)
        ⟨n + 1, by omega⟩ = Q.refl u A t := by
      simp only [Subst.extend, Fin.snoc]; simp
    rw [h1, h2]
    exact JP.J_iota hΓ hA ht hT hb

theorem solCtx_ok (Q : EqPkg E ℓ) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ} {A t : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok) (hA : E[Γ] ⊢ A : .sort u) (ht : E[Γ] ⊢ t : A) :
    E[solCtx Q Γ u A t] ⊢ ok := by
  have hΓA : E[Γ.snoc A] ⊢ ok := hΓ.snoc ⟨_, hA⟩
  exact hΓA.snoc ⟨_, Q.eq_typed (hA.wk A) (ht.wk A) (CtxWF.varLast hΓA)⟩

/-- **Solution.** `Γ, x : A, e : t = x, Θ(x, e) ⇝ Γ, Θ(t, refl t)` for every telescope `Θ`
(which may depend on `x` and `e`): the basic step lifted through `Θ`. `L` gives the level of
`Π Θ. T` from that of `T` (a property of the levels of the entries of `Θ`). The orientation
`x = t` and an equation placed after `Θ` reduce to this form by `symmetry` and a reordering
(`DefEquiv.ofInverse`), the equation's type not depending on `Θ`. -/
theorem solution_ok (Q : EqPkg E ℓ) (JP : JPkg Q) {n k : Nat} {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ}
    {A t : Expr ζ ℓ n} (hΓ : E[Γ] ⊢ ok) (hA : E[Γ] ⊢ A : .sort u) (ht : E[Γ] ⊢ t : A)
    {Θ : Ctx ζ ℓ (n + 2) (n + 2 + k)} (hΘ : TeleWF E (fun _ => True) (solCtx Q Γ u A t) Θ)
    {L : Level ℓ → Level ℓ}
    (hL : ∀ {T : Expr ζ ℓ (n + 2 + k)} {v : Level ℓ}, E[solCtx Q Γ u A t ++ Θ] ⊢ T : .sort v →
      E[solCtx Q Γ u A t] ⊢ Θ.pi T : .sort (L v)) :
    ((solBasic Q JP u A t).liftTele Θ L).OK E (solCtx Q Γ u A t ++ Θ)
      (Γ ++ Θ.substN (solBasic Q JP u A t).g k) :=
  Unifier.liftTele_ok (solBasic_ok Q JP hΓ hA ht) (fun _ => ⟨solCtx_ok Q hΓ hA ht, hΘ⟩) hL

end CaseTrees.Indexed
