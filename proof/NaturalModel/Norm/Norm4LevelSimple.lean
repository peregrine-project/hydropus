import NaturalModel.Norm.Norm4OtherParam

/-!
# The field `levelFalse` of `NeqSteps` for levels without `max` and `imax`

On simple levels (`0`, parameters, successors), a `false` answer of con-leche's level comparison
is sound at every level context `LvCtx.ofNames ks`: `leqCore` answering `false` exhibits an
assignment that violates the inequality (`leqCore_false_simple`), so two simple levels compared
`false` have different translations (`levelFalse_simple`). (At a level context whose name lookup
is not injective the step fails: two names read as one parameter are compared `false` and
translate to one level; `LvCtx.ofNames` is injective on its names.)
-/

namespace NaturalModel.Norm

open Metalean CLAccept

/-- A level built from `0`, parameters and successors. -/
def SimpleL : ConLeche.Level → Prop
  | .zero => True
  | .param _ => True
  | .succ l => SimpleL l
  | _ => False

theorem simplify_simple : ∀ {l : ConLeche.Level}, SimpleL l → ConLeche.Level.simplify l = l
  | .zero, _ => rfl
  | .param _, _ => rfl
  | .succ l, h => by simp only [ConLeche.Level.simplify, simplify_simple (l := l) h]

/-- The parameters of a level are names of `ks` (its translation exists). -/
def ParamsIn (ks : List ConLeche.Name) : ConLeche.Level → Prop
  | .zero => True
  | .param n => n ∈ ks
  | .succ l => ParamsIn ks l
  | .max a b => ParamsIn ks a ∧ ParamsIn ks b
  | .imax a b => ParamsIn ks a ∧ ParamsIn ks b

theorem paramsIn_of_trL {ks : List ConLeche.Name} :
    ∀ {u : ConLeche.Level} {l : Level (LvCtx.ofNames ks).ℓ}, TrL (.ofNames ks) u = some l →
      ParamsIn ks u
  | .zero, _, _ => trivial
  | .succ u, _, h => by
    simp only [TrL, Option.map_eq_some_iff] at h
    obtain ⟨_, h', -⟩ := h
    exact paramsIn_of_trL (u := u) h'
  | .max a b, _, h => by
    simp only [TrL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, ha, _, hb, -⟩ := h
    exact ⟨paramsIn_of_trL ha, paramsIn_of_trL hb⟩
  | .imax a b, _, h => by
    simp only [TrL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, ha, _, hb, -⟩ := h
    exact ⟨paramsIn_of_trL ha, paramsIn_of_trL hb⟩
  | .param n, _, h => by
    cases hp : ks.finIdxOf? n with
    | none => simp [TrL, LvCtx.ofNames, hp] at h
    | some p =>
      rw [List.finIdxOf?_eq_some_iff] at hp
      show n ∈ ks
      rw [← hp.1]
      exact List.getElem_mem _

theorem lvlVal_zero (lps : LvCtx) (n : ConLeche.Name) : lvlVal lps (fun _ => 0) n = 0 := by
  unfold lvlVal
  split <;> rfl

/-- The assignment `K` at the name `a` of `ks`, `0` elsewhere. -/
def indic (ks : List ConLeche.Name) (a : ConLeche.Name) (K : Nat) :
    Fin (LvCtx.ofNames ks).ℓ → Nat :=
  fun i => match ks.finIdxOf? a with
    | some p => if p.val = i.val then K else 0
    | none => 0

theorem lvlVal_indic_self {ks : List ConLeche.Name} {a : ConLeche.Name} (ha : a ∈ ks) (K : Nat) :
    lvlVal (.ofNames ks) (indic ks a K) a = K := by
  obtain ⟨p, hp⟩ : ∃ p, ks.finIdxOf? a = some p := by
    cases h : ks.finIdxOf? a with
    | none => rw [List.finIdxOf?_eq_none_iff] at h; exact absurd ha h
    | some p => exact ⟨p, rfl⟩
  simp [lvlVal, LvCtx.ofNames, indic, hp]

theorem lvlVal_indic_ne {ks : List ConLeche.Name} {a x : ConLeche.Name} (hax : a ≠ x) (K : Nat) :
    lvlVal (.ofNames ks) (indic ks a K) x = 0 := by
  simp only [lvlVal, LvCtx.ofNames, indic]
  cases hx : ks.finIdxOf? x with
  | none => rfl
  | some q =>
    cases ha : ks.finIdxOf? a with
    | none => rfl
    | some p =>
      simp only
      split_ifs with h
      · have hpq : p = q := Fin.ext h
        subst hpq
        rw [List.finIdxOf?_eq_some_iff] at hx ha
        exact absurd (ha.1.symm.trans hx.1) hax
      · rfl

/-- **`leqCore` answering `false` on simple levels exhibits a violating assignment**, of the
form `lvlVal (ofNames ks) ν`. -/
theorem leqCore_false_simple (ks : List ConLeche.Name) : ∀ (fuel : Nat) (l r : ConLeche.Level)
    (diff : Int), SimpleL l → SimpleL r → ParamsIn ks l → ParamsIn ks r →
    ConLeche.Level.leqCore fuel l r diff = some false →
    ∃ ν : Fin (LvCtx.ofNames ks).ℓ → Nat,
      (ConLeche.Level.eval (lvlVal (.ofNames ks) ν) r : Int) + diff <
        ConLeche.Level.eval (lvlVal (.ofNames ks) ν) l := by
  intro fuel
  induction fuel with
  | zero => intro l r diff _ _ _ _ h; simp [ConLeche.Level.leqCore] at h
  | succ f ih =>
    intro l r diff hl hr pl pr h
    unfold ConLeche.Level.leqCore at h
    by_cases h1 : l = .zero ∧ diff ≥ 0
    · simp [h1] at h
    by_cases h2 : r = .zero ∧ diff < 0
    · obtain ⟨rfl, hd⟩ := h2
      refine ⟨fun _ => 0, ?_⟩
      simp [ConLeche.Level.eval]
      omega
    simp only [h1, h2, ite_false] at h
    cases l with
    | zero =>
      cases r with
      | zero => simp at h1 h2; omega
      | param x =>
        simp [ConLeche.Level.rest] at h
        exact ⟨fun _ => 0, by simp [ConLeche.Level.eval, lvlVal_zero]; omega⟩
      | succ s =>
        simp only [ConLeche.Level.rest] at h
        obtain ⟨ν, hν⟩ := ih .zero s (diff + 1) trivial hr pl pr h
        exact ⟨ν, by simp only [ConLeche.Level.eval] at hν ⊢; push_cast; omega⟩
      | max _ _ => exact hr.elim
      | imax _ _ => exact hr.elim
    | param a =>
      cases r with
      | zero =>
        simp at h2
        refine ⟨indic ks a (diff.toNat + 1), ?_⟩
        simp only [ConLeche.Level.eval, lvlVal_indic_self pl]
        omega
      | param x =>
        simp [ConLeche.Level.rest] at h
        by_cases hax : a = x
        · subst hax
          have hd : diff < 0 := by simpa using h
          exact ⟨fun _ => 0, by simp [ConLeche.Level.eval, lvlVal_zero]; omega⟩
        · refine ⟨indic ks a (diff.natAbs + 1), ?_⟩
          simp only [ConLeche.Level.eval, lvlVal_indic_self pl, lvlVal_indic_ne hax]
          omega
      | succ s =>
        simp only [ConLeche.Level.rest] at h
        obtain ⟨ν, hν⟩ := ih (.param a) s (diff + 1) trivial hr pl pr h
        exact ⟨ν, by simp only [ConLeche.Level.eval] at hν ⊢; push_cast; omega⟩
      | max _ _ => exact hr.elim
      | imax _ _ => exact hr.elim
    | succ t =>
      simp only [ConLeche.Level.rest] at h
      obtain ⟨ν, hν⟩ := ih t r (diff - 1) hl hr pl pr h
      exact ⟨ν, by simp only [ConLeche.Level.eval] at hν ⊢; push_cast; omega⟩
    | max _ _ => exact hl.elim
    | imax _ _ => exact hl.elim

theorem leq_false_simple {ks : List ConLeche.Name} {u v : ConLeche.Level} (hu : SimpleL u)
    (hv : SimpleL v) (pu : ParamsIn ks u) (pv : ParamsIn ks v)
    (h : ConLeche.Level.leq u v = some false) :
    ∃ ν : Fin (LvCtx.ofNames ks).ℓ → Nat,
      ConLeche.Level.eval (lvlVal (.ofNames ks) ν) v < ConLeche.Level.eval (lvlVal (.ofNames ks) ν) u := by
  unfold ConLeche.Level.leq at h
  rw [simplify_simple hu, simplify_simple hv] at h
  obtain ⟨ν, hν⟩ := leqCore_false_simple ks _ u v 0 hu hv pu pv h
  exact ⟨ν, by omega⟩

/-- **The field `levelFalse` of `NeqSteps` on simple levels at every level context `LvCtx.ofNames ks`**: two simple
levels compared `false` have different translations. -/
theorem levelFalse_simple (ks : List ConLeche.Name) {u v : ConLeche.Level}
    {l l' : Level (LvCtx.ofNames ks).ℓ} (hu : SimpleL u) (hv : SimpleL v)
    (htu : TrL (.ofNames ks) u = some l) (htv : TrL (.ofNames ks) v = some l')
    (h : ConLeche.Level.isEquiv u v = some false) : l ≠ l' := by
  intro heq
  subst heq
  have pu := paramsIn_of_trL htu
  have pv := paramsIn_of_trL htv
  have key : ∀ ν : Fin (LvCtx.ofNames ks).ℓ → Nat,
      ConLeche.Level.eval (lvlVal (.ofNames ks) ν) u =
        ConLeche.Level.eval (lvlVal (.ofNames ks) ν) v := fun ν => by
    rw [← TrL.eval htu, ← TrL.eval htv]
  by_cases huv : u = v
  · subst huv
    simp [ConLeche.Level.isEquiv] at h
  have hb : (u == v) = false := beq_eq_false_iff_ne.mpr huv
  unfold ConLeche.Level.isEquiv at h
  rw [simplify_simple hu, simplify_simple hv] at h
  simp only [hb, huv, Bool.false_eq_true, ite_false] at h
  cases h1 : ConLeche.Level.leq u v with
  | none => simp [h1] at h
  | some b =>
    cases b with
    | false =>
      obtain ⟨ν, hν⟩ := leq_false_simple hu hv pu pv h1
      exact absurd (key ν) (by omega)
    | true =>
      simp only [h1] at h
      obtain ⟨ν, hν⟩ := leq_false_simple hv hu pv pu (by simpa using h)
      exact absurd (key ν) (by omega)

/-! ## The fragment at every level context, for simple levels -/

section Simple
variable {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env} {ks : List ConLeche.Name}

/-- **The `false` direction on sorts at every level context `ofNames ks`, for simple levels, without open steps**: a `false` run on two
sorts of the bridge's image refutes their conversion. -/
theorem isDefEqCore_false_sound_sorts_simple (hEC : EnvCorr E B (.ofNames ks) env) {d : Nat}
    {u v : ConLeche.Level} (hsu : SimpleL u) (hsv : SimpleL v) {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d}
    (hp : BridgePair E B (.ofNames ks) Γ tys (.sort u) (.sort v) x y A)
    (hrun : ConLeche.isDefEqCore .verified false env d (.sort u) (.sort v) = .ok false) :
    ¬ E[Γ] ⊢ x ≡ y : A := by
  intro hxy
  obtain ⟨l, hl, rfl⟩ := hp.tra.sort_inv
  obtain ⟨m, hm, rfl⟩ := hp.trb.sort_inv
  have hA : E[Γ] ⊢ A ≡ .sort (.succ l) typ := hp.tyx.sort_inv
  exact levelFalse_simple ks hsu hsv hl hm (isEquiv_of_false_sorts hrun)
    (conv_sort_inj hEC.wf hp.ctx.wf (TypeEq.ofDefEq (hA.conv hxy)))

/-- **The `false` direction on Π-types between sorts at every level context `ofNames ks`, for simple levels, without open steps.** -/
theorem isDefEqCore_false_sound_piSorts_simple (hEC : EnvCorr E B (.ofNames ks) env) {d : Nat}
    {u₁ v₁ u₂ v₂ : ConLeche.Level} (hs₁ : SimpleL u₁) (hs₂ : SimpleL u₂) (ht₁ : SimpleL v₁)
    (ht₂ : SimpleL v₂) {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d}
    (hp : BridgePair E B (.ofNames ks) Γ tys (.forallE (.sort u₁) (.sort v₁))
      (.forallE (.sort u₂) (.sort v₂)) x y A)
    (hrun : ConLeche.isDefEqCore .verified false env d (.forallE (.sort u₁) (.sort v₁))
      (.forallE (.sort u₂) (.sort v₂)) = .ok false) :
    ¬ E[Γ] ⊢ x ≡ y : A := by
  intro hxy
  have hE := hEC.wf
  have hΓ := hp.ctx.wf
  obtain ⟨A₁, b₁, hA₁, hb₁, rfl⟩ := hp.tra.forallE_inv
  obtain ⟨A₂, b₂, hA₂, hb₂, rfl⟩ := hp.trb.forallE_inv
  obtain ⟨l₁, hl₁, rfl⟩ := hA₁.sort_inv
  obtain ⟨m₁, hm₁, rfl⟩ := hb₁.sort_inv
  obtain ⟨l₂, hl₂, rfl⟩ := hA₂.sort_inv
  obtain ⟨m₂, hm₂, rfl⟩ := hb₂.sort_inv
  obtain ⟨k₁, k₂, hA₁k, -, hAx⟩ := hp.tyx.forallE_ty_inv
  obtain ⟨hdom, hcod⟩ := conv_forallE_inj hE hΓ (TypeEq.ofDefEq (hAx.conv hxy))
  rcases isDefEqCore_piSorts_false hrun with h' | h'
  · exact levelFalse_simple ks hs₁ hs₂ hl₁ hl₂ (isEquiv_of_false_sorts h') (conv_sort_inj hE hΓ hdom)
  · exact levelFalse_simple ks ht₁ ht₂ hm₁ hm₂ (isEquiv_of_false_sorts h')
      (conv_sort_inj hE (hΓ.snoc ⟨_, hA₁k⟩) hcod)

/-- **The `false` direction on λ-terms between sorts at every level context `ofNames ks`, for simple levels, without open steps.** -/
theorem isDefEqCore_false_sound_lamSorts_simple (hEC : EnvCorr E B (.ofNames ks) env) {d : Nat}
    {u₁ v₁ u₂ v₂ : ConLeche.Level} (hs₁ : SimpleL u₁) (hs₂ : SimpleL u₂) (ht₁ : SimpleL v₁)
    (ht₂ : SimpleL v₂) {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d}
    (hp : BridgePair E B (.ofNames ks) Γ tys (.lam (.sort u₁) (.sort v₁))
      (.lam (.sort u₂) (.sort v₂)) x y A)
    (hrun : ConLeche.isDefEqCore .verified false env d (.lam (.sort u₁) (.sort v₁))
      (.lam (.sort u₂) (.sort v₂)) = .ok false) :
    ¬ E[Γ] ⊢ x ≡ y : A := by
  intro hxy
  have hE := hEC.wf
  have hΓ := hp.ctx.wf
  have tra := hp.tra
  have trb := hp.trb
  cases tra with
  | lam hA₁ hb₁ =>
  cases trb with
  | lam hA₂ hb₂ =>
  obtain ⟨l₁, hl₁, rfl⟩ := hA₁.sort_inv
  obtain ⟨m₁, hm₁, rfl⟩ := hb₁.sort_inv
  obtain ⟨l₂, hl₂, rfl⟩ := hA₂.sort_inv
  obtain ⟨m₂, hm₂, rfl⟩ := hb₂.sort_inv
  obtain ⟨B₁, -, hAA, hbb⟩ := conv_lam_inj hE hΓ hxy
  have hΓ' : E[Γ.snoc (.sort l₁)] ⊢ ok := hΓ.snoc ⟨_, Defeq.sortDF⟩
  have hB : E[Γ.snoc (.sort l₁)] ⊢ B₁ ≡ .sort (.succ m₁) typ := hbb.left.sort_inv
  have hm : m₁ = m₂ := conv_sort_inj hE hΓ' (TypeEq.ofDefEq (hB.conv hbb))
  rcases isDefEqCore_lamSorts_false hrun with h' | h' | h'
  · exact levelFalse_simple ks hs₁ hs₂ hl₁ hl₂ (isEquiv_of_false_sorts h') (conv_sort_inj hE hΓ hAA)
  · exact levelFalse_simple ks ht₁ ht₂ hm₁ hm₂ (isEquiv_of_false_sorts h') hm
  · have hs₁ : TrL (.ofNames ks) (.succ v₁) = some (.succ m₁) := by rw [trL_succ, hm₁]; rfl
    have hs₂ : TrL (.ofNames ks) (.succ v₂) = some (.succ m₂) := by rw [trL_succ, hm₂]; rfl
    exact levelFalse_simple ks (u := .succ v₁) (v := .succ v₂) ht₁ ht₂ hs₁ hs₂
      (isEquiv_of_false_sorts h') (by rw [hm])

/-- **The decision up to declines on sorts at every level context `ofNames ks`, for simple levels**, from `EnvCorr` and
`Open` only: the run declines, or answers `true` exactly when the translations are `≡`. -/
theorem isDefEqCore_decides_sorts_simple (hEC : EnvCorr E B (.ofNames ks) env)
    (hO : Open E B (.ofNames ks) env) {d : Nat} {u v : ConLeche.Level} (hsu : SimpleL u) (hsv : SimpleL v)
    {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d}
    (hp : BridgePair E B (.ofNames ks) Γ tys (.sort u) (.sort v) x y A) :
    (∃ b, ConLeche.isDefEqCore .verified false env d (.sort u) (.sort v) = .ok b ∧
      (b = true ↔ E[Γ] ⊢ x ≡ y : A)) ∨
      Declines (ConLeche.isDefEqCore .verified false env d (.sort u) (.sort v)) := by
  rcases isDefEqCore_sorts_answers_or_declines (env := env) (d := d) u v with ⟨b, hb⟩ | hd
  · refine .inl ⟨b, hb, ?_⟩
    cases b with
    | true => exact ⟨fun _ => isDefEqCore_true_sound hEC hO hp hb, fun _ => rfl⟩
    | false => exact ⟨fun h => (Bool.false_ne_true h).elim,
        fun h => (isDefEqCore_false_sound_sorts_simple hEC hsu hsv hp hb h).elim⟩
  · exact .inr hd

/-- **The decision up to declines on Π-types between sorts at every level context `ofNames ks`, for simple levels**, from
`EnvCorr` and `Open` only. -/
theorem isDefEqCore_decides_piSorts_simple (hEC : EnvCorr E B (.ofNames ks) env)
    (hO : Open E B (.ofNames ks) env) {d : Nat} {u₁ v₁ u₂ v₂ : ConLeche.Level} (hs₁ : SimpleL u₁) (hs₂ : SimpleL u₂)
    (ht₁ : SimpleL v₁) (ht₂ : SimpleL v₂) {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d}
    (hp : BridgePair E B (.ofNames ks) Γ tys (.forallE (.sort u₁) (.sort v₁))
      (.forallE (.sort u₂) (.sort v₂)) x y A) :
    (∃ b, ConLeche.isDefEqCore .verified false env d (.forallE (.sort u₁) (.sort v₁))
      (.forallE (.sort u₂) (.sort v₂)) = .ok b ∧ (b = true ↔ E[Γ] ⊢ x ≡ y : A)) ∨
      Declines (ConLeche.isDefEqCore .verified false env d (.forallE (.sort u₁) (.sort v₁))
        (.forallE (.sort u₂) (.sort v₂))) := by
  rcases isDefEqCore_piSorts_answers_or_declines (env := env) (d := d) u₁ v₁ u₂ v₂ with
    ⟨b, hb⟩ | hd
  · refine .inl ⟨b, hb, ?_⟩
    cases b with
    | true => exact ⟨fun _ => isDefEqCore_true_sound hEC hO hp hb, fun _ => rfl⟩
    | false => exact ⟨fun h => (Bool.false_ne_true h).elim,
        fun h => (isDefEqCore_false_sound_piSorts_simple hEC hs₁ hs₂ ht₁ ht₂ hp hb h).elim⟩
  · exact .inr hd

/-- **The decision up to declines on λ-terms between sorts at every level context `ofNames ks`, for simple levels**, from
`EnvCorr` and `Open` only. -/
theorem isDefEqCore_decides_lamSorts_simple (hEC : EnvCorr E B (.ofNames ks) env)
    (hO : Open E B (.ofNames ks) env) {d : Nat} {u₁ v₁ u₂ v₂ : ConLeche.Level} (hs₁ : SimpleL u₁) (hs₂ : SimpleL u₂)
    (ht₁ : SimpleL v₁) (ht₂ : SimpleL v₂) {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d}
    (hp : BridgePair E B (.ofNames ks) Γ tys (.lam (.sort u₁) (.sort v₁))
      (.lam (.sort u₂) (.sort v₂)) x y A) :
    (∃ b, ConLeche.isDefEqCore .verified false env d (.lam (.sort u₁) (.sort v₁))
      (.lam (.sort u₂) (.sort v₂)) = .ok b ∧ (b = true ↔ E[Γ] ⊢ x ≡ y : A)) ∨
      Declines (ConLeche.isDefEqCore .verified false env d (.lam (.sort u₁) (.sort v₁))
        (.lam (.sort u₂) (.sort v₂))) := by
  rcases isDefEqCore_lamSorts_answers_or_declines (env := env) (d := d) u₁ v₁ u₂ v₂ with
    ⟨b, hb⟩ | hd
  · refine .inl ⟨b, hb, ?_⟩
    cases b with
    | true => exact ⟨fun _ => isDefEqCore_true_sound hEC hO hp hb, fun _ => rfl⟩
    | false => exact ⟨fun h => (Bool.false_ne_true h).elim,
        fun h => (isDefEqCore_false_sound_lamSorts_simple hEC hs₁ hs₂ ht₁ ht₂ hp hb h).elim⟩
  · exact .inr hd

/-- The levels of a term of the fragment are simple. -/
def FragSimple : CExpr → Prop
  | .sort u => SimpleL u
  | .forallE (.sort a) (.sort b) => SimpleL a ∧ SimpleL b
  | .lam (.sort a) (.sort b) => SimpleL a ∧ SimpleL b
  | _ => False

/-- **The decision up to declines on the fragment with simple levels, at every level context
`ofNames ks`**, from `EnvCorr`
and `Open` only: on two terms of the fragment in the bridge's image, the run declines, or answers
`true` exactly when their translations are `≡`. -/
theorem isDefEqCore_decides_frag_simple (hEC : EnvCorr E B (.ofNames ks) env)
    (hO : Open E B (.ofNames ks) env) {d : Nat} {a b : CExpr} (ha : FragTerm a) (hb : FragTerm b)
    (hsa : FragSimple a) (hsb : FragSimple b)
    {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d} (hp : BridgePair E B (.ofNames ks) Γ tys a b x y A) :
    (∃ v, ConLeche.isDefEqCore .verified false env d a b = .ok v ∧
      (v = true ↔ E[Γ] ⊢ x ≡ y : A)) ∨
      Declines (ConLeche.isDefEqCore .verified false env d a b) := by
  have nfalse : ∀ {r : ConLeche.isDefEqCore .verified false env d a b = .ok false},
      ¬ E[Γ] ⊢ x ≡ y : A → (∃ v, ConLeche.isDefEqCore .verified false env d a b = .ok v ∧
        (v = true ↔ E[Γ] ⊢ x ≡ y : A)) := fun {r} hn =>
    ⟨false, r, ⟨fun h => (Bool.false_ne_true h).elim, fun h => (hn h).elim⟩⟩
  cases ha with
  | sort u =>
    cases hb with
    | sort v => exact isDefEqCore_decides_sorts_simple hEC hO hsa hsb hp
    | pi a' b' =>
      obtain ⟨r, hn⟩ := isDefEqCore_decides_sort_piSorts hEC hp
      exact .inl (nfalse (r := r) hn)
    | lam a' b' => exact (lam_not_type hEC hp.ctx (.inl ⟨u, rfl⟩) hp.trb hp.tra hp.tyy hp.tyx).elim
  | pi a₁ b₁ =>
    cases hb with
    | sort v =>
      obtain ⟨r, hn⟩ := isDefEqCore_decides_piSorts_sort hEC hp
      exact .inl (nfalse (r := r) hn)
    | pi a' b' => exact isDefEqCore_decides_piSorts_simple hEC hO hsa.1 hsb.1 hsa.2 hsb.2 hp
    | lam a' b' =>
      exact (lam_not_type hEC hp.ctx (.inr ⟨a₁, b₁, rfl⟩) hp.trb hp.tra hp.tyy hp.tyx).elim
  | lam a₁ b₁ =>
    cases hb with
    | sort v => exact (lam_not_type hEC hp.ctx (.inl ⟨v, rfl⟩) hp.tra hp.trb hp.tyx hp.tyy).elim
    | pi a' b' =>
      exact (lam_not_type hEC hp.ctx (.inr ⟨a', b', rfl⟩) hp.tra hp.trb hp.tyx hp.tyy).elim
    | lam a' b' => exact isDefEqCore_decides_lamSorts_simple hEC hO hsa.1 hsb.1 hsa.2 hsb.2 hp


end Simple

/-! ## Non-dependent Π-telescopes of sorts -/

/-- A non-dependent Π-telescope of sorts: `Sort u`, or `Π (_ : Sort a). T` with `T` a telescope. -/
inductive Tele : CExpr → Prop
  | base (u : ConLeche.Level) : Tele (.sort u)
  | pi (a : ConLeche.Level) {T : CExpr} : Tele T → Tele (.forallE (.sort a) T)

/-- The level of the sort of a telescope. -/
def teleLevel : CExpr → ConLeche.Level
  | .sort u => .succ u
  | .forallE (.sort a) T => .imax (.succ a) (teleLevel T)
  | _ => .zero

theorem instantiate1_tele {T : CExpr} (h : Tele T) : ∀ (v : CExpr) (k : Nat),
    T.instantiate1 v k = T := by
  induction h with
  | base u => intro v k; simp [ConLeche.Expr.instantiate1]
  | pi a _ ih => intro v k; simp [ConLeche.Expr.instantiate1, ih]

theorem inferIO_tele (env : ConLeche.Env) {T : CExpr} (h : Tele T) : ∀ (d : Nat),
    (ConLeche.pureFns .verified false env).inferIO d T = .ok (.sort (teleLevel T)) := by
  induction h with
  | base u => intro d; simp [teleLevel, inferIO_sort]
  | pi a hT ih =>
    intro d
    rw [ConLeche.inferTypeIO_def, ConLeche.inferTypeIO_unfold]
    simp [ConLeche.inferBodyIO, ConLeche.CoreFns.ioView, inferIO_sort, whnf_sort_id, except_ok_bind,
      ConLeche.ensureSort, instantiate1_tele hT, ih, teleLevel]
    rfl

/-- **The run on a sort against a non-dependent Π-telescope of sorts answers `false`**, in every
environment and at every level context. -/
theorem isDefEqCore_sort_tele (env : ConLeche.Env) (d : Nat) (u a : ConLeche.Level) {T : CExpr}
    (hT : Tele T) :
    ConLeche.isDefEqCore .verified false env d (.sort u) (.forallE (.sort a) T) = .ok false := by
  have hI := inferIO_tele env (Tele.pi a hT)
  rw [ConLeche.isDefEqCore_unfold]
  obtain ⟨k, hk⟩ := defeqLoopFuel_succ
  obtain ⟨k', hk'⟩ := unitLikeFuel_succ
  simp [ConLeche.defeqBody, ConLeche.ctorTargetFor, ConLeche.ctorTarget, ConLeche.defeqLazy,
    ConLeche.quickDefEq, ConLeche.Expr.getAppFn, ConLeche.propIrrel, whnfCore_sort_id,
    whnfCore_forallE_id, hk, ConLeche.lazyDeltaReduction, ConLeche.notProofFast,
    ConLeche.proofPW, ConLeche.headProofPW, ConLeche.PropWhen.isProp,
    ConLeche.defeqOffset, ConLeche.Expr.isNatZero, ConLeche.Expr.isLit, ConLeche.Expr.natPred?,
    ConLeche.Expr.hasFvar, ConLeche.reduceNat, ConLeche.lazyDeltaStep, ConLeche.defeqProjPair,
    ConLeche.Expr.headIsProj, ConLeche.defeqStuck, ConLeche.unfoldableHead, ConLeche.stuckIrrel,
    ConLeche.structEtaCert, ConLeche.structUnitCert, ConLeche.proofIrrel, ConLeche.etaCtorShape,
    ConLeche.etaCtorPartial, inferIO_sort, whnf_sort_id, hI,
    ConLeche.unitLikeLoop, hk', ConLeche.unitLikeStruct, isEquiv_succ_zero,
    ConLeche.liftFueled, ConLeche.unitLikeShape, ConLeche.Expr.isForallE, except_ok_bind]
  rfl

/-- The same with the telescope on the left. -/
theorem isDefEqCore_tele_sort (env : ConLeche.Env) (d : Nat) (u a : ConLeche.Level) {T : CExpr}
    (hT : Tele T) :
    ConLeche.isDefEqCore .verified false env d (.forallE (.sort a) T) (.sort u) = .ok false := by
  have hI := inferIO_tele env (Tele.pi a hT)
  rw [ConLeche.isDefEqCore_unfold]
  obtain ⟨k, hk⟩ := defeqLoopFuel_succ
  obtain ⟨k', hk'⟩ := unitLikeFuel_succ
  simp [ConLeche.defeqBody, ConLeche.ctorTargetFor, ConLeche.ctorTarget, ConLeche.defeqLazy,
    ConLeche.quickDefEq, ConLeche.Expr.getAppFn, ConLeche.propIrrel, whnfCore_sort_id,
    whnfCore_forallE_id, hk, ConLeche.lazyDeltaReduction, ConLeche.notProofFast,
    ConLeche.proofPW, ConLeche.headProofPW, ConLeche.PropWhen.isProp,
    ConLeche.defeqOffset, ConLeche.Expr.isNatZero, ConLeche.Expr.isLit, ConLeche.Expr.natPred?,
    ConLeche.Expr.hasFvar, ConLeche.reduceNat, ConLeche.lazyDeltaStep, ConLeche.defeqProjPair,
    ConLeche.Expr.headIsProj, ConLeche.defeqStuck, ConLeche.unfoldableHead, ConLeche.stuckIrrel,
    ConLeche.structEtaCert, ConLeche.structUnitCert, ConLeche.proofIrrel, ConLeche.etaCtorShape,
    ConLeche.etaCtorPartial, inferIO_sort, whnf_sort_id, hI,
    ConLeche.unitLikeLoop, hk', ConLeche.unitLikeStruct, isEquiv_succ_zero,
    ConLeche.liftFueled, ConLeche.unitLikeShape, ConLeche.Expr.isForallE, except_ok_bind]
  rfl

/-- **The decision on a sort against a non-dependent Π-telescope of sorts**, at every level
context, from `EnvCorr` alone: the run answers `false`, and the two are not convertible. -/
theorem isDefEqCore_decides_sort_tele {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    {lps : LvCtx} (hEC : EnvCorr E B lps env) {d : Nat} {u a : ConLeche.Level} {T : CExpr}
    (hT : Tele T) {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr} {x y A : Expr ζ lps.ℓ d}
    (hp : BridgePair E B lps Γ tys (.sort u) (.forallE (.sort a) T) x y A) :
    ConLeche.isDefEqCore .verified false env d (.sort u) (.forallE (.sort a) T) = .ok false ∧
      ¬ E[Γ] ⊢ x ≡ y : A := by
  refine ⟨isDefEqCore_sort_tele _ _ _ _ hT, fun hxy => ?_⟩
  obtain ⟨l, -, rfl⟩ := hp.tra.sort_inv
  obtain ⟨A₂, b₂, -, -, rfl⟩ := hp.trb.forallE_inv
  have hA : E[Γ] ⊢ A ≡ .sort (.succ l) typ := hp.tyx.sort_inv
  exact conv_sort_forallE hEC.wf hp.ctx.wf (TypeEq.ofDefEq (hA.conv hxy))

/-- The same with the telescope on the left. -/
theorem isDefEqCore_decides_tele_sort {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    {lps : LvCtx} (hEC : EnvCorr E B lps env) {d : Nat} {u a : ConLeche.Level} {T : CExpr}
    (hT : Tele T) {Γ : Ctx ζ lps.ℓ 0 d} {tys : Nat → CExpr} {x y A : Expr ζ lps.ℓ d}
    (hp : BridgePair E B lps Γ tys (.forallE (.sort a) T) (.sort u) x y A) :
    ConLeche.isDefEqCore .verified false env d (.forallE (.sort a) T) (.sort u) = .ok false ∧
      ¬ E[Γ] ⊢ x ≡ y : A := by
  refine ⟨isDefEqCore_tele_sort _ _ _ _ hT, fun hxy => ?_⟩
  obtain ⟨l, -, rfl⟩ := hp.trb.sort_inv
  obtain ⟨A₁, b₁, -, -, rfl⟩ := hp.tra.forallE_inv
  have hA : E[Γ] ⊢ A ≡ .sort (.succ l) typ := hp.tyy.sort_inv
  exact conv_sort_forallE hEC.wf hp.ctx.wf (TypeEq.ofDefEq (hA.conv hxy.symm))

end NaturalModel.Norm
