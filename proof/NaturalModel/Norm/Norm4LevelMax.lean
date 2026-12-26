import NaturalModel.Norm.Norm4LevelSimple
import ConLeche.Verify.Level

/-!
# The field `levelFalse` of `NeqSteps` for levels without `imax`

On levels built from `0`, parameters, successors and `max`, a `false` answer of con-leche's
level comparison is sound at every level context `LvCtx.ofNames ks`: two such levels compared
`false` have different translations (`levelFalse_maxL`).

The proof follows `leqCore`'s recursion on its fuel. A `false` answer with a parameter `a` on the
left is witnessed by the assignments `indic ks a N` for every large `N` (`leqCore_false_param`):
the right side is then bounded independently of `N`, because its other parameters read `0`. This
uniform family is what makes the right-hand `max` rule sound, where the two recursive `false`
answers must be refuted by one assignment. With `0` on the left the witness is the zero
assignment (`leqCore_false_zero`). A left-hand `max` or successor takes the witness of the
recursive answer (`leqCore_false_maxL`). Since `leq` compares simplified levels, the result
holds for levels whose simplification has no `imax` (`levelFalse_maxS`), such as the sorts
con-leche infers for Π-types between sorts (`maxL_simplify_imax_succ`).
-/

namespace NaturalModel.Norm

open Metalean CLAccept

/-- A level built from `0`, parameters, successors and `max`. -/
def MaxL : ConLeche.Level → Prop
  | .zero => True
  | .param _ => True
  | .succ l => MaxL l
  | .max a b => MaxL a ∧ MaxL b
  | .imax _ _ => False

theorem maxL_of_simple : ∀ {l : ConLeche.Level}, SimpleL l → MaxL l
  | .zero, _ => trivial
  | .param _, _ => trivial
  | .succ l, h => maxL_of_simple (l := l) h

theorem maxL_combining : ∀ {l r : ConLeche.Level}, MaxL l → MaxL r →
    MaxL (ConLeche.Level.combining l r)
  | l, r, hl, hr => by
    unfold ConLeche.Level.combining
    split
    · exact hr
    · exact hl
    · rename_i a b
      exact maxL_combining (l := a) (r := b) hl hr
    · exact ⟨hl, hr⟩

theorem paramsIn_combining {ks : List ConLeche.Name} : ∀ {l r : ConLeche.Level}, ParamsIn ks l →
    ParamsIn ks r → ParamsIn ks (ConLeche.Level.combining l r)
  | l, r, hl, hr => by
    unfold ConLeche.Level.combining
    split
    · exact hr
    · exact hl
    · rename_i a b
      exact paramsIn_combining (l := a) (r := b) hl hr
    · exact ⟨hl, hr⟩

theorem maxL_simplify : ∀ {l : ConLeche.Level}, MaxL l → MaxL (ConLeche.Level.simplify l)
  | .zero, _ => trivial
  | .param _, _ => trivial
  | .succ l, h => maxL_simplify (l := l) h
  | .max _ _, h => maxL_combining (maxL_simplify h.1) (maxL_simplify h.2)

theorem paramsIn_simplify {ks : List ConLeche.Name} : ∀ {l : ConLeche.Level}, MaxL l →
    ParamsIn ks l → ParamsIn ks (ConLeche.Level.simplify l)
  | .zero, _, _ => trivial
  | .param _, _, h => h
  | .succ l, hm, h => paramsIn_simplify (l := l) hm h
  | .max _ _, hm, h =>
    paramsIn_combining (paramsIn_simplify hm.1 h.1) (paramsIn_simplify hm.2 h.2)

/-- The `do`-block of `leqCore`'s `max` rules answers `false` only through a `false` answer of
its first comparison, or a `true` one followed by a `false` one. -/
theorem bind_false_cases {x y : Option Bool}
    (h : (do if ← x then y else pure false : Option Bool) = some false) :
    x = some false ∨ (x = some true ∧ y = some false) := by
  cases x with
  | none => simp [Bind.bind, Option.bind] at h
  | some b => cases b <;> simp_all [Bind.bind, Option.bind]

/-- The `do`-block of `leqCore`'s right-hand `max` rules answers `false` only when both
comparisons answer `false`. -/
theorem bind_or_false {x y : Option Bool}
    (h : (do if ← x then pure true else y : Option Bool) = some false) :
    x = some false ∧ y = some false := by
  cases x with
  | none => simp [Bind.bind, Option.bind] at h
  | some b => cases b <;> simp_all [Bind.bind, Option.bind]

/-- **`leqCore` answering `false` with `0` on the left** is refuted by the zero assignment. -/
theorem leqCore_false_zero (ks : List ConLeche.Name) : ∀ (fuel : Nat) (r : ConLeche.Level)
    (diff : Int), MaxL r → ConLeche.Level.leqCore fuel .zero r diff = some false →
    (ConLeche.Level.eval (lvlVal (.ofNames ks) (fun _ => 0)) r : Int) + diff < 0 := by
  intro fuel
  induction fuel with
  | zero => intro r diff _ h; simp [ConLeche.Level.leqCore] at h
  | succ f ih =>
    intro r diff hr h
    unfold ConLeche.Level.leqCore at h
    by_cases h1 : diff ≥ 0
    · simp [h1] at h
    by_cases h2 : r = .zero
    · subst h2
      simp [ConLeche.Level.eval]
      omega
    simp only [h2, false_and, true_and, h1, ite_false] at h
    cases r with
    | zero => exact absurd rfl h2
    | param x =>
      simp [ConLeche.Level.eval, lvlVal_zero]
      omega
    | succ s =>
      simp only [ConLeche.Level.rest] at h
      have := ih s (diff + 1) hr h
      simp only [ConLeche.Level.eval] at this ⊢
      push_cast
      omega
    | max x y =>
      simp only [ConLeche.Level.rest] at h
      obtain ⟨hx, hy⟩ := bind_or_false h
      have h1' := ih x diff hr.1 hx
      have h2' := ih y diff hr.2 hy
      simp only [ConLeche.Level.eval] at h1' h2' ⊢
      omega
    | imax _ _ => exact hr.elim

/-- **`leqCore` answering `false` with a parameter `a` on the left** is refuted by the
assignment `indic ks a N` for every large `N`. -/
theorem leqCore_false_param (ks : List ConLeche.Name) {a : ConLeche.Name} (ha : a ∈ ks) :
    ∀ (fuel : Nat) (r : ConLeche.Level) (diff : Int), MaxL r → ParamsIn ks r →
    ConLeche.Level.leqCore fuel (.param a) r diff = some false →
    ∃ M : Nat, ∀ N : Nat, M ≤ N →
      (ConLeche.Level.eval (lvlVal (.ofNames ks) (indic ks a N)) r : Int) + diff < N := by
  intro fuel
  induction fuel with
  | zero => intro r diff _ _ h; simp [ConLeche.Level.leqCore] at h
  | succ f ih =>
    intro r diff hr pr h
    unfold ConLeche.Level.leqCore at h
    by_cases h2 : r = .zero ∧ diff < 0
    · obtain ⟨rfl, hd⟩ := h2
      exact ⟨0, fun N _ => by simp [ConLeche.Level.eval]; omega⟩
    simp only [reduceCtorEq, false_and, h2, ite_false] at h
    cases r with
    | zero => exact ⟨diff.toNat + 1, fun N hN => by simp [ConLeche.Level.eval]; omega⟩
    | param x =>
      simp [ConLeche.Level.rest] at h
      by_cases hax : a = x
      · subst hax
        have hd : diff < 0 := by simpa using h
        exact ⟨0, fun N _ => by simp only [ConLeche.Level.eval, lvlVal_indic_self ha]; omega⟩
      · exact ⟨diff.toNat + 1, fun N hN => by
          simp only [ConLeche.Level.eval, lvlVal_indic_ne hax]; omega⟩
    | succ s =>
      simp only [ConLeche.Level.rest] at h
      obtain ⟨M, hM⟩ := ih s (diff + 1) hr pr h
      exact ⟨M, fun N hN => by
        have := hM N hN
        simp only [ConLeche.Level.eval] at this ⊢
        push_cast
        omega⟩
    | max x y =>
      simp only [ConLeche.Level.rest] at h
      obtain ⟨hx, hy⟩ := bind_or_false h
      obtain ⟨M₁, hM₁⟩ := ih x diff hr.1 pr.1 hx
      obtain ⟨M₂, hM₂⟩ := ih y diff hr.2 pr.2 hy
      exact ⟨max M₁ M₂, fun N hN => by
        have h1' := hM₁ N (le_of_max_le_left hN)
        have h2' := hM₂ N (le_of_max_le_right hN)
        simp only [ConLeche.Level.eval] at h1' h2' ⊢
        omega⟩
    | imax _ _ => exact hr.elim

/-- **`leqCore` answering `false` on levels without `imax` exhibits a violating assignment**, of
the form `lvlVal (ofNames ks) ν`. -/
theorem leqCore_false_maxL (ks : List ConLeche.Name) : ∀ (fuel : Nat) (l r : ConLeche.Level)
    (diff : Int), MaxL l → MaxL r → ParamsIn ks l → ParamsIn ks r →
    ConLeche.Level.leqCore fuel l r diff = some false →
    ∃ ν : Fin (LvCtx.ofNames ks).ℓ → Nat,
      (ConLeche.Level.eval (lvlVal (.ofNames ks) ν) r : Int) + diff <
        ConLeche.Level.eval (lvlVal (.ofNames ks) ν) l := by
  intro fuel
  induction fuel with
  | zero => intro l r diff _ _ _ _ h; simp [ConLeche.Level.leqCore] at h
  | succ f ih =>
    intro l r diff hl hr pl pr h
    cases l with
    | zero =>
      have := leqCore_false_zero ks (f + 1) r diff hr h
      exact ⟨fun _ => 0, by simp only [ConLeche.Level.eval]; push_cast; omega⟩
    | param a =>
      obtain ⟨M, hM⟩ := leqCore_false_param ks pl (f + 1) r diff hr pr h
      exact ⟨indic ks a M, by
        have := hM M le_rfl
        simp only [ConLeche.Level.eval, lvlVal_indic_self pl]
        exact this⟩
    | succ t =>
      unfold ConLeche.Level.leqCore at h
      by_cases h2 : r = .zero ∧ diff < 0
      · obtain ⟨rfl, hd⟩ := h2
        exact ⟨fun _ => 0, by simp only [ConLeche.Level.eval]; push_cast; omega⟩
      simp only [reduceCtorEq, false_and, h2, ite_false, ConLeche.Level.rest] at h
      obtain ⟨ν, hν⟩ := ih t r (diff - 1) hl hr pl pr h
      exact ⟨ν, by simp only [ConLeche.Level.eval] at hν ⊢; push_cast; omega⟩
    | max a b =>
      unfold ConLeche.Level.leqCore at h
      by_cases h2 : r = .zero ∧ diff < 0
      · obtain ⟨rfl, hd⟩ := h2
        exact ⟨fun _ => 0, by simp only [ConLeche.Level.eval]; push_cast; omega⟩
      simp only [reduceCtorEq, false_and, h2, ite_false] at h
      have hmax : ∀ (r : ConLeche.Level), MaxL r → ParamsIn ks r →
          ConLeche.Level.leqCore f a r diff = some false ∨
            (ConLeche.Level.leqCore f a r diff = some true ∧
              ConLeche.Level.leqCore f b r diff = some false) →
          ∃ ν : Fin (LvCtx.ofNames ks).ℓ → Nat,
            (ConLeche.Level.eval (lvlVal (.ofNames ks) ν) r : Int) + diff <
              ConLeche.Level.eval (lvlVal (.ofNames ks) ν) (.max a b) := by
        intro r hr pr hc
        rcases hc with ha | ⟨-, hb⟩
        · obtain ⟨ν, hν⟩ := ih a r diff hl.1 hr pl.1 pr ha
          exact ⟨ν, by simp only [ConLeche.Level.eval]; push_cast; omega⟩
        · obtain ⟨ν, hν⟩ := ih b r diff hl.2 hr pl.2 pr hb
          exact ⟨ν, by simp only [ConLeche.Level.eval]; push_cast; omega⟩
      cases r with
      | succ s =>
        simp only [ConLeche.Level.rest] at h
        obtain ⟨ν, hν⟩ := ih (.max a b) s (diff + 1) hl hr pl pr h
        exact ⟨ν, by simp only [ConLeche.Level.eval] at hν ⊢; push_cast; omega⟩
      | zero =>
        simp only [ConLeche.Level.rest] at h
        exact hmax _ hr pr (bind_false_cases h)
      | param _ =>
        simp only [ConLeche.Level.rest] at h
        exact hmax _ hr pr (bind_false_cases h)
      | max _ _ =>
        simp only [ConLeche.Level.rest] at h
        exact hmax _ hr pr (bind_false_cases h)
      | imax _ _ => exact hr.elim
    | imax _ _ => exact hl.elim

theorem leq_false_maxL {ks : List ConLeche.Name} {u v : ConLeche.Level} (hu : MaxL u)
    (hv : MaxL v) (pu : ParamsIn ks u) (pv : ParamsIn ks v)
    (h : ConLeche.Level.leq u v = some false) :
    ∃ ν : Fin (LvCtx.ofNames ks).ℓ → Nat,
      ConLeche.Level.eval (lvlVal (.ofNames ks) ν) v <
        ConLeche.Level.eval (lvlVal (.ofNames ks) ν) u := by
  unfold ConLeche.Level.leq at h
  obtain ⟨ν, hν⟩ := leqCore_false_maxL ks _ _ _ 0 (maxL_simplify hu) (maxL_simplify hv)
    (paramsIn_simplify hu pu) (paramsIn_simplify hv pv) h
  rw [ConLeche.Level.eval_simplify, ConLeche.Level.eval_simplify] at hν
  exact ⟨ν, by omega⟩

/-- **The field `levelFalse` of `NeqSteps` on levels without `imax` at every level context `LvCtx.ofNames ks`**: two such
levels compared `false` have different translations. -/
theorem levelFalse_maxL (ks : List ConLeche.Name) {u v : ConLeche.Level}
    {l l' : Level (LvCtx.ofNames ks).ℓ} (hu : MaxL u) (hv : MaxL v)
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
  unfold ConLeche.Level.isEquiv at h
  by_cases hb : (u == v) = true
  · simp [hb] at h
  by_cases hs : ConLeche.Level.simplify u = ConLeche.Level.simplify v
  · simp [hs] at h
  simp only [hb, hs, Bool.false_eq_true, ite_false] at h
  cases h1 : ConLeche.Level.leq u v with
  | none => simp [h1] at h
  | some b =>
    cases b with
    | false =>
      obtain ⟨ν, hν⟩ := leq_false_maxL hu hv pu pv h1
      exact absurd (key ν) (by omega)
    | true =>
      simp only [h1] at h
      obtain ⟨ν, hν⟩ := leq_false_maxL hv hu pv pu (by simpa using h)
      exact absurd (key ν) (by omega)

/-! ## Levels whose simplification has no `imax` -/

theorem paramsIn_simplify_all {ks : List ConLeche.Name} : ∀ {l : ConLeche.Level},
    ParamsIn ks l → ParamsIn ks (ConLeche.Level.simplify l)
  | .zero, _ => trivial
  | .param _, h => h
  | .succ l, h => paramsIn_simplify_all (l := l) h
  | .max a b, h => paramsIn_combining (paramsIn_simplify_all h.1) (paramsIn_simplify_all h.2)
  | .imax a b, h => by
    have ha := paramsIn_simplify_all (ks := ks) (l := a) h.1
    have hb := paramsIn_simplify_all (ks := ks) (l := b) h.2
    simp only [ConLeche.Level.simplify]
    split
    · exact hb
    · split
      · trivial
      · exact paramsIn_combining ha hb
      · exact ⟨ha, hb⟩

theorem leq_false_maxS {ks : List ConLeche.Name} {u v : ConLeche.Level}
    (hu : MaxL (ConLeche.Level.simplify u)) (hv : MaxL (ConLeche.Level.simplify v))
    (pu : ParamsIn ks u) (pv : ParamsIn ks v) (h : ConLeche.Level.leq u v = some false) :
    ∃ ν : Fin (LvCtx.ofNames ks).ℓ → Nat,
      ConLeche.Level.eval (lvlVal (.ofNames ks) ν) v <
        ConLeche.Level.eval (lvlVal (.ofNames ks) ν) u := by
  unfold ConLeche.Level.leq at h
  obtain ⟨ν, hν⟩ := leqCore_false_maxL ks _ _ _ 0 hu hv
    (paramsIn_simplify_all pu) (paramsIn_simplify_all pv) h
  rw [ConLeche.Level.eval_simplify, ConLeche.Level.eval_simplify] at hν
  exact ⟨ν, by omega⟩

/-- **The field `levelFalse` of `NeqSteps` on levels whose simplification has no `imax`, at every level context
`LvCtx.ofNames ks`.** This covers the sorts con-leche infers for Π-types between sorts,
`imax (a + 1) (b + 1)`. -/
theorem levelFalse_maxS (ks : List ConLeche.Name) {u v : ConLeche.Level}
    {l l' : Level (LvCtx.ofNames ks).ℓ} (hu : MaxL (ConLeche.Level.simplify u))
    (hv : MaxL (ConLeche.Level.simplify v))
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
  unfold ConLeche.Level.isEquiv at h
  by_cases hb : (u == v) = true
  · simp [hb] at h
  by_cases hs : ConLeche.Level.simplify u = ConLeche.Level.simplify v
  · simp [hs] at h
  simp only [hb, hs, Bool.false_eq_true, ite_false] at h
  cases h1 : ConLeche.Level.leq u v with
  | none => simp [h1] at h
  | some b =>
    cases b with
    | false =>
      obtain ⟨ν, hν⟩ := leq_false_maxS hu hv pu pv h1
      exact absurd (key ν) (by omega)
    | true =>
      simp only [h1] at h
      obtain ⟨ν, hν⟩ := leq_false_maxS hv hu pv pu (by simpa using h)
      exact absurd (key ν) (by omega)

/-- `imax (a + 1) (b + 1)` simplifies to a level without `imax` when `a` and `b` have none. -/
theorem maxL_simplify_imax_succ {a b : ConLeche.Level} (ha : MaxL a) (hb : MaxL b) :
    MaxL (ConLeche.Level.simplify (.imax (.succ a) (.succ b))) := by
  have ha' := maxL_simplify ha
  have hb' := maxL_simplify hb
  simp only [ConLeche.Level.simplify]
  split
  · exact hb'
  · exact maxL_combining ha' hb'

/-! ## The fragment at every level context, for levels without `imax` -/

section MaxLevels
variable {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env} {ks : List ConLeche.Name}

/-- **The `false` direction on sorts at every level context `ofNames ks`, for levels without `imax`, without open steps**: a `false` run on two
sorts of the bridge's image refutes their conversion. -/
theorem isDefEqCore_false_sound_sorts_maxL (hEC : EnvCorr E B (.ofNames ks) env) {d : Nat}
    {u v : ConLeche.Level} (hsu : MaxL u) (hsv : MaxL v) {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
    {x y A : Expr ζ (LvCtx.ofNames ks).ℓ d}
    (hp : BridgePair E B (.ofNames ks) Γ tys (.sort u) (.sort v) x y A)
    (hrun : ConLeche.isDefEqCore .verified false env d (.sort u) (.sort v) = .ok false) :
    ¬ E[Γ] ⊢ x ≡ y : A := by
  intro hxy
  obtain ⟨l, hl, rfl⟩ := hp.tra.sort_inv
  obtain ⟨m, hm, rfl⟩ := hp.trb.sort_inv
  have hA : E[Γ] ⊢ A ≡ .sort (.succ l) typ := hp.tyx.sort_inv
  exact levelFalse_maxL ks hsu hsv hl hm (isEquiv_of_false_sorts hrun)
    (conv_sort_inj hEC.wf hp.ctx.wf (TypeEq.ofDefEq (hA.conv hxy)))

/-- **The `false` direction on Π-types between sorts at every level context `ofNames ks`, for levels without `imax`, without open steps.** -/
theorem isDefEqCore_false_sound_piSorts_maxL (hEC : EnvCorr E B (.ofNames ks) env) {d : Nat}
    {u₁ v₁ u₂ v₂ : ConLeche.Level} (hs₁ : MaxL u₁) (hs₂ : MaxL u₂) (ht₁ : MaxL v₁)
    (ht₂ : MaxL v₂) {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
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
  · exact levelFalse_maxL ks hs₁ hs₂ hl₁ hl₂ (isEquiv_of_false_sorts h') (conv_sort_inj hE hΓ hdom)
  · exact levelFalse_maxL ks ht₁ ht₂ hm₁ hm₂ (isEquiv_of_false_sorts h')
      (conv_sort_inj hE (hΓ.snoc ⟨_, hA₁k⟩) hcod)

/-- **The `false` direction on λ-terms between sorts at every level context `ofNames ks`, for levels without `imax`, without open steps.** -/
theorem isDefEqCore_false_sound_lamSorts_maxL (hEC : EnvCorr E B (.ofNames ks) env) {d : Nat}
    {u₁ v₁ u₂ v₂ : ConLeche.Level} (hs₁ : MaxL u₁) (hs₂ : MaxL u₂) (ht₁ : MaxL v₁)
    (ht₂ : MaxL v₂) {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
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
  · exact levelFalse_maxL ks hs₁ hs₂ hl₁ hl₂ (isEquiv_of_false_sorts h') (conv_sort_inj hE hΓ hAA)
  · exact levelFalse_maxL ks ht₁ ht₂ hm₁ hm₂ (isEquiv_of_false_sorts h') hm
  · have hs₁ : TrL (.ofNames ks) (.succ v₁) = some (.succ m₁) := by rw [trL_succ, hm₁]; rfl
    have hs₂ : TrL (.ofNames ks) (.succ v₂) = some (.succ m₂) := by rw [trL_succ, hm₂]; rfl
    exact levelFalse_maxL ks (u := .succ v₁) (v := .succ v₂) ht₁ ht₂ hs₁ hs₂
      (isEquiv_of_false_sorts h') (by rw [hm])

/-- **The decision up to declines on sorts at every level context `ofNames ks`, for levels without `imax`**, from `EnvCorr` and
`Open` only: the run declines, or answers `true` exactly when the translations are `≡`. -/
theorem isDefEqCore_decides_sorts_maxL (hEC : EnvCorr E B (.ofNames ks) env)
    (hO : Open E B (.ofNames ks) env) {d : Nat} {u v : ConLeche.Level} (hsu : MaxL u) (hsv : MaxL v)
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
        fun h => (isDefEqCore_false_sound_sorts_maxL hEC hsu hsv hp hb h).elim⟩
  · exact .inr hd

/-- **The decision up to declines on Π-types between sorts at every level context `ofNames ks`, for levels without `imax`**, from
`EnvCorr` and `Open` only. -/
theorem isDefEqCore_decides_piSorts_maxL (hEC : EnvCorr E B (.ofNames ks) env)
    (hO : Open E B (.ofNames ks) env) {d : Nat} {u₁ v₁ u₂ v₂ : ConLeche.Level} (hs₁ : MaxL u₁) (hs₂ : MaxL u₂)
    (ht₁ : MaxL v₁) (ht₂ : MaxL v₂) {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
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
        fun h => (isDefEqCore_false_sound_piSorts_maxL hEC hs₁ hs₂ ht₁ ht₂ hp hb h).elim⟩
  · exact .inr hd

/-- **The decision up to declines on λ-terms between sorts at every level context `ofNames ks`, for levels without `imax`**, from
`EnvCorr` and `Open` only. -/
theorem isDefEqCore_decides_lamSorts_maxL (hEC : EnvCorr E B (.ofNames ks) env)
    (hO : Open E B (.ofNames ks) env) {d : Nat} {u₁ v₁ u₂ v₂ : ConLeche.Level} (hs₁ : MaxL u₁) (hs₂ : MaxL u₂)
    (ht₁ : MaxL v₁) (ht₂ : MaxL v₂) {Γ : Ctx ζ (LvCtx.ofNames ks).ℓ 0 d} {tys : Nat → CExpr}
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
        fun h => (isDefEqCore_false_sound_lamSorts_maxL hEC hs₁ hs₂ ht₁ ht₂ hp hb h).elim⟩
  · exact .inr hd

/-- The levels of a term of the fragment have no `imax`. -/
def FragMaxL : CExpr → Prop
  | .sort u => MaxL u
  | .forallE (.sort a) (.sort b) => MaxL a ∧ MaxL b
  | .lam (.sort a) (.sort b) => MaxL a ∧ MaxL b
  | _ => False

/-- **The decision up to declines on the fragment with levels without `imax`, at every level context
`ofNames ks`**, from `EnvCorr`
and `Open` only: on two terms of the fragment in the bridge's image, the run declines, or answers
`true` exactly when their translations are `≡`. -/
theorem isDefEqCore_decides_frag_maxL (hEC : EnvCorr E B (.ofNames ks) env)
    (hO : Open E B (.ofNames ks) env) {d : Nat} {a b : CExpr} (ha : FragTerm a) (hb : FragTerm b)
    (hsa : FragMaxL a) (hsb : FragMaxL b)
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
    | sort v => exact isDefEqCore_decides_sorts_maxL hEC hO hsa hsb hp
    | pi a' b' =>
      obtain ⟨r, hn⟩ := isDefEqCore_decides_sort_piSorts hEC hp
      exact .inl (nfalse (r := r) hn)
    | lam a' b' => exact (lam_not_type hEC hp.ctx (.inl ⟨u, rfl⟩) hp.trb hp.tra hp.tyy hp.tyx).elim
  | pi a₁ b₁ =>
    cases hb with
    | sort v =>
      obtain ⟨r, hn⟩ := isDefEqCore_decides_piSorts_sort hEC hp
      exact .inl (nfalse (r := r) hn)
    | pi a' b' => exact isDefEqCore_decides_piSorts_maxL hEC hO hsa.1 hsb.1 hsa.2 hsb.2 hp
    | lam a' b' =>
      exact (lam_not_type hEC hp.ctx (.inr ⟨a₁, b₁, rfl⟩) hp.trb hp.tra hp.tyy hp.tyx).elim
  | lam a₁ b₁ =>
    cases hb with
    | sort v => exact (lam_not_type hEC hp.ctx (.inl ⟨v, rfl⟩) hp.tra hp.trb hp.tyx hp.tyy).elim
    | pi a' b' =>
      exact (lam_not_type hEC hp.ctx (.inr ⟨a', b', rfl⟩) hp.tra hp.trb hp.tyx hp.tyy).elim
    | lam a' b' => exact isDefEqCore_decides_lamSorts_maxL hEC hO hsa.1 hsb.1 hsa.2 hsb.2 hp


end MaxLevels

end NaturalModel.Norm
