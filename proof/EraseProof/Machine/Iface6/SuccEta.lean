import Pipeline.Spec.StatementsL
import EraseProof.Source.ProofSound

/-!
# The η-expansion of the successor alternatives

A pass over the source that
η-expands the successor alternative of every `Nat.casesOn` spine that is no λ, so that the
decidable premise `SuccLamOK` (`succLamB`) holds of its output.

* `etaSucc`: the pass, structural over `Lean.Expr`; at an application node that is a `Nat.casesOn`
  spine with exactly four arguments whose last argument `s` is no λ, `s` becomes
  `λ (n : Nat). s↑ n` (`fixSucc`); when `s↑ n` is itself such a spine (`s` a `Nat.casesOn` spine
  with three arguments), its last argument `n` becomes `λ (k : Nat). n k` (`etaInner`);
* `succLamB_etaSucc`: `succLamB (etaSucc e) = true` for every term `e`;
* `etaSuccCI`, `succLamOK_etaSucc`: the pass on the declarations' values, and `SuccLamOK` of the
  passed program;
* `etaSucc_of_succLamB`: the pass is the identity on a term with `succLamB` (so on a program with
  `SuccLamOK` the compiler composed with the pass is the compiler).

The typing, environment and evaluation lemmas of the pass are not here (A6).

Counterpart: none (MetaRocq η-expands in λ□, `MR E/EEtaExpanded.v`).
-/

open Lean Erasure EraseProof Pipeline.Spec

namespace EraseProof.Machine.Iface6

open Steps

/-- A `Nat.casesOn` spine with exactly four arguments. -/
def natCases4B (e : Lean.Expr) : Bool :=
  e.getAppFn.isConstOf ``Nat.casesOn && (Steps.spineArgs e).length == 4

/-- The inner η-expansion: `g n` with `n := .bvar 0`, whose argument becomes `λ k. n k` when
`g n` is a `Nat.casesOn` spine with four arguments. -/
def etaInner (g : Lean.Expr) : Lean.Expr :=
  if natCases4B (.app g (.bvar 0)) then
    .app g (.lam `k (.const ``Nat List.nil) (.app (.bvar 1) (.bvar 0)) .default)
  else .app g (.bvar 0)

/-- The node of the pass: `f a`, whose argument becomes `λ n. a↑ n` when `f a` is a `Nat.casesOn`
spine with four arguments and `a` is no λ. -/
def fixSucc (f a : Lean.Expr) : Lean.Expr :=
  if natCases4B (.app f a) && !a.isLambda then
    .app f (.lam `n (.const ``Nat List.nil) (etaInner (a.liftLooseBVars' 0 1)) .default)
  else .app f a

/-- **The η-expansion of the successor alternatives**, structural over `Lean.Expr`. Counterpart:
none (MetaRocq η-expands in λ□, `MR E/EEtaExpanded.v`). -/
def etaSucc : Lean.Expr → Lean.Expr
  | .app f a => fixSucc (etaSucc f) (etaSucc a)
  | .lam n t b bi => .lam n (etaSucc t) (etaSucc b) bi
  | .forallE n t b bi => .forallE n (etaSucc t) (etaSucc b) bi
  | .letE n t v b nd => .letE n (etaSucc t) (etaSucc v) (etaSucc b) nd
  | .mdata d e => .mdata d (etaSucc e)
  | .proj s i e => .proj s i (etaSucc e)
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .mvar m => .mvar m
  | .sort u => .sort u
  | .const c us => .const c us
  | .lit l => .lit l

/-! ## `succSpineB` through the spine -/

/-- The arguments of a spine with a constant head are its `spineArgs`. -/
theorem getAppArgs_of_const {e : Lean.Expr} {c : Name} {us : List Level}
    (h : e.getAppFn = .const c us) : e.getAppArgs = (Steps.spineArgs e).toArray := by
  have := SrcProof.getAppArgs_mkAppN_const c us (Steps.spineArgs e)
  rwa [← h, mkAppN_spine] at this

/-- `succSpineB` of a spine that is no `Nat.casesOn` spine. -/
theorem succSpineB_of_ne {e : Lean.Expr} (h : ∀ us, e.getAppFn ≠ .const ``Nat.casesOn us) :
    succSpineB e = true := by
  unfold succSpineB
  split
  · rename_i n us hn
    have hne : (n == ``Nat.casesOn) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      exact h us hn
    simp [hne]
  · rfl

/-- `succSpineB` of a `Nat.casesOn` spine whose fourth argument, if any, is a λ. -/
theorem succSpineB_of_get {e : Lean.Expr} {us : List Level}
    (h : e.getAppFn = .const ``Nat.casesOn us)
    (hs : ∀ s, (Steps.spineArgs e)[3]? = some s → s.isLambda = true) : succSpineB e = true := by
  unfold succSpineB
  rw [h]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [getAppArgs_of_const h, List.getElem?_toArray]
  cases h3 : (Steps.spineArgs e)[3]? with
  | none => rfl
  | some s =>
    have := hs s h3
    cases s <;> simp_all [Lean.Expr.isLambda]

/-- The fourth argument of a `Nat.casesOn` spine with `succSpineB` is a λ. -/
theorem get_of_succSpineB {e : Lean.Expr} {us : List Level}
    (h : e.getAppFn = .const ``Nat.casesOn us) (hb : succSpineB e = true) :
    ∀ s, (Steps.spineArgs e)[3]? = some s → s.isLambda = true := by
  intro s hs
  unfold succSpineB at hb
  rw [h] at hb
  simp only [beq_self_eq_true, ↓reduceIte] at hb
  rw [getAppArgs_of_const h, List.getElem?_toArray, hs] at hb
  cases s <;> simp_all [Lean.Expr.isLambda]

/-! ## Lifting keeps `succLamB` -/

theorem getAppFn_lift : ∀ (e : Lean.Expr) (s d : Nat),
    (e.liftLooseBVars' s d).getAppFn = e.getAppFn.liftLooseBVars' s d
  | .app f _, s, d => by
    simp only [Lean.Expr.liftLooseBVars', Lean.Expr.getAppFn]
    exact getAppFn_lift f s d
  | .bvar _, _, _ | .fvar _, _, _ | .mvar _, _, _ | .sort _, _, _ | .const _ _, _, _
  | .lit _, _, _ | .lam .., _, _ | .forallE .., _, _ | .letE .., _, _ | .mdata .., _, _
  | .proj .., _, _ => by simp [Lean.Expr.liftLooseBVars', Lean.Expr.getAppFn]

theorem spineArgs_lift : ∀ (e : Lean.Expr) (s d : Nat),
    Steps.spineArgs (e.liftLooseBVars' s d) = (Steps.spineArgs e).map (·.liftLooseBVars' s d)
  | .app f a, s, d => by
    simp only [Lean.Expr.liftLooseBVars', Steps.spineArgs, spineArgs_lift f s d, List.map_append,
      List.map_cons, List.map_nil]
  | .bvar _, _, _ | .fvar _, _, _ | .mvar _, _, _ | .sort _, _, _ | .const _ _, _, _
  | .lit _, _, _ | .lam .., _, _ | .forallE .., _, _ | .letE .., _, _ | .mdata .., _, _
  | .proj .., _, _ => by simp [Lean.Expr.liftLooseBVars', Steps.spineArgs]

theorem isLambda_lift (e : Lean.Expr) (s d : Nat) :
    (e.liftLooseBVars' s d).isLambda = e.isLambda := by
  cases e <;> simp [Lean.Expr.liftLooseBVars', Lean.Expr.isLambda]

theorem lift_eq_const {e : Lean.Expr} {s d : Nat} {c : Name} {us : List Level} :
    e.liftLooseBVars' s d = .const c us ↔ e = .const c us := by
  cases e <;> simp [Lean.Expr.liftLooseBVars']

theorem succSpineB_lift (e : Lean.Expr) (s d : Nat) :
    succSpineB (e.liftLooseBVars' s d) = succSpineB e := by
  by_cases hc : ∃ us, e.getAppFn = .const ``Nat.casesOn us
  · obtain ⟨us, h⟩ := hc
    have h' : (e.liftLooseBVars' s d).getAppFn = .const ``Nat.casesOn us := by
      rw [getAppFn_lift, h]; rfl
    cases hb : succSpineB e with
    | true =>
      apply succSpineB_of_get h'
      intro x hx
      rw [spineArgs_lift, List.getElem?_map] at hx
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
      rw [isLambda_lift]
      exact get_of_succSpineB h hb y hy
    | false =>
      cases hb' : succSpineB (e.liftLooseBVars' s d) with
      | false => rfl
      | true =>
        have : succSpineB e = true := by
          apply succSpineB_of_get h
          intro y hy
          have := get_of_succSpineB h' hb' (y.liftLooseBVars' s d)
            (by rw [spineArgs_lift, List.getElem?_map, hy]; rfl)
          rwa [isLambda_lift] at this
        rw [hb] at this
        cases this
  · have h1 : succSpineB e = true := succSpineB_of_ne fun us h => hc ⟨us, h⟩
    have h2 : succSpineB (e.liftLooseBVars' s d) = true := succSpineB_of_ne fun us h => by
      rw [getAppFn_lift, lift_eq_const] at h
      exact hc ⟨us, h⟩
    rw [h1, h2]

theorem succLamB_lift : ∀ (e : Lean.Expr) (s d : Nat),
    succLamB (e.liftLooseBVars' s d) = succLamB e
  | .app f a, s, d => by
    have h := succSpineB_lift (.app f a) s d
    simp only [Lean.Expr.liftLooseBVars'] at h
    simp only [Lean.Expr.liftLooseBVars', succLamB, h, succLamB_lift f s d, succLamB_lift a s d]
  | .lam _ t b _, s, d => by
    simp only [Lean.Expr.liftLooseBVars', succLamB, succLamB_lift t s d, succLamB_lift b (s + 1) d]
  | .forallE _ t b _, s, d => by
    simp only [Lean.Expr.liftLooseBVars', succLamB, succLamB_lift t s d, succLamB_lift b (s + 1) d]
  | .letE _ t v b _, s, d => by
    simp only [Lean.Expr.liftLooseBVars', succLamB, succLamB_lift t s d, succLamB_lift v s d,
      succLamB_lift b (s + 1) d]
  | .mdata _ e, s, d => by simp only [Lean.Expr.liftLooseBVars', succLamB, succLamB_lift e s d]
  | .proj _ _ e, s, d => by simp only [Lean.Expr.liftLooseBVars', succLamB, succLamB_lift e s d]
  | .bvar _, _, _ | .fvar _, _, _ | .mvar _, _, _ | .sort _, _, _ | .const _ _, _, _
  | .lit _, _, _ => by simp [Lean.Expr.liftLooseBVars', succLamB]

/-- `succLamB` contains `succSpineB` at the root. -/
theorem succSpineB_of_succLamB : ∀ {e : Lean.Expr}, succLamB e = true → succSpineB e = true
  | .app f a, h => by
    rw [show succLamB (.app f a) = (succSpineB (.app f a) && succLamB f && succLamB a) from rfl,
      Bool.and_eq_true, Bool.and_eq_true] at h
    exact h.1.1
  | .const c us, _ => by
    by_cases hc : c = ``Nat.casesOn
    · subst hc
      exact succSpineB_of_get (us := us) rfl (fun s hs => by simp [Steps.spineArgs] at hs)
    · exact succSpineB_of_ne fun us' h => hc (by cases h; rfl)
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .lit _, _ | .lam .., _ | .forallE .., _
  | .letE .., _ | .mdata .., _ | .proj .., _ =>
    succSpineB_of_ne fun us h => by simp [Lean.Expr.getAppFn] at h

/-! ## The nodes of the pass -/

/-- `succSpineB` of an application node: unless it is a `Nat.casesOn` spine with exactly four
arguments, it is the function's (or `true`). -/
theorem succSpineB_app {f a : Lean.Expr} (hf : succSpineB f = true)
    (h4 : natCases4B (.app f a) = false) : succSpineB (.app f a) = true := by
  by_cases hc : ∃ us, f.getAppFn = .const ``Nat.casesOn us
  · obtain ⟨us, h⟩ := hc
    have h' : (Lean.Expr.app f a).getAppFn = .const ``Nat.casesOn us := h
    apply succSpineB_of_get h'
    intro s hs
    have hlen : (Steps.spineArgs (.app f a)).length ≠ 4 := by
      intro hl
      simp [natCases4B, h', hl, Lean.Expr.isConstOf] at h4
    simp only [Steps.spineArgs, List.length_append, List.length_singleton] at hlen
    simp only [Steps.spineArgs] at hs
    by_cases hlt : 3 < (Steps.spineArgs f).length
    · rw [List.getElem?_append_left hlt] at hs
      exact get_of_succSpineB h hf s hs
    · rw [List.getElem?_append_right (by omega)] at hs
      have : 3 - (Steps.spineArgs f).length ≠ 0 := by omega
      simp [this] at hs
  · exact succSpineB_of_ne fun us h => hc ⟨us, h⟩

/-- `succSpineB` of a `Nat.casesOn` node with four arguments whose last one is a λ. -/
theorem succSpineB_app_lam {f a : Lean.Expr} (h4 : natCases4B (.app f a) = true)
    (ha : a.isLambda = true) : succSpineB (.app f a) = true := by
  simp only [natCases4B, Bool.and_eq_true, beq_iff_eq] at h4
  obtain ⟨hc, hl⟩ := h4
  obtain ⟨us, h⟩ : ∃ us, (Lean.Expr.app f a).getAppFn = .const ``Nat.casesOn us := by
    cases hg : (Lean.Expr.app f a).getAppFn with
    | const n us =>
      rw [hg] at hc
      simp only [Lean.Expr.isConstOf, beq_iff_eq] at hc
      subst hc
      exact ⟨us, rfl⟩
    | _ => rw [hg] at hc; simp [Lean.Expr.isConstOf] at hc
  apply succSpineB_of_get h
  intro s hs
  simp only [Steps.spineArgs, List.length_append, List.length_singleton] at hl
  simp only [Steps.spineArgs] at hs
  rw [List.getElem?_append_right (by omega)] at hs
  rw [show 3 - (Steps.spineArgs f).length = 0 by omega] at hs
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
  rw [← hs]
  exact ha

theorem succLamB_etaInner {g : Lean.Expr} (hg : succLamB g = true) :
    succLamB (etaInner g) = true := by
  have hsg := succSpineB_of_succLamB hg
  unfold etaInner
  split
  · rename_i h4
    have hs : succSpineB (.app g (.lam `k (.const ``Nat List.nil) (.app (.bvar 1) (.bvar 0))
        .default)) = true :=
      succSpineB_app_lam (by simpa [natCases4B, Lean.Expr.getAppFn, Steps.spineArgs] using h4) rfl
    rw [show succLamB (.app g (.lam `k (.const ``Nat List.nil) (.app (.bvar 1) (.bvar 0))
        .default)) = (succSpineB (.app g (.lam `k (.const ``Nat List.nil)
          (.app (.bvar 1) (.bvar 0)) .default)) && succLamB g &&
          succLamB (.lam `k (.const ``Nat List.nil) (.app (.bvar 1) (.bvar 0)) .default)) from rfl,
      hs, hg]
    rfl
  · rename_i h4
    rw [show succLamB (.app g (.bvar 0)) =
        (succSpineB (.app g (.bvar 0)) && succLamB g && succLamB (.bvar 0)) from rfl, hg,
      succSpineB_app hsg (by simpa using h4)]
    rfl

theorem succLamB_fixSucc {f a : Lean.Expr} (hf : succLamB f = true) (ha : succLamB a = true) :
    succLamB (fixSucc f a) = true := by
  have hsf := succSpineB_of_succLamB hf
  unfold fixSucc
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    have hs : succSpineB (.app f (.lam `n (.const ``Nat List.nil)
        (etaInner (a.liftLooseBVars' 0 1)) .default)) = true :=
      succSpineB_app_lam (by
        simpa [natCases4B, Lean.Expr.getAppFn, Steps.spineArgs] using hc.1) rfl
    have hi := succLamB_etaInner (g := a.liftLooseBVars' 0 1) (by rw [succLamB_lift]; exact ha)
    rw [show succLamB (.app f (.lam `n (.const ``Nat List.nil) (etaInner (a.liftLooseBVars' 0 1))
        .default)) = (succSpineB (.app f (.lam `n (.const ``Nat List.nil)
          (etaInner (a.liftLooseBVars' 0 1)) .default)) && succLamB f &&
          (succLamB (.const ``Nat List.nil) && succLamB (etaInner (a.liftLooseBVars' 0 1)))) from rfl,
      hs, hf, hi]
    rfl
  · rename_i hc
    rw [show succLamB (.app f a) = (succSpineB (.app f a) && succLamB f && succLamB a) from rfl,
      hf, ha]
    cases h4 : natCases4B (.app f a)
    · rw [succSpineB_app hsf h4]; rfl
    · have hal : a.isLambda = true := by
        rw [h4] at hc
        simpa using hc
      rw [succSpineB_app_lam h4 hal]; rfl

/-- **The pass establishes `succLamB`**: every `Nat.casesOn` spine of `etaSucc e` has a λ
successor alternative. Counterpart: none. -/
theorem succLamB_etaSucc : ∀ e : Lean.Expr, succLamB (etaSucc e) = true
  | .app f a => succLamB_fixSucc (succLamB_etaSucc f) (succLamB_etaSucc a)
  | .lam _ t b _ => by simp [etaSucc, succLamB, succLamB_etaSucc t, succLamB_etaSucc b]
  | .forallE _ t b _ => by simp [etaSucc, succLamB, succLamB_etaSucc t, succLamB_etaSucc b]
  | .letE _ t v b _ => by
    simp [etaSucc, succLamB, succLamB_etaSucc t, succLamB_etaSucc v, succLamB_etaSucc b]
  | .mdata _ e => by simp [etaSucc, succLamB, succLamB_etaSucc e]
  | .proj _ _ e => by simp [etaSucc, succLamB, succLamB_etaSucc e]
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => rfl

/-! ## The pass on a program -/

/-- The pass on a declaration: on its value, for a definition, a theorem and an opaque constant.
Counterpart: none. -/
def etaSuccCI : ConstantInfo → ConstantInfo
  | .defnInfo v => .defnInfo { v with value := etaSucc v.value }
  | .thmInfo v => .thmInfo { v with value := etaSucc v.value }
  | .opaqueInfo v => .opaqueInfo { v with value := etaSucc v.value }
  | .axiomInfo v => .axiomInfo v
  | .quotInfo v => .quotInfo v
  | .inductInfo v => .inductInfo v
  | .ctorInfo v => .ctorInfo v
  | .recInfo v => .recInfo v

/-- The value of a declaration after the pass is the pass of its value. -/
theorem value?_etaSuccCI : ∀ (ci : ConstantInfo),
    (etaSuccCI ci).value? (allowOpaque := true) = (ci.value? (allowOpaque := true)).map etaSucc
  | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ | .quotInfo _ | .inductInfo _
  | .ctorInfo _ | .recInfo _ => rfl

/-- **The pass establishes `SuccLamOK`** on the program with every declaration passed and the
passed main term (A6, the first step of the route). Counterpart: none. -/
theorem succLamOK_etaSucc (P : List ConstantInfo) (e : Lean.Expr) :
    SuccLamOK (P.map etaSuccCI) (etaSucc e) := by
  refine ⟨fun ci hci v hv => ?_, succLamB_etaSucc e⟩
  obtain ⟨ci₀, -, rfl⟩ := List.mem_map.1 hci
  rw [value?_etaSuccCI] at hv
  obtain ⟨v₀, -, rfl⟩ := Option.map_eq_some_iff.1 hv
  exact succLamB_etaSucc v₀

/-! ## The pass is the identity where `succLamB` holds -/

/-- At a four-argument `Nat.casesOn` node with `succSpineB`, the last argument is a λ. -/
theorem isLambda_of_natCases4B {f a : Lean.Expr} (h4 : natCases4B (.app f a) = true)
    (hs : succSpineB (.app f a) = true) : a.isLambda = true := by
  simp only [natCases4B, Bool.and_eq_true, beq_iff_eq] at h4
  obtain ⟨hc, hl⟩ := h4
  obtain ⟨us, h⟩ : ∃ us, (Lean.Expr.app f a).getAppFn = .const ``Nat.casesOn us := by
    cases hg : (Lean.Expr.app f a).getAppFn with
    | const n us =>
      rw [hg] at hc
      simp only [Lean.Expr.isConstOf, beq_iff_eq] at hc
      subst hc
      exact ⟨us, rfl⟩
    | _ => rw [hg] at hc; simp [Lean.Expr.isConstOf] at hc
  apply get_of_succSpineB h hs a
  simp only [Steps.spineArgs, List.length_append, List.length_singleton] at hl ⊢
  rw [List.getElem?_append_right (by omega), show 3 - (Steps.spineArgs f).length = 0 by omega]
  rfl

/-- **The pass is the identity on a term with `succLamB`**: on a program that satisfies
`SuccLamOK`, the compiler composed with the pass is the compiler. Counterpart: none. -/
theorem etaSucc_of_succLamB : ∀ {e : Lean.Expr}, succLamB e = true → etaSucc e = e
  | .app f a, h => by
    have h' := h
    rw [show succLamB (.app f a) = (succSpineB (.app f a) && succLamB f && succLamB a) from rfl,
      Bool.and_eq_true, Bool.and_eq_true] at h'
    obtain ⟨⟨hs, hf⟩, ha⟩ := h'
    show fixSucc (etaSucc f) (etaSucc a) = _
    rw [etaSucc_of_succLamB hf, etaSucc_of_succLamB ha]
    unfold fixSucc
    cases h4 : natCases4B (.app f a)
    · rfl
    · rw [isLambda_of_natCases4B h4 hs]
      rfl
  | .lam _ t b _, h => by
    simp only [succLamB, Bool.and_eq_true] at h
    simp only [etaSucc, etaSucc_of_succLamB h.1, etaSucc_of_succLamB h.2]
  | .forallE _ t b _, h => by
    simp only [succLamB, Bool.and_eq_true] at h
    simp only [etaSucc, etaSucc_of_succLamB h.1, etaSucc_of_succLamB h.2]
  | .letE _ t v b _, h => by
    simp only [succLamB, Bool.and_eq_true] at h
    simp only [etaSucc, etaSucc_of_succLamB h.1.1, etaSucc_of_succLamB h.1.2,
      etaSucc_of_succLamB h.2]
  | .mdata _ e, h => by
    simp only [succLamB] at h
    simp only [etaSucc, etaSucc_of_succLamB h]
  | .proj _ _ e, h => by
    simp only [succLamB] at h
    simp only [etaSucc, etaSucc_of_succLamB h]
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl

/-- The pass is the identity on a declaration whose value has `succLamB`. Counterpart: none. -/
theorem etaSuccCI_of_succLamB : ∀ {ci : ConstantInfo},
    (∀ v, ci.value? (allowOpaque := true) = some v → succLamB v = true) → etaSuccCI ci = ci
  | .defnInfo d, h => by
    show ConstantInfo.defnInfo { d with value := etaSucc d.value } = _
    rw [etaSucc_of_succLamB (h d.value rfl)]
  | .thmInfo d, h => by
    show ConstantInfo.thmInfo { d with value := etaSucc d.value } = _
    rw [etaSucc_of_succLamB (h d.value rfl)]
  | .opaqueInfo d, h => by
    show ConstantInfo.opaqueInfo { d with value := etaSucc d.value } = _
    rw [etaSucc_of_succLamB (h d.value rfl)]
  | .axiomInfo _, _ | .quotInfo _, _ | .inductInfo _, _ | .ctorInfo _, _ | .recInfo _, _ => rfl

/-- **On a program with `SuccLamOK` the pass changes nothing**: the declarations and the main term
are their own images. Counterpart: none. -/
theorem etaSucc_of_succLamOK {P : List ConstantInfo} {e : Lean.Expr} (h : SuccLamOK P e) :
    P.map etaSuccCI = P ∧ etaSucc e = e := by
  refine ⟨?_, etaSucc_of_succLamB h.2⟩
  conv_rhs => rw [← List.map_id P]
  exact List.map_congr_left fun ci hci => etaSuccCI_of_succLamB (h.1 ci hci)

/-- **The pass is idempotent** on terms (`etaSucc_of_succLamB` at `succLamB_etaSucc`).
Counterpart: none. -/
theorem etaSucc_etaSucc (e : Lean.Expr) : etaSucc (etaSucc e) = etaSucc e :=
  etaSucc_of_succLamB (succLamB_etaSucc e)

/-- **The pass is idempotent** on programs (`etaSucc_of_succLamOK` at `succLamOK_etaSucc`).
Counterpart: none. -/
theorem etaSuccCI_etaSuccCI (P : List ConstantInfo) :
    (P.map etaSuccCI).map etaSuccCI = P.map etaSuccCI :=
  (etaSucc_of_succLamOK (succLamOK_etaSucc P (.bvar 0))).1

end EraseProof.Machine.Iface6
