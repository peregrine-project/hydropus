import NaturalModel.Norm.Norm4LevelMax

/-!
# The field `levelFalse` of `NeqSteps` fails with `imax` at a level parameter

Con-leche's level comparison answers `false` on two levels with `imax` that are equal at every
assignment. At the level context `[u]` (`lpsU`), with `X := imax (u + 1) u`,
`U := max X 1` and `V := max U (u + 1)`, every assignment gives `V = U` (at `u = 0` both are `1`;
otherwise both are `u + 1`), but `isEquiv V U` answers `false` (`isEquiv_V_U`). The comparison
`leq V U` reaches `u ≤ X - 1` and `u ≤ 1 - 1` through the right-hand `max` rule; the first is
refuted only at `u = 0` (by `byCases`) and the second only at `u ≥ 1`, so each answers `false`
but no single assignment refutes `u + 1 ≤ U`.

Consequences: the field `levelFalse` of `NeqSteps` fails at `lpsU` (`not_levelFalse_param`), so `NeqSteps` is
unsatisfiable at `lpsU` in every environment (`not_neqSteps_imax`), and con-leche's conversion
check answers `false` on `Sort V` against `Sort U` in every environment, although their
translations are one Metalean term (`isDefEqCore_sort_V_U`, `trL_V_eq_U`). The same levels at
any name `a ∈ ks` make `NeqSteps` unsatisfiable at every level context `ofNames ks` with a
parameter (`not_neqSteps_imax_ofNames`), and the `false` direction fails there
(`false_run_conv_ofNames`).
-/

namespace NaturalModel.Norm

open Metalean CLAccept

/-- `imax (u + 1) u`. -/
abbrev levX : ConLeche.Level := .imax (.succ (.param lpU)) (.param lpU)

/-- `max (imax (u + 1) u) 1`. -/
abbrev levU : ConLeche.Level := .max levX (.succ .zero)

/-- `max (max (imax (u + 1) u) 1) (u + 1)`. -/
abbrev levV : ConLeche.Level := .max levU (.succ (.param lpU))

theorem eval_V_U (φ : ConLeche.Name → Nat) :
    ConLeche.Level.eval φ levV = ConLeche.Level.eval φ levU := by
  simp only [ConLeche.Level.eval]
  by_cases h : φ lpU = 0 <;> simp [h]

/-- **Con-leche's level comparison answers `false` on `V` against `U`**, at the pinned version
(ac7b9899; the same `Kernel/Level.lean` at 61dd3abd7), although `V` and `U` are equal at every
assignment (`eval_V_U`); Lean 4.37.0's kernel and nanoda also reject `Sort U ≡ Sort V`. The
kernel comparison of Lean ≥ 4.38 (lean4#15198, Lean4Lean's complete level equality as a
fallback) is complete and accepts it. This is the counterexample, at `[u]`, to the property that
the comparison answers `false` only on levels with different translations. -/
theorem isEquiv_V_U : ConLeche.Level.isEquiv levV levU = some false := by
  simp [ConLeche.Level.isEquiv, ConLeche.Level.leq, ConLeche.Level.simplify,
    ConLeche.Level.combining]
  rw [show ConLeche.Level.defaultFuel = 9999 + 1 from rfl]
  simp [ConLeche.Level.leqCore, ConLeche.Level.rest, ConLeche.Level.imaxRules,
    ConLeche.Level.byCases, ConLeche.Level.subst, ConLeche.Level.subst.go,
    ConLeche.Level.simplify, ConLeche.Level.combining]

theorem trL_V_eq_U : ∃ l : Level lpsU.ℓ, TrL lpsU levV = some l ∧ TrL lpsU levU = some l := by
  obtain ⟨lV, hV⟩ : ∃ l, TrL lpsU levV = some l := ⟨_, rfl⟩
  obtain ⟨lU, hU⟩ : ∃ l, TrL lpsU levU = some l := ⟨_, rfl⟩
  refine ⟨lV, hV, ?_⟩
  rw [hU]
  congr 1
  ext ν
  rw [TrL.eval hU, TrL.eval hV, eval_V_U]

/-- **The field `levelFalse` of `NeqSteps` fails at the level context `[u]`.** -/
theorem not_levelFalse_param :
    ¬ ∀ {u v : ConLeche.Level} {l l' : Level lpsU.ℓ}, TrL lpsU u = some l →
      TrL lpsU v = some l' → ConLeche.Level.isEquiv u v = some false → l ≠ l' := by
  intro h
  obtain ⟨l, hV, hU⟩ := trL_V_eq_U
  exact h hV hU isEquiv_V_U rfl

/-- **`NeqSteps` is unsatisfiable at the level context `[u]`**, in every environment. -/
theorem not_neqSteps_imax {ζ : Sigs} (E : Env ζ) (B : CBinds ζ) (env : ConLeche.Env) :
    ¬ NeqSteps E B lpsU env := fun h => not_levelFalse_param h.levelFalse

/-- **Con-leche's conversion check answers `false` on `Sort V` against `Sort U`**, in every
environment; their translations are one term (`trL_V_eq_U`). -/
theorem isDefEqCore_sort_V_U (env : ConLeche.Env) (d : Nat) :
    ConLeche.isDefEqCore .verified false env d (.sort levV) (.sort levU) = .ok false :=
  isDefEqCore_sort_ne (by decide) isEquiv_V_U

/-! ## Every level context with a parameter -/

/-- A level whose parameters are names of `ks` has a translation at `ofNames ks`. -/
theorem trL_of_paramsIn {ks : List ConLeche.Name} :
    ∀ {u : ConLeche.Level}, ParamsIn ks u → ∃ l, TrL (.ofNames ks) u = some l
  | .zero, _ => ⟨_, rfl⟩
  | .succ u, h => by
    obtain ⟨l, hl⟩ := trL_of_paramsIn (u := u) h
    exact ⟨l.succ, by simp [TrL, hl]⟩
  | .max a b, h => by
    obtain ⟨la, ha⟩ := trL_of_paramsIn (u := a) h.1
    obtain ⟨lb, hb⟩ := trL_of_paramsIn (u := b) h.2
    exact ⟨la.max lb, by simp [TrL, ha, hb]⟩
  | .imax a b, h => by
    obtain ⟨la, ha⟩ := trL_of_paramsIn (u := a) h.1
    obtain ⟨lb, hb⟩ := trL_of_paramsIn (u := b) h.2
    exact ⟨la.imax lb, by simp [TrL, ha, hb]⟩
  | .param n, h => by
    obtain ⟨p, hp⟩ : ∃ p, ks.finIdxOf? n = some p := by
      cases hc : ks.finIdxOf? n with
      | none => rw [List.finIdxOf?_eq_none_iff] at hc; exact absurd h hc
      | some p => exact ⟨p, rfl⟩
    exact ⟨.param p, by simp [TrL, LvCtx.ofNames, hp]⟩

/-- `imax (a + 1) a`. -/
abbrev levXa (a : ConLeche.Name) : ConLeche.Level := .imax (.succ (.param a)) (.param a)

/-- `max (imax (a + 1) a) 1`. -/
abbrev levUa (a : ConLeche.Name) : ConLeche.Level := .max (levXa a) (.succ .zero)

/-- `max (max (imax (a + 1) a) 1) (a + 1)`. -/
abbrev levVa (a : ConLeche.Name) : ConLeche.Level := .max (levUa a) (.succ (.param a))

theorem eval_Va_Ua (a : ConLeche.Name) (φ : ConLeche.Name → Nat) :
    ConLeche.Level.eval φ (levVa a) = ConLeche.Level.eval φ (levUa a) := by
  simp only [ConLeche.Level.eval]
  by_cases h : φ a = 0 <;> simp [h]

theorem isEquiv_Va_Ua (a : ConLeche.Name) :
    ConLeche.Level.isEquiv (levVa a) (levUa a) = some false := by
  simp [ConLeche.Level.isEquiv, ConLeche.Level.leq, ConLeche.Level.simplify,
    ConLeche.Level.combining]
  rw [show ConLeche.Level.defaultFuel = 9999 + 1 from rfl]
  simp [ConLeche.Level.leqCore, ConLeche.Level.rest, ConLeche.Level.imaxRules,
    ConLeche.Level.byCases, ConLeche.Level.subst, ConLeche.Level.subst.go,
    ConLeche.Level.simplify, ConLeche.Level.combining]

/-- **`NeqSteps` is unsatisfiable at every level context `ofNames ks` with a parameter**, in every
environment. -/
theorem not_neqSteps_imax_ofNames {ζ : Sigs} (E : Env ζ) (B : CBinds ζ) (env : ConLeche.Env)
    {ks : List ConLeche.Name} {a : ConLeche.Name} (ha : a ∈ ks) :
    ¬ NeqSteps E B (.ofNames ks) env := by
  intro h
  obtain ⟨lV, hV⟩ := trL_of_paramsIn (ks := ks) (u := levVa a) ⟨⟨⟨ha, ha⟩, trivial⟩, ha⟩
  obtain ⟨lU, hU⟩ := trL_of_paramsIn (ks := ks) (u := levUa a) ⟨⟨ha, ha⟩, trivial⟩
  refine h.levelFalse hV hU (isEquiv_Va_Ua a) ?_
  ext ν
  rw [TrL.eval hU, TrL.eval hV, eval_Va_Ua]

/-! ## The `false` direction fails at a parameter -/

/-- **The `false` direction of partial correctness fails at the level context `[u]`**: over the
environment `[c.{u}]`, which corresponds to its Metalean translation (`envCorr_U`), `Sort V` and
`Sort U` form a bridge pair whose translations are one term, so they are convertible, and the
run answers `false`. The failure concerns con-leche at the pinned version (`isEquiv_V_U`); the
level comparison of the kernel of Lean ≥ 4.38 (lean4#15198) is complete. -/
theorem false_run_conv_param : ∃ l : Level lpsU.ℓ,
    EnvCorr axEnvU bindsU lpsU envU ∧
    BridgePair axEnvU bindsU lpsU (.nil : Ctx _ lpsU.ℓ 0 0) (fun _ => .bvar 0) (.sort levV)
      (.sort levU) (.sort l) (.sort l) (.sort (.succ l)) ∧
    ConLeche.isDefEqCore .verified false envU 0 (.sort levV) (.sort levU) = .ok false ∧
    axEnvU[(.nil : Ctx _ lpsU.ℓ 0 0)] ⊢ .sort l ≡ .sort l : .sort (.succ l) := by
  obtain ⟨l, hV, hU⟩ := trL_V_eq_U
  have hsV : TrX bindsU lpsU 0 0 (.sort levV) (.sort l) := .sort le_rfl hV
  have hsU : TrX bindsU lpsU 0 0 (.sort levU) (.sort l) := .sort le_rfl hU
  exact ⟨l, envCorr_U lpsU, ⟨ctxOK_nil, hsV.fvTys_zero _ 0, hsU.fvTys_zero _ 0, hsV, hsU,
    Defeq.sortDF, Defeq.sortDF⟩, isDefEqCore_sort_V_U envU 0, Defeq.sortDF⟩

/-- **The `false` direction of partial correctness fails at every level context `ofNames ks` with
a parameter `a`**: over `[c.{u}]` (`envCorr_U` holds at every level context), `Sort (levVa a)` and
`Sort (levUa a)` form a bridge pair whose translations are one term, and the run answers
`false`. -/
theorem false_run_conv_ofNames {ks : List ConLeche.Name} {a : ConLeche.Name} (ha : a ∈ ks) :
    ∃ l : Level (LvCtx.ofNames ks).ℓ,
    EnvCorr axEnvU bindsU (.ofNames ks) envU ∧
    BridgePair axEnvU bindsU (.ofNames ks) (.nil : Ctx _ (LvCtx.ofNames ks).ℓ 0 0)
      (fun _ => .bvar 0) (.sort (levVa a)) (.sort (levUa a)) (.sort l) (.sort l)
      (.sort (.succ l)) ∧
    ConLeche.isDefEqCore .verified false envU 0 (.sort (levVa a)) (.sort (levUa a)) = .ok false ∧
    axEnvU[(.nil : Ctx _ (LvCtx.ofNames ks).ℓ 0 0)] ⊢ .sort l ≡ .sort l : .sort (.succ l) := by
  obtain ⟨lV, hV⟩ := trL_of_paramsIn (ks := ks) (u := levVa a) ⟨⟨⟨ha, ha⟩, trivial⟩, ha⟩
  obtain ⟨lU, hU⟩ := trL_of_paramsIn (ks := ks) (u := levUa a) ⟨⟨ha, ha⟩, trivial⟩
  have e : lU = lV := by
    ext ν
    rw [TrL.eval hU, TrL.eval hV, eval_Va_Ua]
  subst e
  have hsV : TrX bindsU (.ofNames ks) 0 0 (.sort (levVa a)) (.sort lU) := .sort le_rfl hV
  have hsU : TrX bindsU (.ofNames ks) 0 0 (.sort (levUa a)) (.sort lU) := .sort le_rfl hU
  have hne : levVa a ≠ levUa a := fun h => by cases h
  exact ⟨lU, envCorr_U _, ⟨ctxOK_nil, hsV.fvTys_zero _ 0, hsU.fvTys_zero _ 0, hsV, hsU,
    Defeq.sortDF, Defeq.sortDF⟩, isDefEqCore_sort_ne hne (isEquiv_Va_Ua a), Defeq.sortDF⟩

end NaturalModel.Norm
