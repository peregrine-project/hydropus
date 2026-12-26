import Middle.Inline.KcDiv
import Middle.M4.PassesDiv

/-!
# The shrink reducer as a `Pipeline.Pass` on λpure

* `kcPassN`: projection and case of known constructors (`kcDs`) on pass B's programs with `Nat`
  builtins; correct by `kcDs_evalDecl` (the target at one more level of fuel), with the fuel bound
  `kA ds * n + maxCases ds` (`kcDs_timeout`) and divergence preservation.
* `shrinkPassN = kcPassN ≫ₚ M4.deadPassN`: the shrink reducer (`shrinkDs`); the dead-let pass
  removes the allocations that the known-constructor rules leave unread.
* `pureM4S = M4.pureM4 ≫ₚ shrinkPassN`: the λpure passes of the route followed by the shrink
  reducer; `m4sDs ds = shrinkDs (M4.m4Ds ds)` its output; `RelM4S.num`: the relation is the
  identity on numbers; `pureM4S_divPres`, `pureM4S_fuelBound`.
-/

open Lean Lean.Compiler.LCNF
open Pipeline E2E.NatE2E

namespace Middle.Inline

open LcnfProof.Impure
open Middle.M4

/-- Projection and case of known constructors on programs with `Nat` builtins. -/
def kcPassN : Pass PureNL PureNL where
  Err := Empty
  compile ds := .ok (kcDs ds)
  check _ := true
  Rel ds w w' := VC (maxCases ds) w w'
  correct := by
    intro ds q w _ hq hw
    cases hq
    obtain ⟨n, hn⟩ := hw
    obtain ⟨w', e, hr⟩ := kcDs_evalDecl natPrimsB_num (pr := PB) hn
    exact ⟨w', ⟨n + 1, e⟩, hr⟩

theorem kcPassN_fuelBound : kcPassN.FuelBound (fun ds n => kA ds * n + maxCases ds) := by
  intro ds q n _ hq h
  cases hq
  exact kcDs_timeout natPrimsB_num (pr := PB) h

theorem kcPassN_divPres : kcPassN.DivPres := by
  intro ds q _ hq hd
  cases hq
  exact kcDs_diverges natPrimsB_num (pr := PB) hd

/-- **The shrink reducer**: known constructors, then dead lets. -/
def shrinkPassN : Pass PureNL PureNL := kcPassN.comp deadPassN

theorem shrinkPassN_compile (ds : Array (Decl .impure)) :
    shrinkPassN.compile ds = .ok (shrinkDs ds) :=
  Pass.comp_compile_ok.mpr ⟨_, rfl, rfl⟩

theorem shrinkPassN_check (ds : Array (Decl .impure)) : shrinkPassN.check ds = true :=
  Pass.comp_check_of (A := kcPassN) (B := deadPassN) rfl rfl rfl

/-- The bound of the shrink reducer. -/
def boundShrink : PureNL.Prog → Nat → Nat :=
  Pass.compBound kcPassN (fun ds n => kA ds * n + maxCases ds)
    (fun ds n => Dead.dA ds * n + Middle.Dead.maxLets ds)

theorem shrinkPassN_fuelBound : shrinkPassN.FuelBound boundShrink :=
  Pass.comp_fuelBound kcPassN_fuelBound deadPassN_fuelBound

theorem shrinkPassN_divPres : shrinkPassN.DivPres :=
  Pass.comp_divPres kcPassN_divPres deadPassN_divPres

/-- The relation of the shrink reducer at the intermediate program. -/
def RelShrink (ds : Array (Decl .impure)) (w w₂ : IVal) : Prop :=
  ∃ w₁, VC (maxCases ds) w w₁ ∧
    Dead.VD (Middle.Dead.dropOf (kcDs ds)) (Middle.Dead.maxLets (kcDs ds)) w₁ w₂

theorem shrinkPassN_rel {ds : Array (Decl .impure)} {w w' : IVal} (h : shrinkPassN.Rel ds w w') :
    RelShrink ds w w' := by
  obtain ⟨q₁, w₁, hq₁, h₁, h₂⟩ := h
  cases hq₁
  exact ⟨w₁, h₁, h₂⟩

/-- **The shrink reducer keeps a number.** -/
theorem RelShrink.num {ds : Array (Decl .impure)} {x : Nat} {w : IVal}
    (h : RelShrink ds (.num x) w) : w = .num x := by
  obtain ⟨w₁, h₁, h₂⟩ := h
  rw [LPure.V.num_inv h₁] at h₂
  exact LPure.V.num_inv h₂

/-! ## The λpure passes of the route followed by the shrink reducer -/

/-- The λpure passes and the shrink reducer. -/
def pureM4S : Pass PureNL PureNL := pureM4.comp shrinkPassN

/-- The declarations after the λpure passes and the shrink reducer. -/
def m4sDs (ds : Array (Decl .impure)) : Array (Decl .impure) := shrinkDs (m4Ds ds)

theorem pureM4S_compile (ds : Array (Decl .impure)) : pureM4S.compile ds = .ok (m4sDs ds) :=
  Pass.comp_compile_ok.mpr ⟨_, pureM4_compile ds, shrinkPassN_compile _⟩

theorem pureM4S_check (ds : Array (Decl .impure)) : pureM4S.check ds = true :=
  Pass.comp_check_of (pureM4_compile ds) (pureM4_check ds) (shrinkPassN_check _)

/-- The relation of `pureM4S` at the intermediate program. -/
def RelM4S (ds : Array (Decl .impure)) (w w' : IVal) : Prop :=
  ∃ w₅, RelM4 ds w w₅ ∧ RelShrink (m4Ds ds) w₅ w'

theorem pureM4S_rel {ds : Array (Decl .impure)} {w w' : IVal} (h : pureM4S.Rel ds w w') :
    RelM4S ds w w' := by
  obtain ⟨q₁, w₁, hq₁, h₁, h₂⟩ := h
  rw [pureM4_compile] at hq₁
  cases hq₁
  exact ⟨w₁, pureM4_rel h₁, shrinkPassN_rel h₂⟩

/-- **The λpure passes and the shrink reducer keep a number.** -/
theorem RelM4S.num {ds : Array (Decl .impure)} {x : Nat} {w : IVal} (h : RelM4S ds (.num x) w) :
    w = .num x := by
  obtain ⟨w₅, h₁, h₂⟩ := h
  rw [h₁.num] at h₂
  exact h₂.num

/-- **The λpure passes and the shrink reducer preserve divergence.** -/
theorem pureM4S_divPres : pureM4S.DivPres := Pass.comp_divPres pureM4_divPres shrinkPassN_divPres

/-- The composite bound of `pureM4S`. -/
def boundM4S : PureNL.Prog → Nat → Nat := Pass.compBound pureM4 boundM4 boundShrink

/-- **The fuel bound of the λpure passes and the shrink reducer.** -/
theorem pureM4S_fuelBound : pureM4S.FuelBound boundM4S :=
  Pass.comp_fuelBound pureM4_fuelBound shrinkPassN_fuelBound

/-- A terminating run of the λpure passes' output with a number gives a terminating run of the
shrink reducer's output with the same number. -/
theorem m4sDs_eval_num {ds : Array (Decl .impure)} {x : Nat} (h : PureNL.Eval (m4Ds ds) (.num x)) :
    PureNL.Eval (m4sDs ds) (.num x) := by
  obtain ⟨w, hw, hr⟩ := shrinkPassN.correct (shrinkPassN_check _) (shrinkPassN_compile _) h
  rw [(shrinkPassN_rel hr).num] at hw
  exact hw

/-- Divergence of the λpure passes' output gives divergence of the shrink reducer's output. -/
theorem m4sDs_diverges {ds : Array (Decl .impure)} (h : PureNL.Diverges (m4Ds ds)) :
    PureNL.Diverges (m4sDs ds) :=
  shrinkPassN_divPres (shrinkPassN_check _) (shrinkPassN_compile _) h

end Middle.Inline
