import Middle.Inline.InlDiv
import Middle.Inline.Pass

/-!
# Inlining and the inline/shrink loop as `Pipeline.Pass`es

* `inlPassN S`: one round of inlining (`inlDs S`) on pass B's programs with `Nat` builtins;
  correct by `inlDs_evalDecl`, with the fuel bound `iA * n` and divergence preservation.
* `inlShrinkPassN S r`: `r` rounds of `inlPassN S ≫ₚ shrinkPassN` (`inlShrinkDs S r`), the form of
  CertiRocq's `inline_shrink_loop` (`inline.v`); fuel bound `boundLoop S r`, divergence
  preservation, and the relation keeps numbers (`inlShrinkPassN_num`).
* `pureM4SI S r = pureM4S ≫ₚ inlShrinkPassN S r`: the route's λpure passes, the shrink reducer and
  the loop; `m4siDs S r ds` its output.
-/

open Lean Lean.Compiler.LCNF
open Pipeline E2E.NatE2E

namespace Middle.Inline

open LcnfProof.Impure
open Middle.M4

/-- One round of inlining on programs with `Nat` builtins. -/
def inlPassN (S : InlSel) : Pass PureNL PureNL where
  Err := Empty
  compile ds := .ok (inlDs S ds)
  check _ := true
  Rel ds w w' := VI S ds w w'
  correct := by
    intro ds q w _ hq hw
    cases hq
    obtain ⟨n, hn⟩ := hw
    obtain ⟨m, w', e, hr⟩ := inlDs_evalDecl (S := S) natPrimsB_num (pr := PB) hn
    exact ⟨w', ⟨m, e⟩, hr⟩

theorem inlPassN_fuelBound (S : InlSel) : (inlPassN S).FuelBound (fun _ n => iA * n) := by
  intro ds q n _ hq h
  cases hq
  exact inlDs_timeout natPrimsB_num (pr := PB) h

theorem inlPassN_divPres (S : InlSel) : (inlPassN S).DivPres := by
  intro ds q _ hq hd
  cases hq
  exact inlDs_diverges natPrimsB_num (pr := PB) hd

/-- **The inline/shrink loop**: `r` rounds of inlining, each followed by the shrink reducer. -/
def inlShrinkPassN (S : InlSel) : Nat → Pass PureNL PureNL
  | 0 => Pass.id PureNL
  | r + 1 => (inlPassN S).comp (shrinkPassN.comp (inlShrinkPassN S r))

theorem inlShrinkPassN_compile (S : InlSel) : ∀ (r : Nat) (ds : Array (Decl .impure)),
    (inlShrinkPassN S r).compile ds = .ok (inlShrinkDs S r ds)
  | 0, _ => rfl
  | r + 1, ds => Pass.comp_compile_ok.mpr ⟨_, rfl, Pass.comp_compile_ok.mpr
      ⟨_, shrinkPassN_compile _, inlShrinkPassN_compile S r _⟩⟩

theorem inlShrinkPassN_check (S : InlSel) : ∀ (r : Nat) (ds : Array (Decl .impure)),
    (inlShrinkPassN S r).check ds = true
  | 0, _ => rfl
  | r + 1, ds => Pass.comp_check_of (A := inlPassN S) rfl rfl
      (Pass.comp_check_of (shrinkPassN_compile _) (shrinkPassN_check _)
        (inlShrinkPassN_check S r _))

/-- **The loop keeps a number.** -/
theorem inlShrinkPassN_num (S : InlSel) : ∀ (r : Nat) {ds : Array (Decl .impure)} {x : Nat}
    {w : IVal}, (inlShrinkPassN S r).Rel ds (.num x) w → w = .num x
  | 0, _, _, _, h => h
  | r + 1, _, _, _, h => by
    obtain ⟨q₁, w₁, hq₁, h₁, q₂, w₂, hq₂, h₂, h₃⟩ := h
    rw [LPure.V.num_inv h₁] at h₂
    rw [(shrinkPassN_rel h₂).num] at h₃
    exact inlShrinkPassN_num S r h₃

/-- The fuel bound of the loop. -/
def boundLoop (S : InlSel) : Nat → PureNL.Prog → Nat → Nat
  | 0 => fun _ n => n
  | r + 1 => Pass.compBound (inlPassN S) (fun _ n => iA * n)
      (Pass.compBound shrinkPassN boundShrink (boundLoop S r))

theorem inlShrinkPassN_fuelBound (S : InlSel) : ∀ r, (inlShrinkPassN S r).FuelBound (boundLoop S r)
  | 0 => fun _ _ hq h => by cases hq; exact h
  | r + 1 => Pass.comp_fuelBound (inlPassN_fuelBound S)
      (Pass.comp_fuelBound shrinkPassN_fuelBound (inlShrinkPassN_fuelBound S r))

theorem inlShrinkPassN_divPres (S : InlSel) : ∀ r, (inlShrinkPassN S r).DivPres
  | 0 => Pass.id_divPres _
  | r + 1 => Pass.comp_divPres (inlPassN_divPres S)
      (Pass.comp_divPres shrinkPassN_divPres (inlShrinkPassN_divPres S r))

/-! ## The route's λpure passes, the shrink reducer and the loop -/

/-- The λpure passes, the shrink reducer and `r` rounds of the inline/shrink loop. -/
def pureM4SI (S : InlSel) (r : Nat) : Pass PureNL PureNL := pureM4S.comp (inlShrinkPassN S r)

/-- The declarations after `pureM4SI S r`. -/
def m4siDs (S : InlSel) (r : Nat) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  inlShrinkDs S r (m4sDs ds)

theorem pureM4SI_compile (S : InlSel) (r : Nat) (ds : Array (Decl .impure)) :
    (pureM4SI S r).compile ds = .ok (m4siDs S r ds) :=
  Pass.comp_compile_ok.mpr ⟨_, pureM4S_compile ds, inlShrinkPassN_compile S r _⟩

theorem pureM4SI_check (S : InlSel) (r : Nat) (ds : Array (Decl .impure)) : (pureM4SI S r).check ds = true :=
  Pass.comp_check_of (pureM4S_compile ds) (pureM4S_check ds) (inlShrinkPassN_check S r _)

/-- **`pureM4SI` keeps a number.** -/
theorem pureM4SI_num (S : InlSel) (r : Nat) {ds : Array (Decl .impure)} {x : Nat} {w : IVal}
    (h : (pureM4SI S r).Rel ds (.num x) w) : w = .num x := by
  obtain ⟨q₁, w₁, hq₁, h₁, h₂⟩ := h
  rw [pureM4S_compile] at hq₁
  cases hq₁
  rw [(pureM4S_rel h₁).num] at h₂
  exact inlShrinkPassN_num S r h₂

theorem pureM4SI_divPres (S : InlSel) (r : Nat) : (pureM4SI S r).DivPres :=
  Pass.comp_divPres pureM4S_divPres (inlShrinkPassN_divPres S r)

theorem pureM4SI_fuelBound (S : InlSel) (r : Nat) :
    (pureM4SI S r).FuelBound (Pass.compBound pureM4S boundM4S (boundLoop S r)) :=
  Pass.comp_fuelBound pureM4S_fuelBound (inlShrinkPassN_fuelBound S r)

end Middle.Inline
