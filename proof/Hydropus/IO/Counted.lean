import PureVeir.Proof.RcRlink.Total
import Hydropus.IO.Values

/-!
# The values of observations in the program with counts

* `val_counted`: the value of an observation in the λpure program of the gate has a related value in the program with counts. This holds for every
  application that the driver makes, also of a closure that the program itself never applies: `tot` and `fwd` of pure-veir speak of related values.
* **`pureNum_counted`**: a number of an observation of the front's program is its number in the program with counts. The only premises are the check of
  the wrappers and the gate. So there is no check for the driver.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink

namespace Hydropus.IO

/-- **From the values of the λpure program to the program with counts.** -/
theorem val_counted {ds dr : List (Decl .impure)} {ss : List Live.Reu.Sk} (S : FSim ds dr ss)
    (hm : LcnfProof.PassB.mainName ∈ ds.map (·.name)) {a : Obs} {v : IVal} (h : ValObs (progC ds) a v) :
    ∃ v', ValObs (Live.Reu.progR dr ss) a v' ∧ RcRlink.VS ds dr ss v v' := by
  induction h with
  | @main k v h =>
    obtain ⟨b, hb⟩ := (tot S k).call _ _ _ _ ⟨.inl hm⟩ .nil h
    obtain ⟨w', h1, m, h2⟩ := (fwd S k).call _ _ _ _ _ ⟨.inl hm⟩ .nil hb
    exact ⟨w', .main (h2 m (Nat.le_refl _)).1, h1⟩
  | num => exact ⟨_, .num, .num _⟩
  | @app f x vf vx k v _ _ h ihf ihx =>
    obtain ⟨f', hf, rf⟩ := ihf
    obtain ⟨x', hx, rx⟩ := ihx
    obtain ⟨b, hb⟩ := (tot S k).app _ _ _ _ _ rf (.cons rx .nil) h
    obtain ⟨w', h1, m, h2⟩ := (fwd S k).app _ _ _ _ _ _ rf (.cons rx .nil) hb
    exact ⟨w', .app hf hx (h2 m (Nat.le_refl _)).1, h1⟩

/-- **A number of an observation of the front's program is its number in the program with counts.** -/
theorem pureNum_counted {K : Kd} {ds : Array (Decl .impure)} (hw : E2E.NatW.wcheck ds = true) (hk : Middle.Inline.Tag.rcCheckB K ds = true)
    {a : Obs} {n : Nat} (h : PureNum ds a n) :
    ValObs (Live.Reu.progR (Middle.RouteRR.RcR.cntR K ds).dr (Middle.RouteRR.RcR.cntR K ds).ss) a (.num n) := by
  obtain ⟨h1, -, h3⟩ := gate_parts hk
  obtain ⟨v', h4, h5⟩ := val_counted (fwdB_sound h3) (srcB_sound h1).2.2.2.1 (valObs_src hw hk h)
  cases h5
  exact h4

end Hydropus.IO
