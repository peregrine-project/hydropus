import EraseProof.Machine.NV.Progs

/-!
# A Boolean check on the result of `frontGen`

`k1EnvRun f k tk s` runs `frontGen k tk s` and applies the Boolean check `f` to its result; it is
`false` if `frontGen` fails. With it, a long check can be split into several theorems, each
evaluated by the kernel separately.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv Pipeline.Spec

namespace EraseProof.Machine.NV

/-- `frontGen` and a check `f` on its result. -/
def k1EnvRun (f : ∀ {s : FrontSrc}, FrontOK s → Bool) (k tk : Nat) (s : FrontSrc) : Bool :=
  match frontGen k tk s with
  | .ok r => f r
  | .error _ => false

/-- **Three runs give the check**, when the three checks together imply `k1EnvB`. -/
theorem k1EnvCheck_of_runs {k tk k' : Nat} {s : FrontSrc} {f g h : ∀ {s : FrontSrc}, FrontOK s → Bool}
    (hfgh : ∀ r : FrontOK s, f r = true → g r = true → h r = true → k1EnvB k' r = true)
    (h0 : k1EnvRun f k tk s = true) (h1 : k1EnvRun g k tk s = true)
    (h2 : k1EnvRun h k tk s = true) : k1EnvCheck k tk k' s = true := by
  unfold k1EnvRun at h0 h1 h2
  unfold k1EnvCheck
  split
  · rename_i r hr
    rw [hr] at h0 h1 h2
    exact hfgh r h0 h1 h2
  · rename_i hr
    rw [hr] at h0
    cases h0

/-- The first part: the `σ`-side check, the bindings, `Bool` not a proposition, the table
constants without an equation unbound, the equations of `Nat.ble`, `Nat.add`, `Nat.beq`, and the
first-order checks. -/
def envPartA (k' : Nat) {s : FrontSrc} (r : FrontOK s) : Bool :=
  machineSigmaB r.1.view r.1.cfg r.1.P && natBindsB r.1.B && boolBindsB r.1.B &&
    boolNPB r.1.E r.1.B &&
    (kernelOps.all fun op =>
      op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq ||
        moreOps.contains op.name || (decOp? op.name).isSome || (r.1.B op.name).isNone) &&
    bleEqB k' r.1.E r.2.2.2.2.2.2.hwf r.1.B && addEqB k' r.1.E r.2.2.2.2.2.2.hwf r.1.B &&
    beqEqB k' r.1.E r.2.2.2.2.2.2.hwf r.1.B && foChecksB k' r.1.E r.2.2.2.2.2.2.hwf r.1.B

/-- The second part: the equations of `Nat.sub` and `Nat.mul`. -/
def envPartB (k' : Nat) {s : FrontSrc} (r : FrontOK s) : Bool :=
  subEqB k' r.1.E r.2.2.2.2.2.2.hwf r.1.B && mulEqB k' r.1.E r.2.2.2.2.2.2.hwf r.1.B

/-- The third part: the equations of the other operations of `moreOps` and of the comparisons. -/
def envPartC (k' : Nat) {s : FrontSrc} (r : FrontOK s) : Bool :=
  let E := r.1.E; let hE := r.2.2.2.2.2.2.hwf; let B := r.1.B
  shlEqB k' E hE B && powEqB k' E hE B && DivGo.divEqB k' E hE B && shrEqB k' E hE B &&
    ModGo.modEqB k' E hE B && GcdFix.gcdEqB k' E hE B && BitFix.bitEqB k' E hE B ``Nat.land and &&
    BitFix.bitEqB k' E hE B ``Nat.lor or && BitFix.bitEqB k' E hE B ``Nat.xor bne &&
    decOpB k' k' E hE B

/-- The three parts together are `k1EnvB`. -/
theorem k1EnvB_of_parts {k' : Nat} {s : FrontSrc} (r : FrontOK s) (ha : envPartA k' r = true)
    (hb : envPartB k' r = true) (hc : envPartC k' r = true) : k1EnvB k' r = true := by
  simp only [envPartA, envPartB, envPartC, Bool.and_eq_true] at ha hb hc
  simp only [k1EnvB, kernelOpsB, moreEqB, Bool.and_eq_true]
  tauto

end EraseProof.Machine.NV
