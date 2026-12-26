import Middle.M4.Passes
import Middle.M4.KnownDiv
import Middle.M4.UncurryDiv
import Middle.M4.DeadDiv
import Middle.M4.GlobDiv

/-!
# The λpure passes over `Nat` builtins preserve divergence

`PureNL.Diverges ds`: every run of the entry of `progP natPrimsB ds` is out of fuel. Each pass of
`pureM4` carries diverging sources to diverging targets, from its timeout clause:

| pass | bound (source fuel for target fuel `n`) |
|---|---|
| `knownPassN` | `2 n` |
| `uncurryPassN spec` | `2 n` |
| `deadPassN` | `(maxLets ds + 5) n + maxLets ds` |
| `globPassN` | `n + initFuel + 2` |

`pureM4_divPres` is their composite, as CertiRocq composes the divergence
preservation of its λANF passes along `R_n` (`rel_comp.v`, `toplevel_theorems.v`).
The bounds are fuel bounds of passes (`PureNL.OutOfFuel ds n`: the run of the entry at fuel `n` is
out of fuel); `pureM4_fuelBound` is their composite, and
`pureM4_timeout` spells it out: the entry of `ds` out of fuel at
`8 (A₃ (n + initFuel + 2) + L₃)` gives the entry of `m4Ds ds` out of fuel at `n`, with `A₃`, `L₃`
the constants of the dead-let pass on its input `ds₃`.
-/

open Lean Lean.Compiler.LCNF
open Pipeline E2E.NatE2E

namespace Middle.M4

open LcnfProof.Impure

theorem knownPassN_divPres : knownPassN.DivPres := by
  intro ds q _ hq hd
  cases hq
  exact Known.knownDs_diverges natPrimsB_num (pr := PB) hd

theorem uncurryPassN_divPres (spec : Bool) : (uncurryPassN spec).DivPres := by
  intro ds q _ hq hd
  cases hq
  exact Uncurry.uncurryDs_diverges Uncurry.natPrimsB_uprims (pr := PB) hd

theorem deadPassN_divPres : deadPassN.DivPres := by
  intro ds q _ hq hd
  cases hq
  exact Dead.deadDs_diverges natPrimsB_num (pr := PB) hd

theorem globPassN_divPres : globPassN.DivPres := by
  intro ds q _ hq hd
  cases hq
  exact Glob.globDs_diverges natPrimsB_num (pr := PB) hd

/-- **The λpure passes preserve divergence.** -/
theorem pureM4_divPres : pureM4.DivPres :=
  Pass.comp_divPres knownPassN_divPres (Pass.comp_divPres (uncurryPassN_divPres false)
    (Pass.comp_divPres (uncurryPassN_divPres true)
      (Pass.comp_divPres deadPassN_divPres globPassN_divPres)))

/-- The input of the dead-let pass. -/
def ds₃ (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  Uncurry.uncurryDsP PB true (Uncurry.uncurryDsP PB false (Middle.Known.knownDs ds))

/-- The composite bound: the source fuel for the target fuel `n`. -/
def fM4 (ds : Array (Decl .impure)) (n : Nat) : Nat :=
  2 * (2 * (2 * (Dead.dA (ds₃ ds) * (n + Glob.gD) + Middle.Dead.maxLets (ds₃ ds))))

/-- **The timeout clause of the λpure passes**: the entry of `ds` out of fuel at `fM4 ds n` gives
the entry of `m4Ds ds` out of fuel at `n`. -/
theorem pureM4_timeout {ds : Array (Decl .impure)} {n : Nat}
    (h : evalDecl (progP PB ds) (fM4 ds n) LcnfProof.PassB.mainName = .timeout) :
    evalDecl (progP PB (m4Ds ds)) n LcnfProof.PassB.mainName = .timeout := by
  have h1 := Known.knownDs_timeout natPrimsB_num (pr := PB) h
  have h2 := Uncurry.uncurryDs_timeout Uncurry.natPrimsB_uprims (pr := PB) (spec := false) h1
  have h3 := Uncurry.uncurryDs_timeout Uncurry.natPrimsB_uprims (pr := PB) (spec := true) h2
  have h4 := Dead.deadDs_timeout natPrimsB_num (pr := PB) h3
  exact Glob.globDs_timeout natPrimsB_num (pr := PB) h4

/-! ## Fuel bounds -/

theorem knownPassN_fuelBound : knownPassN.FuelBound (fun _ n => 2 * n) := by
  intro ds q n _ hq h
  cases hq
  exact Known.knownDs_timeout natPrimsB_num (pr := PB) h

theorem uncurryPassN_fuelBound (spec : Bool) : (uncurryPassN spec).FuelBound (fun _ n => 2 * n) := by
  intro ds q n _ hq h
  cases hq
  exact Uncurry.uncurryDs_timeout Uncurry.natPrimsB_uprims (pr := PB) h

theorem deadPassN_fuelBound :
    deadPassN.FuelBound (fun ds n => Dead.dA ds * n + Middle.Dead.maxLets ds) := by
  intro ds q n _ hq h
  cases hq
  exact Dead.deadDs_timeout natPrimsB_num (pr := PB) h

theorem globPassN_fuelBound : globPassN.FuelBound (fun _ n => n + Glob.gD) := by
  intro ds q n _ hq h
  cases hq
  exact Glob.globDs_timeout natPrimsB_num (pr := PB) h

/-- The composite bound of `pureM4`. -/
def boundM4 : PureNL.Prog → Nat → Nat :=
  Pass.compBound knownPassN (fun _ n => 2 * n)
    (Pass.compBound (uncurryPassN false) (fun _ n => 2 * n)
      (Pass.compBound (uncurryPassN true) (fun _ n => 2 * n)
        (Pass.compBound deadPassN (fun ds n => Dead.dA ds * n + Middle.Dead.maxLets ds)
          (fun _ n => n + Glob.gD))))

/-- **The fuel bound of the λpure passes**, the composite of the passes' bounds. -/
theorem pureM4_fuelBound : pureM4.FuelBound boundM4 :=
  Pass.comp_fuelBound knownPassN_fuelBound (Pass.comp_fuelBound (uncurryPassN_fuelBound false)
    (Pass.comp_fuelBound (uncurryPassN_fuelBound true)
      (Pass.comp_fuelBound deadPassN_fuelBound globPassN_fuelBound)))

end Middle.M4
