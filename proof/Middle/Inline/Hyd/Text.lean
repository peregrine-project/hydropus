import Middle.ComposeK.Iface15.Runs
import Middle.Inline.Hyd.Front
import EraseProof.MachineEnv.EnvCheckD

/-!
# The text of the driver from a front source

`leanVeirHyd_text` speaks about the λpure program of `compileK4E`. The driver built its program with a copy of the
route that lacked `etaOps` and the guards, so for a source with `==` on `Nat` (`Nat.decEq` as an argument of
`instBEqOfDecidableEq`) its text was not a text of the theorem. Here the function of the driver and its theorem are one
definition apart:

* `Route.frontText r s`: the cheap checks of the source (`frontEndB`, `frontChecksCB`), the compiler of the theorem
  (`runKE 3`, which is `compileK4E 3`), then `Route.text r`. A text only if all of them succeed.
* `Route.frontText_correct`: a text of `frontText` is the text of a correct module, from the two checks of the
  environment (`k1EnvCheck`, `k1EnvRun`), the bound on the run and the value of the source.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E

namespace Middle.Inline.Hyd

open Middle.RouteRR.RcM (VBuilt FewFuncs)
open Middle.RouteRR.RcR (BudgetR)
open Erasure AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.ComposeK Middle.ComposeK.Iface9 Middle.ComposeK.Iface15

/-- **What the driver writes for a front source**: the λpure program of the theorem's compiler and the text of the route,
after the checks `frontEndB` and `frontChecksCB` of the source. -/
def Route.frontText (r : Route) (s : FrontSrc) : Except String (Array (Decl .impure) × String) :=
  if frontEndB s then
    if frontChecksCB s then
      match runKE 3 s with
      | some ds =>
        match r.text ds with
        | .ok txt => .ok (ds, txt)
        | .error e => .error e
      | none => .error "the compiler of the theorem (compileK4E 3) gives no program"
    else .error "frontChecksCB is false"
  else .error "frontEndB is false"

/-- **The theorem of `Route.frontText` at a generated environment**: `r₀` is any front program of the source `s` with
`FrontHyp` that passes the two checks, whatever generator and fuel gave it. -/
theorem Route.frontText_correct_of_gen {r : Route} {s : FrontSrc} (r₀ : FrontOK s) {k' k'' : Nat} (hcfg : s.cfg = cfgK)
    (h : k1EnvB k' r₀ = true) (ho : EraseProof.Machine.Iface2.opTypesR k'' r₀ = true)
    {ds : Array (Decl .impure)} {txt : String} (ht : r.frontText s = .ok (ds, txt)) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧ compileK4E 3 p = .ok ds ∧
      (BudgetR (r.ds ds) → ∀ n, LeanMN.Eval p n → ∃ q : VBuilt, txt = q.C.module.print ∧ r.Correct ds q n) := by
  unfold Route.frontText at ht
  split at ht
  · rename_i hf
    split at ht
    · rename_i hc
      split at ht
      · rename_i ds' hrun
        split at ht
        · rename_i txt' htxt
          cases ht
          obtain ⟨p, hP, hv, hcf, hl, he, hH, H⟩ := leanVeirHyd_of_gen r₀ hcfg h ho hf hc
          obtain ⟨ds', hrun', hcp⟩ := compileK4E_of_run (n₀ := 3) (p := p) hv hcf he (by rw [hrun]; rfl)
          rw [hrun] at hrun'
          cases hrun'
          obtain ⟨hk, q, hq, hfew, hprint⟩ := Route.text_ok htxt
          exact ⟨p, hP, hv, hcf, hl, he, hH, hcp, fun hcost n hev =>
            ⟨q, hprint, H r 3 ds q hcp hk hq hfew hcost n hev⟩⟩
        · cases ht
      · cases ht
    · cases ht
  · cases ht

/-- **The theorem of `Route.frontText`**: for a source whose environment passes the two checks `k1EnvCheck` and `k1EnvRun`,
the program that `frontText` returns is that of `compileK4E 3`, and its text is the print of a built module whose run
returns the value of the Lean program and frees its memory, or the model fails. The premises that `frontText` does not
compute: the two checks of the environment, the bound on the counts of the run, and the value of the source. -/
theorem Route.frontText_correct {r : Route} {s : FrontSrc} (hcfg : s.cfg = cfgK)
    (h : k1EnvCheck 300 300 300 s = true)
    (ho : k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true)
    {ds : Array (Decl .impure)} {txt : String} (ht : r.frontText s = .ok (ds, txt)) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧ compileK4E 3 p = .ok ds ∧
      (BudgetR (r.ds ds) → ∀ n, LeanMN.Eval p n → ∃ q : VBuilt, txt = q.C.module.print ∧ r.Correct ds q n) :=
  have ⟨r₀, _, h, ho⟩ := Middle.RouteRR.RcB.gen_of_front h ho
  Route.frontText_correct_of_gen r₀ hcfg h ho ht

/-- **The theorem of the driver**: `Route.frontText_correct` with the one check `envCheckD` of the environment, for all lists
`fs` of fuels of the generator and `ks` of parameters of the checks. -/
theorem Route.frontText_correct_env {r : Route} {s : FrontSrc} {fs ks : List Nat} (hcfg : s.cfg = cfgK)
    (h : Lazy.envCheckD fs ks s = true)
    {ds : Array (Decl .impure)} {txt : String} (ht : r.frontText s = .ok (ds, txt)) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
      FrontHyp p ∧ compileK4E 3 p = .ok ds ∧
      (BudgetR (r.ds ds) → ∀ n, LeanMN.Eval p n → ∃ q : VBuilt, txt = q.C.module.print ∧ r.Correct ds q n) :=
  have ⟨r₀, _, _, h, ho⟩ := Lazy.gen_of_envCheckD h
  Route.frontText_correct_of_gen r₀ hcfg h ho ht

/-- The fuels of the check of the environment (`sourceEnv`, `PrepSource.lean`): those of the driver, then the one of the option. -/
def envFuels (fuel : Option Nat) : List Nat := Lazy.driverFuels ++ fuel.toList

end Middle.Inline.Hyd
