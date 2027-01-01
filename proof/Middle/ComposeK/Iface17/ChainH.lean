import EraseProof.Machine.Iface17.HookR6
import Middle.ComposeK.Iface15.ChainC
import Middle.ComposeK.Iface16.Value
import Middle.ComposeK.Iface17.Fuel

/-!
# The compiler theorem at constructors with a recursive field before an ordinary one

The recursor of a type such as `node (left : Tree) (key : Nat) (right : Tree)` is in `RecSimpleT1` but not
in `RecSimple`, so the fragment test at the default parameter and the hook `hookTB` both fail. Here the
fragment is taken at the parameter `recFlagAny` (`RecSimpleT1` recursors and motives of `Nat.rec` over any
Π-type admitted) and the hook is the check `recHookB` on the generated environment (`EraseProof/Machine/Iface17/HookR6.lean`, by route 6).

* `frontCHB`: the checks without an environment; `genHB`: the checks on the generated environment;
* `leanVeirValue_of_genHB`: the theorem at any generated front program;
* `leanVeirValue_ofH3`: the theorem from three runs of the generator, for the environment and the types of
  the operations, for the hook, and for the source value.

Counterpart: none.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open AsmNat Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf EraseProof.ProgModel.Gen EraseProof.Machine.Trav.M
open Middle.ComposeK (compileK4E)

namespace Middle.ComposeK.Iface17

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 EraseProof.Machine.Iface4
open EraseProof.Machine.Iface11 EraseProof.Machine.Iface17
open Middle.ComposeK.Iface9 (frontEndB)

/-- The front conditions and the checks of the closure, with the recursors in `RecSimpleT1` and the motives of
`Nat.rec` over any Π-type admitted. -/
def frontCHB (s : FrontSrc) : Bool := frontEndB s && @frontChecksGB recFlagAny s

/-- `recHookB` at a generated front program. -/
def hookRB {s : FrontSrc} (r : FrontOK s) : Bool :=
  match collectDepsMachine s.view s.cfg s.e with
  | .ok D => recHookB s.view s.cfg r.1.E r.1.B D
  | .error _ => false

/-- The checks on a generated front program: `genB` and the hook. -/
def genHB (k' fuel n : Nat) {s : FrontSrc} (r : FrontOK s) : Bool := genB k' fuel n r && hookRB r

/-- **The compiler theorem with a value at a generated front program, with the hook by route 6.**
Counterpart: CertiRocq's `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`) at one program. -/
theorem leanVeirValue_of_genHB {s : FrontSrc} (r : FrontOK s) {k' fuel n n₀ : Nat}
    (hcfg : s.cfg = cfgK) (h : genHB k' fuel n r = true) (hc : frontCHB s = true)
    (hr : (runKE n₀ s).isSome = true) : LeanVeirValue s n₀ n := by
  obtain ⟨hg, hk⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h12, hev⟩ := Bool.and_eq_true_iff.1 hg
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
  obtain ⟨hf, hc⟩ := Bool.and_eq_true_iff.1 hc
  obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r
  obtain ⟨ds, hds, hcp⟩ := compileK4E_of_run hv hcf he hr
  have hE : LeanMN.Eval p n := by
    refine ⟨_, ?_, rfl⟩
    have h1 := evalMA_sound _ _ _ (cRecC_cvOf k' k' p.E p.B hH.hwf _) fuel s.e _ (runsTo_some hev)
    unfold FrontProg.σ
    rw [hP, hv, hcf, hl, he]
    exact h1
  have hT : ∀ D, collectDepsMachine s.view s.cfg s.e = .ok D →
      CoreEnvM p.E p.B p.P D p.view p.cfg →
      EraseProof.Machine.Iface12.HookT p.view p.cfg p.E p.B D
        (@EraseProof.Machine.Iface15.QC recFlagAny p.view p.cfg D) := fun D hD hG => by
    refine hookT_of_R6B hG ?_
    unfold hookRB at hk
    rw [hD] at hk
    rw [hv, hcf]
    exact hk
  exact ⟨p, ds, hP, hv, hcf, hl, he, hH, hE, hds, hcp, fun l q h3 h4 h5 rt =>
    @leanVeir_atG recFlagAny s p hcfg hP hv hcf he hH
      (machineSrc_of_checks ⟨p, hP, hv, hcf, hl, he, hH⟩ h1)
      (EraseProof.Machine.Iface2.opTypes_of_B h2) hT hf hc n₀ l ds q hcp h3 h4 h5 n hE rt⟩

/-- The checks of the environment and of the types of the operations, without the value and the hook. -/
def envOpB (k' : Nat) {s : FrontSrc} (r : FrontOK s) : Bool :=
  k1EnvB k' r && EraseProof.Machine.Iface2.opTypesR k' r

/-- **The compiler theorem with a value at a front source, with the environment's run in three parts**:
the checks, the hook, the value. Each part can be a theorem of its own in a module of its own.
Counterpart: none. -/
theorem leanVeirValue_ofH3 {s : FrontSrc} {k tk k' fuel n n₀ : Nat} (hcfg : s.cfg = cfgK)
    (h1 : k1EnvRun (fun r => envOpB k' r) k tk s = true)
    (h2 : k1EnvRun (fun r => hookRB r) k tk s = true)
    (h3 : k1EnvRun (fun r => evalRunRK k' k' fuel n r) k tk s = true) (hc : frontCHB s = true)
    (hr : (runKE n₀ s).isSome = true) : LeanVeirValue s n₀ n := by
  unfold k1EnvRun at h1 h2 h3
  split at h1
  · rename_i r hr'
    rw [hr'] at h2 h3
    exact leanVeirValue_of_genHB r hcfg
      (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨h1, h3⟩, h2⟩) hc hr
  · cases h1

end Middle.ComposeK.Iface17
