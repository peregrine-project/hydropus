import Hydropus.IO.FrontPrep
import Middle.Inline.Accept.Main

/-!
# The code generator accepts the programs of the tool's fronts

`Main.lean` speaks about `tailK4`. Here the statements are about the functions that the tool calls, for every choice `box` of the optional λ□ passes, and `WfPure` is no
premise: it follows from checks that are computed.

* **The front `.kernel`** (`kernelPure`): `emitClean_kernel`, from `checksB`, the premises that `validate` computes.
* **λ□ programs** (`lboxToPure`, so also `nestedPure` and the second route of `.compiler`): `emitClean_lbox`, from `boxWfB`, the two checks of `WfLB`.
* **The main route of the front `.compiler`** (`lcnfPure`): `emitClean_lcnf`, from `lcnfWfB`. This route does not run the checks of `lcnfWfB` itself, so a program can
  have a text and fail them; the theorem then says nothing.

"Every configuration" means every option of the code generator: `emit` does not read `front`, `guarantee`, `checked` and `allowSorry`.
-/

open Lean Lean.Compiler.LCNF
open EraseProof EraseProof.MachineEnv
open Pipeline Pipeline.Spec E2E.NatW
open Middle.Inline.Hyd Middle.Inline.Big Middle.Inline.Hyd.Prep Middle.Inline.Hyd.LazyArgs
open Middle.Inline.Arr.Copy
open Middle.ComposeK Middle.ComposeK.Iface13
open Middle.FrontProg.Closed Middle.FrontProg.Inst
open Middle.LcnfSim (AllInL)
open Middle.LBoxNat (frontCheckS)
open LcnfProof.PassB.N (natChecks)

namespace Middle.Inline.Accept

/-! ## λ□ programs -/

/-- The two checks of `WfLB`. -/
def boxWfB (L : LProg) : Bool := frontCheckS L && natChecks L.1 L.2

theorem wfLB_of_boxWfB {L : LProg} (h : boxWfB L = true) : WfLB L := by
  rw [boxWfB, Bool.and_eq_true] at h
  exact wfLB_of_checks h.1 h.2

theorem lboxToPure_ok {box : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)} (h : Hydropus.lboxToPure box L = .ok ds) :
    (tailK4 3 box).compile (Middle.EtaOps.etaOps L) = .ok ds := by
  unfold Hydropus.lboxToPure at h
  split at h
  · rename_i ds' hr
    cases h
    unfold RCBDriver.tailChecked at hr
    split at hr
    · rename_i hds
      cases hr
      exact hds
    · cases hr
  · cases h

/-- **`WfPure` of a program made from λ□**, from the two checks. -/
theorem wfPure_lbox {box : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)} (hw : boxWfB (Middle.EtaOps.etaOps L) = true)
    (h : Hydropus.lboxToPure box L = .ok ds) : WfPure ds := (tailK4 3 box).wf (wfLB_of_boxWfB hw) (lboxToPure_ok h)

/-- **The code generator accepts every program made from λ□** within the bounds, at all its options. -/
theorem emitClean_lbox {c : Hydropus.Config} {box : Middle.Red.BoxOpts} {L : LProg} {ds : Array (Decl .impure)} (hw : boxWfB (Middle.EtaOps.etaOps L) = true)
    (h : Hydropus.lboxToPure box L = .ok ds) (hb : boundB ds = true) (ht : ctP ds = true) (hR : Reads (bare c).route (cpDs ds)) :
    ∃ c' ds' o, emitClean c ds = .ok (c', ds', o) := emitClean_front (lboxToPure_ok h) (wfPure_lbox hw h) hb ht hR

/-- **The same for a source with nested types.** -/
theorem emitClean_nested {c : Hydropus.Config} {box : Middle.Red.BoxOpts} {s : FrontSrc} {L : LProg} {ds : Array (Decl .impure)}
    (hL : Middle.NestFront.boxN s = .ok L) (hw : boxWfB (Middle.EtaOps.etaOps L) = true) (h : Hydropus.nestedPure box s = .ok ds)
    (hb : boundB ds = true) (ht : ctP ds = true) (hR : Reads (bare c).route (cpDs ds)) : ∃ c' ds' o, emitClean c ds = .ok (c', ds', o) :=
  emitClean_lbox hw (Hydropus.nestedPure_eq hL ▸ h) hb ht hR

/-! ## The front `.kernel` -/

/-- The program of `kernelPure` is one of `tailK4`. -/
theorem kernelPure_tail {box : Middle.Red.BoxOpts} {st : Middle.Word.Stage} {s : FrontSrc} {ds : Array (Decl .impure)}
    (h : Hydropus.kernelPure box s st = .ok ds) : ∃ L, (tailK4 Hydropus.rounds box).compile L = .ok ds := by
  have h := Hydropus.kernelPure_ok h
  unfold Middle.Word.runKS at h
  split at h
  · split at h
    · rename_i hds
      cases h
      exact ⟨_, hds⟩
    · cases h
  · cases h

/-- The step to a program `s` with other values, as in `Hydropus.IO.front_step`. -/
theorem wfPure_step {b : Middle.Red.BoxOpts} {st : Middle.Word.Stage} {p : FrontProg} (hF : FrontHyp p) (hM : EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ)
    (hOp : OpTypes p.E p.B) (hcfg : p.cfg = cfgK) {F : DefinitionVal → Lean.Expr} {s : FrontSrc} (hS : StepOK p F s.e) (hP : s.P = p.P.map (setVal F))
    (hcf : s.cfg = p.cfg) (hview : ViewAgrees s.view s.P) (hx : s.view.isExtern = p.view.isExtern) (hpre : PreDefsB p.E p.B s.view p.cfg p.P)
    (hK : keptB p.σ (evalEnvOf s.view p.cfg s.P) = true) {ds : Array (Decl .impure)} (h3 : Middle.ComposeK.Iface9.frontEndB s = true)
    (h4 : Middle.ComposeK.Iface15.frontChecksCB s = true) (hp : Hydropus.kernelPure b s st = .ok ds) : WfPure ds := by
  obtain ⟨hcs, hds⟩ := kept_of_B (hP ▸ hK)
  obtain ⟨E', t', hF', hR, hL, -⟩ := frontHyp_step hF hS (hP ▸ hview) hpre (.inr hcs)
  have hsrc' := machineSrc_prep hR hL hx hcs hds hM
  have hcp := Middle.Word.compileKS_of_run (s := s) (p := stepProg p F s.view s.e E' t') rfl hcf.symm rfl (Hydropus.kernelPure_ok hp)
  obtain ⟨L, hL', hds'⟩ := Middle.Word.compileKS_ok hcp
  obtain ⟨hwn, hod⟩ := frontWf_at (s := s) (p := stepProg p F s.view s.e E' t') (hcf.trans hcfg) hP.symm rfl hcf.symm rfl hF' hsrc' (opTypes_envRepl hR hOp) h3 h4 hL'
  exact (tailK4 _ b).wf (st.sound.1 _ _ (Middle.EtaOps.etaOps_wfLB_decl hwn hod) rfl) hds'

/-- **`WfPure` of the program of the front `.kernel`**, from the checks that `validate` computes. No number and no evaluation is a premise. -/
theorem wfPure_kernel {box : Middle.Red.BoxOpts} {st : Middle.Word.Stage} {fuel : Option Nat} {u : UserSource} {ds : Array (Decl .impure)}
    (hcfg : u.user.cfg = cfgK) (h : Hydropus.checksB fuel u = true) (hp : Hydropus.kernelPure box u.src st = .ok ds) : WfPure ds := by
  simp only [Hydropus.checksB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h3⟩, h4⟩ := h
  have h := Middle.Inline.Hyd.sourceEnvB_prep h1
  unfold prepCheckD at h
  split at h
  swap
  · cases h
  rename_i r₀ _
  obtain ⟨r₀, ⟨hS, hpre, hslot⟩, hsrc, ⟨k', hk'⟩, hb, hK⟩ := r₀
  have hOp := EraseProof.Machine.Iface2.opTypes_of_B hk'
  obtain ⟨user, new, main, axs, changed, repl⟩ := u
  obtain ⟨⟨P, ζ, E, B, view, cfg, lps, e, t⟩, hP, hv, hc, hl, he, hF⟩ := r₀
  dsimp only at hP hv hc hl he hS hpre hK hcfg
  subst hP hv hc hl he
  exact wfPure_step (s := prepSrc user new main) hF hsrc hOp hcfg hS (prepSrc_P user new main) rfl
    (by rw [prepSrc_P]; exact viewAgrees_prep hF.hview new) rfl hpre hK h3 h4 hp

/-- **The code generator accepts every program of the front `.kernel`** within the bounds, at all its options and for every choice of the optional λ□ passes. The
premise `h` is what `validate` computes. -/
theorem emitClean_kernel {c : Hydropus.Config} {box : Middle.Red.BoxOpts} {st : Middle.Word.Stage} {fuel : Option Nat} {u : UserSource} {ds : Array (Decl .impure)}
    (hcfg : u.user.cfg = cfgK) (h : Hydropus.checksB fuel u = true) (hp : Hydropus.kernelPure box u.src st = .ok ds) (hb : boundB ds = true)
    (ht : ctP ds = true) (hR : Reads (bare c).route (cpDs ds)) : ∃ c' ds' o, emitClean c ds = .ok (c', ds', o) := by
  obtain ⟨L, hL⟩ := kernelPure_tail hp
  exact emitClean_front hL (wfPure_kernel hcfg h hp) hb ht hR

/-! ## The main route of the front `.compiler` -/

/-- **The checks that this route leaves out** and `tailK4` has: `frontCheckS` and `wfE3B` of the program before pass B, and `chainChecksB` of the one after it. -/
def lcnfWfB {x : AllInL} {box : Middle.Red.BoxOpts} (b : LcnfPure x box) : Bool :=
  frontCheckS b.pq' && LcnfProof.PassB.N.WfB.wfE3B b.pq' && chainChecksB b.out.decls

theorem wfPure_lcnf {x : AllInL} {box : Middle.Red.BoxOpts} (b : LcnfPure x box) (h : lcnfWfB b = true) : WfPure b.ds := by
  simp only [lcnfWfB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hq : passBPass3S.compile b.pq' = .ok b.out.decls := by
    rw [passBPass3S_compile, passBCompile, b.passB]
    rfl
  have hp := passBPass3S.wf (LcnfProof.PassB.N.WfB.wfLBE3_of_wfE3B (wfLB_of_checks h1 b.natOK) h2) hq
  have hg : chainGuard.compile b.out.decls = .ok b.out.decls := by
    show chainGuardCompile _ = _
    rw [chainGuardCompile, h3]
    rfl
  exact Middle.M4.purePassC3.wf (chainGuard.wf hp hg) rfl

/-- **The code generator accepts every program of this route** within the bounds that passes `lcnfWfB`. -/
theorem emitClean_lcnf {c : Hydropus.Config} {x : AllInL} {box : Middle.Red.BoxOpts} (b : LcnfPure x box) (h : lcnfWfB b = true) (hb : boundB b.ds = true)
    (ht : ctP b.ds = true) (hR : Reads (bare c).route (cpDs b.ds)) : ∃ c' ds' o, emitClean c b.ds = .ok (c', ds', o) := by
  obtain ⟨h1, h2, h3⟩ := front_facts b.passB (wfPure_lcnf b h)
  exact emitClean_of_front h1 hb ht h2 h3 hR

end Middle.Inline.Accept
