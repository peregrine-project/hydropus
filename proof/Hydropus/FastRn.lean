import Hydropus.CorrectTotalRn
import Middle.Inline.Hyd.Fast.Run

/-! `kernelPureR` with the fast stages of the command (`Fast.tailRun`), as `Fast.runKE_csimp` has them for `kernelPure`. -/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF EraseProof

namespace Hydropus

/-- `kernelPureR` with the fast stages. -/
def kernelPureRF (box : Middle.Red.BoxOpts) (s : Middle.FrontProg.Closed.FrontSrc) (st : Middle.Word.Stage := Middle.Word.stageFor s) :
    Except Refusal (Array (Decl .impure)) :=
  match EraseProof.Machine.NV.frontMDOf s.view s.cfg s.e with
  | .error err => .error (frontRefusal s err)
  | .ok L =>
    if rnOkB L then
      let L' := rnOps L
      match Middle.Inline.Hyd.Fast.tailRun rounds box (st.f (Middle.EtaOps.etaOps L')) with
      | some ds => .ok ds
      | none => .error (tailRefusalHint box L' st.f)
    else .error (freshRefusal L)

@[csimp] theorem kernelPureR_csimp : @kernelPureR = @kernelPureRF := by
  funext box s st
  unfold kernelPureR kernelPureRF
  rcases EraseProof.Machine.NV.frontMDOf s.view s.cfg s.e with _ | L
  · rfl
  · simp only [Middle.Inline.Hyd.Fast.tailRun_eq]
    split
    · cases (Middle.ComposeK.tailK4 rounds box).compile (st.f (Middle.EtaOps.etaOps (rnOps L))) <;> rfl
    · rfl

end Hydropus
