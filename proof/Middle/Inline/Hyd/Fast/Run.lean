import Middle.Inline.Hyd.Fast.Red

/-!
# The run of the kernel route

* `tailRun`: the stages after the front, with each program computed once; `tailRun_eq`: it is `tailK4`, for every choice of the optional λ□ passes.
* `runKE_csimp`: the kernel route with the fast functions of this directory (`chainRun` for the λpure passes).
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace Middle.Inline.Hyd.Fast

/-- The stages after the front, with the optional λ□ passes `o` and with each program computed once. -/
def tailRun (n₀ : Nat) (o : Middle.Red.BoxOpts) (L : Pipeline.Spec.LProg) : Option (Array (Decl .impure)) :=
  match Middle.M4.m4Prog n₀ (Middle.Unrec.unrecProg n₀ L) with
  | none => none
  | some q₀ =>
    let q := Middle.Red.optBox o n₀ q₀
    if LcnfProof.PassB.N.WfB.wfE3B q then
      match LcnfProof.PassB.N.passBOut q.1 q.2 with
      | .ok o => chainRun o.decls
      | .error _ => none
    else none

theorem tailRun_eq (n₀ : Nat) (o : Middle.Red.BoxOpts) (L : Pipeline.Spec.LProg) :
    tailRun n₀ o L = match (Middle.ComposeK.tailK4 n₀ o).compile L with
      | .ok ds => some ds
      | .error _ => none := by
  simp only [tailRun, chainRun_eq, Middle.ComposeK.tailK4, Pipeline.PassI.comp, Pipeline.compileComp, Middle.Red.boxPass, Middle.Red.boxCompile,
    Middle.Unrec.boxCompile, Pipeline.Spec.lboxCompile, LcnfProof.PassB.N.WfB.guardPass, LcnfProof.PassB.N.WfB.guardCompile, Middle.ComposeK.passBPass3S_compile,
    Pipeline.Spec.passBCompile, Middle.ComposeK.chainGuard, Middle.ComposeK.chainGuardCompile, Middle.M4.purePassC3,
    Pipeline.Spec.pureCompile]
  cases Middle.M4.m4Prog n₀ (Middle.Unrec.unrecProg n₀ L) with
  | none => rfl
  | some q₀ =>
    simp only [Except.map]
    generalize Middle.Red.optBox o n₀ q₀ = q
    cases h : LcnfProof.PassB.N.WfB.wfE3B q with
    | false => simp
    | true =>
      rcases h' : LcnfProof.PassB.N.passBOut q.1 q.2 with e | o
      · simp [h']
      · cases hc : Middle.ComposeK.chainChecksB o.decls <;> simp [h', hc]

/-- `runKE` with the fast stages. -/
def runKEF (n₀ : Nat) (s : Middle.FrontProg.Closed.FrontSrc) (o : Middle.Red.BoxOpts) : Option (Array (Decl .impure)) :=
  match EraseProof.Machine.NV.frontMDOf s.view s.cfg s.e with
  | .ok L => tailRun n₀ o (Middle.EtaOps.etaOps L)
  | .error _ => none

@[csimp] theorem runKE_csimp : @Middle.ComposeK.Iface15.runKE = @runKEF := by
  funext n₀ s o; simp only [runKEF, tailRun_eq]; rfl

end Middle.Inline.Hyd.Fast
