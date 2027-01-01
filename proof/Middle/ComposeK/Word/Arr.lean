import Middle.ComposeK.Word.Big
import Middle.ComposeK.Word.EnvAny

/-!
# Programs that call primitives on arrays of machine words, in VeIR

A primitive on arrays (`PureVeir.ArrCall`), such as the block step of SHA-256, is an operation of the program and a stub in the module that hands the
words of its arguments to a kernel. An array of `n` words is one number with `n + 1` limbs, the words and a top limb 1, in the whole pipeline. This
is not a constructor object with `8 n` scalar bytes.

`user_cnt` says nothing about a program that declares such a primitive: its premise `envCheckW` is false for it (`envCheckW_false_of_arr`), because
the check has no checker for the equation of the primitive. `user_arr` has the equation as a premise, and **`user_arrC` computes it**
(`envCheckA`). The new premises:

* `ArrRuns K`: each kernel on arrays meets `KernelSpec` at its signature. This holds of no real kernel yet by a proof: for the machine code of
  `catcrypt_sha256_absorb_block` it is an assumption;
* `EqsAt arrNames`: in the typed environment of the program, the primitive at numerals is equal by definition to its value. It is a property of
  the Lean definition of the primitive, not of the kernel. `eqsAt_of_B` gives it from the check `arrEqB`, which goes through the definitions of
  the primitive one by one (`PrimP1/ShaChain.lean`).

**Programs that meet the computed premises**: five programs have been tried, among them the digest of `abc` and one of two blocks,
which are written with numbers and without the types of machine words. Each computed premise and the source value were evaluated for them;
that is a test and not a theorem. For a program with `UInt64` no such example is known, as for `user_cnt` (see the head of `Big.lean`): the
environment refuses the theorems of the library on words. `CntCost` is not computed for any program. From the λpure program on,
`veirNumArr_of_wrap` has `ArrRuns K` as its only new premise.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E

namespace Middle.Word

open Erasure AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv
open Middle.ComposeK Middle.ComposeK.Iface9 Middle.ComposeK.Iface15
open Middle.Inline.Hyd (hydDs hydDs_num hydDs_wcheck)
open Middle.Mpn.RcCat PureVeir.Proof.Mpn

/-- Each of them is an operation of the front, with the same meaning on numbers. -/
theorem arrNames_ops : ∀ A ∈ PureVeir.arrCalls, ∃ op ∈ natOpsK, op.name = A.name ∧ op.ar = A.args.length ∧ ∀ xs, op.f xs = .nat (A.natF xs) := by
  intro A hA
  rw [← arrKernels_calls, List.mem_map] at hA
  obtain ⟨R, -, rfl⟩ := hA
  exact ⟨R.op, R.mem, R.name, R.ar, R.f⟩

/-- **`user_cnt` is empty for a program with a primitive on arrays**: if the generated environment of the source declares one, the check of the
environment fails. -/
theorem envCheckW_false_of_arr {fs ks : List Nat} {s : FrontSrc} {A : PureVeir.ArrCall} (hA : A ∈ PureVeir.arrCalls)
    (hd : ∀ r : FrontOK s, r.1.B A.name ≠ none) : envCheckW fs ks s = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨r, k, _, h, -⟩ := gen_of_envCheckW h
  simp only [k1EnvL, Bool.and_eq_true] at h
  obtain ⟨op, hop, hn, -⟩ := arrNames_ops A hA
  exact hd r (hn ▸ not_declared_of_W h.1.2 op hop)

/-- **From a Lean program with machine words and arrays of them to VeIR.** `r₀` is the environment that the check returns. The conclusion is that of
`user_cnt`, and that the model of the number runtime calls the kernels on arrays as they are: so its alternative, a failure of the model, is not one
for want of a contract. An argument that is no array of its length gives 0 (`ArrCall.natF`). The stub copies the argument that the kernel updates,
also when its count is 1. `user_arrC` computes the premise `hEq`. -/
theorem user_arr (st : Stage) {s : FrontSrc} {ops : List Name} {fs ks : List Nat} (hcfg : s.cfg = cfgK) (hw : wordB ops s = true)
    {r₀ : EnvPassedL arrNames (renSrc (swapOf ops) s)} (_h : envL arrNames fs ks (renSrc (swapOf ops) s) = .ok r₀)
    (hEq : EqsAt arrNames r₀.1.1.E r₀.1.1.B) (hf : frontEndB (renSrc (swapOf ops) s) = true)
    (hfc : frontChecksCB (renSrc (swapOf ops) s) = true) :
    ∃ (p : FrontProg) (B : Binds p.ζ), TypesUser s p B ∧ FrontHyp p ∧
      ∀ (o : Middle.Inline.Hyd.Opt.Opts) (n₀ l : Nat) (ds : Array (Decl .impure)) (c : Cut) (q : CntProg),
        runKS st n₀ (renSrc (swapOf ops) s) = some ds → cntCheck c (hydDs o ds) = true → emitCnt c (hydDs o ds) = .ok q →
        cntGate c (hydDs o ds) l q = true → CntCost c (hydDs o ds) < 2 ^ 32 →
        ∀ n, LeanMN.Eval p n → IsNumeral p B n ∧ ∀ K, KernelRuns K → Cnt.ArrRuns K →
          VeirNumCnt K l c (hydDs o ds) q n ∧
            PureVeir.Proof.RcMain.Free.CntLink.cntKernels (envK K q.ctx q.mop) PureVeirTest.SimNonVacuity.Tm =
              moduleKernels (envK K q.ctx q.mop) PureVeirTest.SimNonVacuity.Tm := by
  obtain ⟨r, ⟨_, h⟩, _, ho⟩ := r₀
  obtain ⟨p, B, ht, hH, H⟩ := user_pure st hcfg hw r (machineSrc_of_L r h hEq) ho hf hfc
  refine ⟨p, B, ht, hH, fun o n₀ l ds c q hrun hk hq hg hcost n hev => ?_⟩
  obtain ⟨hn, hp, hwc⟩ := H n₀ ds hrun n hev
  exact ⟨hn, fun K hK hA => ⟨veirNumCnt_of_pure hK (hydDs_num hp) (hydDs_wcheck hwc) hk hq hg hcost,
    cntKernels_envK hA (modB_sound (emitCnt_ok hq) hg).noBody⟩⟩

/-! ## With a computed check of the equations (`EnvAny.lean`) -/

/-- **The premise on the environment for a program with primitives on arrays**: `envCheckW` with a check of their equations. -/
def envCheckA (fs ks : List Nat) (s : FrontSrc) : Bool :=
  match envL arrNames fs ks s with
  | .ok r => ks.any fun k => arrEqB k r.1.1.E r.1.2.2.2.2.2.2.hwf r.1.1.B
  | .error _ => false

/-- **From a Lean program with machine words and arrays of them to VeIR**, with a computed premise on the environment. It is `user_cnt` with
`envCheckA` for `envCheckW`; the only new premise that is not computed is `ArrRuns K`: each kernel on arrays meets `KernelSpec`. -/
theorem user_arrC (st : Stage) {s : FrontSrc} {ops : List Name} {fs ks : List Nat} (hcfg : s.cfg = cfgK) (hw : wordB ops s = true)
    (h : envCheckA fs ks (renSrc (swapOf ops) s) = true) (hf : frontEndB (renSrc (swapOf ops) s) = true)
    (hfc : frontChecksCB (renSrc (swapOf ops) s) = true) :
    ∃ (p : FrontProg) (B : Binds p.ζ), TypesUser s p B ∧ FrontHyp p ∧
      ∀ (o : Middle.Inline.Hyd.Opt.Opts) (n₀ l : Nat) (ds : Array (Decl .impure)) (c : Cut) (q : CntProg),
        runKS st n₀ (renSrc (swapOf ops) s) = some ds → cntCheck c (hydDs o ds) = true → emitCnt c (hydDs o ds) = .ok q →
        cntGate c (hydDs o ds) l q = true → CntCost c (hydDs o ds) < 2 ^ 32 →
        ∀ n, LeanMN.Eval p n → IsNumeral p B n ∧ ∀ K, KernelRuns K → Cnt.ArrRuns K →
          VeirNumCnt K l c (hydDs o ds) q n ∧
            PureVeir.Proof.RcMain.Free.CntLink.cntKernels (envK K q.ctx q.mop) PureVeirTest.SimNonVacuity.Tm =
              moduleKernels (envK K q.ctx q.mop) PureVeirTest.SimNonVacuity.Tm := by
  unfold envCheckA at h
  split at h
  · rename_i r₀ hr
    obtain ⟨k', _, h'⟩ := List.any_eq_true.1 h
    obtain ⟨k, hk⟩ := r₀.2.1
    simp only [k1EnvL, Bool.and_eq_true] at hk
    exact user_arr st hcfg hw hr (eqsAt_of_B hk.1.2 h') hf hfc
  · cases h

end Middle.Word
