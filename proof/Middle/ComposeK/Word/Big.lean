import Middle.ComposeK.Word.User
import Middle.Inline.Hyd.Runtimes

/-!
# Machine words in VeIR, with numbers of any size

A word is its number in λpure (`unbStage`), and a `UInt64` can be `2^63` or more. The run-time system of the command has no model for such a
number, so `compile_correct_words` allows that the model fails there. The emitter `emitCnt` puts a number runtime in the module, which has
numbers of any size and frees them. Here is the theorem for that emitter: for **every** word the result is the value of the program, or the model
fails. The kernels of the run-time system are a parameter `K` with `KernelRuns K`, which allows that they fail.

**No program is known to meet all premises of `user_cnt`.** The check of the environment (`envCheckW`) and the value (`LeanMN.Eval`) speak about
the same declarations. With the theorems of Lean's library as they are, the check refuses `Nat.mod_lt`, which each literal of a word
type uses. With each theorem as an axiom (`axOf` in the tests) the check holds, but no value of the program was found: the source semantics is
call by value and evaluates proofs, and an axiom whose statement is no evident proposition has no value. A rule by which a theorem enters the
typed environment by its statement, and is still a theorem in the program, should close this gap. `cntCheck`,
`cntGate` and the run in VeIR were evaluated for 20 programs, not these two premises.

* `user_pure`: the λpure program of the renamed source computes the number of the user's term, for any emitter.
* **`user_cnt`**: from the user's program with machine words to VeIR with the counted number runtime.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E

namespace Middle.Word

open Erasure AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv
open Middle.ComposeK Middle.ComposeK.Iface9 Middle.ComposeK.Iface15
open Middle.Inline.Hyd (hydDs hydDs_num hydDs_wcheck)
open Middle.Mpn.RcCat PureVeir.Proof.Mpn

/-- **The user's program and its λpure program**, at a checked environment `r₀` of the renamed source. An emitter with a theorem about λpure
programs gives a theorem for programs with machine words from this one. -/
theorem user_pure (st : Stage) {s : FrontSrc} {ops : List Name} (hcfg : s.cfg = cfgK) (hw : wordB ops s = true)
    (r₀ : FrontOK (renSrc (swapOf ops) s)) {k' : Nat} (hM : MachineSrc r₀.1.E r₀.1.B r₀.1.lps r₀.1.σ)
    (ho : EraseProof.Machine.Iface2.opTypesR k' r₀ = true) (hf : frontEndB (renSrc (swapOf ops) s) = true)
    (hfc : frontChecksCB (renSrc (swapOf ops) s) = true) :
    ∃ (q : FrontProg) (B : Binds q.ζ), TypesUser s q B ∧ FrontHyp q ∧
      ∀ (n₀ : Nat) (ds : Array (Decl .impure)), runKS st n₀ (renSrc (swapOf ops) s) = some ds → ∀ n, LeanMN.Eval q n →
        IsNumeral q B n ∧ PureN.Eval ds n ∧ wcheck ds = true := by
  obtain ⟨hρ, hc, hb⟩ := renOK_of_B hw
  obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r₀
  have hsrc : MachineSrc p.E p.B p.lps p.σ := hM
  refine ⟨p, _, typesUser_of_ren hρ hc hP he hH, hH, fun n₀ ds hrun n hev => ⟨?_, ?_⟩⟩
  · obtain ⟨ηN, _, _, hN, -, -⟩ := id hsrc.natBinds
    refine ⟨ηN, by simp only [hρ.nat]; exact hN, fun T hT => ?_⟩
    exact Middle.Inline.Hyd.LazyArgs.defeq_of_eval hH ⟨hsrc, by show Iface2.boolIndB p.P _ = true; rw [hP]; exact hb⟩ hN hev hT
  · obtain ⟨hp, hwf⟩ := leanPureS_at (s := renSrc (swapOf ops) s) st hcfg hP hv hcf he hH hsrc (EraseProof.Machine.Iface2.opTypes_of_B ho) hf hfc
      (compileKS_of_run hv hcf he hrun) hev
    exact ⟨hp, hwf.wcheck⟩

/-- **From a Lean program with machine words to VeIR, for every word.** The environment of the checked program is one of the user's declarations
and its term is the user's (`TypesUser`). If the program has the value `n`, the user's term is equal to `n` by definition, and VeIR's run
of the module with the counted number runtime returns `n`, a number of any size, and leaves only its objects allocated, or the model fails at
every fuel and level (`VeirNumCnt`). The premises on the module (`cntCheck`, `cntGate`) are computed; `CntCost`, the number of the
references that the run makes, is not. **No program is known that passes `envCheckW` and has a value** (see the head of this file). -/
theorem user_cnt (st : Stage) {s : FrontSrc} {ops : List Name} {fs ks : List Nat} (hcfg : s.cfg = cfgK) (hw : wordB ops s = true)
    (h : envCheckW fs ks (renSrc (swapOf ops) s) = true) (hf : frontEndB (renSrc (swapOf ops) s) = true)
    (hfc : frontChecksCB (renSrc (swapOf ops) s) = true) :
    ∃ (p : FrontProg) (B : Binds p.ζ), TypesUser s p B ∧ FrontHyp p ∧
      ∀ (o : Middle.Inline.Hyd.Opt.Opts) (n₀ l : Nat) (ds : Array (Decl .impure)) (c : Cut) (q : CntProg),
        runKS st n₀ (renSrc (swapOf ops) s) = some ds → cntCheck c (hydDs o ds) = true → emitCnt c (hydDs o ds) = .ok q →
        cntGate c (hydDs o ds) l q = true → CntCost c (hydDs o ds) < 2 ^ 32 →
        ∀ n, LeanMN.Eval p n → IsNumeral p B n ∧ ∀ K, KernelRuns K → VeirNumCnt K l c (hydDs o ds) q n := by
  obtain ⟨r₀, _, _, h, ho⟩ := gen_of_envCheckW h
  obtain ⟨p, B, ht, hH, H⟩ := user_pure st hcfg hw r₀ (machineSrc_of_W r₀ h) ho hf hfc
  refine ⟨p, B, ht, hH, fun o n₀ l ds c q hrun hk hq hg hcost n hev => ?_⟩
  obtain ⟨hn, hp, hwc⟩ := H n₀ ds hrun n hev
  exact ⟨hn, fun K hK => veirNumCnt_of_pure hK (hydDs_num hp) (hydDs_wcheck hwc) hk hq hg hcost⟩

end Middle.Word
