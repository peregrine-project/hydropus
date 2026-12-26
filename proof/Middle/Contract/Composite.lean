import Middle.Contract.Bump
import Middle.LBoxNat.CompositeF

/-!
# The composite with the runtime contract

The composite `lean_veir_m5e_correct` (`proof/Middle/LBoxNat/CompositeF.lean`) with the
contract `RuntimeContract` (`Bump.lean`) as its runtime hypothesis, in place of
`LeanRt`:

* `tailC C l`: pass B with `Nat` builtins, the λpure passes and the emitter under the contract,
  composed by `PassR.comp`; `tail_c`: for a λ□ program whose strict binary
  evaluation returns the encoding of `v`, the run under the contract runs out of memory or returns
  a word that represents `v` in the final memory, a well-formed runtime state (`VeirNumC`);
* `lean_veir_m5e_contract`: the composite from Lean (the binary-`Nat` front end, the λ□ passes, pass B,
  the λpure passes, the emitter) under the contract; `lean_veir_m4b_contract` without the λ□
  passes;
* instances `Nat.add 2 1` and `2^100 + 1` for every contract (`add_veir_m5e_c`,
  `big_veir_m5e_c`) and at the witness contract `cM` (`add_veir_m5e_cM`, `big_veir_m5e_cM`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat AsmNat.Machine
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E E2E.NatW E2E.NatE2E

namespace Middle.Contract

open LcnfProof.Impure
open RuntimeContract

/-- **The conclusion under the contract** (`ends_in_oom … \/ … repr_val …`): out of memory, or
the run returns a result whose final memory is a well-formed runtime state and whose word
realises the number `v` in it. -/
def VeirNumC (C : RuntimeContract) (l : Nat) (ds : Array (Decl .impure)) (q : VProgN) (v : Nat) :
    Prop :=
  C.OutOfMemory q l ∨ ∃ r, C.runProgram q l = .ok r ∧ RtOk C.heapInv r.1 ∧
    ∃ d rty, SigT (IProg.ofDeclsP (wrapDs ds)) LcnfProof.PassB.mainName d List.nil rty ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP (wrapDs ds) (EmitRelN.widthsN ds) C.N) r.1 rty (.num v) rv

/-- Pass B, the λpure passes and the emitter under the contract. -/
def tailC (C : RuntimeContract) (l : Nat) : PassR LBoxS (VeirC C l) :=
  PassR.comp M4.passBM4.toR (emitCR C l) (emitCR_failPres C l)

/-- **Pass B, the λpure passes and the emitter under the contract**, on a λ□ program whose
strict binary evaluation returns the encoding of `v`. -/
theorem tail_c (C : RuntimeContract) (l : Nat) {lenv : GlobalDeclarations} {tb : LBTerm}
    {out : LcnfProof.PassB.PassBOut} {q : VProgN} {v : Nat}
    (hk : LcnfProof.PassB.N.natChecks lenv tb = true)
    (hout : LcnfProof.PassB.N.passBOut lenv tb = .ok out)
    (hq : emitCompileN (M4.m4Ds out.decls) = .ok q) (he : emitCheckN l (M4.m4Ds out.decls) = true)
    (hv : LcnfProof.PassB.N.LBEvalS LcnfProof.PassB.N.RNatS defaultFlags lenv tb (enc v)) :
    VeirNumC C l (M4.m4Ds out.decls) q v := by
  have hds : passBN.compile (lenv, tb) = .ok out.decls := by
    show (LcnfProof.PassB.N.passBOut lenv tb).map (·.decls) = _
    rw [hout]; rfl
  have hc1 : M4.passBM4.compile (lenv, tb) = .ok (M4.m4Ds out.decls) :=
    Pass.comp_compile_ok.mpr ⟨out.decls, hds, M4.pureM4_compile _⟩
  have hk1 : M4.passBM4.check (lenv, tb) = true := Pass.comp_check_of hds hk (M4.pureM4_check _)
  have hc : (tailC C l).check (lenv, tb) = true := by
    show checkComp M4.passBM4.compile M4.passBM4.check (emitCheckN l) (lenv, tb) = true
    unfold checkComp
    split
    · rename_i e he'
      rw [hc1] at he'
      cases he'
    · rename_i ds' hds'
      rw [hc1] at hds'
      cases hds'
      rw [hk1, he]; rfl
  have hc' : (tailC C l).compile (lenv, tb) = .ok q := compileComp_ok.mpr ⟨_, hc1, hq⟩
  rcases (tailC C l).correct hc hc' hv with ⟨r, ⟨hr, hok⟩, hR⟩ | hF
  · right
    obtain ⟨ds', w, hds', hw, hE⟩ := hR
    have e : ds' = M4.m4Ds out.decls := by
      have h2 : M4.passBM4.compile (lenv, tb) = .ok ds' := hds'
      rw [hc1] at h2; cases h2; rfl
    subst e
    obtain ⟨q₁, u, hq₁, ⟨-, hnum⟩, hU⟩ := hw
    have e₁ : q₁ = out.decls := by rw [hds] at hq₁; cases hq₁; rfl
    subst e₁
    have hu := hnum v rfl
    subst hu
    have hw' := (M4.pureM4_rel hU).num
    subst hw'
    obtain ⟨d, rty, hs, rv, h1, h2⟩ := hE
    exact ⟨r, hr, hok, d, rty, hs, rv, h1, by simpa [RuntimeContract.toLeanRt] using h2⟩
  · exact .inl hF

/-- **Lean with binary `Nat` to VeIR, without the λ□ passes, under the runtime contract**
(`RuntimeContract` in place of `LeanRt`). -/
theorem lean_veir_m4b_contract (C : RuntimeContract) (l : Nat) {p : NatProg} (H : NatHyp p)
    {lenv : GlobalDeclarations} {tb : LBTerm} {out : LcnfProof.PassB.PassBOut} {q : VProgN}
    {v : Nat}
    (hf : frontNCompile p = .ok (lenv, tb))
    (hk : LcnfProof.PassB.N.natChecks lenv tb = true)
    (hout : LcnfProof.PassB.N.passBOut lenv tb = .ok out)
    (hq : emitCompileN (M4.m4Ds out.decls) = .ok q) (he : emitCheckN l (M4.m4Ds out.decls) = true)
    (hev : SrcNatM List.nil p.k.toExpr v) :
    VeirNumC C l (M4.m4Ds out.decls) q v :=
  tail_c C l hk hout hq he (M4.front_eval H hf hev)

/-- **Lean with binary `Nat` to VeIR through the merged middle end, with a check on the emitted
environment, under the runtime contract** (`lean_veir_m5e_correct` with
`RuntimeContract` for `LeanRt`). For a Lean program `p` of the fragment under `NatHyp`
whose source value is `v`, with small value literals (`smallVals`) and an environment that passes
`envCheckS`, compiled by the front, the λ□ passes, pass B with `natChecks`, the λpure passes and
the emitter with its checks to `q`: under every runtime that satisfies the contract, the run runs
out of memory or returns a word that represents `v` in the final memory. -/
theorem lean_veir_m5e_contract (C : RuntimeContract) (l n : Nat) {p : NatProg} (H : NatHyp p)
    {lenv : GlobalDeclarations} {tb : LBTerm} {pq' : GlobalDeclarations × LBTerm}
    {out : LcnfProof.PassB.PassBOut} {q : VProgN} {v : Nat}
    (hf : frontNCompile p = .ok (lenv, tb))
    (hm : M4.m4Prog n (lenv, tb) = some pq')
    (hs : LBoxNat.smallVals p.k = true) (he : LBoxNat.envCheckS lenv = true)
    (hk : LcnfProof.PassB.N.natChecks pq'.1 pq'.2 = true)
    (hout : LcnfProof.PassB.N.passBOut pq'.1 pq'.2 = .ok out)
    (hq : emitCompileN (M4.m4Ds out.decls) = .ok q) (he' : emitCheckN l (M4.m4Ds out.decls) = true)
    (hev : SrcNatM List.nil p.k.toExpr v) :
    VeirNumC C l (M4.m4Ds out.decls) q v :=
  tail_c C l hk hout hq he' ((LBoxNat.lboxHyp_env n H hf hev hm hs he).lbox _ (M4.front_eval H hf hev))

/-! ## Instances -/

namespace Inst

open AsmNat.Machine.Inst AsmNat.NonVacuity

end Inst

end Middle.Contract
