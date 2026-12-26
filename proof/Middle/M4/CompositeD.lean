import Middle.LBoxNat.CompositeF
import Middle.M4.PassesDiv

/-!
# The merged middle end with divergence: the λpure part

`lean_veir_m5e_correct` (Lean with binary `Nat` to VeIR, with the checks
`smallVals` and `envCheckS` in place of the open step) is about terminating sources. Its
λpure part, the passes `pureM4` from pass B's output `out.decls` to `m4Ds out.decls`, is restated
here with the divergence clause: under the hypotheses of `lean_veir_m5e_correct`,

* a terminating Lean source gives VeIR's result (`lean_veir_m5e_correct`);
* a diverging λpure program `out.decls` (every run of its entry out of fuel) gives a diverging
  `m4Ds out.decls` (`pureM4_divPres`);
* the bound: `out.decls` out of fuel at `fM4 out.decls k` gives `m4Ds out.decls` out of fuel at
  `k` (`pureM4_timeout`).

The front, the λ□ passes and pass B have no divergence clause: a diverging Lean source is not
known to give a diverging `out.decls`, and the emitter has no clause from a diverging λpure
program to VeIR.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat AsmNat.Machine
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E.NatW E2E.NatE2E

namespace Middle.M4

open LcnfProof.Impure

/-- **Lean with binary `Nat` to VeIR, with the divergence clause of the λpure passes.** -/
theorem lean_veir_m5e_div (rt : LeanRt) (l n : Nat) {p : NatProg} (H : NatHyp p)
    {lenv : GlobalDeclarations} {tb : LBTerm} {pq' : GlobalDeclarations × LBTerm}
    {out : LcnfProof.PassB.PassBOut} {q : VProgN}
    (hf : frontNCompile p = .ok (lenv, tb))
    (hm : m4Prog n (lenv, tb) = some pq')
    (hs : LBoxNat.smallVals p.k = true) (he : LBoxNat.envCheckS lenv = true)
    (hk : LcnfProof.PassB.N.natChecks pq'.1 pq'.2 = true)
    (hout : LcnfProof.PassB.N.passBOut pq'.1 pq'.2 = .ok out)
    (hq : emitCompileN (m4Ds out.decls) = .ok q) (he' : emitCheckN l (m4Ds out.decls) = true) :
    (∀ v, SrcNatM List.nil p.k.toExpr v → VeirNum rt l (m4Ds out.decls) q v) ∧
    (PureNL.Diverges out.decls → PureNL.Diverges (m4Ds out.decls)) ∧
    (∀ k, evalDecl (LcnfProof.PassB.N.progOfDecls out.decls) (fM4 out.decls k)
        LcnfProof.PassB.mainName = .timeout →
      evalDecl (LcnfProof.PassB.N.progOfDecls (m4Ds out.decls)) k LcnfProof.PassB.mainName =
        .timeout) :=
  ⟨fun _ hev => LBoxNat.lean_veir_m5e_correct rt l n H hf hm hs he hk hout hq he' hev,
    fun hd => pureM4_divPres (pureM4_check out.decls) (pureM4_compile out.decls) hd,
    fun _ h => pureM4_timeout h⟩

end Middle.M4
