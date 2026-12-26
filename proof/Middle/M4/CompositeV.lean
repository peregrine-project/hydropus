import Middle.M4.Composite

/-!
# The λ□ passes on binary `Nat` checked by evaluation

The open step of the λ□ passes is that they preserve the strict evaluation on the program. Here it follows
from a check on the program: the fuel evaluator `evalS RNatS k` returns the same value, at the
same fuel `k`, on the input and on the output of the λ□ passes (`hL`), and a value on the input
(`hS`). Since every strict value of the front's program is the encoding of the source value
(`erase_correct_machine`, under `NatHyp`), the output of the λ□ passes evaluates to that encoding
(`lboxHyp_of_evalS`).

The check runs the program in the λ□ interpreter, so it is a translation validation of the λ□
passes on one program, not a proof of the passes.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat AsmNat.Machine
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E.NatW E2E.NatE2E

namespace Middle.M4

open LcnfProof.PassB.N (LBEvalS RNatS evalS evalS_sound)

/-- Every strict value of the front's program is the encoding of the source value. -/
theorem front_unique {p : NatProg} (H : NatHyp p) {lenv : GlobalDeclarations} {tb : LBTerm}
    {v : Nat} (hf : frontNCompile p = .ok (lenv, tb)) (hev : SrcNatM List.nil p.k.toExpr v)
    {w : LBTerm} (hw : LBEvalS RNatS defaultFlags lenv tb w) : w = enc v := by
  obtain ⟨inl, hfrag, hrun⟩ := frontNCompile_ok hf
  obtain ⟨lenv', inl', tb', hp, -, huniq, -, -⟩ := erase_correct_machine.{0} H.sc hfrag H.run hev
  rw [hrun] at hp
  cases hp
  exact huniq w (LcnfProof.PassB.N.LBEvalS.toRNat hw)

/-- **The open step of the λ□ passes from the check.** -/
theorem lboxHyp_of_evalS {p : NatProg} (H : NatHyp p) {lenv : GlobalDeclarations} {tb : LBTerm}
    {v : Nat} (hf : frontNCompile p = .ok (lenv, tb)) (hev : SrcNatM List.nil p.k.toExpr v)
    {pq' : GlobalDeclarations × LBTerm} {k : Nat}
    (hL : evalS RNatS k pq'.1 pq'.2 = evalS RNatS k lenv tb)
    (hS : (evalS RNatS k lenv tb).isSome = true) :
    LBEvalS RNatS defaultFlags pq'.1 pq'.2 (enc v) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hS
  have e : w = enc v := front_unique H hf hev (evalS_sound hw)
  subst e
  rw [← hL] at hw
  exact evalS_sound hw

/-- **Lean with binary `Nat` to VeIR through the merged middle end, the λ□ passes checked by
evaluation.** The preservation of evaluation by the λ□ passes is the check that the fuel
evaluator returns a value on the front's program and the same value on the output of the λ□
passes (`hS`, `hL`). -/
theorem lean_veir_m4v_correct (rt : LeanRt) (l n k : Nat) {p : NatProg} (H : NatHyp p)
    {lenv : GlobalDeclarations} {tb : LBTerm} {pq' : GlobalDeclarations × LBTerm}
    {out : LcnfProof.PassB.PassBOut} {q : VProgN} {v : Nat}
    (hf : frontNCompile p = .ok (lenv, tb))
    (hm : m4Prog n (lenv, tb) = some pq')
    (hS : (evalS RNatS k lenv tb).isSome = true)
    (hL : evalS RNatS k pq'.1 pq'.2 = evalS RNatS k lenv tb)
    (hk : LcnfProof.PassB.N.natChecks pq'.1 pq'.2 = true)
    (hout : LcnfProof.PassB.N.passBOut pq'.1 pq'.2 = .ok out)
    (hq : emitCompileN (m4Ds out.decls) = .ok q) (he : emitCheckN l (m4Ds out.decls) = true)
    (hev : SrcNatM List.nil p.k.toExpr v) :
    VeirNum rt l (m4Ds out.decls) q v := by
  have _ := hm
  exact tail_m4 rt l hk hout hq he (lboxHyp_of_evalS H hf hev hL hS)

end Middle.M4
