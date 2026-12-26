import LcnfProof.PassBN.WCases

/-!
# The constructors of pass B's output: index and arity bounds

A part of the check `chk` of pass B's bodies (`B_chk_decls_statement`): `initB` admits a
constructor object only with an index below `256` and fewer than `256` fields. Pass B's
constructor objects come from constructors of `lenv` found by `lookupCtor`; `ctorB` (in `fmtB`)
bounds their number by `250` and their arity by `256`. `lookupCtor_bound`: a constructor found by
`lookupCtor` in an environment with `ctorB` has an index below `250` and an arity below `256`.

Counterpart: none in CertiRocq.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB

/-- **A constructor of an environment with `ctorB`**: index below `250`, arity below `256`. -/
theorem lookupCtor_bound {lenv : GlobalDeclarations} (hb : ctorB lenv = true) {ind : InductiveId}
    {c : Nat} {mib : MutualInductiveBody} {oib : OneInductiveBody} {cb : ConstructorBody}
    (h : lookupCtor lenv ind c = some (mib, oib, cb)) : c < 250 ∧ mib.npars + cb.nargs < 256 := by
  unfold lookupCtor lookupInd at h
  split at h
  · rename_i k mib' hf
    simp only [Option.bind_eq_bind] at h
    cases ho : mib'.bodies[ind.idx]? with
    | none => simp [ho] at h
    | some oib' =>
      cases hc : oib'.ctors[c]? with
      | none => simp [ho, hc] at h
      | some cb' =>
        simp [ho, hc] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hmem := List.mem_of_find?_eq_some hf
        have hd := List.all_eq_true.mp hb _ hmem
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hd
        have hoib := hd oib' (List.mem_of_getElem? ho)
        obtain ⟨hlen, hall⟩ := hoib
        have hcl : c < oib'.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
        exact ⟨by omega, hall cb' (List.mem_of_getElem? hc)⟩
  · simp at h

end LcnfProof.PassB.N.WfB
