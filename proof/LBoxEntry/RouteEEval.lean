import LBBoundary.FullEval
import LBoxEntry.Route

/-!
# The route from λ□ with MetaRocq's full evaluation

`lbox_veir_correct` takes the evaluation `LBEval defaultFlags` on the terms of `LBTerm`. MetaRocq's
`EWcbvEval.eval` is defined on a larger syntax (`ETerm`, with cofixpoints, lazy terms and the other
primitives) and has rules for it; `EEval` transcribes all of them. On the embedding of an `LBTerm`
the two evaluations agree (`eeval_emb_iff`), so the route theorem holds for `EEval` too
(`lbox_veir_correct_eeval`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof EraseProof.Boundary
open PureVeir.Proof E2E.NatE2E
open Middle.Contract (RuntimeContract)

namespace LBoxEntry

/-- **The route from λ□ to VeIR, with MetaRocq's evaluation.** `lbox_veir_correct` for a value of
`EEval defaultFlags` (the transcription of all rules of MetaRocq's `EWcbvEval.eval`) on the
embedded program: the value is the embedding of an `LBTerm` (`eeval_emb_iff`). -/
theorem lbox_veir_correct_eeval (SIMC : SimCfgStatement) (C : RuntimeContract) (l n : Nat)
    {p : GlobalDeclarations × LBTerm} {ds : Array (Decl .impure)} {q : VProgN} {w : ETerm}
    (h : routeLB l n p = .ok (ds, q))
    (hev : EEval defaultFlags (embEnv p.1) (emb p.2) w)
    (hfo : ∀ v, w = emb v → FoVal v)
    (hA : C.ModelAdequate q l) :
    ∃ v pq', w = emb v ∧ Middle.LBoxNat.m4ProgK keepAll n p = some pq' ∧ VeirLB C l pq' ds q v := by
  obtain ⟨v, rfl, hv⟩ := eeval_emb_iff.mp hev
  obtain ⟨pq', hm, hR⟩ := lbox_veir_correct SIMC C l n h hv (hfo v rfl) hA
  exact ⟨v, pq', rfl, hm, hR⟩

end LBoxEntry
