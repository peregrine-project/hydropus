import Middle.ComposeK.PrimP1.OpTable

/-!
# The front part of the compiler theorem over a table

`FrontValue s n`: a front program of the source `s` with `FrontHyp`, the semantic premises `MachineSrc` (with them the
equations of the operations) and `OpTypes`, that evaluates to `n`. These are the premises of the compiler theorem that a
new operation has to give; the checks on the code after K1 are not among them. `frontValue_of_table`: from the checks on a
literal, for every table.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.EnvLit
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV EraseProof.MachineEnv.DivM
open Pipeline Pipeline.Spec EraseProof.ProgModel.Gen
open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18
open EraseProof.Machine.Iface2 (opTypes_of_B)

namespace Middle.Prim

/-- The premises of the compiler theorem on the source `s`, with the value `n`. -/
def FrontValue (s : FrontSrc) (n : Nat) : Prop :=
  ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = [] ∧ p.e = s.e ∧
    FrontHyp p ∧ MachineSrc p.E p.B p.lps p.σ ∧ OpTypes p.E p.B ∧ LeanMN.Eval p n

/-- **The front part over a table, from the checks on a literal.** Counterpart: none. -/
theorem frontValue_of_table {T : List OpEntry} (hT : TableOK T) {s : FrontSrc} {L : CLit} {fuel n : Nat}
    (h : EnvOkT T s L) (hm : mainB 300 300 L.E L.B h.gen.props.2 s.e = true)
    (hv : evalOn s fuel n L.ζ L.E h.gen.props.2 L.B = true) : FrontValue s n := by
  classical
  obtain ⟨r, hF⟩ := frontOK_of_lit h.gen ⟨h.names, h.pre, hm⟩
  have hg : GenT T r := by
    obtain ⟨hP, hvw, hcf, -⟩ := r.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hP, hvw, hcf]
      exact (hF fun _ E _ B => machineSigmaB s.view s.cfg s.P && natBindsB B && boolBindsB B &&
        boolNPB E B).trans h.sigma
    · exact of_decide_eq_true
        ((hF fun _ _ _ B => decide (Covers B T)).trans (decide_eq_true h.covers))
    · exact of_decide_eq_true
        ((hF fun _ E hE B => decide (Checked E hE B T)).trans (decide_eq_true h.checked))
    · exact (hF fun _ E hE B => decOpB 300 300 E hE B).trans (decOpB_of_parts h.dec)
    · exact (hF fun _ E hE B => foChecksB 300 E hE B).trans h.fo
    · exact (hF fun _ E hE B => EraseProof.Machine.Iface2.opTypesB 300 E hE B).trans h.types
  have hM := hg.src hT
  have ho := hg.types
  have hev : evalRunRK 300 300 fuel n r = true := (hF (evalOn s fuel n)).trans hv
  obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r
  refine ⟨p, hP, hv, hcf, hl, he, hH, hM, opTypes_of_B ho, _, ?_, rfl⟩
  have h1 := evalMA_sound _ _ _ (cRecC_cvOf 300 300 p.E p.B hH.hwf _) fuel s.e _ (runsTo_some hev)
  unfold FrontProg.σ
  rw [hP, hv, hcf, hl, he]
  exact h1

end Middle.Prim
