import Middle.E2E.RealDataNot
import Middle.E2E.RealDataMap
import Middle.E2E.RealDataRev
import Middle.E2E.RealDataSum
import Middle.E2E.RealDataSub

/-!
# The instances of the end theorem without the premise on inaccessible cardinals

The axiom `Cardinal.exists_inaccessibles`, which the proof of the end theorem uses, states its premise `hm hi`. So each instance holds without it. The
functions are stated with those of Lean's library: `not`, `List.map Nat.succ`, `List.reverse` and `List.sum`; for pairs and positive numbers they are
written out. The general form (`code_of_runsD`) keeps the premise.
-/

set_option autoImplicit false

namespace KleeneReal
open PureVeir.Proof.RcMain.Free (LiveB)

variable [LiveB]

/-- The emitted code of `not` computes `not`. -/
theorem not_emits : EmitsD DataNot.nt_P DataNot.nt_out .bool .bool not :=
  let ⟨_, hm, hi⟩ := Cardinal.exists_inaccessibles
  DataNot.not_total hm hi

/-- The emitted code of `mapS` computes the successor on each number of a list. -/
theorem map_emits : EmitsD DataMap.mp_P DataMap.mp_out (.list .nat) (.list .nat) (List.map Nat.succ) :=
  let ⟨_, hm, hi⟩ := Cardinal.exists_inaccessibles
  (funext DataMap.mapS_eq : DataMap.mapS = _) ▸ DataMap.mapS_total hm hi

/-- The emitted code of `revL` computes the reverse of a list. -/
theorem reverse_emits : EmitsD DataRev.rv_P DataRev.rv_out (.list .nat) (.list .nat) List.reverse :=
  let ⟨_, hm, hi⟩ := Cardinal.exists_inaccessibles
  (funext DataRev.revL_eq : DataRev.revL = _) ▸ DataRev.revL_total hm hi

/-- The emitted code of `sumL` computes the sum of a list. -/
theorem sum_emits : EmitsD DataSum.sm_P DataSum.sm_out (.list .nat) .nat List.sum :=
  let ⟨_, hm, hi⟩ := Cardinal.exists_inaccessibles
  (funext DataSum.sumL_eq : DataSum.sumL = _) ▸ DataSum.sumL_total hm hi

/-- The emitted code of `swapN` exchanges the components of a pair. -/
theorem swap_emits : EmitsD DataRev.sw_P DataRev.sw_out (.prod .nat .bool) (.prod .bool .nat) (fun p => (p.2, p.1)) :=
  let ⟨_, hm, hi⟩ := Cardinal.exists_inaccessibles
  DataRev.swapN_total hm hi

/-- The emitted code of `succP` computes the successor on the positive numbers. -/
theorem succ_pos_emits : EmitsD DataSub.sp_P DataSub.sp_out DataSub.Pos DataSub.Pos (fun x => ⟨x.1 + 1, Nat.succ_pos x.1⟩) :=
  let ⟨_, hm, hi⟩ := Cardinal.exists_inaccessibles
  DataSub.succP_total hm hi

end KleeneReal
