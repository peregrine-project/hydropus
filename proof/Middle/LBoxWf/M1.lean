import Middle.LBoxWf.Sat
import Middle.LBoxNat.RecS
import Pipeline.Spec.Statements

/-!
# M1, recursor inlining (`recProg`): `WfLB` and the simulation

`recT L` replaces a recursor constant with a closed body in `L` by that body. The body is guarded
and saturated (`LenvWfix`, `SatL` of `WfLB`), so the rewritten term is (`recT_wfix`, `recT_satU`);
`wfLB_recProg` assembles `WfLB` of the output by `wfLB_mapApp`. The simulation `recProg_sim` is
`ss_evalR` (the shrinking relation `SS`, rule `inline`) at an arbitrary value, with the
identity on encodings (`RArg.ss_eq`).

Counterpart: Peregrine's `RecursorInlining` with MetaRocq's verified inlining
(MetaRocq's `transform_inlining`, with MetaRocq's `wellformed` as pre- and postcondition).
-/

open Lean EraseProof AsmNat
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open Middle.LBoxNat Pipeline.Spec

namespace Middle.LBoxWf

/-! ## The environment's `noLimbs` check through a rewrite of the bodies -/

theorem envNoLimbsB_mapApp {g : LBTerm → LBTerm} {L new : GlobalDeclarations}
    (hL : envNoLimbsB L = true) (hg : ∀ b, noLimbs b = true → noLimbs (g b) = true)
    (hN : envNoLimbsB new = true) : envNoLimbsB (PG.mapBodies g L ++ new) = true := by
  unfold envNoLimbsB at *
  rw [List.all_append, hN, Bool.and_true]
  unfold PG.mapBodies
  rw [List.all_map]
  refine List.all_eq_true.mpr fun d hd => ?_
  have := List.all_eq_true.mp hL d hd
  obtain ⟨kn, d⟩ := d
  cases d with
  | inductiveDecl _ => rfl
  | constantDecl cb =>
    obtain ⟨b⟩ := cb
    cases b with
    | none => rfl
    | some b => exact hg b this

/-! ## `recT` keeps guardedness and saturation -/

/-- The inlined recursor bodies are guarded and saturated. -/
def RecOK (L : GlobalDeclarations) : Prop :=
  ∀ k b, PG.recBody L k = some b → G0.wfix b = true ∧ satU b = true

section
variable {L : GlobalDeclarations}

theorem recT_lamsAtLeast : ∀ (r : Nat) (t : LBTerm), G0.lamsAtLeast r t = true →
    G0.lamsAtLeast r (PG.recT L t) = true
  | 0, .lambda _ _, _ => rfl
  | r + 1, .lambda _ b, h => by
    simp only [G0.lamsAtLeast, PG.recT] at h ⊢; exact recT_lamsAtLeast r b h


mutual
theorem recT_wfix (hL : RecOK L) : ∀ t : LBTerm, G0.wfix t = true → G0.wfix (PG.recT L t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h => h
  | .const k, _ => by
    simp only [PG.recT]
    split
    · rename_i b e; exact (hL k b e).1
    · rfl
  | .lambda _ b, h => by
    simp only [G0.wfix, PG.recT] at h ⊢; exact recT_wfix hL b h
  | .letIn _ b c, h => by
    simp only [G0.wfix, PG.recT, Bool.and_eq_true] at h ⊢; exact ⟨recT_wfix hL b h.1, recT_wfix hL c h.2⟩
  | .app f a, h => by
    simp only [G0.wfix, PG.recT, Bool.and_eq_true] at h ⊢; exact ⟨recT_wfix hL f h.1, recT_wfix hL a h.2⟩
  | .construct _ _ as, h => by
    simp only [G0.wfix, PG.recT] at h ⊢; exact recL_wfix hL as h
  | .case _ d bs, h => by
    simp only [G0.wfix, PG.recT, Bool.and_eq_true] at h ⊢; exact ⟨recT_wfix hL d h.1, recB_wfix hL bs h.2⟩
  | .proj _ d, h => by simp only [G0.wfix, PG.recT] at h ⊢; exact recT_wfix hL d h
  | .fix ds _, h => by simp only [G0.wfix, PG.recT] at h ⊢; exact recD_wfix hL ds h
theorem recL_wfix (hL : RecOK L) : ∀ as : List LBTerm, G0.wfixL as = true → G0.wfixL (PG.recL L as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [G0.wfixL, PG.recL, Bool.and_eq_true] at h ⊢; exact ⟨recT_wfix hL a h.1, recL_wfix hL as h.2⟩
theorem recB_wfix (hL : RecOK L) : ∀ bs : List (List BinderName × LBTerm), G0.wfixB bs = true →
    G0.wfixB (PG.recB L bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [G0.wfixB, PG.recB, Bool.and_eq_true] at h ⊢; exact ⟨recT_wfix hL b h.1, recB_wfix hL bs h.2⟩
theorem recD_wfix (hL : RecOK L) : ∀ ds : List (@FixDef LBTerm), G0.wfixD ds = true → G0.wfixD (PG.recD L ds) = true
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, h => by
    simp only [G0.wfixD, PG.recD, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨⟨?_, recT_wfix hL b h.1.2⟩, recD_wfix hL ds h.2⟩
    rcases h.1.1 with h0 | h0
    · exact .inl h0
    · exact .inr (recT_lamsAtLeast r b h0)
end

mutual
theorem recT_satU (hL : RecOK L) : ∀ t : LBTerm, satU t = true → satU (PG.recT L t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h => h
  | .const k, h => by
    simp only [PG.recT]
    split
    · rename_i b e; exact (hL k b e).2
    · exact h
  | .lambda _ b, h => by
    simp only [satU, PG.recT] at h ⊢; exact recT_satU hL b h
  | .letIn _ b c, h => by
    simp only [satU, PG.recT, Bool.and_eq_true] at h ⊢; exact ⟨recT_satU hL b h.1, recT_satU hL c h.2⟩
  | .app f a, h => by
    simp only [satU, PG.recT, Bool.and_eq_true] at h ⊢; exact ⟨recT_satHU hL f h.1, recT_satU hL a h.2⟩
  | .construct _ _ as, h => by
    simp only [satU, PG.recT] at h ⊢; exact recL_satU hL as h
  | .case _ d bs, h => by
    simp only [satU, PG.recT, Bool.and_eq_true] at h ⊢; exact ⟨recT_satU hL d h.1, recB_satU hL bs h.2⟩
  | .proj _ d, h => by simp only [satU, PG.recT] at h ⊢; exact recT_satU hL d h
  | .fix ds _, h => by simp only [satU, PG.recT] at h ⊢; exact recD_satU hL ds h
theorem recT_satHU (hL : RecOK L) : ∀ t : LBTerm, satHU t = true → satHU (PG.recT L t) = true
  | .box, h | .bvar _, h | .fvar _, h | .prim _, h => h
  | .const k, h => by
    simp only [PG.recT]
    split
    · rename_i b e; exact satHU_of_satU _ (hL k b e).2
    · exact h
  | .lambda _ b, h => by
    simp only [satHU, PG.recT] at h ⊢; exact recT_satU hL b h
  | .letIn _ b c, h => by
    simp only [satHU, PG.recT, Bool.and_eq_true] at h ⊢; exact ⟨recT_satU hL b h.1, recT_satU hL c h.2⟩
  | .app f a, h => by
    by_cases hf : ∃ c, f = .const c
    · obtain ⟨c, rfl⟩ := hf
      simp only [PG.recT]
      split
      · rename_i b e
        simp only [satHU, Bool.and_eq_true] at h
        exact satHU_app (satHU_of_satU _ (hL c b e).2) (recT_satU hL a h.2)
      · simp only [satHU, Bool.and_eq_true] at h ⊢; exact ⟨h.1, recT_satU hL a h.2⟩
    · have hf' : ∀ c, f ≠ .const c := fun c e => hf ⟨c, e⟩
      rw [satHU_app_ne hf', Bool.and_eq_true] at h
      simp only [PG.recT]
      exact satHU_app (recT_satHU hL f h.1) (recT_satU hL a h.2)
  | .construct _ _ as, h => by
    simp only [satHU, PG.recT] at h ⊢; exact recL_satU hL as h
  | .case _ d bs, h => by
    simp only [satHU, PG.recT, Bool.and_eq_true] at h ⊢; exact ⟨recT_satU hL d h.1, recB_satU hL bs h.2⟩
  | .proj _ d, h => by simp only [satHU, PG.recT] at h ⊢; exact recT_satU hL d h
  | .fix ds _, h => by simp only [satHU, PG.recT] at h ⊢; exact recD_satU hL ds h
theorem recL_satU (hL : RecOK L) : ∀ as : List LBTerm, satUL as = true → satUL (PG.recL L as) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [satUL, PG.recL, Bool.and_eq_true] at h ⊢; exact ⟨recT_satU hL a h.1, recL_satU hL as h.2⟩
theorem recB_satU (hL : RecOK L) : ∀ bs : List (List BinderName × LBTerm), satUB bs = true →
    satUB (PG.recB L bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [satUB, PG.recB, Bool.and_eq_true] at h ⊢; exact ⟨recT_satU hL b h.1, recB_satU hL bs h.2⟩
theorem recD_satU (hL : RecOK L) : ∀ ds : List (@FixDef LBTerm), satUD ds = true → satUD (PG.recD L ds) = true
  | [], _ => rfl
  | ⟨_, b, r⟩ :: ds, h => by
    simp only [satUD, PG.recD, Bool.and_eq_true] at h ⊢; exact ⟨recT_satU hL b h.1, recD_satU hL ds h.2⟩
end

end

/-! ## M1 -/

theorem recProg_eq (p : GlobalDeclarations × LBTerm) :
    PG.recProg p = (PG.mapBodies (PG.recT p.1) p.1 ++ [], PG.recT p.1 p.2) := by
  simp only [PG.recProg, List.append_nil, PG.mapBodies]
  exact Prod.ext (List.map_congr_left fun d _ => recDecl_eq p.1 d) rfl

/-- **M1 preserves `WfLB`.** -/
theorem wfLB_recProg {p : GlobalDeclarations × LBTerm} (h : WfLB p) : WfLB (PG.recProg p) := by
  obtain ⟨L, t⟩ := p
  have hnl := h.noLimbs
  simp only [noLimbsProg, Bool.and_eq_true] at hnl
  have hE := envNoLimbs_of_B hnl.2
  have hR : RecOK L := by
    intro k b e
    obtain ⟨hl, -⟩ := PG.recBody_spec e
    exact ⟨h.lenvWfix k _ b hl rfl, satU_of_satT b (h.satL k _ b hl rfl)⟩
  have hSS : ∀ b, noLimbs b = true → SS RNatS L L b (PG.recT L b) :=
    fun b hb => recT_ss (R := RNatS) (lenv' := L) hE b hb
  have hnT : ∀ b, noLimbs b = true → noLimbs (PG.recT L b) = true :=
    fun b hb => SS.noLimbs hE (hSS b hb) hb
  rw [recProg_eq]
  have hn : noLimbsProg (PG.mapBodies (PG.recT L) L ++ [], PG.recT L t) = true := by
    simp only [noLimbsProg, Bool.and_eq_true]
    exact ⟨hnT t hnl.1, envNoLimbsB_mapApp hnl.2 hnT rfl⟩
  refine wfLB_mapApp h (fun kn cb b hl hb => ?_) NewOK.nil
    (SS.closedn (hSS t hnl.1) 0 h.closed) (recT_wfix hR t h.wfix)
    (satT_of_satU _ (recT_satU hR t (satU_of_satT t h.sat)) (hnT t hnl.1)) hn
  have hbn := hE kn cb b hl hb
  exact ⟨SS.closedn (hSS b hbn) 0 (h.bodies kn cb b hl hb), recT_wfix hR b (h.lenvWfix kn cb b hl hb),
    satT_of_satU _ (recT_satU hR b (satU_of_satT b (h.satL kn cb b hl hb))) (hnT b hbn)⟩

/-- **M1, the simulation**: a well-formed program's strict evaluation is simulated by
`recProg`'s output, to a value related by `SS`, equal on encodings. -/
theorem recProg_sim {p : GlobalDeclarations × LBTerm} {w : LBTerm} (h : WfLB p)
    (hv : LBEvalS RNatS defaultFlags p.1 p.2 w) :
    ∃ w', LBEvalS RNatS defaultFlags (PG.recProg p).1 (PG.recProg p).2 w' ∧
      ∀ n, w = enc n → w' = enc n := by
  have hnl := h.noLimbs
  simp only [noLimbsProg, Bool.and_eq_true] at hnl
  have hE := envNoLimbs_of_B hnl.2
  obtain ⟨v', ev, sv, -⟩ := ss_evalR h.bodies (recProg_envSS hE) hv h.closed
    (recT_ss hE p.2 hnl.1)
  refine ⟨v', ev, fun n hn => ?_⟩
  subst hn
  exact ((rarg_enc (I := fun _ => false) n).ss_eq sv)

/-- **M1** (`M1_statement`, pinned in `proof/Pipeline/Spec/iface.pin`). -/
theorem m1 : M1_statement := by
  refine ⟨fun p q hp hq => ?_, fun p q w hp hq hv => ?_⟩
  · cases hq; exact wfLB_recProg hp
  · cases hq; exact recProg_sim hp hv

end Middle.LBoxWf
