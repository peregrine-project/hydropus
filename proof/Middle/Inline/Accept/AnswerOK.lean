import Middle.Inline.Accept.RefsFin
import Middle.Inline.Big.Class

/-!
# The model answers each call of a program of the class

`Route.bigText` refuses a program with a reachable call that the model of the conclusion does not answer (`unansweredOn`). **`unanswered_class`: for a program of
the class there is no such call, if it does not reach one of the two kernels `Prim.subShift` and `Prim.subMulAddShift`** (`noKernels`, a check of the λpure
program). The premise is needed: the text of these two builtins calls `prim_sub_shift` and `prim_sub_mul_add_shift`, for which the model has no function
(`kernels_unanswered`), and the front does reach them.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Gate PureVeir.Proof.Loop
open PureVeir.Proof.RcMain.Live.Reu (Sk skName skFn semDecl progR progR_decl FragR DeclR compCR compBR arR)
open PureVeir.Proof.RcRlink (cntOf cntGate_sound Kd srcD)
open Middle.RouteRR.Rc0 (eV)
open Middle.RouteRR.RcR (srcDs cntR)
open Middle.Inline.Big Middle.Inline.Hyd
open Veir.Data

namespace Middle.Inline.Accept

variable {on lp : Bool} {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId} {Cs Bs : List Name}

/-! ## The names that a run can reach -/

/-- A name that is called belongs to a function of the table. -/
theorem calledNames_mem {t : List (ByteArray × MFunc)} {s : String} (h : s ∈ calledNames t) : ∃ q ∈ t, s ∈ q.2.refs := by
  obtain ⟨m, -, h⟩ := List.mem_flatMap.1 h
  obtain ⟨f, h1, h2⟩ := List.mem_flatMap.1 h
  obtain ⟨q, h3, rfl⟩ := List.mem_map.1 (List.mem_filter.1 h1).1
  exact ⟨q, h3, h2⟩

theorem unanswered_nil {t : List (ByteArray × MFunc)} (h : ∀ q ∈ t, FnRf false (Answers t) q.2) : unanswered t = List.nil := by
  unfold unanswered
  have : ((calledNames t).filter fun s => !answersB t s) = List.nil := by
    rw [List.filter_eq_nil_iff]
    intro s hs
    obtain ⟨q, h1, h2⟩ := calledNames_mem hs
    rw [answersB_iff.2 ((fnRf_iff.1 (h q h1)).2 s h2)]
    simp
  rw [this]; rfl

/-! ## The table -/

/-- The names of the first table and the reference counts. -/
def TabN (t : List (ByteArray × MFunc)) (s : String) : Prop := s ∈ countNames ∨ ∃ q ∈ t, q.1 = sym s

theorem TabN.ans {t : List (ByteArray × MFunc)} {s : String} (h : TabN t s) : Answers (tableLT false on lp t) s := by
  rcases h with h | ⟨q, h1, h2⟩
  · exact .inl h
  · refine .inr (.inl ⟨(q.1, finF on lp q.2), ?_, h2⟩)
    rw [tableLT_eq]; exact List.mem_map.2 ⟨q, h1, rfl⟩

/-- **The functions of the table name only functions that the model has.** -/
theorem tableG_ans {cl : String → Nat → MFunc} {ap : MFunc} (hcl : CloOK cl) (hc : ∀ s n, FnRf false (· = s) (cl s n)) (ha : ap.name = "pg_apply_1") (har : FnRf false CntN ap)
    (h : FragR dr ss F Yv Cs Bs) (hn : (dr.map (·.name)).Nodup) (hC : compBR dr ss = true) (hN : ∀ d ∈ dr, natN on (mangle (nameStr d.name)))
    (hk : ∀ f ∈ Bs, f ∉ kernels) : unanswered (tableLT false on lp (tableG cl ap dr ss Cs Bs)) = List.nil := by
  have mD : ∀ d ∈ dr, TabN (tableG cl ap dr ss Cs Bs) (mangle (nameStr d.name)) := fun d hd =>
    .inr ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩), rfl⟩
  have mC : ∀ g ∈ Cs, TabN (tableG cl ap dr ss Cs Bs) (mangle (nameStr g) ++ "._clo") := fun g hg =>
    .inr ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)), rfl⟩
  have mA : TabN (tableG cl ap dr ss Cs Bs) "pg_apply_1" :=
    .inr ⟨_, List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self), rfl⟩
  have mB : ∀ f ∈ Bs, TabN (tableG cl ap dr ss Cs Bs) (mangle (nameStr f)) := fun f hf =>
    .inr ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩)))), rfl⟩
  have mS : ∀ s ∈ ss, TabN (tableG cl ap dr ss Cs Bs) (mangle (nameStr (skName s))) := fun s hs =>
    .inr ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩)))), rfl⟩
  have hR : RefOK (TabN (tableG cl ap dr ss Cs Bs)) (progR dr ss) Cs Bs := by
    refine ⟨⟨.inl (by decide), .inl (by decide), .inl (by decide), mA⟩, fun f fd ps rt hs => ?_, mB, mC⟩
    rcases progR_decl hs.1 with ⟨hm, rfl⟩ | ⟨s, hsm, rfl, rfl⟩
    · exact mD fd hm
    · exact mS s hsm
  have cnt : ∀ {fn : MFunc}, FnRf false CntN fn → FnRf false (TabN (tableG cl ap dr ss Cs Bs)) fn := fun h => h.imp fun _ h => .inl h
  refine unanswered_nil fun q hq => ?_
  rw [tableLT_eq] at hq ⊢
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  rw [← tableLT_eq]
  simp only [Gate.tableG, List.mem_append,List.mem_cons, List.mem_map] at hp
  rcases hp with ⟨d, hd, rfl⟩ | ⟨g, hg, rfl⟩ | rfl | ⟨f, hf, rfl⟩ | ⟨s, hs, rfl⟩
  · obtain ⟨d', hd', -, he, b, tys, h0⟩ := h.decl d hd
    obtain rfl := RcBlink.inj_of_nodup_map hn hd' hd he
    obtain ⟨fn, hf⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hC d' hd)
    obtain ⟨ms, hm⟩ := compCR_some hf
    have h1 : FnRf false (TabN (tableG cl ap dr ss Cs Bs)) fn := compileDecl_refs hR h0.val h0.self h0.own hm
    dsimp only
    rw [hf]
    exact (h1.fin (by rw [compileDecl_name hm]; exact hN d' hd)).imp fun _ h => h.ans
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (h.clo g hg).1
    refine FnRf.imp (FnRf.fin (hc _ _) (by rw [hcl.name]; exact natN_clo _)) fun s e => ?_
    subst e; exact (mD d hd).ans
  · refine (cnt har |>.fin (fun _ g hg => ?_)).imp fun _ h => h.ans
    rw [ha]
    exact of_decide_eq_true (List.all_eq_true.1 (show (natTagPrims.all fun g => decide (mangle (nameStr g) ≠ "pg_apply_1")) = true by decide +kernel) g hg)
  · refine (rf_prim (h.prim f hf) (hk f hf)).imp fun s hs => ?_
    exact hs.elim .inl fun h => .inr (.inr h)
  · exact (FnRf.fin (cnt (rf_sk s)) (natN_sk s)).imp fun _ h => h.ans

/-! ## For a program of the class -/

/-- **The program reaches none of the two kernels that the model does not have.** -/
def noKernels (ds : Array (Decl .impure)) : Bool := kernels.all fun k => !(reachD LcnfProof.PassB.mainName (srcA ds)).contains k

/-- **For a program of the class the model answers each call that a run can reach**, if the program reaches none of the two kernels. -/
theorem unanswered_class {r : Route} {ds : Array (Decl .impure)} (hp : r.kind.projB = true) (h : classB r.natTag ds = true) (hk : noKernels ds = true)
    (C : Compiled) : unansweredOn r ds C = List.nil := by
  obtain ⟨h1, h2, h3, -⟩ := classB_parts h
  have hS : classS LcnfProof.PassB.mainName (srcA ds) = true := by unfold classR at h1; exact (Bool.and_eq_true _ _ ▸ h1).1
  have hC := classR_comp (e := eV) (K := r.kind) hp fresh_eV h1 h2
  obtain ⟨-, p1, p2, p3⟩ := classS_sound (rrd := r.kind.rrd) fresh_eV hS
  have hg := cntGate_sound (infer_accepts p1 hp p2 rfl p3)
  have hnd : ((srcA ds).map (·.name)).Nodup := by
    unfold classS classX at hS
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hS
    exact hS.1.1.1.1.1.1.1.1
  have hB : ∀ f ∈ (cntOf eV LcnfProof.PassB.mainName (srcDs ds) r.kind).Bs LcnfProof.PassB.mainName, f ∉ kernels := by
    intro f hf hm
    rw [srcDs_uq, cntOf_eq] at hf
    have h4 := ((p1.mem_Bs hp rfl).1 hf).2.2
    have h5 := reachD_uq hnd f (List.mem_filter.1 h4).1
    have h6 := List.all_eq_true.1 hk f hm
    rw [List.contains_iff_mem.2 h5] at h6
    cases h6
  show unanswered (tableLT false r.natTag r.loops (tableSD r.direct C LcnfProof.PassB.mainName (cntOf eV LcnfProof.PassB.mainName (srcDs ds) r.kind))) = _
  rw [srcDs_uq, cntOf_eq] at hB ⊢
  rw [cntOf_eq] at hC
  have hF := Live.Reu.rcFragR_sound hg.frag
  have hM := natN_names (dr_names hp p1) (natS_src hS h3)
  have hN : ((cntX List.nil (srcD eV LcnfProof.PassB.mainName (uqP (srcA ds))) LcnfProof.PassB.mainName r.kind).dr.map (·.name)).Nodup := by
    rw [dr_names hp p1]; exact p1.nd
  unfold tableSD
  split
  · exact tableG_ans (cloD_ok fun k => dirPad_le (dirBad C) k) (fun _ _ => rf_cloD) rfl rf_applyDir hF hN hC hM hB
  · exact tableG_ans cloLit_ok (fun _ _ => rf_clo) rfl rf_applyLit hF hN hC hM hB

/-! ## The premise is needed -/

/-- **The two kernels name functions that the model does not have.** So no table makes these calls answered, unless it has a function of that name. -/
theorem kernels_unanswered : (kernels.all fun f => ((primLit f).getD default).refs.any fun s => !rtNB s) = true := by decide +kernel

end Middle.Inline.Accept
