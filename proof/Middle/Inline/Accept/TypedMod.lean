import Middle.Inline.Accept.TypedLit
import Middle.Inline.Accept.TypedFix
import Middle.Inline.Accept.ModuleOK

/-!
# Each function of the emitted module passes the check `fnW`

**`table_fnW`**: a function of the last table of a program of the class has `fnW`, if the offsets of its field accesses fit in 32 bits (`gepF`). The class has no bound
on the index of a projection, so this is a check of the text.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Gate PureVeir.Proof.Loop PureVeir.Proof.RcLink
open PureVeir.Proof.RcMain.Live.Reu (Sk skName skFn skArity semDecl sigT_sem progR progR_decl FragR DeclR compCR compBR arR)
open PureVeir.Proof.RcRlink (tableGR Cnt)
open Middle.Inline.Big
open Veir.Data

namespace Middle.Inline.Accept

variable {on lp : Bool} {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId} {Cs Bs : List Name}

/-! ## The names -/

theorem symW_mangle (s : String) : symW (mangle s) = true := by
  have h : '\\' ∉ (mangle s).toList := by unfold mangle; simpa using Middle.RouteRR.RcM.mangleL_plain s.toList
  simp [symW, h]

theorem symW_clo (s : String) : symW (mangle s ++ "._clo") = true := by
  have h : '\\' ∉ (mangle s).toList := by unfold mangle; simpa using Middle.RouteRR.RcM.mangleL_plain s.toList
  simp [symW, h]

theorem symW_cnt : (countNames.all symW) = true := by decide +kernel

/-! ## The functions of the table -/

/-- The last form of a function without a call of itself. -/
theorem fin_lit {fn : MFunc} (h : FnP fn) (hI : InlF fn) (hs : NoSelf fn) (hN : natN on fn.name) (hr : FnRf false (fun s => symW s = true) fn)
    (hg : gepF (finF on lp fn) = true) : fnW (finF on lp fn) = true := by
  have hr' := (fnRf_iff.1 (hr.fin (lp := lp) hN)).2
  rw [finF_id hN] at hg hr' ⊢
  have e : loopFnIf lp fn = fn := by
    cases lp with
    | false => rfl
    | true => exact (noSelf_loop hI.name hs).1
  rw [e] at hg hr' ⊢
  exact (h.inl hI).fnW hg hr'

/-- **A function of the last table has `fnW`.** -/
theorem table_fnW (h : FragR dr ss F Yv Cs Bs) (hn : (dr.map (·.name)).Nodup) (hC : compBR dr ss = true) (hJ : ∀ d ∈ dr, JU (bodyD d))
    (hN : ∀ d ∈ dr, natN on (mangle (nameStr d.name))) :
    ∀ q ∈ Live.Reu.tableR dr ss Cs Bs, gepF (finF on lp q.2) = true → fnW (finF on lp q.2) = true := by
  have hap : AppOK on lp applyRCLit := appLit_ok
  have e0 : Live.Reu.tableR dr ss Cs Bs = tableG cloLitN applyRCLit dr ss Cs Bs := rfl
  rw [e0]
  have hD : ∀ d ∈ dr, (∃ b tys, DeclR dr ss F Yv Cs Bs d b tys) ∧ (progR dr ss).decl? d.name = some d ∧
      ∃ fn ms, compCR dr ss d = some fn ∧ PureVeir.Compiler.compileDecl (progR dr ss) {} d false = .ok (fn, ms) := by
    intro d hd
    obtain ⟨d', hd', h1, he, h2⟩ := h.decl d hd
    obtain rfl := RcBlink.inj_of_nodup_map hn hd' hd he
    obtain ⟨fn, hf⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hC d' hd)
    obtain ⟨ms, hc⟩ := compCR_some hf
    exact ⟨h2, h1, fn, ms, hf, hc⟩
  have mD : ∀ d ∈ dr, (sym (mangle (nameStr d.name)), (compCR dr ss d).getD default) ∈ tableG cloLitN applyRCLit dr ss Cs Bs := fun d hd =>
    List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)
  have mA : (sym "pg_apply_1", applyRCLit) ∈ tableG cloLitN applyRCLit dr ss Cs Bs := List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  have mB : ∀ f ∈ Bs, (sym (mangle (nameStr f)), (primLit f).getD default) ∈ tableG cloLitN applyRCLit dr ss Cs Bs := fun f hf =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩))))
  have mS : ∀ s ∈ ss, (sym (mangle (nameStr (skName s))), skFn s) ∈ tableG cloLitN applyRCLit dr ss Cs Bs := fun s hs =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩))))
  have cases : ∀ {P : ByteArray × MFunc → Prop},
      (∀ d ∈ dr, P (sym (mangle (nameStr d.name)), (compCR dr ss d).getD default)) →
      (∀ g ∈ Cs, P (sym (mangle (nameStr g) ++ "._clo"), cloLitN (mangle (nameStr g)) (arR dr ss g))) →
      P (sym "pg_apply_1", applyRCLit) → (∀ f ∈ Bs, P (sym (mangle (nameStr f)), (primLit f).getD default)) →
      (∀ s ∈ ss, P (sym (mangle (nameStr (skName s))), skFn s)) → ∀ q ∈ tableG cloLitN applyRCLit dr ss Cs Bs, P q := by
    intro P h1 h2 h3 h4 h5 q hq
    simp only [Gate.tableG, List.mem_append, List.mem_cons, List.mem_map] at hq
    rcases hq with ⟨d, hd, rfl⟩ | ⟨g, hg, rfl⟩ | rfl | ⟨f, hf, rfl⟩ | ⟨s, hs, rfl⟩
    · exact h1 d hd
    · exact h2 g hg
    · exact h3
    · exact h4 f hf
    · exact h5 s hs
  have hkey : ∀ q ∈ tableG cloLitN applyRCLit dr ss Cs Bs, q.1 = sym q.2.name := by
    refine cases (fun d hd => ?_) (fun g _ => rfl) rfl (fun f hf => ?_) fun s _ => ?_
    · obtain ⟨-, -, fn, ms, h1, h2⟩ := hD d hd
      rw [h1]; exact congrArg sym (compileDecl_name h2).symm
    · obtain ⟨fn, h1, -, -, h2⟩ := prim_fin (h.prim f hf)
      rw [h1]; exact congrArg sym h2.symm
    · exact congrArg sym (skFn_name s).symm
  have hT : TabS applyRCLit on lp (tableG cloLitN applyRCLit dr ss Cs Bs) := by
    refine ⟨?_, hkey, fun q hq => ?_, ?_, mA, hap.sig.2⟩
    · rw [tableG_fst]
      exact List.pairwise_map.2 (h.nodup.imp fun h1 h2 => h1 (sym_inj h2))
    · have h1 : q.1 ∈ (Live.Reu.namesR dr ss Cs Bs).map sym := by rw [← tableG_fst cloLitN applyRCLit]; exact List.mem_map_of_mem hq
      obtain ⟨s, hs, h2⟩ := List.mem_map.1 h1
      rw [hkey q hq] at h2
      exact sym_inj h2 ▸ h.names s hs
    · refine cases (fun d hd => ?_) (fun g _ => keep_id (natN_clo _)) hap.keep (fun f hf => ?_) fun s _ => keep_id (natN_sk s)
      · obtain ⟨-, -, fn, ms, h1, h2⟩ := hD d hd
        rw [h1]; exact keep_id (by rw [show ((some fn).getD default).name = _ from compileDecl_name h2]; exact hN d hd)
      · obtain ⟨fn, h1, h2, h3, -⟩ := prim_fin (h.prim f hf)
        rw [h1]; exact fin_keep ⟨h2, h3⟩
  have lD : ∀ d ∈ dr, mangle (nameStr d.name) ∉ rcNames ∧
      tS on lp (tableG cloLitN applyRCLit dr ss Cs Bs) (mangle (nameStr d.name)) = some (List.replicate d.params.size .ptr, .ptr) := by
    intro d hd
    obtain ⟨⟨b, tys, h0⟩, -, fn, ms, h1, h2⟩ := hD d hd
    obtain ⟨h3, h4, h5, -⟩ := comp_sig h0.htys h0.obj h0.res h2
    have h6 := mD d hd
    rw [h1] at h6
    have h7 := hT.look h6
    have h8 := (hT.names _ h6).1
    dsimp only [Option.getD_some] at h7 h8
    rw [h3] at h7 h8
    exact ⟨h8, by rw [h7, h4, h5]⟩
  have lS : ∀ s ∈ ss, (skFn s).name ∉ rcNames := fun s hs => (hT.names _ (mS s hs)).1
  have nd : ∀ {x : String}, x ∉ rcNames → x ≠ "pg_dec" := fun h e => h (by rw [e]; decide)
  have hK : SOK (tS on lp (tableG cloLitN applyRCLit dr ss Cs Bs)) (progR dr ss) Bs := by
    refine hT.sok (fun f fd ps rt hs => ?_) fun f hf => ⟨h.prim f hf, mB f hf⟩
    rcases progR_decl hs.1 with ⟨hm, rfl⟩ | ⟨s, hsm, rfl, rfl⟩
    · obtain ⟨⟨b, tys, h0⟩, -, -⟩ := hD fd hm
      obtain ⟨-, -, h1, h2⟩ := hs
      rw [h0.htys] at h1; cases h1
      rw [h0.res] at h2; cases h2
      have hlt : ps.length = fd.params.size := by have := mapM_rtyOf_length _ _ h0.htys; simpa using this
      obtain ⟨h3, h4⟩ := lD fd hm
      exact ⟨nd h3, by rw [h4, objs_mty h0.obj, hlt]; rfl⟩
    · have h1 := sigT_sem (h.sem s hsm).1
      obtain rfl := sigT_unique hs h1
      have h2 := hs.2.2.2.symm.trans h1.2.2.2
      cases h2
      have h3 := hT.look (mS s hsm)
      dsimp only at h3
      rw [skFn_name, (skFn_sig s).1, (skFn_sig s).2] at h3
      have h4 := lS s hsm
      rw [skFn_name] at h4
      exact ⟨nd h4, by rw [h3, reps_mty]; rfl⟩
  have hR : RefOK (fun s => symW s = true) (progR dr ss) Cs Bs :=
    ⟨by decide +kernel, fun _ _ _ _ _ => symW_mangle _, fun _ _ => symW_mangle _, fun _ _ => symW_clo _⟩
  refine cases (fun d hd hg => ?_) (fun g hgm hg => ?_) (fun _ => apply_W) (fun f hf _ => prim_W (h.prim f hf)) fun s hs hg => ?_
  · obtain ⟨⟨b, tys, h0⟩, -, fn, ms, h1, h2⟩ := hD d hd
    have h3 := hJ d hd
    unfold bodyD at h3
    rw [h0.val] at h3
    obtain ⟨h4, h5, h6, M, h7⟩ := compileDecl_text hK (fun _ => rfl) h0.val h0.htys h0.obj h0.res h0.self h0.own h3 h2
    have hW : WtF fn := compileDecl_ty (fun _ => rfl) h0.val h0.htys h0.obj h0.res h0.self h0.own h2
    have hf : FnRf false (fun s => symW s = true) fn := compileDecl_refs hR h0.val h0.self h0.own h2
    dsimp only at hg ⊢
    rw [h1] at hg ⊢
    have hN' : natN on fn.name := by rw [h4]; exact hN d hd
    have hr' := (fnRf_iff.1 (hf.fin (lp := lp) hN')).2
    obtain ⟨n1, n2⟩ := lD d hd
    have hne : fn.name ≠ "pg_dec" := by rw [h4]; exact nd n1
    show fnW (finF on lp fn) = true
    replace hg : gepF (finF on lp fn) = true := hg
    rw [finF_id hN'] at hg hr' ⊢
    refine FnP.fnW ?_ hg hr'
    cases lp with
    | false => exact (FnG.fnP h7 hW).inl (h7.inlF hne)
    | true => exact (FnG.loop_fnP h7 hW (by rw [h4, n2, h5, h6]) hne).inl (h7.loop_inlF hne)
  · have hne : mangle (nameStr g) ++ "._clo" ≠ "pg_dec" := by
      intro e
      have := congrArg (fun s => s.toList.reverse.head?) e
      simp [String.toList_append] at this
    have h2 : mangle (nameStr g) ≠ "pg_dec" := by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (h.clo g hgm).1
      exact nd (lD d hd).1
    have hI : InlF (cloLitN (mangle (nameStr g)) (arR dr ss g)) :=
      (clo_ok (S := fun _ => some (List.replicate (arR dr ss g) .ptr, .ptr)) h2 hne rfl).2
    exact fin_lit (clo_fnP _ _) hI clo_noSelf (natN_clo _) (rf_clo.imp fun s e => by rw [e]; exact symW_mangle _) hg
  · have h1 := lS s hs
    have hI : InlF (skFn s) := (sk_ok (S := sRt) s rfl rfl rfl (nd h1)).2
    have h3 : ∀ x ∈ rcNames, (skFn s).name ≠ x := fun x hx e => h1 (e ▸ hx)
    have h4 : NoSelf (skFn s) := sk_noSelf s (by
      unfold sRt
      rw [ite_eq_right (h3 _ (by decide)), ite_eq_right (h3 _ (by decide)), ite_eq_right (h3 _ (by decide))])
    exact fin_lit (sk_fnP s) hI h4 (natN_sk s) ((rf_sk s).imp fun s hs => List.all_eq_true.1 symW_cnt s hs) hg

end Middle.Inline.Accept
