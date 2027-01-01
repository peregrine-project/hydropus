import Middle.Inline.Accept.Few

/-!
# Each function of the emitted module is one of the table

`emit_linkR` (PureVeir) finds each function of the table in the module. **`emit_table` is the converse**: a function of the module is a declaration without a body,
`pg_inc`, `pg_dec`, `pg_arr_inc`, or a function of the table.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink
open PureVeir.Proof.RcMain.Live.Reu (Sk skName skFn tableR)
open Veir.Data

namespace Middle.Inline.Accept

/-- The name of a reset or reuse function starts with an underscore. -/
theorem skName_ne {s : Sk} {t : String} (ht : t.toList.head? ≠ some '_') : mangle (nameStr (skName s)) ≠ t := by
  intro h
  obtain ⟨u, hu⟩ := Middle.RouteRR.RcR.nameL_skName s
  have h1 := congrArg String.toList h
  unfold mangle nameStr at h1
  rw [String.toList_ofList, String.toList_ofList, hu] at h1
  have h2 : mangleL ('_' :: u) = '_' :: mangleL u := rfl
  rw [h2] at h1
  exact ht (by rw [← h1]; rfl)

theorem aux_head : (auxNamesB.all fun t => decide (t.toList.head? ≠ some '_') && decide (t ≠ "pg_apply_1")) = true := by decide +kernel

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {C : Compiled}

/-- **What a function of the emitted module is.** -/
theorem emit_table (hX : cntOf e root ds K = X) (h : cntGate root X = true) (hC : emitR e root ds K = .ok C) :
    ∀ fn ∈ C.module.funcs, (fn.blocks = List.nil ∧ fn.name ∈ auxNamesB) ∨ fn = incFnLit ∨ fn = decFnI ∨ fn = arrIncFn ∨
      ∃ q ∈ tableGR root X, fn = inlineDec q.2 ∧ sym fn.name = q.1 := by
  have G := cntGate_sound h
  have hmok : ∀ q ∈ (passR (progC (dsOf e (reachD root ds) ds)) root K).2.2, q.2 ≠ 0 := by
    have h1 := G.mok
    rw [← hX] at h1
    simpa [cntOf] using h1
  obtain ⟨C0, mine, h0, hm, hF⟩ := compileProgRCBR_run hmok hC
  have hmine : ∀ g, g ∈ mine ↔ ∃ s ∈ X.sk, g = skFn s := by rw [← hX]; exact hm
  have O : CntOK (passR (progC (dsOf e (reachD root ds) ds)) root K).1 X := hX ▸ cntOf_ok e root ds K
  have W := G.work O
  have hnd := (Live.Reu.rcFragR_sound G.frag).nodup
  have hdecl : ∀ {f : Name} {d : Decl .impure}, f ∈ X.R root → (passR (progC (dsOf e (reachD root ds) ds)) root K).1.decl? f = some d →
      d ∈ X.all ∧ d.name = f := fun hf hd => W.look_mem hf hd
  have hk := compileProg_kinds W.progE (fun r hr => by obtain rfl : r = root := by simpa using hr
                                                       exact W.root_in) (by simp) (fun f d hf hd => (hdecl hf hd).2) h0
  have hap1 : ∀ d ∈ X.dr, mangle (nameStr d.name) ≠ "pg_apply_1" := fun d hd e =>
    (List.nodup_append.1 hnd).2.2 _ (List.mem_map.2 ⟨d, hd, rfl⟩) _ (List.mem_append_right _ List.mem_cons_self) e
  have hap2 : ∀ g ∈ X.Cs root, mangle (nameStr g) ++ "._clo" ≠ "pg_apply_1" := fun g hg e =>
    (List.nodup_append.1 (List.nodup_append.1 hnd).2.1).2.2 _ (List.mem_map.2 ⟨g, hg, rfl⟩) _ List.mem_cons_self e
  have hap3 : ∀ f ∈ X.Bs root, mangle (nameStr f) ≠ "pg_apply_1" := fun f hf e =>
    (List.nodup_cons.1 (List.nodup_append.1 (List.nodup_append.1 hnd).2.1).2.1).1 (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, e⟩))
  have hmn : ∀ g ∈ mine, ∃ s ∈ X.sk, g = skFn s ∧ g.name = mangle (nameStr (skName s)) := fun g hg => by
    obtain ⟨s, hs, rfl⟩ := (hmine g).1 hg
    exact ⟨s, hs, rfl, skFn_name s⟩
  have hrep : ∀ s ∈ X.ss, ∀ fn : MFunc, fn.name = mangle (nameStr (skName s)) → repF mine fn = skFn s := by
    intro s hs fn hn
    have hsk := G.sub s hs
    unfold repF
    rw [ite_eq_right (by rw [hn]; simpa using (skn_ne G hsk).2.2.1)]
    cases h : mine.find? (·.name == fn.name) with
    | none =>
      have := List.find?_eq_none.1 h (skFn s) ((hmine _).2 ⟨s, hsk, rfl⟩)
      simp [skFn_name, hn] at this
    | some g =>
      obtain ⟨s', hs', rfl, h2⟩ := hmn g (List.mem_of_find?_eq_some h)
      have h3 : (skFn s').name = fn.name := by simpa using List.find?_some h
      rw [inj_of_nodup_map G.nodup hs' hsk (by rw [← h2, h3, hn])]
  -- a function of the first module, after the replacement
  have key : ∀ fn ∈ C0.module.funcs, ((repF mine fn).blocks = List.nil ∧ (repF mine fn).name ∈ auxNamesB) ∨ repF mine fn = arrIncFn ∨
      (sym (repF mine fn).name, repF mine fn) ∈ tableR X.dr X.ss (X.Cs root) (X.Bs root) := by
    intro fn hf
    rcases hk fn hf with ⟨f, hfR, hco, -⟩ | ⟨g, f, d, b, hfR, hd, hb, hg, hn, ms1, ms2, hco⟩ | h2 | rfl | ⟨h1, h2⟩
    · cases hd : (progC X.all).decl? f with
      | none =>
        have hb : f ∈ X.Bs root := List.mem_filter.2 ⟨hfR, by rw [hd]; rfl⟩
        obtain ⟨h2, h3⟩ := G.comp_prim O hb hco
        refine .inr (.inr ?_)
        rw [repF_id (by rw [h3]; exact hap3 f hb) fun g hg e => by
          obtain ⟨s, hs, -, h4⟩ := hmn g hg
          exact (skn_ne G hs).2.2.2 f hb (by rw [← h4, e, h3])]
        refine List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨f, hb, ?_⟩))))
        rw [h3, ← h2]
      | some d =>
        obtain ⟨hm, rfl⟩ := W.look_mem hfR ((W.look hfR).trans hd)
        refine .inr (.inr ?_)
        rcases List.mem_append.1 hm with hm | hm
        · obtain ⟨h2, h3⟩ := G.comp_dr O hm hco
          rw [repF_id (by rw [h3]; exact hap1 d hm) fun g hg e => by
            obtain ⟨s, hs, -, h4⟩ := hmn g hg
            exact (skn_ne G hs).1 d hm (by rw [← h4, e, h3])]
          exact List.mem_append_left _ (List.mem_map.2 ⟨d, hm, by rw [h2, h3]; rfl⟩)
        · obtain ⟨s, hs, -, h3⟩ := G.comp_rd O hm hco
          rw [hrep s hs _ h3, skFn_name]
          exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩))))
    · have hg : g ∈ X.Cs root := by
        obtain ⟨h3, h4⟩ := hdecl hfR hd
        show g ∈ csOf (X.R root) X.all
        unfold csOf
        rw [List.mem_eraseDups]
        refine List.mem_flatMap.2 ⟨d, ?_, ?_⟩
        · unfold keep
          exact List.mem_filter.2 ⟨h3, by simpa [h4] using hfR⟩
        · unfold closD
          rw [hb]
          exact List.mem_filterMap.2 ⟨_, hg, rfl⟩
      obtain ⟨h2, h3⟩ := G.comp_clo O hg hco
      refine .inr (.inr ?_)
      rw [repF_id (by rw [h3]; exact hap2 g hg) fun g' hg' e => by
        obtain ⟨s, hs, -, h4⟩ := hmn g' hg'
        exact (skn_ne G hs).2.1 g hg (by rw [← h4, e, h3])]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, by rw [h3, ← h2]⟩))
    · refine .inr (.inr ?_)
      have : repF mine fn = applyRCLit := by unfold repF; rw [ite_eq_left (by simp [h2])]
      rw [this]
      exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
    · refine .inr (.inl (repF_id (by decide) fun g hg e => ?_))
      obtain ⟨s, -, -, h4⟩ := hmn g hg
      exact skName_ne (by decide) (h4.symm.trans e)
    · have h3 : fn.name ∈ auxNamesB := List.mem_cons_of_mem _ h2
      have h4 := List.all_eq_true.1 aux_head _ h3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      left
      rw [repF_id h4.2 fun g hg e => by
        obtain ⟨s, -, -, h5⟩ := hmn g hg
        exact skName_ne h4.1 (h5.symm.trans e)]
      exact ⟨h1, h3⟩
  intro fn hfn
  rw [hF] at hfn
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hfn
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    rcases key g' hg' with ⟨h1, h2⟩ | h1 | h1
    · exact .inl ⟨inlineDec_nil h1, h2⟩
    · rw [h1]; exact .inr (.inr (.inr (.inl (by decide +kernel))))
    · exact .inr (.inr (.inr (.inr ⟨_, h1, rfl, rfl⟩)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact .inr (.inl (by decide +kernel))
    · exact .inr (.inr (.inl rfl))
    · exact .inl ⟨rfl, by decide +kernel⟩
    · exact .inl ⟨rfl, by decide +kernel⟩

end Middle.Inline.Accept
