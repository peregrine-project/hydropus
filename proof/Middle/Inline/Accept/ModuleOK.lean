import Middle.Inline.Accept.AnswerOK
import Middle.Inline.Accept.Emitted
import Middle.Inline.Accept.ModShapes
import Middle.Inline.Accept.Front

/-!
# The checks of the built module hold for a program of the class

`moduleB` compares the built module with the emitted text: the linked functions have no body, and the functions have the shapes of the text. **`moduleB_class`: it is
true for every program of the class with `noOwn`**, a check of the λpure program: no reachable declaration has the symbol of a function of the number run-time or of a
kernel. `addOwn` replaces a function with such a symbol by its own, so the premise is needed (`noOwn_needed`), and the front never writes such a name (`noOwn_front`); both
are in `Accept/NoOwn.lean`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Gate PureVeir.Proof.Loop PureVeir.Proof.RcLink PureVeir.Proof.RcBlink PureVeir.Proof.NumAlloc
open PureVeir.Proof.RcMain.Live.Reu (Sk skName skFn progR FragR compCR compBR arR)
open PureVeir.Proof.RcRlink (cntOf cntGate_sound Kd srcD emitR tableGR Cnt)
open PureVeir.Proof.Mpn (kernelNames)
open Middle.RouteRR.Rc0 (eV)
open Middle.RouteRR.RcR (srcDs cntR)
open Middle.RouteRR.RcM (VBuilt buildC buildC_ok build_noBody callTy_tyFor typed_mem callTy_decI FnCallTy)
open Middle.Inline.Big Middle.Inline.Hyd
open Veir.Data

namespace Middle.Inline.Accept

variable {on lp : Bool} {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId} {Cs Bs : List Name}

/-! ## The functions of the table have only plain operations -/

theorem FnRf.plain {N : String → Prop} {fn : MFunc} (h : FnRf true N fn) : plainFn fn = true := (fnRf_iff.1 h).1 rfl

/-- **A function of the last table has only plain operations**, except `pg_apply_1`. -/
theorem tableR_plain (h : FragR dr ss F Yv Cs Bs) (hn : (dr.map (·.name)).Nodup) (hC : compBR dr ss = true)
    (hN : ∀ d ∈ dr, natN on (mangle (nameStr d.name))) :
    ∀ q ∈ Live.Reu.tableR dr ss Cs Bs, q.1 = sym "pg_apply_1" ∨ plainFn (finF on lp q.2) = true := by
  intro q hq
  simp only [Live.Reu.tableR, List.mem_append, List.mem_cons, List.mem_map] at hq
  rcases hq with ⟨d, hd, rfl⟩ | ⟨g, hg, rfl⟩ | rfl | ⟨f, hf, rfl⟩ | ⟨s, hs, rfl⟩
  · right
    obtain ⟨d', hd', -, he, b, tys, h0⟩ := h.decl d hd
    obtain rfl := RcBlink.inj_of_nodup_map hn hd' hd he
    obtain ⟨fn, hf⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hC d' hd)
    obtain ⟨ms, hm⟩ := compCR_some hf
    have hR : RefOK (fun _ => True) (progR dr ss) Cs Bs :=
      ⟨⟨trivial, trivial, trivial, trivial⟩, fun _ _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
    have h1 : FnRf true (fun _ => True) fn := compileDecl_refs hR h0.val h0.self h0.own hm
    dsimp only
    rw [hf]
    exact (h1.fin (by rw [compileDecl_name hm]; exact hN d' hd)).plain
  · exact .inr (FnRf.fin rf_clo (by rw [cloLit_ok.name]; exact natN_clo _)).plain
  · exact .inl rfl
  · exact .inr (prim_plain (h.prim f hf))
  · exact .inr (FnRf.fin (rf_sk s) (natN_sk s)).plain

/-! ## The names of the number run-time -/

/-- The symbols of the functions that `addOwn` adds and of the kernels. -/
def ownNames : List String := (ownFns ++ Big.ownDecls).map (·.name) ++ kernelNames

/-- **No declaration that the main function reaches has the symbol of a function of the number run-time.** -/
def noOwn (ds : Array (Decl .impure)) : Bool := (reached ds).all fun d => !ownNames.contains (mangle (nameStr d.name))

/-- The fixed names of the module are none of them. -/
theorem own_fixed : (ownNames.all fun s => decide (s.toList.head? ≠ some '_') && !("._clo".toList.isSuffixOf s.toList) &&
    !(incFnLit.name :: decFnI.name :: arrIncFn.name :: "pg_apply_1" :: natPrimsC.map fun f => mangle (nameStr f)).contains s) = true := by decide +kernel

theorem own_head {s : String} (h : s ∈ ownNames) : s.toList.head? ≠ some '_' ∧ (∀ t, s ≠ t ++ "._clo") ∧
    s ∉ incFnLit.name :: decFnI.name :: arrIncFn.name :: "pg_apply_1" :: natPrimsC.map fun f => mangle (nameStr f) := by
  have h1 := List.all_eq_true.1 own_fixed s h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
  refine ⟨h1.1.1, fun t e => ?_, fun hm => ?_⟩
  · have h2 : "._clo".toList.isSuffixOf (t ++ "._clo").toList = true := by
      rw [String.toList_append, List.isSuffixOf_iff_suffix]; exact List.suffix_append _ _
    rw [e, h2] at h1
    simp at h1
  · rw [List.contains_iff_mem.2 hm] at h1
    simp at h1

/-- **No function of the table has the name of a function of the number run-time.** -/
theorem table_noOwn (hp : ∀ f ∈ Bs, f ∈ natPrimsC) (hd : ∀ d ∈ dr, mangle (nameStr d.name) ∉ ownNames) :
    ∀ q ∈ Live.Reu.tableR dr ss Cs Bs, ∀ s ∈ ownNames, q.1 ≠ sym s := by
  intro q hq s hs e
  obtain ⟨h1, h2, h3⟩ := own_head hs
  simp only [Live.Reu.tableR, List.mem_append, List.mem_cons, List.mem_map] at hq
  rcases hq with ⟨d, hdm, rfl⟩ | ⟨g, hg, rfl⟩ | rfl | ⟨f, hf, rfl⟩ | ⟨k, hk, rfl⟩
  · exact hd d hdm (by rw [sym_inj e]; exact hs)
  · exact h2 _ (sym_inj e).symm
  · obtain rfl : "pg_apply_1" = s := sym_inj e
    exact h3 (by simp)
  · obtain rfl : mangle (nameStr f) = s := sym_inj e
    exact h3 <| List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨f, hp f hf, rfl⟩))))
  · exact skName_ne h1 (sym_inj e)

/-! ## The own functions -/

/-- The calls of the own functions, as a check. -/
def tyAB (ty : ByteArray → Option MTy) (fn : MFunc) : Bool := fn.blocks.all fun b => b.ops.toList.all fun op =>
  match op with
  | .call _ rty f _ => decide (ty (sym f) = some rty)
  | .callInd _ rty _ _ => decide (rty = .ptr)
  | _ => true

theorem tyAB_sound {ty : ByteArray → Option MTy} {fn : MFunc} (h : tyAB ty fn = true) : FnTyA ty fn := fun b hb op hop => by
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h b hb) op hop
  cases op <;> first | trivial | (simp only [decide_eq_true_eq] at h1; exact h1)

theorem own_typed : (ownFns.all fun fn => !fn.blocks.isEmpty && tyAB ownTy fn) = true := by decide +kernel

/-- The linked functions among the own ones have no body. -/
theorem own_linked : ((ownFns ++ Big.ownDecls).all fun fn => fn.blocks.isEmpty ||
    !("pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: (kernelNames ++ PureVeir.Proof.Mpn.Cnt.arrKernels)).contains fn.name) = true := by decide +kernel

theorem linked_names : (("pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: (kernelNames ++ PureVeir.Proof.Mpn.Cnt.arrKernels)).all fun s =>
    ownNames.contains s || (auxNamesB.contains s && !(incFnLit.name :: decFnI.name :: arrIncFn.name :: List.nil).contains s)) = true := by decide +kernel

/-! ## The module of the route -/

theorem aux_natN : (auxNamesB.all fun s => natTagPrims.all fun g => decide (mangle (nameStr g) ≠ s)) = true := by decide +kernel

theorem natN_aux {s : String} (h : s ∈ auxNamesB) : natN on s := fun _ g hg => by
  have := List.all_eq_true.1 (List.all_eq_true.1 aux_natN s h) g hg
  simpa using this

theorem arrInc_name : arrIncFn.name ∈ auxNamesB := by decide +kernel

theorem arrInc_loop : loopFnIf lp arrIncFn = arrIncFn := by cases lp <;> decide +kernel

theorem finF_name (fn : MFunc) : (finF on lp fn).name = fn.name := by
  unfold finF
  rw [show (RcTag.tagFn on (inlineDec (loopFnIf lp fn))).name = (inlineDec (loopFnIf lp fn)).name from Middle.Inline.Tag.tagF_name, inlineDec_name, loopFnIf_name]

theorem loopFnIf_nil {fn : MFunc} (h : fn.blocks = List.nil) : (loopFnIf lp fn).blocks = List.nil := by
  cases lp with
  | false => exact h
  | true =>
    show (loopFn fn).blocks = _
    rcases loopFn_cases fn with e | ⟨b, bs, e, -⟩
    · rw [e]; exact h
    · rw [h] at e; cases e

/-- What a function of the module of the route is, before `addOwn`. -/
theorem route_table {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {C : Compiled} (hX : cntOf e root ds K = X)
    (h : RcRlink.cntGate root X = true) (hC : emitR e root ds K = .ok C) (hck : loopChk lp (tableGR root X) = true) :
    ∀ fn ∈ (Arena.arMod false on (loopMod lp C)).module.funcs, (fn.blocks = List.nil ∧ fn.name ∈ auxNamesB) ∨ fn = incFnLit ∨ fn = decFnI ∨ fn = arrIncFn ∨
      ∃ q ∈ tableGR root X, fn = finF on lp q.2 ∧ sym fn.name = q.1 := by
  intro fn hfn
  rw [Arena.arMod_funcs, loopMod_funcs, List.map_map] at hfn
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hfn
  show _ ∨ _ ∨ _ ∨ _ ∨ _
  have e1 : ((fun fn => RcTag.tagFn on (Arena.alcFn false fn)) ∘ loopFnIf lp) g = RcTag.tagFn on (loopFnIf lp g) := rfl
  rw [e1]
  rcases emit_table hX h hC g hg with ⟨h1, h2⟩ | rfl | rfl | rfl | ⟨q, hq, rfl, h2⟩
  · have h3 : RcTag.tagFn on (loopFnIf lp g) = loopFnIf lp g := tagFn_id (by rw [loopFnIf_name]; exact natN_aux h2)
    rw [h3]
    exact .inl ⟨loopFnIf_nil h1, by rw [loopFnIf_name]; exact h2⟩
  · rw [Loop.loopFnIf_inc, RcTag.tagFn_inc]; exact .inr (.inl rfl)
  · rw [Loop.loopFnIf_dec, RcTag.tagFn_dec]; exact .inr (.inr (.inl rfl))
  · rw [arrInc_loop, tagFn_id (natN_aux arrInc_name)]; exact .inr (.inr (.inr (.inl rfl)))
  · rw [(loopChk_sound hck).2 q hq]
    refine .inr (.inr (.inr (.inr ⟨q, hq, rfl, ?_⟩)))
    rw [← h2]
    exact congrArg sym (finF_name q.2)

/-- **No emitted function with a body has the name of a function of the number run-time**, for a program of the class with `noOwn`. -/
theorem route_noOwn {r : Route} {ds : Array (Decl .impure)} {C : Compiled} (hp : r.kind.projB = true) (h : classB r.natTag ds = true)
    (ho : noOwn ds = true) (hC : emitR eV LcnfProof.PassB.mainName (srcDs ds) r.kind = .ok C) :
    ∀ fn ∈ (Arena.arMod false r.natTag (loopMod r.loops C)).module.funcs, fn.blocks ≠ List.nil → fn.name ∉ ownNames := by
  obtain ⟨h1, h2, h3, -⟩ := classB_parts h
  have hS : classS LcnfProof.PassB.mainName (srcA ds) = true := by unfold classR at h1; exact (Bool.and_eq_true _ _ ▸ h1).1
  obtain ⟨-, p1, p2, p3⟩ := classS_sound (rrd := r.kind.rrd) fresh_eV hS
  have hgate := infer_accepts p1 hp p2 rfl p3
  have hg := cntGate_sound hgate
  have hnd : ((srcA ds).map (·.name)).Nodup := by
    unfold classS classX at hS
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hS
    exact hS.1.1.1.1.1.1.1.1
  obtain ⟨t1, -⟩ := Gate.classR_text (e := eV) (K := r.kind) (on := r.natTag) (lp := r.loops) hp fresh_eV h1 h2 h3 false C
  have hdr := dr_names hp p1
  rw [srcDs_uq] at hC
  have hX : cntOf eV LcnfProof.PassB.mainName (uqP (srcA ds)) r.kind = _ := cntOf_eq _ _ _ _
  rw [hX] at t1
  have hO : ∀ d ∈ (cntX List.nil (srcD eV LcnfProof.PassB.mainName (uqP (srcA ds))) LcnfProof.PassB.mainName r.kind).dr,
      mangle (nameStr d.name) ∉ ownNames := by
    intro d hdm hm
    have h5 : d.name ∈ (srcD eV LcnfProof.PassB.mainName (uqP (srcA ds))).map (·.name) := by rw [← hdr]; exact List.mem_map_of_mem hdm
    obtain ⟨d', hd', h6⟩ := List.mem_map.1 h5
    obtain ⟨d2, h7, rfl⟩ := List.mem_map.1 hd'
    have h8 := reachD_uq hnd _ (List.contains_iff_mem.1 (List.mem_filter.1 h7).2)
    have h10 : d2.name ∈ (srcA ds).map (·.name) := by rw [← uqP_names]; exact List.mem_map_of_mem (List.mem_filter.1 h7).1
    obtain ⟨d3, h11, h12⟩ := List.mem_map.1 h10
    have h9 := List.all_eq_true.1 ho d3 (List.mem_filter.2 ⟨h11, List.contains_iff_mem.2 (h12 ▸ h8)⟩)
    have e2 : d3.name = d.name := h12.trans ((subD_name (e := eV) d2).symm.trans h6)
    rw [e2, List.contains_iff_mem.2 hm] at h9
    cases h9
  have hfun := route_table (on := r.natTag) (lp := r.loops) hX hgate hC t1
  have htab := table_noOwn (ss := (cntX List.nil (srcD eV LcnfProof.PassB.mainName (uqP (srcA ds))) LcnfProof.PassB.mainName r.kind).ss)
    (Cs := (cntX List.nil (srcD eV LcnfProof.PassB.mainName (uqP (srcA ds))) LcnfProof.PassB.mainName r.kind).Cs LcnfProof.PassB.mainName)
    (fun f hf => (Live.Reu.rcFragR_sound hg.frag).prim f hf) hO
  have hfix : ∀ s ∈ ownNames, s ≠ incFnLit.name ∧ s ≠ decFnI.name ∧ s ≠ arrIncFn.name := fun s hs => by
    have := (own_head hs).2.2
    simp only [List.mem_cons, not_or] at this
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  intro fn hfn hne hm
  rcases hfun fn hfn with ⟨h4, -⟩ | rfl | rfl | rfl | ⟨p, hp', -, h4⟩
  · exact hne h4
  · exact (hfix _ hm).1 rfl
  · exact (hfix _ hm).2.1 rfl
  · exact (hfix _ hm).2.2 rfl
  · exact htab p hp' _ hm h4.symm

/-- **The names of the own functions are free** (`Checks.ownFreeB`, a check of `emit`), for a program of the class with `noOwn`. -/
theorem ownFree_class {r : Route} {ds : Array (Decl .impure)} {C : Compiled} (hd : r.direct = false) (hp : r.kind.projB = true)
    (h : classB r.natTag ds = true) (ho : noOwn ds = true) (hC : emitR eV LcnfProof.PassB.mainName (srcDs ds) r.kind = .ok C) :
    Checks.ownFreeB (Arena.arMod false r.natTag (loopMod r.loops (dirMod r.direct applyRCLit inlineDec C))) = true := by
  rw [hd]
  refine List.all_eq_true.2 fun fn hfn => ?_
  by_cases hne : fn.blocks = List.nil
  · simp [hne]
  · rw [Bool.or_eq_true]
    refine .inr ?_
    rw [Bool.not_eq_true', List.any_eq_false]
    intro g hg he
    exact route_noOwn hp h ho hC fn hfn hne (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, by simpa using he⟩))

/-- **The checks of the built module are true for a program of the class** that reaches no name of the number run-time. -/
theorem moduleB_class {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} (hd : r.direct = false) (hp : r.kind.projB = true)
    (h : classB r.natTag ds = true) (ho : noOwn ds = true) (hC : emitR eV LcnfProof.PassB.mainName (srcDs ds) r.kind = .ok C)
    (hq : buildC (bigC r.direct r.natTag r.loops C) = some q) : moduleB r ds C q = true := by
  obtain ⟨h1, h2, h3, -⟩ := classB_parts h
  have hS : classS LcnfProof.PassB.mainName (srcA ds) = true := by unfold classR at h1; exact (Bool.and_eq_true _ _ ▸ h1).1
  have hK := classR_comp (e := eV) (K := r.kind) hp fresh_eV h1 h2
  obtain ⟨-, p1, p2, p3⟩ := classS_sound (rrd := r.kind.rrd) fresh_eV hS
  have hgate := infer_accepts p1 hp p2 rfl p3
  have hg := cntGate_sound hgate
  have hnd : ((srcA ds).map (·.name)).Nodup := by
    unfold classS classX at hS
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hS
    exact hS.1.1.1.1.1.1.1.1
  obtain ⟨t1, t2⟩ := Gate.classR_text (e := eV) (K := r.kind) (on := r.natTag) (lp := r.loops) hp fresh_eV h1 h2 h3 false C
  have hM := natN_names (dr_names hp p1) (natS_src hS h3)
  have hdr := dr_names hp p1
  rw [srcDs_uq] at hC
  have hX : cntOf eV LcnfProof.PassB.mainName (uqP (srcA ds)) r.kind = _ := cntOf_eq _ _ _ _
  have hT : tableOn r ds C = tableSD false C LcnfProof.PassB.mainName (cntOf eV LcnfProof.PassB.mainName (uqP (srcA ds)) r.kind) := by
    show tableSD r.direct C _ (cntOf eV _ (srcDs ds) r.kind) = _
    rw [hd, srcDs_uq]
  unfold moduleB
  rw [hT]
  rw [hd] at hq ⊢
  rw [hX] at hK t1 t2 ⊢
  revert hK t1 t2
  generalize hXX : cntX List.nil (srcD eV LcnfProof.PassB.mainName (uqP (srcA ds))) LcnfProof.PassB.mainName r.kind = X at *
  intro hK t1 t2
  have e0 : tableSD false C LcnfProof.PassB.mainName X = tableGR LcnfProof.PassB.mainName X := rfl
  rw [e0] at t1 t2 ⊢
  have hF := Live.Reu.rcFragR_sound hg.frag
  have hN : (X.dr.map (·.name)).Nodup := by rw [hdr]; exact p1.nd
  have hO : ∀ d ∈ X.dr, mangle (nameStr d.name) ∉ ownNames := by
    intro d hdm hm
    have h4 := hg.reached d (List.mem_append_left _ hdm)
    have h5 : d.name ∈ (srcD eV LcnfProof.PassB.mainName (uqP (srcA ds))).map (·.name) := by rw [← hdr]; exact List.mem_map_of_mem hdm
    obtain ⟨d', hd', h6⟩ := List.mem_map.1 h5
    obtain ⟨d2, h7, rfl⟩ := List.mem_map.1 hd'
    have h8 := reachD_uq hnd _ (List.contains_iff_mem.1 (List.mem_filter.1 h7).2)
    have h10 : d2.name ∈ (srcA ds).map (·.name) := by rw [← uqP_names]; exact List.mem_map_of_mem (List.mem_filter.1 h7).1
    obtain ⟨d3, h11, h12⟩ := List.mem_map.1 h10
    have h9 := List.all_eq_true.1 ho d3 (List.mem_filter.2 ⟨h11, List.contains_iff_mem.2 (h12 ▸ h8)⟩)
    have e2 : d3.name = d.name := h12.trans ((subD_name (e := eV) d2).symm.trans h6)
    rw [e2, List.contains_iff_mem.2 hm] at h9
    cases h9
  have hfun := route_table (on := r.natTag) (lp := r.loops) hX hgate hC t1
  have htab := table_noOwn (ss := X.ss) (Cs := X.Cs LcnfProof.PassB.mainName) (fun f hf => hF.prim f hf) hO
  obtain ⟨e3, hb⟩ := buildC_ok hq
  have hfix : ∀ s ∈ ownNames, s ≠ incFnLit.name ∧ s ≠ decFnI.name ∧ s ≠ arrIncFn.name := fun s hs => by
    have := (own_head hs).2.2
    simp only [List.mem_cons, not_or] at this
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  -- a function with a body does not have the name of an own function
  have hno : ∀ fn ∈ (Arena.arMod false r.natTag (loopMod r.loops C)).module.funcs, fn.blocks ≠ List.nil → fn.name ∉ ownNames := by
    intro fn hfn hne hm
    rcases hfun fn hfn with ⟨h4, -⟩ | rfl | rfl | rfl | ⟨p, hp', -, h4⟩
    · exact hne h4
    · exact (hfix _ hm).1 rfl
    · exact (hfix _ hm).2.1 rfl
    · exact (hfix _ hm).2.2 rfl
    · exact htab p hp' _ hm h4.symm
  have hfs : q.C.module.funcs = ((Arena.arMod false r.natTag (loopMod r.loops C)).module.funcs.filter
      fun f => !((ownFns ++ Big.ownDecls).any fun g => g.name == f.name)) ++ (ownFns ++ Big.ownDecls) := by rw [e3]; rfl
  have hkeep : ∀ fn ∈ (Arena.arMod false r.natTag (loopMod r.loops C)).module.funcs, fn.blocks ≠ List.nil → fn ∈ q.C.module.funcs := by
    intro fn hfn hne
    rw [hfs]
    refine List.mem_append_left _ (List.mem_filter.2 ⟨hfn, ?_⟩)
    rw [Bool.not_eq_true', List.any_eq_false]
    intro g hg he
    exact hno fn hfn hne (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, by simpa using he⟩))
  have haux : ∀ p ∈ tableGR LcnfProof.PassB.mainName X, ∀ s ∈ auxNamesB, p.1 ≠ sym s := by
    intro p hp' s hs e
    have h4 : p.1 ∈ (tableGR LcnfProof.PassB.mainName X).map (·.1) := List.mem_map_of_mem hp'
    unfold tableGR at h4
    rw [Live.Reu.tableR_fst] at h4
    obtain ⟨t, h5, h6⟩ := List.mem_map.1 h4
    exact hg.aux t h5 (by rw [sym_inj (h6.trans e)]; exact hs)
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- the linked functions
    refine List.all_eq_true.2 fun n hn => ?_
    rw [Option.isNone_iff_eq_none]
    refine build_noBody hb fun fn hfn hname => ?_
    rw [hfs] at hfn
    by_contra hne
    rcases List.mem_append.1 hfn with hfn | hfn
    · have h4 := (List.mem_filter.1 hfn).1
      have h5 := hno fn h4 hne
      have h6 := List.all_eq_true.1 linked_names n hn
      rw [Bool.or_eq_true] at h6
      rcases h6 with h6 | h6
      · exact h5 (hname ▸ List.contains_iff_mem.1 h6)
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h6
        have h7 : n ∉ incFnLit.name :: decFnI.name :: arrIncFn.name :: List.nil := fun hm => by
          have := h6.2; rw [List.contains_iff_mem.2 hm] at this; cases this
        rcases hfun fn h4 with ⟨h8, -⟩ | rfl | rfl | rfl | ⟨p, hp', -, h8⟩
        · exact hne h8
        · exact h7 (by rw [← hname]; simp)
        · exact h7 (by rw [← hname]; simp)
        · exact h7 (by rw [← hname]; simp)
        · exact haux p hp' n h6.1 (by rw [← h8, hname])
    · have h4 := List.all_eq_true.1 own_linked fn hfn
      rw [Bool.or_eq_true] at h4
      rcases h4 with h4 | h4
      · exact hne (by simpa using h4)
      · rw [hname, List.contains_iff_mem.2 hn] at h4; cases h4
  · -- the functions of the number run-time
    refine List.all_eq_true.2 fun fn hfn => ?_
    have h4 := List.all_eq_true.1 own_typed fn hfn
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4
    exact build_shapedA hb rfl (by rw [hfs]; exact List.mem_append_right _ (List.mem_append_left _ hfn)) (by simpa using h4.1) (tyAB_sound h4.2)
  · -- the functions of the text
    refine List.all_eq_true.2 fun fn hfn => ?_
    rw [Bool.or_eq_true]
    by_cases hne : fn.blocks = List.nil
    · exact .inl (by simp [hne])
    refine .inr ?_
    have hin := hkeep fn hfn hne
    have hty : FnCallTy (tyFor (fueled 0 (tableLT false r.natTag r.loops (tableGR LcnfProof.PassB.mainName X))) fn) fn ∧
        (fn.name ∉ rtBodies → plainFn fn = true) := by
      rcases hfun fn hfn with ⟨h4, -⟩ | rfl | rfl | rfl | ⟨p, hp', rfl, h4⟩
      · exact absurd h4 hne
      · exact ⟨callTy_tyFor (inc_typed _), fun h => absurd (by decide) h⟩
      · exact ⟨callTy_decI _, fun h => absurd (by decide) h⟩
      · refine ⟨fun b hb op hop => ?_, fun _ => by decide +kernel⟩
        have h5 : (arrIncFn.blocks.all fun b => b.ops.toList.all fun op => match op with | .call .. => false | .callInd .. => false | _ => true) = true := by
          decide +kernel
        have h6 := List.all_eq_true.1 (List.all_eq_true.1 h5 b hb) op hop
        cases op <;> trivial
      · have h5 : (p.1, finF r.natTag r.loops p.2) ∈ tableLT false r.natTag r.loops (tableGR LcnfProof.PassB.mainName X) := by
          rw [tableLT_eq]; exact List.mem_map.2 ⟨p, hp', rfl⟩
        have h6 : typedRC (fueled 0 (tableLT false r.natTag r.loops (tableGR LcnfProof.PassB.mainName X))) = true := by
          unfold rcOutL at t2
          simp only [Bool.and_eq_true] at t2
          exact t2.1.1.2
        refine ⟨callTy_tyFor (typed_mem h6 (List.mem_map.2 ⟨_, h5, rfl⟩)), fun h7 => ?_⟩
        rcases tableR_plain (on := r.natTag) (lp := r.loops) hF hN hK hM p hp' with h8 | h8
        · rw [h8] at h4
          exact absurd (by rw [sym_inj h4]; decide) h7
        · exact h8
    unfold shapedB
    split
    · rename_i hr
      have h5 := hty.1
      unfold tyFor at h5
      rw [ite_eq_left hr] at h5
      exact build_shapedA hb rfl hin hne (fnTyA_ptr h5)
    · rename_i hr
      have h5 := hty.1
      unfold tyFor at h5
      rw [ite_eq_right hr] at h5
      exact build_shapedB hb rfl hin hne h5 (hty.2 hr)

end Middle.Inline.Accept
