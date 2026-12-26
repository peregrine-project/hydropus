import Middle.RouteRR.RcM.Module
import Middle.RouteRR.Rc0.Mod
import Middle.RouteRR.RcB.Bod
import PureVeir.Proof.RcFront.Main

/-!
# Lemmas on the built module for VeIR's interpreter

* `allocDecl`, `allocDecl_mem_prog`: the emitter `compileProg` declares `pg_alloc` without a body.
* `handlers_of_decls`: in the built module, `pg_alloc` and `pg_free` are the linked ones.
* `callTy_tyFor`, `typed_mem`, `callTy_decN`: the types of the calls of the emitted functions.
* `interp_of_levels`: if at every level a run returns a result of `I` or fails, then `I` returns,
  or all levels fail.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink
open PureVeir.Proof.Ren PureVeir.Proof.RcMain.Live.Bor
open E2E (Tm)

namespace Middle.RouteRR.RcM

/-! ## The declarations without a body -/

/-- The declaration of `pg_alloc` in the emitted module. -/
def allocDecl : MFunc := { name := "pg_alloc", params := [.i 64], ret := .ptr, blocks := [] }

theorem allocDecl_mem_prog {P : IProg} {roots : List Name} {C : Compiled}
    (h : compileProg P roots false false = .ok C) : allocDecl ∈ C.module.funcs := by
  unfold compileProg at h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨⟨ms, don, fs, i⟩, _, h⟩ := ex_bind_ok h
  dsimp only at h
  -- the bound of the worklist is not reached: that is an error
  split at h
  · cases h
  obtain ⟨⟨ms2, fs2, ars⟩, _, h⟩ := ex_bind_ok h
  obtain ⟨ap, _, h⟩ := ex_bind_ok h
  obtain ⟨fs3, he1, h⟩ := ex_bind_ok h
  obtain ⟨fs4, he2, h⟩ := ex_bind_ok h
  dsimp only at he1 he2 h
  have h4 : allocDecl ∈ fs4 := (externs_run he2).1 _ ((externs_run he1).1 _ (by simp [allocDecl]))
  split at h <;> cases h <;> simp [h4]

theorem allocDecl_mem_map {fs : List MFunc} (h : allocDecl ∈ fs) (ap : MFunc) :
    allocDecl ∈ fs.map fun f => if f.name == "pg_apply_1" then ap else f :=
  List.mem_map.2 ⟨allocDecl, h, by simp [allocDecl]⟩

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)} {C : Compiled} {projB : Bool}

theorem decls_owned (h : emitRC0 e root ds = .ok C) :
    allocDecl ∈ C.module.funcs ∧ freeExtern ∈ C.module.funcs := by
  unfold emitRC0 compileProgRC at h
  obtain ⟨C0, h0, h⟩ := ex_bind_ok h
  dsimp only at h
  obtain ⟨ar, _, h⟩ := ex_bind_ok h
  obtain ⟨fi, _, h⟩ := ex_bind_ok h
  obtain ⟨fd, _, h⟩ := ex_bind_ok h
  cases h
  exact ⟨List.mem_append_left _ (allocDecl_mem_map (allocDecl_mem_prog h0) _), by simp⟩

theorem decls_borrowed (h : emitRCB0 e root ds projB = .ok C) :
    allocDecl ∈ C.module.funcs ∧ freeExtern ∈ C.module.funcs := by
  unfold emitRCB0 compileProgRCB at h
  obtain ⟨C0, h0, h⟩ := ex_bind_ok h
  dsimp only at h
  obtain ⟨ar, _, h⟩ := ex_bind_ok h
  obtain ⟨fi, _, h⟩ := ex_bind_ok h
  obtain ⟨fd, _, h⟩ := ex_bind_ok h
  cases h
  exact ⟨List.mem_map.2 ⟨allocDecl, List.mem_append_left _ (allocDecl_mem_map (allocDecl_mem_prog h0) _),
    by decide +kernel⟩, List.mem_map.2 ⟨freeExtern, by simp, by decide +kernel⟩⟩

/-- `pg_alloc` and `pg_free` are the linked ones in the built module. -/
theorem handlers_of_decls {b : Built} (hb : buildModule C.module = some b)
    (hd : allocDecl ∈ C.module.funcs ∧ freeExtern ∈ C.module.funcs) {M : ModuleEnv b.ctx}
    (hM : M.functions = b.functions) (ha : M.externals (sym "pg_alloc") = some pgAlloc)
    (hf : M.externals (sym "pg_free") = some pgFreeModel) : RcHandlers M :=
  rcHandlers_of_externals (by rw [hM]; exact build_noBody_of_decl hb hd.1 rfl) ha
    (by rw [hM]; exact build_noBody_of_decl hb hd.2 rfl) hf

/-! ## The shapes of the functions that the knot runs -/

theorem callTy_tyFor {fns : List (ByteArray × Nat × MFunc)} {fn : MFunc} (h : fnTyB (sgOf fns fn) fn = true) :
    FnCallTy (tyFor fns fn) fn := by
  unfold sgOf at h
  unfold tyFor
  split at h
  · rename_i hn
    rw [ite_eq_left hn]
    exact callTy_of_typed h (fun s ps rt hs => by rw [sgRt_ret hs]; rfl) fun _ _ => rfl
  · rename_i hn
    rw [ite_eq_right hn]
    exact callTy_of_typed h (fun s ps rt hs => by simp only at hs; simp [tyRC, hs]) fun hc => by cases hc

theorem typed_mem {fns : List (ByteArray × Nat × MFunc)} (h : typedRC fns = true) {q : ByteArray × Nat × MFunc}
    (hq : q ∈ fns) : fnTyB (sgOf fns q.2.2) q.2.2 = true := by
  have := List.all_eq_true.1 h q hq
  simp only [Bool.and_eq_true] at this
  exact this.1.1

/-- **The shapes of the built module, owned parameters.** -/
theorem shaped_owned {b : Built} (hb : buildModule C.module = some b) {M : ModuleEnv b.ctx}
    (hM : M.functions = b.functions) (hO : rcOutB e root ds C = true) (fuel : Nat) :
    RcShaped M Tm (fueled fuel (tableG e root ds)) := by
  simp only [rcOutB, Bool.and_eq_true] at hO
  have hin : ∀ fn ∈ bodiesC (dsOf e (reachD root ds) ds) (csOf (reachD root ds) ds) (bsOf (reachD root ds) ds),
      fn ∈ C.module.funcs ∧ fn.blocks ≠ [] := by
    intro fn hfn
    have h1 := List.all_eq_true.1 hO.2 fn hfn
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at h1
    obtain ⟨h2, fn', hm, rfl⟩ := h1
    exact ⟨hm, by simpa using h2⟩
  have hty : typedRC (fueled fuel (tableG e root ds)) = true := by rw [typedRC_fueled]; exact hO.1
  have hi := hin incFnLit (by simp [bodiesC])
  have hd := hin decFnLit (by simp [bodiesC])
  refine ⟨build_shaped hb hM hi.1 hi.2 (callTy_tyFor (inc_typed _)),
    build_shaped hb hM hd.1 hd.2 (callTy_tyFor (dec_typed _)), fun q hq => ?_⟩
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  have h := hin q'.2 (by
    simp only [bodiesC, List.mem_cons]
    exact .inr (.inr (List.mem_map.2 ⟨q', hq', rfl⟩)))
  exact build_shaped hb hM h.1 h.2 (callTy_tyFor (typed_mem hty hq))

/-- The calls of the emitter's `pg_dec` return pointers. -/
theorem callTy_decN (fns : List (ByteArray × Nat × MFunc)) : FnCallTy (tyFor fns decFnNLit) decFnNLit := by
  unfold tyFor
  rw [ite_eq_left (by decide)]
  refine callTy_of_typed (decN_typed fun _ => false) (fun s ps rt hs => ?_) fun _ _ => rfl
  simp only [sgBig] at hs
  split at hs
  · cases hs; rfl
  · rw [sgRt_ret hs]; rfl

/-- **The shapes of the built module, borrowed parameters.** -/
theorem shaped_borrowed {b : Built} (hb : buildModule C.module = some b) {M : ModuleEnv b.ctx}
    (hM : M.functions = b.functions) (h : rcCheckBB e root ds projB = true)
    (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBB e root ds projB = true) (fuel : Nat) :
    RcShapedN M Tm (fueled fuel (tableIB e root ds projB)) := by
  obtain ⟨-, hl, hi, hd⟩ := emit_linkB h hC
  simp only [rcOutBB, Bool.and_eq_true] at hO
  have hty : typedRC (fueled fuel (tableIB e root ds projB)) = true := by rw [typedRC_fueled]; exact hO.1.2
  refine ⟨build_shaped hb hM hi (by decide +kernel) (callTy_tyFor (inc_typed _)),
    build_shaped hb hM hd (by decide +kernel) (callTy_decN _), fun q hq => ?_⟩
  have hc := typed_mem hty hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  have hbd := List.all_eq_true.1 hO.2 q' hq'
  obtain ⟨q'', hq'', rfl⟩ := List.mem_map.1 hq'
  exact build_shaped hb hM (List.mem_of_find?_eq_some (hl q'' hq'')) (by simpa using hbd) (callTy_tyFor hc)

/-! ## The level theorems with the shapes as a proposition -/

/-- From the levels to the interpreter: some level returns, and then VeIR's run does, or all fail. -/
theorem interp_of_levels {α : Type} {K : Nat → Nat → Nat → Interp α} {I : Interp α} {Q : α → Prop}
    (h : ∀ fi fuel n, OkOrFail (K fi fuel n) fun r => I = .ok r ∧ Q r) :
    (∃ r, I = .ok r ∧ Q r) ∨ ∀ fi fuel n, ∃ op, K fi fuel n = .fail op := by
  by_cases hex : ∃ fi fuel n r, K fi fuel n = .ok r
  · obtain ⟨fi, fuel, n, r, hr⟩ := hex
    rcases h fi fuel n with ⟨op, hf⟩ | ⟨a, _, hq⟩
    · rw [hr] at hf; cases hf
    · exact .inl ⟨a, hq⟩
  · refine .inr fun fi fuel n => ?_
    rcases h fi fuel n with hf | ⟨a, ha, -⟩
    · exact hf
    · exact absurd ⟨fi, fuel, n, a, ha⟩ hex

/-- The entry is not one of the four runtime functions. -/
theorem sgRt_root {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true)
    (hroot : root ∈ ds.map (·.name)) : sgRt (sym (mangle (nameStr root))) = none := by
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hroot
  obtain ⟨h1, h2, h3, h4⟩ := rcNames_sound
    (h.2 _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))).1
  simp [sgRt, h1, h2, h3, h4]

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}

/-- `rcFront_level` with the shapes as a proposition. -/
theorem rcFront_levelS (hT : TOK T) (hM : RcHandlers M) (h : rcCheckB e root ds = true)
    (hC : emitRC0 e root ds = .ok C) (hO : rcOutB e root ds C = true)
    (hsh : ∀ fuel, RcShaped M T (fueled fuel (tableG e root ds)))
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root List.nil = .ok (.num k))
    (hcost : costF (progC (dsOf e (reachD root ds) ds)) root List.nil < 2 ^ 32)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (fi fuel n : Nat) :
    OkOrFail (@knotRC (ovfOf M) T fi (fueled fuel (tableG e root ds)) n (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed k m r := by
  have G := gateR_sound h
  have hcomp := (emit_link h hC).1
  simp only [rcOutB, Bool.and_eq_true] at hO
  have hr := callDecl_subD (e := e) G.ok (callDecl_gate h hrun)
  obtain ⟨pa, hTp⟩ := hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  letI : OvfRt := ovfOf M
  rcases Live.rcMain_num_freed hT8 hT32 hT16 hT64 hTp fi fuel G.frag hcomp G.root_decl G.root_ar hr
    hcost hinv hgl n with hf | ⟨r, hk, hq⟩
  · exact .inl hf
  · have hty : typedRC (fueled fuel (tableG e root ds)) = true := by rw [typedRC_fueled]; exact hO.1
    obtain ⟨rt, hrt⟩ := knotRC_nullary hty (sgRt_root G.frag G.root_decl) hk
    exact .inr ⟨r, hk, (knotRC_le_interp hT hM hty (hsh fuel) fi n hrt (a := #[]) trivial hk).1, hq⟩

/-- `rcFrontB_level` with the shapes as a proposition. -/
theorem rcFrontB_levelS (hT : TOK T) (hM : RcHandlers M) (h : rcCheckBB e root ds projB = true)
    (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBB e root ds projB = true)
    (hsh : ∀ fuel, RcShapedN M T (fueled fuel (tableIB e root ds projB)))
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root List.nil = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (fi fuel n : Nat) :
    OkOrFail (@knotRCN (ovfOf M) T fi (fueled fuel (tableIB e root ds projB)) n (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed k m r := by
  obtain ⟨h1, hown, -⟩ := rcCheckBB_sound h
  have G := gateR_sound h1
  have hcomp := (emit_linkB h hC).1
  have hbig := noBigB_of_gate h
  simp only [rcOutBB, Bool.and_eq_true] at hO
  obtain ⟨pa, hTp⟩ := hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  letI : OvfRt := ovfOf M
  have hf := rcMainBE_num_freed_emit hT8 hT32 hT16 hT64 hTp fi fuel G.ok G.frag hown hcomp hO.1.1 hbig
    G.root_decl G.root_ar (callDecl_gate h1 hrun) hcost hinv hgl hnla n
  have hno : NoBig (fueled fuel (tableIB e root ds projB)) := by
    have := noBig_of_B hbig fuel
    rwa [inlFns_fueled] at this
  rw [inlFns_fueled] at hf
  rcases hf with hf | ⟨r, hr, hq⟩
  · exact .inl hf
  · have hty : typedRC (fueled fuel (tableIB e root ds projB)) = true := by
      rw [typedRC_fueled]; exact hO.1.2
    obtain ⟨rt, hrt⟩ := knotRCN_nullary hty (sgRt_root G.frag G.root_decl) hr
    exact .inr ⟨r, hr, (knotRCN_le_interp hT hM hty (hsh fuel) hno fi n hrt (a := #[]) trivial hr).1, hq⟩

end Middle.RouteRR.RcM
