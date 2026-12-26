import Middle.RouteRR.RcM.Link
import PureVeir.Proof.RcRlink.FrontS

/-!
# The emitter with reset and reuse and the built module

The lemmas on the built module for `emitR`. `rcFrontS_interp` (pure-veir) takes the computed check `rcParsedR` of the parsed module;
here the shapes of the built module are a theorem.

* `skName_ne_alloc`: the name of a reset or reuse function is not `pg_alloc`, so the emitter does not replace the
  declaration of `pg_alloc`.
* `decls_reuse`: the emitter declares `pg_alloc` and `pg_free` without a body.
* `shaped_reuse`: `RcShapedN` of the built module.
* `knotR_levelS`, `rcFrontS_levelS`: the level theorems of pure-veir with the shapes as a proposition; the proof of the
  first is that of `knotR_level`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink
open PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.RcMain.Live.Reu

namespace Middle.RouteRR.RcR

open Middle.RouteRR.RcM (Built buildModule allocDecl allocDecl_mem_prog handlers_of_decls callTy_tyFor callTy_decN typed_mem)

/-! ## The declarations without a body -/

theorem nameL_skName (s : Sk) : ∃ t, nameL (skName s) = '_' :: t := by
  cases s with
  | reset n M =>
    by_cases hM : M = 0
    · subst hM; exact ⟨_, rfl⟩
    · have e : skName (.reset n M) = RCB.resetMName n M := by simp only [skName, hM, ite_false]
      rw [e]; exact ⟨_, rfl⟩
  | reuse t n => exact ⟨_, rfl⟩
  | reuseD t n => exact ⟨_, rfl⟩

theorem skName_ne_alloc (s : Sk) : mangle (nameStr (skName s)) ≠ "pg_alloc" := by
  intro h
  obtain ⟨t, ht⟩ := nameL_skName s
  have h1 := congrArg String.toList h
  unfold mangle nameStr at h1
  rw [String.toList_ofList, String.toList_ofList, ht] at h1
  have h2 : mangleL ('_' :: t) = '_' :: mangleL t := rfl
  rw [h2] at h1
  have h3 : "pg_alloc".toList = 'p' :: "g_alloc".toList := by decide +kernel
  rw [h3] at h1
  exact absurd (List.cons.inj h1).1 (by decide)

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {C : Compiled}

theorem decls_reuse (hX : cntOf e root ds K = X) (h : cntGate root X = true) (hC : emitR e root ds K = .ok C) :
    allocDecl ∈ C.module.funcs ∧ freeExtern ∈ C.module.funcs := by
  have hmok : ∀ q ∈ (passR (progC (dsOf e (reachD root ds) ds)) root K).2.2, q.2 ≠ 0 := by
    have h1 := (cntGate_sound h).mok
    rw [← hX] at h1
    simpa [cntOf] using h1
  obtain ⟨C0, mine, h0, hm, hF⟩ := compileProgRCBR_run hmok hC
  rw [hF]
  refine ⟨List.mem_map.2 ⟨allocDecl, List.mem_append_left _ (List.mem_map.2 ⟨allocDecl, allocDecl_mem_prog h0, ?_⟩),
    by decide +kernel⟩, List.mem_map.2 ⟨freeExtern, by simp, by decide +kernel⟩⟩
  refine repF_id (by decide) fun g hg => ?_
  obtain ⟨s, -, rfl⟩ := (hm g).1 hg
  rw [skFn_name]
  exact skName_ne_alloc s

/-! ## The shapes of the functions that the knot runs -/

/-- **The shapes of the built module, with reset and reuse.** -/
theorem shaped_reuse {b : Built} (hb : buildModule C.module = some b) {M : ModuleEnv b.ctx}
    (hM : M.functions = b.functions) (hX : cntOf e root ds K = X) (h : cntGate root X = true)
    (hC : emitR e root ds K = .ok C) (hO : rcOutR root X = true) (fuel : Nat) :
    RcShapedN M E2E.Tm (fueled fuel (tableIR root X)) := by
  obtain ⟨-, hl, hi, hd⟩ := emit_linkR hX h hC
  simp only [rcOutR, Bool.and_eq_true] at hO
  have hty : typedRC (fueled fuel (tableIR root X)) = true := by rw [typedRC_fueled]; exact hO.1.2
  refine ⟨RcM.build_shaped hb hM hi (by decide +kernel) (callTy_tyFor (inc_typed _)),
    RcM.build_shaped hb hM hd (by decide +kernel) (callTy_decN _), fun q hq => ?_⟩
  have hc := typed_mem hty hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  have hbd := List.all_eq_true.1 hO.2 q' hq'
  obtain ⟨q'', hq'', rfl⟩ := List.mem_map.1 hq'
  exact RcM.build_shaped hb hM (List.mem_of_find?_eq_some (hl q'' hq'')) (by simpa using hbd) (callTy_tyFor hc)

/-! ## The level theorems with the shapes as a proposition -/

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}

/-- `knotR_level` with the shapes as a proposition. -/
theorem knotR_levelS (hT : TOK T) (hM : RcHandlers M) (hX : cntOf e root ds K = X)
    (h : cntGate root X = true) (hC : emitR e root ds K = .ok C) (hO : rcOutR root X = true)
    (hsh : ∀ fuel, RcShapedN M T (fueled fuel (tableIR root X))) {n₀ k : Nat}
    (hrun : callDecl (progR X.dr X.ss) n₀ root List.nil = .ok (.num k))
    (hcost : costF (progR X.dr X.ss) root List.nil < 2 ^ 32)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (fi fuel n : Nat) :
    OkOrFail (@knotRCN (ovfOf M) T fi (fueled (fuel + 4) (tableIR root X)) n (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed k m r := by
  have G := cntGate_sound h
  have hcomp := (emit_linkR hX h hC).1
  have hbig := noBigR_of_gate h
  simp only [rcOutR, Bool.and_eq_true] at hO
  obtain ⟨pa, hTp⟩ := hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  have hf := (letI : OvfRt := ovfOf M
    rcMainR_num_freed_emit hT8 hT32 hT16 hT64 hTp fi fuel G.frag hcomp hO.1.1 hbig G.root_decl
      G.root_ar hrun hcost hinv hgl hnla n)
  rw [inlFns_fueled] at hf
  have hno : NoBig (fueled (fuel + 4) (tableIR root X)) := by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨q'', hq'', rfl⟩ := List.mem_map.1 hq'
    simpa using List.all_eq_true.1 hbig q'' hq''
  rcases hf with hf | ⟨r, hr, hq⟩
  · exact .inl hf
  · refine .inr ⟨r, hr, ?_, hq⟩
    have hty : typedRC (fueled (fuel + 4) (tableIR root X)) = true := by
      rw [typedRC_fueled]; exact hO.1.2
    have hs : sgRt (sym (mangle (nameStr root))) = none := by
      obtain ⟨d, hd, he⟩ := List.mem_map.1 G.root_decl
      obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound
        ((rcFragR_sound G.frag).names _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))).1
      rw [he] at n1 n2 n3 n4
      simp [sgRt, n1, n2, n3, n4]
    obtain ⟨rt, hrt⟩ := (letI : OvfRt := ovfOf M; knotRCN_nullary hty hs hr)
    exact (knotRCN_le_interp hT hM hty (hsh (fuel + 4)) hno fi n hrt (a := #[]) trivial hr).1

/-- `rcFrontS_interp` at one level, with the shapes as a proposition. -/
theorem rcFrontS_levelS {fc fs : Nat} {A : Tab} (hT : TOK T) (hM : RcHandlers M) (hX : cntOf e root ds K = X)
    (h : rcCheckT fc fs A e root ds X = true) (hC : emitR e root ds K = .ok C) (hO : rcOutR root X = true)
    (hsh : ∀ fuel, RcShapedN M T (fueled fuel (tableIR root X))) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root List.nil = .ok (.num k)) (hcost : BudgetS e root ds)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (fi fuel n : Nat) :
    OkOrFail (@knotRCN (ovfOf M) T fi (fueled (fuel + 4) (tableIR root X)) n (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed k m r := by
  simp only [rcCheckT, Bool.and_eq_true] at h
  have h1 := h.1
  simp only [rcCheckR, Bool.and_eq_true] at h1
  obtain ⟨b, hb⟩ := sizes_of_flow h.2 (srcB_sound h1.1.1).2.2.2.1 (callDecl_srcD h1.1.1 hrun)
  obtain ⟨⟨m₁, h2⟩, h3⟩ := counted_run h.1 hrun hb
  exact knotR_levelS hT hM hX h1.1.2 hC hO hsh h2 (Nat.lt_of_le_of_lt h3 (hcost _ _ hb)) hinv hgl hnla fi fuel n

end Middle.RouteRR.RcR
