import Middle.Inline.Hyd.LoopKnot
import Middle.RouteRR.RcR.Front

/-!
# The emitter with reset and reuse, with self tail calls as jumps

`veirNumMR0_of_pure` (`RouteRR/RcR/Front.lean`) for the module `loopMod lp C`, where `C` is the output of the emitter.
With `lp = false` it is that theorem.

* `emitBuildL lp K ds`: the emitter, the jumps if `lp` holds, `buildModule`.
* `loopOutB lp X`: the computed check of the functions with jumps.
* `VeirNumL lp`: the conclusion. The model is the knot over the functions of the module, with jumps.
* **`veirNumL_of_pure`**: from the λpure program to VeIR. The premise `lp = true → MulFree rt` is new: the linked
  multiplication does not read the numbers of the stack frames (`FrameFree`). The theorem without jumps has no premise on
  it, because there the run of the module and the run of the counted program have the same frames.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.Loop
open PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.RcMain.Live.Reu
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open Middle.M4 Middle.EmitWf

namespace Middle.Inline.Hyd

open Middle.RouteRR.Rc0 (RcRt eV srcDs)
open Middle.RouteRR.RcM (VBuilt buildC buildC_ok buildModule Built FewFuncs heap_of_few interp_of_levels
  handlers_of_decls allocDecl callTy_tyFor callTy_decN typed_mem build_noBody)
open Middle.RouteRR.RcR (cntR rcCheckR0 rcCheckX BudgetR VeirNumMR0 callDecl_srcB decls_reuse)

/-! ## Definitions -/

/-- The symbol of the linked multiplication. -/
def mulName : String := "lean_nat_overflow_mul"

/-- No function of the module defines the linked multiplication. -/
def noMulB (C : Compiled) : Bool := C.module.funcs.all fun f => f.name != mulName || f.blocks.isEmpty

/-- **The linked multiplication does not read the numbers of the stack frames.** -/
def MulFree (rt : RcRt) : Prop := ∀ f, rt.ext (sym mulName) = some f → FrameFree f

/-- The functions that the knot runs. -/
abbrev tableL (lp : Bool) (X : Cnt) : List (ByteArray × MFunc) := loopT lp (tableIR LcnfProof.PassB.mainName X)

/-- **The check of the functions with jumps**: the pass applies, and its output is typed and has bodies. -/
def loopOutB (lp : Bool) (X : Cnt) : Bool :=
  loopOKT lp (tableIR LcnfProof.PassB.mainName X) && typedRC (fueled 0 (tableL lp X)) &&
    (tableL lp X).all fun q => !q.2.blocks.isEmpty

/-- **The emitter, the jumps, and `buildModule`.** -/
def emitBuildL (lp : Bool) (K : Kd) (ds : Array (Decl .impure)) : Option VBuilt :=
  match emitR eV LcnfProof.PassB.mainName (srcDs ds) K with
  | .ok C => if noMulB C then buildC (loopMod lp C) else none
  | .error _ => none

/-- **The conclusion**, as `VeirNumMR0`: VeIR's run of the built module returns the box of `n` and every heap object that
the run allocated is freed, or the model of the module with jumps fails at every fuel and level. -/
def VeirNumL (lp : Bool) (rt : RcRt) (l : Nat) (X : Cnt) (q : VBuilt) (n : Nat) : Prop :=
  (∃ r, interpretSym (q.M rt) E2E.rootSym #[] (q.m₀ rt l) = .ok r ∧ RunFreed n (q.m₀ rt l) r) ∨
  ∀ fi fuel lv, ∃ op, @knotRCN (ovfOf (q.M rt)) E2E.Tm fi (fueled (fuel + 4) (tableL lp X)) lv
    E2E.rootSym #[] (q.m₀ rt l) = .fail op

theorem veirNumL_false {rt : RcRt} {l n : Nat} {X : Cnt} {q : VBuilt} :
    VeirNumL false rt l X q n ↔ VeirNumMR0 rt l X q n := by
  unfold VeirNumL VeirNumMR0 tableL
  rw [loopT_false]

theorem emitBuildL_ok {lp : Bool} {K : Kd} {ds : Array (Decl .impure)} {q : VBuilt}
    (h : emitBuildL lp K ds = some q) : ∃ C, emitR eV LcnfProof.PassB.mainName (srcDs ds) K = .ok C ∧
      noMulB C = true ∧ q.C = loopMod lp C ∧ buildModule (loopMod lp C).module = some q.b := by
  unfold emitBuildL at h
  split at h
  · rename_i C hC
    split at h
    · rename_i hn
      obtain ⟨h1, h2⟩ := buildC_ok h
      exact ⟨C, hC, hn, h1, by rw [← h1]; exact h2⟩
    · cases h
  · cases h

/-! ## The module with jumps -/

theorem loopFnIf_inc (lp : Bool) : loopFnIf lp incFnLit = incFnLit := by
  cases lp
  · rfl
  · show loopFn incFnLit = incFnLit
    decide +kernel

theorem loopFnIf_dec (lp : Bool) : loopFnIf lp decFnNLit = decFnNLit := by
  cases lp
  · rfl
  · show loopFn decFnNLit = decFnNLit
    decide +kernel

theorem loopFnIf_nil (lp : Bool) {f : MFunc} (h : f.blocks = []) : loopFnIf lp f = f := by
  cases lp
  · rfl
  · show loopFn f = f
    unfold loopFn; rw [h]

theorem loopFnIf_name (lp : Bool) (f : MFunc) : (loopFnIf lp f).name = f.name := by
  cases lp
  · rfl
  · show (loopFn f).name = f.name
    unfold loopFn
    split
    · rfl
    · split
      · rfl
      · split <;> rfl

variable {lp : Bool} {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {C : Compiled}

theorem decls_loop (h : allocDecl ∈ C.module.funcs ∧ freeExtern ∈ C.module.funcs) :
    allocDecl ∈ (loopMod lp C).module.funcs ∧ freeExtern ∈ (loopMod lp C).module.funcs := by
  rw [loopMod_funcs]
  exact ⟨List.mem_map.2 ⟨_, h.1, loopFnIf_nil lp rfl⟩, List.mem_map.2 ⟨_, h.2, loopFnIf_nil lp rfl⟩⟩

/-- **The shapes of the built module with jumps.** -/
theorem shaped_loop {b : Built} (hb : buildModule (loopMod lp C).module = some b) {M : ModuleEnv b.ctx}
    (hM : M.functions = b.functions) (hX : cntOf e root ds K = X) (h : cntGate root X = true)
    (hC : emitR e root ds K = .ok C) (hty0 : typedRC (fueled 0 (loopT lp (tableIR root X))) = true)
    (hne : ((loopT lp (tableIR root X)).all fun q => !q.2.blocks.isEmpty) = true) (fuel : Nat) :
    RcShapedN M E2E.Tm (fueled fuel (loopT lp (tableIR root X))) := by
  obtain ⟨-, hl, hi, hd⟩ := emit_linkR hX h hC
  have hty : typedRC (fueled fuel (loopT lp (tableIR root X))) = true := by rw [typedRC_fueled]; exact hty0
  have hmem : ∀ {f : MFunc}, f ∈ C.module.funcs → loopFnIf lp f ∈ (loopMod lp C).module.funcs := fun hf => by
    rw [loopMod_funcs]; exact List.mem_map.2 ⟨_, hf, rfl⟩
  refine ⟨RouteRR.RcM.build_shaped hb hM (loopFnIf_inc lp ▸ hmem hi) (by decide +kernel) (callTy_tyFor (inc_typed _)),
    RouteRR.RcM.build_shaped hb hM (loopFnIf_dec lp ▸ hmem hd) (by decide +kernel) (callTy_decN _), fun q hq => ?_⟩
  have hc := typed_mem hty hq
  obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq
  have hbd := List.all_eq_true.1 hne q₁ hq₁
  obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hq₁
  obtain ⟨q₃, hq₃, rfl⟩ := List.mem_map.1 hq₂
  exact RouteRR.RcM.build_shaped hb hM (hmem (List.mem_of_find?_eq_some (hl q₃ hq₃))) (by simpa using hbd)
    (callTy_tyFor hc)

/-- What the model takes from the linked multiplication does not depend on the frames. -/
theorem frameFree_of_rt {rt : RcRt} (hf : MulFree rt) {q : VBuilt} (hb : buildModule q.C.module = some q.b)
    (hq : q.C = loopMod lp C) (hn : noMulB C = true) : FrameFree (interpretSym (q.M rt) (sym mulName)) := by
  have h0 : (q.M rt).functions[sym mulName]? = none := by
    refine build_noBody hb fun fn hfn hname => ?_
    rw [hq, loopMod_funcs] at hfn
    obtain ⟨fn₀, hfn₀, rfl⟩ := List.mem_map.1 hfn
    rw [loopFnIf_name] at hname
    have h1 := List.all_eq_true.1 hn fn₀ hfn₀
    simp only [hname, bne_self_eq_false, Bool.false_or, List.isEmpty_iff] at h1
    rw [loopFnIf_nil lp h1]; exact h1
  cases hx : rt.ext (sym mulName) with
  | some f =>
    have e1 : interpretSym (q.M rt) (sym mulName) = f :=
      funext fun a => funext fun m => interpretSym_eq_external (q.M rt) h0 hx a m
    rw [e1]; exact hf f hx
  | none =>
    refine frameFree_pure fun a m r h => ?_
    have hx' : (q.M rt).externals (sym mulName) = none := hx
    rw [interpretSym.eq_1] at h
    simp only [h0, hx'] at h
    cases h

/-! ## The run -/

/-- **The run of the counted functions with calls**, over any linked multiplication: the first half of `knotR_level`. -/
theorem knotR_freed {T : MTy → TypeAttr} (R : OvfRt) (hT : TOK T) (hX : cntOf e root ds K = X)
    (h : cntGate root X = true) (hC : emitR e root ds K = .ok C) (hO : rcOutR root X = true) {n₀ k : Nat}
    (hrun : callDecl (progR X.dr X.ss) n₀ root List.nil = .ok (.num k))
    (hcost : costF (progR X.dr X.ss) root List.nil < 2 ^ 32)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (fi fuel n : Nat) :
    OkOrFail (@knotRCN R T fi (fueled (fuel + 4) (tableIR root X)) n (sym (mangle (nameStr root))) #[] m)
      (RunFreed k m) := by
  have G := cntGate_sound h
  have hcomp := (emit_linkR hX h hC).1
  simp only [rcOutR, Bool.and_eq_true] at hO
  obtain ⟨pa, hTp⟩ := hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  have hf := (letI : OvfRt := R
    rcMainR_num_freed_emit hT8 hT32 hT16 hT64 hTp fi fuel G.frag hcomp hO.1.1 (noBigR_of_gate h) G.root_decl
      G.root_ar hrun hcost hinv hgl hnla n)
  rw [inlFns_fueled] at hf
  exact hf

/-- **One level of the knot of the module with jumps.** -/
theorem loop_levelS {fc fs : Nat} {A : Tab} {b : Built} {M : ModuleEnv b.ctx}
    (hb : buildModule (loopMod lp C).module = some b) (hMf : M.functions = b.functions) (hM : RcHandlers M)
    (hmul : lp = true → FrameFree (interpretSym M (sym mulName))) (hX : cntOf e root ds K = X)
    (h : rcCheckT fc fs A e root ds X = true) (hC : emitR e root ds K = .ok C) (hO : rcOutR root X = true)
    (hL : loopOKT lp (tableIR root X) = true) (hty0 : typedRC (fueled 0 (loopT lp (tableIR root X))) = true)
    (hne : ((loopT lp (tableIR root X)).all fun q => !q.2.blocks.isEmpty) = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root List.nil = .ok (.num k)) (hcost : BudgetS e root ds)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (fi fuel n : Nat) :
    OkOrFail (@knotRCN (ovfOf M) E2E.Tm fi (fueled (fuel + 4) (loopT lp (tableIR root X))) n
        (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed k m r := by
  have hT : TOK E2E.Tm := ⟨tm_ptr, tm_int⟩
  simp only [rcCheckT, Bool.and_eq_true] at h
  have h1 := h.1
  simp only [rcCheckR, Bool.and_eq_true] at h1
  obtain ⟨b', hb'⟩ := sizes_of_flow h.2 (srcB_sound h1.1.1).2.2.2.1 (callDecl_srcD h1.1.1 hrun)
  obtain ⟨⟨m₁, h2⟩, h3⟩ := counted_run h.1 hrun hb'
  have hg := h1.1.2
  have hfr := fun fuel n => knotR_freed (ovfOf M) hT hX hg hC hO h2 (Nat.lt_of_le_of_lt h3 (hcost _ _ hb')) hinv hgl
    hnla fi fuel n
  have hf : OkOrFail (@knotRCN (ovfOf M) E2E.Tm fi (fueled (fuel + 4) (loopT lp (tableIR root X))) n
      (sym (mangle (nameStr root))) #[] m) (RunFreed k m) := by
    cases lp with
    | false => rw [loopT_false]; exact hfr fuel n
    | true =>
      refine loop_freed (hmul rfl) hL hnla (fuel + 4) n fun g n hle => ?_
      obtain ⟨g, rfl⟩ : ∃ j, g = j + 4 := ⟨g - 4, by omega⟩
      exact hfr g n
  have G := cntGate_sound hg
  have hbig := noBigR_of_gate hg
  have hno : NoBig (fueled (fuel + 4) (loopT lp (tableIR root X))) := by
    intro q hq
    obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq
    obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hq₁
    obtain ⟨q₃, hq₃, rfl⟩ := List.mem_map.1 hq₂
    simpa using List.all_eq_true.1 hbig q₃ hq₃
  rcases hf with hf | ⟨r, hr, hq⟩
  · exact .inl hf
  · refine .inr ⟨r, hr, ?_, hq⟩
    have hty : typedRC (fueled (fuel + 4) (loopT lp (tableIR root X))) = true := by
      rw [typedRC_fueled]; exact hty0
    have hs : sgRt (sym (mangle (nameStr root))) = none := by
      obtain ⟨d, hd, he⟩ := List.mem_map.1 G.root_decl
      obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound
        ((rcFragR_sound G.frag).names _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))).1
      rw [he] at n1 n2 n3 n4
      simp [sgRt, n1, n2, n3, n4]
    obtain ⟨rt, hrt⟩ := (letI : OvfRt := ovfOf M; knotRCN_nullary hty hs hr)
    exact (knotRCN_le_interp hT hM hty (shaped_loop hb hMf hX hg hC hty0 hne (fuel + 4)) hno fi n hrt (a := #[])
      trivial hr).1

/-! ## From λpure to VeIR -/

/-- **From the λpure program to VeIR**, for the counted program `X` and the table `A` of the sizes. -/
theorem veirNumL_of_pureX {lp : Bool} (rt : RcRt) (hmul : lp = true → MulFree rt) {K : Kd} {fc fs l n : Nat} {A : Tab}
    {X : Cnt} {ds : Array (Decl .impure)} {q : VBuilt} (hm : PureN.Eval ds n) (hw : wcheck ds = true)
    (hX : cntR K ds = X) (hk : rcCheckX fc fs A ds X = true) (hO : rcOutR LcnfProof.PassB.mainName X = true)
    (hL : loopOutB lp X = true) (hq : emitBuildL lp K ds = some q) (hl : FewFuncs q) (hcost : BudgetR ds) :
    VeirNumL lp rt l X q n := by
  obtain ⟨k, hk'⟩ := hm
  obtain ⟨k', hr⟩ := evalDecl_wrap_num hw hk'
  obtain ⟨C, hC, hn, hqC, hb⟩ := emitBuildL_ok hq
  have h1 := hk
  simp only [rcCheckX, rcCheckT, rcCheckR, Bool.and_eq_true] at h1
  simp only [loopOutB, Bool.and_eq_true] at hL
  have hb' : buildModule q.C.module = some q.b := by rw [hqC]; exact hb
  have hheap := ofModule_ok (q.M rt) l (heap_of_few hb' hl rt l)
  have hM := handlers_of_decls hb (decls_loop (decls_reuse hX h1.1.1.2 hC)) (M := q.M rt) rfl rt.alloc rt.free
  exact interp_of_levels fun fi fuel lv => loop_levelS hb rfl hM
    (fun h => frameFree_of_rt (hmul h) hb' hqC hn) hX hk hC hO hL.1.1 hL.1.2 hL.2 (callDecl_srcB h1.1.1.1 hr) hcost
    hheap.1 hheap.2 (nla_ofModule (q.M rt) l) fi fuel lv

/-- **The gate of the module with jumps**: `rcCheckR0`, and the check of the functions with jumps. -/
def rcCheckL (lp : Bool) (K : Kd) (ds : Array (Decl .impure)) : Bool :=
  rcCheckR0 K ds && (!lp || loopOutB lp (cntR K ds))

/-- **From the λpure program to VeIR**, with the gate. -/
theorem veirNumL_of_pure {lp : Bool} (rt : RcRt) (hmul : lp = true → MulFree rt) {K : Kd} {l n : Nat}
    {ds : Array (Decl .impure)} {q : VBuilt} (hm : PureN.Eval ds n) (hw : wcheck ds = true)
    (hk : rcCheckL lp K ds = true) (hq : emitBuildL lp K ds = some q) (hl : FewFuncs q) (hcost : BudgetR ds) :
    VeirNumL lp rt l (cntR K ds) q n := by
  obtain ⟨h0, hL⟩ := Bool.and_eq_true_iff.1 hk
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h0
  refine veirNumL_of_pureX rt hmul hm hw rfl h1 h2 ?_ hq hl hcost
  cases lp with
  | true => simpa using hL
  | false =>
    simp only [rcOutR, Bool.and_eq_true] at h2
    simp only [loopOutB, tableL, loopT_false, Bool.and_eq_true]
    exact ⟨⟨rfl, h2.1.2⟩, h2.2⟩

end Middle.Inline.Hyd
