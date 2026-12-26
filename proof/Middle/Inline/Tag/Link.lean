import Middle.Inline.Hyd.FlowCSound
import Middle.Inline.Hyd.LoopLink
import Middle.Inline.Tag.Knot

/-!
# The module with jumps and with `Nat` on tagged words

`Hyd/LoopLink.lean` for the module `natTag on (loopMod lp C)`, where `C` is the output of the emitter with reset and
reuse. With `on = false` it is the module of that file.

* `tableT on lp X`: the functions that the knot runs. `tagOutB on lp X`: their computed check.
* `emitBuildT on lp K ds`: the emitter, the jumps, the flag, `buildModule`.
* `VeirNumT R on lp`: the conclusion, for a model whose multiplication is `R`.
* **`veirNumT_of_pure`**: from the λpure program to VeIR, with two models: `mulOf M`, the linked multiplication where it
  answers as the pure one (`pureMul`), without any premise on the linked side; and `ovfOf M`, as in `veirNumL_of_pure`,
  if `MulFree rt` holds or there are no jumps.
* `veirNumT_pure`: the conclusion for `ovfOf M` implies the one for `mulOf M`.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.Loop
open PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.RcTag (tagT tagOKT natTag_funcs)
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open Middle.M4 Middle.EmitWf

namespace Middle.Inline.Tag

open Middle.Inline.Hyd
open Middle.RouteRR.Rc0 (RcRt eV srcDs)
open Middle.RouteRR.RcM (VBuilt buildC buildC_ok buildModule Built FewFuncs heap_of_few interp_of_levels
  handlers_of_decls allocDecl callTy_tyFor callTy_decN typed_mem build_noBody)
open Middle.RouteRR.RcR (cntR rcCheckR0 rcCheckX BudgetR callDecl_srcB decls_reuse)

/-- `RcTag.tagFn`; the name is also used in `NatTag`. -/
abbrev tagF (on : Bool) (fn : MFunc) : MFunc := PureVeir.Proof.RcTag.tagFn on fn

/-! ## Definitions -/

/-- The functions that the knot runs. -/
abbrev tableT (on lp : Bool) (X : Cnt) : List (ByteArray × MFunc) := tagT on (tableL lp X)

/-- **The check of the functions with jumps and with the flag**: the pass for the jumps applies, a replaced `Nat` function
is the emitter's one, and the functions are typed and have bodies. -/
def tagOutB (on lp : Bool) (X : Cnt) : Bool :=
  loopOKT lp (tableIR LcnfProof.PassB.mainName X) && tagOKT on (tableL lp X) &&
    typedRC (fueled 0 (tableT on lp X)) && (tableT on lp X).all fun q => !q.2.blocks.isEmpty

/-- **The emitter, the jumps, the flag, and `buildModule`.** -/
def emitBuildT (on lp : Bool) (K : Kd) (ds : Array (Decl .impure)) : Option VBuilt :=
  match emitR eV LcnfProof.PassB.mainName (srcDs ds) K with
  | .ok C => if noMulB C then buildC (natTag on (loopMod lp C)) else none
  | .error _ => none

/-- The linked multiplication of a module where it answers as the pure one. -/
@[reducible] noncomputable def mulOf {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) : OvfRt :=
  ⟨pureMul (interpretSym M (sym mulName))⟩

/-- **The conclusion**: VeIR's run of the built module returns the box of `n` and every heap object that the run allocated
is freed, or the model of the module, with the multiplication `R`, fails at every fuel and level. -/
def VeirNumT (R : OvfRt) (on lp : Bool) (rt : RcRt) (l : Nat) (X : Cnt) (q : VBuilt) (n : Nat) : Prop :=
  (∃ r, interpretSym (q.M rt) E2E.rootSym #[] (q.m₀ rt l) = .ok r ∧ RunFreed n (q.m₀ rt l) r) ∨
  ∀ fi fuel lv, ∃ op, @knotRCN R E2E.Tm fi (fueled (fuel + 4) (tableT on lp X)) lv
    E2E.rootSym #[] (q.m₀ rt l) = .fail op

/-- Without the flag, and with the linked multiplication, this is the conclusion of the inliner. -/
theorem veirNumT_off {lp : Bool} {rt : RcRt} {l n : Nat} {X : Cnt} {q : VBuilt} :
    VeirNumT (ovfOf (q.M rt)) false lp rt l X q n ↔ VeirNumL lp rt l X q n := by
  unfold VeirNumT VeirNumL tableT
  rw [PureVeir.Proof.RcTag.tagT_off]

/-- **The conclusion for the linked multiplication implies the one for its pure part.** -/
theorem veirNumT_pure {on lp : Bool} {rt : RcRt} {l n : Nat} {X : Cnt} {q : VBuilt}
    (h : VeirNumT (ovfOf (q.M rt)) on lp rt l X q n) : VeirNumT (mulOf (q.M rt)) on lp rt l X q n := by
  rcases h with h | h
  · exact .inl h
  · refine .inr fun fi fuel lv => ?_
    obtain ⟨op, h⟩ := h fi fuel lv
    have h1 := knotRCN_mul (T := E2E.Tm) (fi := fi) (R₁ := mulOf (q.M rt)) (R₂ := ovfOf (q.M rt))
      (pureMul_ref _) (fueled (fuel + 4) (tableT on lp X)) lv E2E.rootSym #[] (q.m₀ rt l)
    rw [h] at h1
    cases hx : @knotRCN (mulOf (q.M rt)) E2E.Tm fi (fueled (fuel + 4) (tableT on lp X)) lv E2E.rootSym #[]
      (q.m₀ rt l) with
    | fail e => exact ⟨e, rfl⟩
    | _ => rw [hx] at h1; exact h1.elim

theorem emitBuildT_ok {on lp : Bool} {K : Kd} {ds : Array (Decl .impure)} {q : VBuilt}
    (h : emitBuildT on lp K ds = some q) : ∃ C, emitR eV LcnfProof.PassB.mainName (srcDs ds) K = .ok C ∧
      noMulB C = true ∧ q.C = natTag on (loopMod lp C) ∧
      buildModule (natTag on (loopMod lp C)).module = some q.b := by
  unfold emitBuildT at h
  split at h
  · rename_i C hC
    split at h
    · rename_i hn
      obtain ⟨h1, h2⟩ := buildC_ok h
      exact ⟨C, hC, hn, h1, by rw [← h1]; exact h2⟩
    · cases h
  · cases h

/-! ## The functions that the flag leaves alone -/

theorem natTagPrims_other : (natTagPrims.all fun g => mangle (nameStr g) != "pg_inc" &&
    mangle (nameStr g) != "pg_dec" && mangle (nameStr g) != "pg_free" && mangle (nameStr g) != "pg_alloc" &&
    mangle (nameStr g) != mulName) = true := by decide +kernel

theorem tagF_other {on : Bool} {fn : MFunc} (h : fn.name = "pg_inc" ∨ fn.name = "pg_dec" ∨ fn.name = "pg_free" ∨
    fn.name = "pg_alloc" ∨ fn.name = mulName) : tagF on fn = fn := by
  cases on with
  | false => rfl
  | true =>
    show natTagFn fn = fn
    unfold natTagFn
    cases hf : natTagFns.find? (·.name == fn.name) with
    | none => rfl
    | some fT =>
      exfalso
      have hn : fT.name = fn.name := by simpa using List.find?_some hf
      obtain ⟨g, hg, hT⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some hf)
      have h1 := List.all_eq_true.1 natTagPrims_other g hg
      rw [← PureVeir.Proof.RcTag.natTagLit_name hT, hn] at h1
      rcases h with h | h | h | h | h <;> rw [h] at h1 <;> simp at h1

theorem tagF_name {on : Bool} {fn : MFunc} : (tagF on fn).name = fn.name := by
  cases on with
  | false => rfl
  | true =>
    show (natTagFn fn).name = fn.name
    unfold natTagFn
    cases hf : natTagFns.find? (·.name == fn.name) with
    | none => rfl
    | some fT => simpa using List.find?_some hf

variable {on lp : Bool} {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {C : Compiled}

theorem decls_tag (h : allocDecl ∈ C.module.funcs ∧ freeExtern ∈ C.module.funcs) :
    allocDecl ∈ (natTag on (loopMod lp C)).module.funcs ∧ freeExtern ∈ (natTag on (loopMod lp C)).module.funcs := by
  obtain ⟨h1, h2⟩ := decls_loop (lp := lp) h
  rw [natTag_funcs]
  exact ⟨List.mem_map.2 ⟨_, h1, tagF_other (.inr (.inr (.inr (.inl rfl))))⟩,
    List.mem_map.2 ⟨_, h2, tagF_other (.inr (.inr (.inl rfl)))⟩⟩

/-- **The shapes of the built module.** -/
theorem shaped_tag {b : Built} (hb : buildModule (natTag on (loopMod lp C)).module = some b) {M : ModuleEnv b.ctx}
    (hM : M.functions = b.functions) (hX : cntOf e root ds K = X) (h : cntGate root X = true)
    (hC : emitR e root ds K = .ok C) (hty0 : typedRC (fueled 0 (tagT on (loopT lp (tableIR root X)))) = true)
    (hne : ((tagT on (loopT lp (tableIR root X))).all fun q => !q.2.blocks.isEmpty) = true) (fuel : Nat) :
    RcShapedN M E2E.Tm (fueled fuel (tagT on (loopT lp (tableIR root X)))) := by
  obtain ⟨-, hl, hi, hd⟩ := emit_linkR hX h hC
  have hty : typedRC (fueled fuel (tagT on (loopT lp (tableIR root X)))) = true := by rw [typedRC_fueled]; exact hty0
  have hmem : ∀ {f : MFunc}, f ∈ C.module.funcs →
      tagF on (loopFnIf lp f) ∈ (natTag on (loopMod lp C)).module.funcs := fun hf => by
    rw [natTag_funcs, loopMod_funcs]
    exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, hf, rfl⟩, rfl⟩
  have hinc : tagF on (loopFnIf lp incFnLit) = incFnLit := by rw [Hyd.loopFnIf_inc]; exact tagF_other (.inl rfl)
  have hdec : tagF on (loopFnIf lp decFnNLit) = decFnNLit := by
    rw [Hyd.loopFnIf_dec]; exact tagF_other (.inr (.inl rfl))
  refine ⟨RouteRR.RcM.build_shaped hb hM (hinc ▸ hmem hi) (by decide +kernel) (callTy_tyFor (inc_typed _)),
    RouteRR.RcM.build_shaped hb hM (hdec ▸ hmem hd) (by decide +kernel) (callTy_decN _), fun q hq => ?_⟩
  have hc := typed_mem hty hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq
  have hbd := List.all_eq_true.1 hne q₀ hq₀
  obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq₀
  obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hq₁
  obtain ⟨q₃, hq₃, rfl⟩ := List.mem_map.1 hq₂
  exact RouteRR.RcM.build_shaped hb hM (hmem (List.mem_of_find?_eq_some (hl q₃ hq₃))) (by simpa using hbd)
    (callTy_tyFor hc)

/-- What the model takes from the linked multiplication does not depend on the frames, if `MulFree` holds. -/
theorem frameFree_of_rtT {rt : RcRt} (hf : MulFree rt) {q : VBuilt} (hb : buildModule q.C.module = some q.b)
    (hq : q.C = natTag on (loopMod lp C)) (hn : noMulB C = true) :
    FrameFree (interpretSym (q.M rt) (sym mulName)) := by
  have h0 : (q.M rt).functions[sym mulName]? = none := by
    refine build_noBody hb fun fn hfn hname => ?_
    rw [hq, natTag_funcs, loopMod_funcs] at hfn
    obtain ⟨fn₁, hfn₁, rfl⟩ := List.mem_map.1 hfn
    obtain ⟨fn₀, hfn₀, rfl⟩ := List.mem_map.1 hfn₁
    have hname' : (loopFnIf lp fn₀).name = mulName := (tagF_name (on := on)).symm.trans hname
    show (tagF on (loopFnIf lp fn₀)).blocks = _
    rw [tagF_other (.inr (.inr (.inr (.inr hname'))))]
    rw [loopFnIf_name] at hname'
    have h1 := List.all_eq_true.1 hn fn₀ hfn₀
    simp only [hname', bne_self_eq_false, Bool.false_or, List.isEmpty_iff] at h1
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

/-- **The run of the functions with jumps and the flag**, for a multiplication `f₁` whose answers are, up to frame
numbers, those of some `f₂`, or without jumps: a failure, or the box of `k` with everything freed. -/
theorem tag_freed {T : MTy → TypeAttr} {f₁ f₂ : MemFn}
    (hf : Resp (@ovfRt ⟨f₁⟩) (@ovfRt ⟨f₂⟩) ∨ (lp = false ∧ f₁ = f₂)) (hT : TOK T)
    (hX : cntOf e root ds K = X) (h : cntGate root X = true) (hC : emitR e root ds K = .ok C)
    (hO : rcOutR root X = true) (hL : loopOKT lp (tableIR root X) = true)
    (ht : tagOKT on (loopT lp (tableIR root X)) = true) {n₀ k : Nat}
    (hrun : callDecl (progR X.dr X.ss) n₀ root List.nil = .ok (.num k))
    (hcost : costF (progR X.dr X.ss) root List.nil < 2 ^ 32)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (fi fuel n : Nat) :
    OkOrFail (@knotRCN ⟨f₁⟩ T fi (fueled (fuel + 4) (tagT on (loopT lp (tableIR root X)))) n
      (sym (mangle (nameStr root))) #[] m) (RunFreed k m) := by
  refine tagT_okOrFail ht ?_
  rcases hf with hf | ⟨rfl, rfl⟩
  · refine loop_freed hf hL hnla (fuel + 4) n fun g n hle => ?_
    obtain ⟨g, rfl⟩ : ∃ j, g = j + 4 := ⟨g - 4, by omega⟩
    exact knotR_freed ⟨f₂⟩ hT hX h hC hO hrun hcost hinv hgl hnla fi g n
  · rw [loopT_false]
    exact knotR_freed ⟨f₁⟩ hT hX h hC hO hrun hcost hinv hgl hnla fi fuel n

/-- **The sizes agree**: each result of the λpure program is one of the evaluator with sizes. Two computed checks give it:
`flowB` (one set of values for each variable) and `FlowC.sizeK` (one for each context of a function). -/
def SizesOK (e : FVarId) (root : Name) (ds : List (Decl .impure)) : Prop :=
  ∀ n v, callDecl (progC (srcD e root ds)) n root List.nil = .ok v →
    ∃ b, callDeclS (progC (srcD e root ds)) n root List.nil = .ok (v, b)

/-- **One level of the knot of the module**, for a multiplication `f₁` that removes answers from the linked one. -/
theorem tag_levelS {f₁ f₂ : MemFn} {fc : Nat} {b : Built} {M : ModuleEnv b.ctx}
    (hb : buildModule (natTag on (loopMod lp C)).module = some b) (hMf : M.functions = b.functions)
    (hM : RcHandlers M) (hle : ∀ a m, RefR Eq (@ovfRt ⟨f₁⟩ a m) (@ovfRt (ovfOf M) a m))
    (hmul : Resp (@ovfRt ⟨f₁⟩) (@ovfRt ⟨f₂⟩) ∨ (lp = false ∧ f₁ = f₂)) (hX : cntOf e root ds K = X)
    (h : rcCheckR fc e root ds X = true) (hz : SizesOK e root ds) (hC : emitR e root ds K = .ok C)
    (hO : rcOutR root X = true) (hL : loopOKT lp (tableIR root X) = true) (ht : tagOKT on (loopT lp (tableIR root X)) = true)
    (hty0 : typedRC (fueled 0 (tagT on (loopT lp (tableIR root X)))) = true)
    (hne : ((tagT on (loopT lp (tableIR root X))).all fun q => !q.2.blocks.isEmpty) = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root List.nil = .ok (.num k)) (hcost : BudgetS e root ds)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (fi fuel n : Nat) :
    OkOrFail (@knotRCN ⟨f₁⟩ E2E.Tm fi (fueled (fuel + 4) (tagT on (loopT lp (tableIR root X)))) n
        (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed k m r := by
  have hT : TOK E2E.Tm := ⟨tm_ptr, tm_int⟩
  have h1 := h
  simp only [rcCheckR, Bool.and_eq_true] at h1
  obtain ⟨b', hb'⟩ := hz _ _ (callDecl_srcD h1.1.1 hrun)
  obtain ⟨⟨m₁, h2⟩, h3⟩ := counted_run h hrun hb'
  have hg := h1.1.2
  have hf := tag_freed (T := E2E.Tm) (on := on) hmul hT hX hg hC hO hL ht h2 (Nat.lt_of_le_of_lt h3 (hcost _ _ hb'))
    hinv hgl hnla fi fuel n
  have G := cntGate_sound hg
  have hbig := noBigR_of_gate hg
  have hno : NoBig (fueled (fuel + 4) (tagT on (loopT lp (tableIR root X)))) := by
    refine PureVeir.Proof.RcTag.noBig_tagT fun q hq => ?_
    obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq
    obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hq₁
    obtain ⟨q₃, hq₃, rfl⟩ := List.mem_map.1 hq₂
    simpa using List.all_eq_true.1 hbig q₃ hq₃
  rcases hf with hf | ⟨r, hr, hq⟩
  · exact .inl hf
  · refine .inr ⟨r, hr, ?_, hq⟩
    have hr' := (knotRCN_mul (T := E2E.Tm) (fi := fi) (R₁ := ⟨f₁⟩) (R₂ := ovfOf M) hle _ n _ _ _).eq_of_ok hr
    have hty : typedRC (fueled (fuel + 4) (tagT on (loopT lp (tableIR root X)))) = true := by
      rw [typedRC_fueled]; exact hty0
    have hs : sgRt (sym (mangle (nameStr root))) = none := by
      obtain ⟨d, hd, he⟩ := List.mem_map.1 G.root_decl
      obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound
        ((rcFragR_sound G.frag).names _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))).1
      rw [he] at n1 n2 n3 n4
      simp [sgRt, n1, n2, n3, n4]
    obtain ⟨rt, hrt⟩ := (letI : OvfRt := ovfOf M; knotRCN_nullary hty hs hr')
    exact (knotRCN_le_interp hT hM hty (shaped_tag hb hMf hX hg hC hty0 hne (fuel + 4)) hno fi n hrt (a := #[])
      trivial hr').1

/-! ## From λpure to VeIR -/

/-- **From the λpure program to VeIR**, for the counted program `X`, if the sizes agree. The first part has no
premise on the linked side; the second is the form of `veirNumL_of_pureX`. -/
theorem veirNumT_of_pureX {on lp : Bool} (rt : RcRt) {K : Kd} {fc l n : Nat}
    {X : Cnt} {ds : Array (Decl .impure)} {q : VBuilt} (hm : PureN.Eval ds n) (hw : wcheck ds = true)
    (hX : cntR K ds = X) (hk : rcCheckR fc eV LcnfProof.PassB.mainName (srcDs ds) X = true)
    (hz : SizesOK eV LcnfProof.PassB.mainName (srcDs ds)) (hO : rcOutR LcnfProof.PassB.mainName X = true)
    (hL : tagOutB on lp X = true) (hq : emitBuildT on lp K ds = some q) (hl : FewFuncs q) (hcost : BudgetR ds) :
    VeirNumT (mulOf (q.M rt)) on lp rt l X q n ∧
      ((lp = true → MulFree rt) → VeirNumT (ovfOf (q.M rt)) on lp rt l X q n) := by
  obtain ⟨k, hk'⟩ := hm
  obtain ⟨k', hr⟩ := evalDecl_wrap_num hw hk'
  obtain ⟨C, hC, hn, hqC, hb⟩ := emitBuildT_ok hq
  have h1 := hk
  simp only [rcCheckR, Bool.and_eq_true] at h1
  simp only [tagOutB, Bool.and_eq_true] at hL
  have hb' : buildModule q.C.module = some q.b := by rw [hqC]; exact hb
  have hheap := ofModule_ok (q.M rt) l (heap_of_few hb' hl rt l)
  have hM := handlers_of_decls hb (decls_tag (decls_reuse hX h1.1.2 hC)) (M := q.M rt) rfl rt.alloc rt.free
  have key : ∀ {f₁ f₂ : MemFn}, (∀ a m, RefR Eq (@ovfRt ⟨f₁⟩ a m) (@ovfRt (ovfOf (q.M rt)) a m)) →
      Resp (@ovfRt ⟨f₁⟩) (@ovfRt ⟨f₂⟩) ∨ (lp = false ∧ f₁ = f₂) → VeirNumT ⟨f₁⟩ on lp rt l X q n := fun h₁ h₂ =>
    interp_of_levels fun fi fuel lv => tag_levelS hb rfl hM h₁ h₂ hX hk hz hC hO hL.1.1.1 hL.1.1.2 hL.1.2 hL.2
      (callDecl_srcB h1.1.1 hr) hcost hheap.1 hheap.2 (nla_ofModule (q.M rt) l) fi fuel lv
  refine ⟨key (pureMul_ref _) (.inl (pureMul_resp _)), fun hmul => ?_⟩
  cases lp with
  | true => exact key (fun _ _ => RefR.refl _) (.inl (frameFree_of_rtT (hmul rfl) hb' hqC hn))
  | false => exact key (fun _ _ => RefR.refl _) (.inr ⟨rfl, rfl⟩)

/-- The lengths of the chains of calls that the gate tries as contexts, one after the other. -/
def ctxLens : List Nat := List.cons 1 (List.cons 2 (List.cons 4 (List.cons 8 (List.cons 16 List.nil))))

/-- **The check that the sizes agree**: with one set of values for each variable, as in `rcCheckR0`, and if that fails and
`cx` holds, with one for each context of a function, for at most 20000 functions with their contexts. -/
def sizesB (cx : Bool) (ds : List (Decl .impure)) (root : Name) : Bool :=
  flowB (tabM (solve (progC ds) 100000 ds 200 {})) 100000 ds ||
    (cx && Hyd.FlowC.sizeK 100000 20000 1000000 ctxLens ds root)

/-- The check of the counted program: `rcCheckR0`, with the contexts if `cx` holds. -/
def rcCheckC (cx : Bool) (K : Kd) (ds : Array (Decl .impure)) : Bool :=
  let X := cntR K ds
  (rcCheckR 100000 eV LcnfProof.PassB.mainName (srcDs ds) X &&
    sizesB cx (srcD eV LcnfProof.PassB.mainName (srcDs ds)) LcnfProof.PassB.mainName) &&
    rcOutR LcnfProof.PassB.mainName X

/-- Without the contexts it is the old check. -/
theorem rcCheckC_off {K : Kd} {ds : Array (Decl .impure)} : rcCheckC false K ds = rcCheckR0 K ds := by
  simp [rcCheckC, rcCheckR0, rcCheckS, rcCheckT, sizesB]

/-- **The contexts only add programs.** -/
theorem rcCheckC_of_R0 {cx : Bool} {K : Kd} {ds : Array (Decl .impure)} (h : rcCheckR0 K ds = true) :
    rcCheckC cx K ds = true := by
  rw [← rcCheckC_off] at h
  simp only [rcCheckC, sizesB, Bool.false_and, Bool.or_false, Bool.and_eq_true] at h
  simp [rcCheckC, sizesB, h]

/-- The check gives the premise of `tag_levelS`. -/
theorem sizesB_ok {cx : Bool} {e : FVarId} {root : Name} {ds : List (Decl .impure)}
    (h : sizesB cx (srcD e root ds) root = true) (hr : root ∈ (srcD e root ds).map (·.name)) : SizesOK e root ds := by
  intro n v hev
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact sizes_of_flow h hr hev
  · exact Hyd.FlowC.sizeK_sound (Bool.and_eq_true_iff.1 h).2 hr hev

/-- **The gate of the module with jumps and the flag.** `cx`: the sizes are also checked with contexts. -/
def rcCheckTag (cx on lp : Bool) (K : Kd) (ds : Array (Decl .impure)) : Bool :=
  rcCheckC cx K ds && ((!on && !lp) || tagOutB on lp (cntR K ds))

/-- **From the λpure program to VeIR**, with the gate. -/
theorem veirNumT_of_pure {cx on lp : Bool} (rt : RcRt) {K : Kd} {l n : Nat}
    {ds : Array (Decl .impure)} {q : VBuilt} (hm : PureN.Eval ds n) (hw : wcheck ds = true)
    (hk : rcCheckTag cx on lp K ds = true) (hq : emitBuildT on lp K ds = some q) (hl : FewFuncs q)
    (hcost : BudgetR ds) :
    VeirNumT (mulOf (q.M rt)) on lp rt l (cntR K ds) q n ∧
      ((lp = true → MulFree rt) → VeirNumT (ovfOf (q.M rt)) on lp rt l (cntR K ds) q n) := by
  obtain ⟨h0, hL⟩ := Bool.and_eq_true_iff.1 hk
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h0
  obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.1 h1
  have h4 := h1
  simp only [rcCheckR, Bool.and_eq_true] at h4
  refine veirNumT_of_pureX rt hm hw rfl h1 (sizesB_ok h3 (srcB_sound h4.1.1).2.2.2.1) h2 ?_ hq hl hcost
  rcases Bool.or_eq_true_iff.1 hL with hL | hL
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hL
    obtain ⟨rfl, rfl⟩ := hL
    simp only [rcOutR, Bool.and_eq_true] at h2
    simp only [tagOutB, tableT, tableL, loopT_false, PureVeir.Proof.RcTag.tagT_off, Bool.and_eq_true]
    exact ⟨⟨⟨rfl, rfl⟩, h2.1.2⟩, h2.2⟩
  · exact hL

end Middle.Inline.Tag
