import Middle.Inline.Dir.Defs
import Middle.Inline.Dir.Knot

/-!
# The module with direct calls of closures: from λpure to VeIR

`Tag/Link.lean` for the module `modD d on lp C = natTag on (loopMod lp (dirMod d applyRCLit inlineDec C))`, where `C` is the output
of the emitter with reset and reuse. With `d = false` it is the module of that file.

* `dirD_freed`: the run of the functions of the emitted program with direct calls frees everything (`Knot.lean`).
* `shaped_dir`, `dir_levelS`: the shapes of the built module and one level of its knot.
* **`veirNumK_of_pure`**: from the λpure program to VeIR, with the gate `rcCheckDir`. The premises are those of `veirNumT_of_pure`.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.Loop
open PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.RcTag (tagT tagOKT natTag_funcs)
open PureVeir.Proof.Dir (padC padC_le dirMod_keep dirMod_on dirMod_off)
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open Middle.M4 Middle.EmitWf

namespace Middle.Inline.Dir

open Middle.Inline.Hyd Middle.Inline.Tag
open Middle.RouteRR.Rc0 (RcRt eV srcDs)
open Middle.RouteRR.RcM (VBuilt buildC buildC_ok buildModule Built FewFuncs heap_of_few interp_of_levels
  handlers_of_decls allocDecl callTy_tyFor callTy_decN typed_mem)
open Middle.RouteRR.RcR (cntR rcCheckR0 rcCheckX BudgetR callDecl_srcB decls_reuse)

theorem emitBuildD_ok {d on lp : Bool} {K : Kd} {ds : Array (Decl .impure)} {q : VBuilt}
    (h : emitBuildD d on lp K ds = some q) : ∃ C, emitR eV LcnfProof.PassB.mainName (srcDs ds) K = .ok C ∧
      noMulB C = true ∧ q.C = modD d on lp C ∧ buildModule (modD d on lp C).module = some q.b := by
  unfold emitBuildD at h
  split at h
  · rename_i C hC
    split at h
    · rename_i hn
      obtain ⟨h1, h2⟩ := buildC_ok h
      exact ⟨C, hC, hn, h1, by rw [← h1]; exact h2⟩
    · cases h
  · cases h

variable {d on lp : Bool} {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {C : Compiled}

/-! ## The functions that the pass leaves alone -/

/-- A runtime function of the emitted program is no companion. -/
theorem isClo_rc (hX : cntOf e root ds K = X) (h : cntGate root X = true) (hC : emitR e root ds K = .ok C) {s : String}
    (hs : s ∈ rcNames) : isClo C s = false := by
  obtain ⟨-, hcl⟩ := emit_linkRC hX h hC
  have hfr := rcFragR_sound (cntGate_sound h).frag
  cases hi : isClo C s with
  | false => rfl
  | true =>
    obtain ⟨g, hg, he⟩ := (hcl s).1 (isClo_iff.1 hi)
    exact absurd (he ▸ hs) (hfr.names _
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))).1

/-- The declarations of the runtime stay in the module. -/
theorem decls_dir (hX : cntOf e root ds K = X) (h : cntGate root X = true) (hC : emitR e root ds K = .ok C)
    (hd : allocDecl ∈ C.module.funcs ∧ freeExtern ∈ C.module.funcs) :
    allocDecl ∈ (dirC d C).module.funcs ∧ freeExtern ∈ (dirC d C).module.funcs :=
  ⟨dirMod_keep hd.1 (by decide) (isClo_rc hX h hC (by decide)),
    dirMod_keep hd.2 (by decide) (isClo_rc hX h hC (by decide))⟩

/-- A companion that the pass reads has a block, and it keeps its name. -/
theorem dirClo?_some {p : Nat → Nat} {f g : MFunc} (h : dirClo? p f = some g) : g.name = f.name ∧ f.blocks ≠ [] := by
  unfold dirClo? at h
  split at h
  · rename_i b hb
    refine ⟨?_, by rw [hb]; simp⟩
    split at h
    · split at h
      · cases h
      · split at h <;> cases h <;> rfl
    · cases h
  · cases h

/-- The pass defines no function under the name of the linked multiplication. -/
theorem noMulB_dir (hn : noMulB C = true) : noMulB (dirC d C) = true := by
  cases hd : d && dirOK C with
  | false => unfold dirC; rw [dirMod_off hd]; exact hn
  | true =>
    unfold noMulB dirC
    rw [dirMod_on hd, List.all_map, List.all_eq_true]
    intro f hf
    have h1 := List.all_eq_true.1 hn f hf
    simp only [Function.comp_apply]
    split
    · have h2 : (inlineDec (applyDir (padC C) applyRCLit)).name = "pg_apply_1" := inlineDec_name _
      rw [h2]; rfl
    · unfold dirFn
      split
      · cases hg : dirClo? (padC C) f with
        | none => exact h1
        | some g =>
          obtain ⟨h2, h3⟩ := dirClo?_some hg
          simp only [Option.getD_some, h2]
          simp only [Bool.or_eq_true, List.isEmpty_iff, h3, or_false] at h1
          simp [h1]
      · exact h1

/-! ## The shapes of the built module -/

/-- **The shapes of the built module.** -/
theorem shaped_dir {b : Built} (hb : buildModule (modD d on lp C).module = some b) {M : ModuleEnv b.ctx}
    (hM : M.functions = b.functions) (hX : cntOf e root ds K = X) (h : cntGate root X = true)
    (hC : emitR e root ds K = .ok C) (hty0 : typedRC (fueled 0 (tagT on (loopT lp (tableID d C root X)))) = true)
    (hne : ((tagT on (loopT lp (tableID d C root X))).all fun q => !q.2.blocks.isEmpty) = true) (fuel : Nat) :
    RcShapedN M E2E.Tm (fueled fuel (tagT on (loopT lp (tableID d C root X)))) := by
  obtain ⟨hl, hi, hd⟩ := dir_linkS (d := d) hX h hC (applyFnRC_eq (progFull ds))
  have hty : typedRC (fueled fuel (tagT on (loopT lp (tableID d C root X)))) = true := by rw [typedRC_fueled]; exact hty0
  have hmem : ∀ {f : MFunc}, f ∈ (dirC d C).module.funcs →
      tagF on (loopFnIf lp f) ∈ (modD d on lp C).module.funcs := fun hf => by
    unfold modD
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
  exact RouteRR.RcM.build_shaped hb hM (hmem (hl q₃ hq₃)) (by simpa using hbd) (callTy_tyFor hc)

/-! ## The run -/

/-- **The run of the functions of the emitted program with direct calls**, over any linked multiplication: `knotR_freed`. -/
theorem dirD_freed {T : MTy → TypeAttr} (R : OvfRt) (hT : TOK T) (hX : cntOf e root ds K = X)
    (h : cntGate root X = true) (hC : emitR e root ds K = .ok C)
    (hO : ((tableSD d C root X).all fun q => inlOK q.2) = true) {n₀ k : Nat}
    (hrun : callDecl (progR X.dr X.ss) n₀ root List.nil = .ok (.num k))
    (hcost : costF (progR X.dr X.ss) root List.nil < 2 ^ 32)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (fi fuel n : Nat) :
    OkOrFail (@knotRCN R T fi (fueled (fuel + 4) (tableID d C root X)) n (sym (mangle (nameStr root))) #[] m)
      (RunFreed k m) := by
  have G := cntGate_sound h
  have hcomp := (emit_linkR hX h hC).1
  have hbig := noBigSD (d := d) h C
  obtain ⟨pa, hTp⟩ := hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  unfold tableID
  unfold tableSD at hO hbig ⊢
  split at hO
  · rename_i hd
    simp only [hd, ite_true] at hbig ⊢
    have hf := (letI : OvfRt := R
      rcMainD_num_freed_emit (padC_le C) hT8 hT32 hT16 hT64 hTp fi fuel G.frag hcomp hO hbig G.root_decl G.root_ar hrun
        hcost hinv hgl hnla n)
    rw [inlFns_fueled] at hf
    exact hf
  · rename_i hd
    simp only [hd] at hbig ⊢
    have hf := (letI : OvfRt := R
      rcMainR_num_freed_emit hT8 hT32 hT16 hT64 hTp fi fuel G.frag hcomp hO hbig G.root_decl
        G.root_ar hrun hcost hinv hgl hnla n)
    rw [inlFns_fueled] at hf
    exact hf

/-- **The run of the functions of the module**: `tag_freed`. -/
theorem dir_freed {T : MTy → TypeAttr} {f₁ f₂ : MemFn}
    (hf : Resp (@ovfRt ⟨f₁⟩) (@ovfRt ⟨f₂⟩) ∨ (lp = false ∧ f₁ = f₂)) (hT : TOK T)
    (hX : cntOf e root ds K = X) (h : cntGate root X = true) (hC : emitR e root ds K = .ok C)
    (hO : ((tableSD d C root X).all fun q => inlOK q.2) = true) (hL : loopOKT lp (tableID d C root X) = true)
    (ht : tagOKT on (loopT lp (tableID d C root X)) = true) {n₀ k : Nat}
    (hrun : callDecl (progR X.dr X.ss) n₀ root List.nil = .ok (.num k))
    (hcost : costF (progR X.dr X.ss) root List.nil < 2 ^ 32)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (fi fuel n : Nat) :
    OkOrFail (@knotRCN ⟨f₁⟩ T fi (fueled (fuel + 4) (tagT on (loopT lp (tableID d C root X)))) n
      (sym (mangle (nameStr root))) #[] m) (RunFreed k m) := by
  refine tagT_okOrFail ht ?_
  rcases hf with hf | ⟨rfl, rfl⟩
  · refine loop_freed hf hL hnla (fuel + 4) n fun g n hle => ?_
    obtain ⟨g, rfl⟩ : ∃ j, g = j + 4 := ⟨g - 4, by omega⟩
    exact dirD_freed ⟨f₂⟩ hT hX h hC hO hrun hcost hinv hgl hnla fi g n
  · rw [loopT_false]
    exact dirD_freed ⟨f₁⟩ hT hX h hC hO hrun hcost hinv hgl hnla fi fuel n

/-- **One level of the knot of the module**: `tag_levelS`. -/
theorem dir_levelS {f₁ f₂ : MemFn} {fc : Nat} {b : Built} {M : ModuleEnv b.ctx}
    (hb : buildModule (modD d on lp C).module = some b) (hMf : M.functions = b.functions)
    (hM : RcHandlers M) (hle : ∀ a m, RefR Eq (@ovfRt ⟨f₁⟩ a m) (@ovfRt (ovfOf M) a m))
    (hmul : Resp (@ovfRt ⟨f₁⟩) (@ovfRt ⟨f₂⟩) ∨ (lp = false ∧ f₁ = f₂)) (hX : cntOf e root ds K = X)
    (h : rcCheckR fc e root ds X = true) (hz : SizesOK e root ds) (hC : emitR e root ds K = .ok C)
    (hO : ((tableSD d C root X).all fun q => inlOK q.2) = true)
    (hL : loopOKT lp (tableID d C root X) = true) (ht : tagOKT on (loopT lp (tableID d C root X)) = true)
    (hty0 : typedRC (fueled 0 (tagT on (loopT lp (tableID d C root X)))) = true)
    (hne : ((tagT on (loopT lp (tableID d C root X))).all fun q => !q.2.blocks.isEmpty) = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root List.nil = .ok (.num k)) (hcost : BudgetS e root ds)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (fi fuel n : Nat) :
    OkOrFail (@knotRCN ⟨f₁⟩ E2E.Tm fi (fueled (fuel + 4) (tagT on (loopT lp (tableID d C root X)))) n
        (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed k m r := by
  have hT : TOK E2E.Tm := ⟨tm_ptr, tm_int⟩
  have h1 := h
  simp only [rcCheckR, Bool.and_eq_true] at h1
  obtain ⟨b', hb'⟩ := hz _ _ (callDecl_srcD h1.1.1 hrun)
  obtain ⟨⟨m₁, h2⟩, h3⟩ := counted_run h hrun hb'
  have hg := h1.1.2
  have hf := dir_freed (T := E2E.Tm) (on := on) hmul hT hX hg hC hO hL ht h2 (Nat.lt_of_le_of_lt h3 (hcost _ _ hb'))
    hinv hgl hnla fi fuel n
  have G := cntGate_sound hg
  have hbig := noBigSD (d := d) hg C
  have hno : NoBig (fueled (fuel + 4) (tagT on (loopT lp (tableID d C root X)))) := by
    refine PureVeir.Proof.RcTag.noBig_tagT fun q hq => ?_
    obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq
    obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hq₁
    obtain ⟨q₃, hq₃, rfl⟩ := List.mem_map.1 hq₂
    simpa using List.all_eq_true.1 hbig q₃ hq₃
  rcases hf with hf | ⟨r, hr, hq⟩
  · exact .inl hf
  · refine .inr ⟨r, hr, ?_, hq⟩
    have hr' := (knotRCN_mul (T := E2E.Tm) (fi := fi) (R₁ := ⟨f₁⟩) (R₂ := ovfOf M) hle _ n _ _ _).eq_of_ok hr
    have hty : typedRC (fueled (fuel + 4) (tagT on (loopT lp (tableID d C root X)))) = true := by
      rw [typedRC_fueled]; exact hty0
    have hs : sgRt (sym (mangle (nameStr root))) = none := by
      obtain ⟨d, hd, he⟩ := List.mem_map.1 G.root_decl
      obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound
        ((rcFragR_sound G.frag).names _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))).1
      rw [he] at n1 n2 n3 n4
      simp [sgRt, n1, n2, n3, n4]
    obtain ⟨rt, hrt⟩ := (letI : OvfRt := ovfOf M; knotRCN_nullary hty hs hr')
    exact (knotRCN_le_interp hT hM hty (shaped_dir hb hMf hX hg hC hty0 hne (fuel + 4)) hno fi n hrt (a := #[])
      trivial hr').1

/-! ## From λpure to VeIR -/

/-- **From the λpure program to VeIR**, for the emitted program `C` and the counted program `X`, if the sizes agree:
`veirNumT_of_pureX`. -/
theorem veirNumK_of_pureX (rt : RcRt) {fc l n : Nat} {ds : Array (Decl .impure)} {q : VBuilt}
    (hm : PureN.Eval ds n) (hw : wcheck ds = true) (hX : cntR K ds = X) (hk : rcCheckR fc eV LcnfProof.PassB.mainName (srcDs ds) X = true)
    (hz : SizesOK eV LcnfProof.PassB.mainName (srcDs ds))
    (hC : emitR eV LcnfProof.PassB.mainName (srcDs ds) K = .ok C) (hL : dirOutB d on lp C X = true)
    (hq : emitBuildD d on lp K ds = some q) (hl : FewFuncs q) (hcost : BudgetR ds) :
    VeirNumK (mulOf (q.M rt)) (tableTD d on lp C X) rt l q n ∧
      ((lp = true → MulFree rt) → VeirNumK (ovfOf (q.M rt)) (tableTD d on lp C X) rt l q n) := by
  obtain ⟨k, hk'⟩ := hm
  obtain ⟨k', hr⟩ := evalDecl_wrap_num hw hk'
  obtain ⟨C', hC', hn, hqC, hb⟩ := emitBuildD_ok hq
  cases hC.symm.trans hC'
  have h1 := hk
  simp only [rcCheckR, Bool.and_eq_true] at h1
  simp only [dirOutB, Bool.and_eq_true] at hL
  have hb' : buildModule q.C.module = some q.b := by rw [hqC]; exact hb
  have hheap := ofModule_ok (q.M rt) l (heap_of_few hb' hl rt l)
  have hM := handlers_of_decls hb (decls_tag (decls_dir (d := d) hX h1.1.2 hC (decls_reuse hX h1.1.2 hC)))
    (M := q.M rt) rfl rt.alloc rt.free
  have key : ∀ {f₁ f₂ : MemFn}, (∀ a m, RefR Eq (@ovfRt ⟨f₁⟩ a m) (@ovfRt (ovfOf (q.M rt)) a m)) →
      Resp (@ovfRt ⟨f₁⟩) (@ovfRt ⟨f₂⟩) ∨ (lp = false ∧ f₁ = f₂) →
      VeirNumK ⟨f₁⟩ (tableTD d on lp C X) rt l q n := fun h₁ h₂ =>
    interp_of_levels fun fi fuel lv => dir_levelS hb rfl hM h₁ h₂ hX hk hz hC hL.1.1.2 hL.1.1.1.1 hL.1.1.1.2 hL.1.2 hL.2
      (callDecl_srcB h1.1.1 hr) hcost hheap.1 hheap.2 (nla_ofModule (q.M rt) l) fi fuel lv
  refine ⟨key (pureMul_ref _) (.inl (pureMul_resp _)), fun hmul => ?_⟩
  cases lp with
  | true => exact key (fun _ _ => RefR.refl _) (.inl (frameFree_of_rtT (hmul rfl) hb' hqC (noMulB_dir hn)))
  | false => exact key (fun _ _ => RefR.refl _) (.inr ⟨rfl, rfl⟩)

/-- **From the λpure program to VeIR, with direct calls of closures**, with the gate `rcCheckDir`. -/
theorem veirNumK_of_pure {cx : Bool} (rt : RcRt) {l n : Nat} {ds : Array (Decl .impure)} {q : VBuilt} (hm : PureN.Eval ds n)
    (hw : wcheck ds = true) (hk : rcCheckDir cx on lp K ds = true)
    (hC : emitR eV LcnfProof.PassB.mainName (srcDs ds) K = .ok C) (hq : emitBuildD true on lp K ds = some q)
    (hl : FewFuncs q) (hcost : BudgetR ds) :
    VeirNumK (mulOf (q.M rt)) (tableTD true on lp C (cntR K ds)) rt l q n ∧
      ((lp = true → MulFree rt) → VeirNumK (ovfOf (q.M rt)) (tableTD true on lp C (cntR K ds)) rt l q n) := by
  obtain ⟨h0, hL⟩ := Bool.and_eq_true_iff.1 hk
  obtain ⟨h1, -⟩ := Bool.and_eq_true_iff.1 h0
  obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.1 h1
  have h4 := h1
  simp only [rcCheckR, Bool.and_eq_true] at h4
  rw [hC] at hL
  exact veirNumK_of_pureX rt hm hw rfl h1 (sizesB_ok h3 (srcB_sound h4.1.1).2.2.2.1) hC hL hq hl hcost

end Middle.Inline.Dir
