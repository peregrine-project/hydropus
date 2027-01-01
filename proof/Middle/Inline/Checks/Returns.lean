import Middle.Inline.Big.Returns
import Middle.Inline.Checks.Gate

/-!
# A written text returns, or it has a named cause, without a check on a built module

The theorems of `Inline/Big/Returns.lean` with `gateT` for `gateM`, and "the part builds" for `partOf`.

* `rcFrontP_shaped_returns`, `rcFrontP_shaped_returns_or`: pure-veir's `rcFrontP_returns` and `rcFrontP_returns_or` with the shapes as propositions.
* `returnsBig_shaped`, `returnsPart_shaped`, `textWholeT_returns`, `textT_returns`: the ends.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.Loop
open PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt PureVeir.Proof.RcNumR PureVeir.Proof.RcEval PureVeir.Proof.NumAlloc
open PureVeir.Proof.RcMain.Free (RunFreed)
open PureVeir.Proof.RcMain.Free.Reu (tagsRB)
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E

namespace Middle.Inline.Checks

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode

open Middle.Inline.Hyd Middle.Inline.Dir Middle.Inline.Big
open Middle.RouteRR.RcM (VBuilt FewFuncs buildC buildC_ok buildModule)
open Middle.RouteRR.Rc0 (RcRt eV)
open Middle.RouteRR.RcR (srcDs)
open PureVeir.Proof.Used (Hdl extsB keptO keepG KernelsRet kernelsRet_congr kernelsRet_keepG whole modelExt)

section
variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {on lp : Bool} {e : FVarId} {root : Name}
  {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {fc : Nat}

/-- `rcFrontP_returns` with the shapes as propositions. -/
theorem rcFrontP_shaped_returns (hT : TOK T) (hM : RcHandlers M) (hN : NumHandlers M) (hR : OwnShapedT M T) {B : Nat} (hK : EvalKernels M B)
    (hX : cntOf e root ds K = X) (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hJ : loopChk lp (tableSD false C root X) = true) (hO : rcOutL false on lp (tableSD false C root X) = true)
    (hS : ∀ fuel, RcShapedN M T (fueled fuel (tableLT false on lp (tableSD false C root X))))
    (hG : tagsRB X.dr = true) {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root List.nil = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) {a : Nat}
    (hneed : RcRet.needF (progC (srcD e root ds)) root List.nil = some a) (hroom : m.nextBase + a ≤ min B (min (2 ^ 64) m.heapLimit)) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r ∧ NLA r.1 ∧ r.1.depth = m.depth) ∨
      CountLimit X root := by
  by_cases hc : CountLimit X root
  · exact .inr hc
  · refine .inl ?_
    rcases rcFrontP_shaped (d := false) hT hM hN hR hK.runs hX h hC hJ hO hS hG hrun hinv hgl hnla with h1 | h1
    · exact h1
    · obtain ⟨r, hr⟩ := ideal_returns hT hX h hC hG hrun (Nat.lt_of_not_le hc) hinv hgl hnla hneed hroom
      obtain ⟨F, fi, fuel, n, r, hr⟩ := final_returns hT hK (loopChk_sound hJ).1 hO hnla hr
      obtain ⟨op, h2⟩ := Middle.Inline.Big.fail_of_numRtA (h1 F fi fuel n)
      rw [hr] at h2
      cases h2

/-- `rcFrontP_returns_or` with the shapes as propositions. -/
theorem rcFrontP_shaped_returns_or (hT : TOK T) (hM : RcHandlers M) (hN : NumHandlers M) (hR : OwnShapedT M T) {B : Nat} (hK : EvalKernels M B)
    (hX : cntOf e root ds K = X) (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hJ : loopChk lp (tableSD false C root X) = true) (hO : rcOutL false on lp (tableSD false C root X) = true)
    (hS : ∀ fuel, RcShapedN M T (fueled fuel (tableLT false on lp (tableSD false C root X))))
    (hG : tagsRB X.dr = true) {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root List.nil = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r ∧ NLA r.1 ∧ r.1.depth = m.depth) ∨
      Cause X (progC (srcD e root ds)) root B m := by
  cases ha : RcRet.needF (progC (srcD e root ds)) root List.nil with
  | some a =>
    by_cases hroom : m.nextBase + a ≤ min B (min (2 ^ 64) m.heapLimit)
    · exact (rcFrontP_shaped_returns hT hM hN hR hK hX h hC hJ hO hS hG hrun hinv hgl hnla ha hroom).imp_right .count
    · exact .inr (.memory a ha (Nat.lt_of_not_le hroom))
  | none =>
    refine .inr ?_
    by_cases hs : ∀ n, stopCall (progC (srcD e root ds)) n root List.nil = List.nil
    · exact .bytes ha hs
    · obtain ⟨n, hn⟩ := not_forall.1 hs
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hn
      have hreal := (stop_real (progC (srcD e root ds)) n).2.2 root List.nil s hs
      cases s with
      | pow a x => exact .pow n a x hreal.1 hreal.2 hs
      | shift a x => exact .shift n a x hreal.1 hreal.2 hs
      | big f vs => exact .big n f vs hreal hs
      | closure => exact .closure n hs
end

/-- `whole_eval` with `UsedP`. -/
theorem whole_evalP {ctx ctx' : WfIRContext OpCode} {K : List ByteArray} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} {al fr : Hdl} {B : Nat}
    (hu : UsedP K M M') (h : extsB M = true) (hK : KernelsRet (keptO K (interpretSym M')) B) :
    EvalKernels (whole K (modelExt al fr) M M') B :=
  have h := kernelsRet_congr (fun _ hn => whole_kernelP (al := al) (fr := fr) hu h hn) (kernelsRet_keepG hK)
  ⟨h.runs, h.add, h.sub, h.mul, h.shift, h.bit⟩

/-- **`Route.returnsBig` without the shape checks.** -/
theorem returnsBig_shaped {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q : VBuilt} {n : Nat}
    (hd : r.direct = false) (hm : PureN.Eval ds n) (hw : wcheck ds = true)
    (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
    (hg : gateT r ds C = true) : r.ReturnsBig ds q n := by
  intro L μ hμ B hK
  obtain ⟨k, hr⟩ := source_run hm hw hk
  obtain ⟨s1, s2⟩ := shapes_of_gate hk hq hg (M := q.M L.rt) rfl
  have P := facts hq hl (gateT_linked hq hg) 0 L
  obtain ⟨m1, m2, m3⟩ := start_facts hq hl L hμ
  simp only [gateT, tableB, tableOn, hd, Bool.and_eq_true] at hg s2
  exact rcFrontP_shaped_returns_or (on := r.natTag) (lp := r.loops) ⟨tm_ptr, tm_int⟩ P.handlers P.numHandlers s1 hK rfl
    (Middle.RouteRR.RcR.rcCheckR0_parts hk).1 P.emitted hg.1.1.1.2 hg.1.1.2 s2 hg.1.2 hr m1 m2 m3

/-- **`Route.returnsPart` without the shape checks and without `partB`.** -/
theorem returnsPart_shaped {r : Route} {ds : Array (Decl .impure)} {C : Compiled} {q q' : VBuilt} {n : Nat}
    (hd : r.direct = false) (hm : PureN.Eval ds n) (hw : wcheck ds = true)
    (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
    (hg : gateT r ds C = true) (hq' : buildC (partC q.C) = some q') : r.ReturnsPart ds q q' n := by
  intro L μ hμ B hK
  obtain ⟨k, hr⟩ := source_run hm hw hk
  obtain ⟨s1, s2⟩ := shapes_of_gate hk hq hg (M := Used.wholeP (partNames q.C) (bare q) (L.M q')) rfl
  obtain ⟨hC', hb'⟩ := buildC_ok hq'
  have hlk : extsB (bare q) = true := extsB_of_linked (gateT_linked hq hg)
  have hb'' : buildModule (pruneMod partRoots q.C.module) = some q'.b := by rw [hC'] at hb'; exact hb'
  have hU : UsedP (partNames q.C) (bare q) (L.M q') := part_same (emitBig_built hq).2 hb''
  have hO : Used.onlyB (partNames q.C) (L.M q') = true := part_onlyB hb''
  have hroot : E2E.rootSym ∈ partNames q.C :=
    List.mem_map.2 ⟨mangle (nameStr LcnfProof.PassB.mainName), usedNames_roots partRoots _ _ (by simp [partRoots]), rfl⟩
  obtain ⟨m1, m2, m3, m4⟩ := hμ.facts (fun l => by
    have h1 := Middle.RouteRR.RcM.build_nextBase hb' (M := L.M q') rfl rfl l
    have h2 : q'.C.module.funcs.length ≤ q.C.module.funcs.length := by rw [hC']; exact List.length_filter_le _ _
    unfold FewFuncs at hl
    show (MemoryState.ofModule (L.M q') l).nextBase < 2 ^ 64
    omega) hO
  simp only [gateT, tableB, tableOn, hd, Bool.and_eq_true] at hg s2
  exact (rcFrontP_shaped_returns_or (M := Used.wholeP (partNames q.C) (bare q) (L.M q')) (on := r.natTag) (lp := r.loops) ⟨tm_ptr, tm_int⟩
    (Used.whole_rc hlk (L.keptP q').alloc (L.keptP q').free) (Used.whole_num hlk (L.keptN q').alloc (L.keptN q').free) s1
    (whole_evalP hU hlk hK) rfl (Middle.RouteRR.RcR.rcCheckR0_parts hk).1 (emitBig_emitR hq) hg.1.1.1.2 hg.1.1.2 s2 hg.1.2 hr m1 m2 m3).imp_left
    (part_runP hU hroot m4)

/-- **A written text of the whole module returns, or it has a named cause.** -/
theorem textWholeT_returns {r : Route} {ds : Array (Decl .impure)} {txt : String} {n : Nat}
    (hd : r.direct = false) (hm : PureN.Eval ds n) (hw : wcheck ds = true) (h : textWholeT r ds = .ok txt) :
    ∃ C q, r.emitBig ds = some (C, q) ∧ txt = q.C.module.print ∧ r.ReturnsBig ds q n := by
  obtain ⟨hk, C, q, hq, hl, hg, ht⟩ := bigTextT_ok h
  exact ⟨C, q, hq, (printT_ok (emitBig_built hq).2 ht).1, returnsBig_shaped hd hm hw hk hq hl hg⟩

/-- **A written text returns, or it has a named cause.** -/
theorem textT_returns {r : Route} {ds : Array (Decl .impure)} {txt : String} {n : Nat}
    (hd : r.direct = false) (hm : PureN.Eval ds n) (hw : wcheck ds = true) (h : textT r ds = .ok txt) :
    ∃ C q q', r.emitBig ds = some (C, q) ∧ buildC (partC q.C) = some q' ∧ txt = q'.C.module.print ∧ r.ReturnsPart ds q q' n := by
  obtain ⟨hk, C, q, hq, hl, hg, ht⟩ := bigTextT_ok h
  split at ht
  · cases ht
  · rename_i q' hq'
    exact ⟨C, q, q', hq, hq', (printT_ok (buildC_ok hq').2 ht).1, returnsPart_shaped hd hm hw hk hq hl hg hq'⟩

end Middle.Inline.Checks
