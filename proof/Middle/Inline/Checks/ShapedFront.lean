import Middle.Inline.Big.ArrRt
import Middle.Inline.Checks.Own

/-!
# pure-veir's front theorem for numbers of any size, with the shapes as propositions

`rcFrontP_shaped` is pure-veir's `rcFrontP_big` with two propositions in place of two checks: `OwnShapedT` for `ownShapesB`, and the shapes of the functions
that the model runs (`RcShapedN`) for `rcParsedL`. The lemmas before it are those of pure-veir with `OwnShapedT` as the premise.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E (Tm)
open Middle.RouteRR.RcM
open Lean Lean.Compiler.LCNF EraseProof
open PureVeir.Impure PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcRlink PureVeir.Proof.Ren PureVeir.Proof.Loop
open PureVeir.Proof.NumAlloc PureVeir.Proof.Arena PureVeir.Proof.RcTag
open PureVeir.Proof.Mpn (KernelRuns kernelNames)
open PureVeir.Proof.Mpn.Cnt (cntStart)
open PureVeir.Proof.RcMain.Free (cntMode cntRep RtCnt FreeBigOK RunFreed)
open PureVeir.Proof.RcMain.Free.Reu (tagsRB)
open Middle.Inline.Big

namespace Middle.Inline.Checks

attribute [local instance] cntStart cntMode

open PureVeir.Proof.Mpn.Cnt PureVeir.Proof.RcMain.Free.CntLink
open PureVeir.Proof.Mpn (layer checkedRun checkRes_iff mask_of moduleKernels baseOracle)

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}

/-- `moduleCnt_own_mask` with `OwnShapedT` for `ownShapesB`. -/
theorem moduleCnt_own_mask' (hT : TOK T) (hN : NumHandlers M) (hR : OwnShapedT M T) (F : Nat) :
    OwnLe M T (moduleCnt M T F) := by
  obtain ⟨pa, hP⟩ := hT.ptr
  have hb : OwnLe M T (baseOracleC (objK (cntKernels M T))) := by
    intro s a m r h
    unfold baseOracleC at h
    split at h
    · rename_i hs; subst hs
      show maskOracle M T ownTy (ownSym (sym "pg_free")) a m = .ok r
      rw [ownSym_sym]
      refine mask_of ((hN.free a m).trans h) fun t ht => ?_
      rw [show ownTy (sym (ownName "pg_free")) = some .ptr by decide +kernel] at ht
      cases ht; exact pgFree_conf hT h
    split at h
    · rename_i hk
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hk
      obtain ⟨k1, k2⟩ := arr_own n hn
      obtain ⟨h1, h2⟩ := checkRes_iff.mp (arrK_ok (objK_iff.mp h).1)
      show maskOracle M T ownTy (ownSym (sym n)) a m = .ok r
      rw [ownSym_sym, k1]
      refine mask_of h1 fun t ht => ?_
      rw [k2] at ht
      cases ht; exact h2
    · unfold baseOracle at h
      split at h
      · rename_i hs; subst hs
        show maskOracle M T ownTy (ownSym (sym "pg_alloc")) a m = .ok r
        rw [ownSym_sym]
        refine mask_of ((hN.alloc a m).trans h) fun t ht => ?_
        rw [show ownTy (sym (ownName "pg_alloc")) = some .ptr by decide +kernel] at ht
        cases ht; exact pgAlloc_conforms hP h
      · split at h
        · rename_i hk
          obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hk
          obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kernel_own n hn
          obtain ⟨h1, h2⟩ := checkRes_iff.mp (arrK_ok (objK_iff.mp h).1)
          show maskOracle M T ownTy (ownSym (sym n)) a m = .ok r
          rw [ownSym_sym, k1]
          refine mask_of h1 fun t ht => ?_
          rw [ownTy, ite_eq_right (Arena.sym_ne k2), ite_eq_right (Arena.sym_ne k3), cntTy, ite_eq_right (Arena.sym_ne k4),
            ite_eq_right (Arena.sym_ne k5), ite_eq_right (not_arr k6), ite_eq_left hk] at ht
          cases ht; exact h2
        · cases h
  have hl : ∀ fn ∈ cntFns, ownSym (sym fn.name) = sym fn.name ∧ ownTy (sym fn.name) = some fn.ret ∧
      Mpn.noIndFn fn = true ∧ FuncLinkMask M T ownTy (ownFn fn) := fun fn hf =>
    ⟨by rw [ownSym_sym, ownFns_names fn hf], ownFns_ty fn hf, cntFns_noInd fn hf,
      funcLinkMask_of_shaped (hR (ownFn fn) (List.mem_map_of_mem hf))⟩
  exact layer_own (F := F) (layer_own (F := F) (layer_own (F := F) (layer_own (F := F)
    (recRuntimeC_ind (F := F) (P := fun c => OwnLe M T c)
      (layer_own (F := F) hb limbFnsC fun fn h => hl fn (by simp [cntFns, h]))
      (fun _ hc => layer_own (F := F) hc recFnsC fun fn h => hl fn (by simp [cntFns, h])) F) midFnsC
    fun fn h => hl fn (by simp [cntFns, h])) mulFnsC
    fun fn h => hl fn (by simp [cntFns, h])) bigFnsC fun fn h => hl fn (by simp [cntFns, h]))
    glFnsC fun fn h => hl fn (by simp [cntFns, h])

/-- `numRt_below` with `OwnShapedT`. -/
theorem numRt_below' (hT : TOK T) (hN : NumHandlers M) (hR : OwnShapedT M T) (F : Nat) : BelowRt M T (numRt M T F) := by
  have hget : ∀ {s a m r}, numRt M T F s a m = .ok r → ∃ q ∈ rtDecls, q.1 = s ∧ a.size = q.2.params.length ∧
      maskOracle M T ownTy s a m = .ok r := by
    intro s a m r h
    unfold numRt rtN at h
    split at h
    · rename_i hs
      obtain ⟨q, hq, rfl⟩ := hs
      refine ⟨q, hq, rfl, ?_, ?_⟩
      · obtain ⟨fn, hfn, h1, h2⟩ := rtDecls_fns q hq
        rw [← h2]
        exact moduleCnt_fit F fn hfn a m r (by rw [h1]; exact h)
      · have h1 : maskOracle M T ownTy (ownSym q.1) a m = .ok r := moduleCnt_own_mask' hT hN hR F _ _ _ _ h
        obtain ⟨n, hn, ho⟩ := rtDecls_own q hq
        rwa [hn, ownSym_sym, ho, ← hn] at h1
    · cases h
  refine ⟨fun s ps t a m r hs h => ?_, fun s v m r h => ?_, fun s m r h => ?_, fun s a m r h3 h => ?_⟩
  · obtain ⟨q, hq, rfl, -, h1⟩ := hget h
    refine ⟨mask_oracleLe M T ownTy _ _ _ _ h1, mask_conforms M T ownTy _ _ _ _ _ _ ?_ h1⟩
    unfold sgExt at hs
    rw [ite_eq_right (rtDecls_uns q hq)] at hs
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hs
    obtain ⟨e, he, -, rfl⟩ := hs
    obtain ⟨hem, hes⟩ := find?_some_mem he
    simp only [beq_iff_eq] at hes
    rw [← hes]; exact ownTy_ext e hem
  · obtain ⟨q, hq, rfl, h2, h1⟩ := hget h
    exact ⟨mask_oracleLe M T ownTy _ _ _ _ h1,
      mask_conforms M T ownTy _ _ _ _ _ _ (rtDecls_ty1 q hq (by simpa using h2.symm)) h1⟩
  · obtain ⟨q, hq, rfl, h2, -⟩ := hget h
    exact rtDecls_pos q hq (by simpa using h2.symm)
  · obtain ⟨q, hq, rfl, h2, -⟩ := hget h
    have := rtDecls_two q hq
    omega

open PureVeir.Proof.RcNumR

open Middle.Inline.Big (IsRtA rtNA numRtA arrCalls_stub stub_mem numRtA_nla rtNA_resp rtCnt_rtNA)
open PureVeir (ArrCall arrCalls)
open PureVeir.Proof.Mpn (guardOracle okOrFail_guard checkedRun_ok)

/-- The results at the stubs are typed results of the module. -/
theorem stub_below' (hT : TOK T) (hN : NumHandlers M) (hR : OwnShapedT M T) (F : Nat) {A : ArrCall} (hA : A ∈ arrCalls)
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue} (h : moduleCnt M T F (sym A.sym) a m = .ok r) :
    a.size = A.args.length ∧ interpretSym M (sym A.sym) a m = .ok r ∧ RsConform T .ptr r.2 := by
  obtain ⟨-, -, hn, ht, -, -⟩ := arrCalls_stub A hA
  have h1 : maskOracle M T ownTy (ownSym (sym A.sym)) a m = .ok r := moduleCnt_own_mask' hT hN hR F _ _ _ _ h
  rw [ownSym_sym, hn] at h1
  refine ⟨?_, mask_oracleLe M T ownTy _ _ _ _ h1, mask_conforms M T ownTy _ _ _ _ _ _ ht h1⟩
  have := moduleCnt_fit F _ (stub_mem hA) a m r h
  simpa [Prim.Arr.stubFn] using this

/-- `numRtA_below` with `OwnShapedT`. -/
theorem numRtA_below' (hT : TOK T) (hN : NumHandlers M) (hR : OwnShapedT M T) (F : Nat) : BelowRt M T (numRtA M T F) := by
  have B := numRt_below' hT hN hR F
  have old : ∀ {s a m r}, IsRt s → moduleCnt M T F s a m = .ok r → numRt M T F s a m = .ok r := fun hs h => by
    unfold numRt; rw [rtN_eq hs]; exact h
  have key : ∀ {s a m r}, numRtA M T F s a m = .ok r → IsRtA s ∧ moduleCnt M T F s a m = .ok r := fun {s a m r} h => by
    unfold numRtA rtNA at h
    split at h
    · rename_i hs; exact ⟨hs, h⟩
    · cases h
  refine ⟨fun s ps t a m r hs h => ?_, fun s v m r h => ?_, fun s m r h => ?_, fun s a m r h3 h => ?_⟩ <;>
    obtain ⟨hs' | ⟨A, hA, rfl⟩, h⟩ := key h
  · exact B.dir s ps t a m r hs (old hs' h)
  · obtain ⟨-, h1, h2⟩ := stub_below' hT hN hR F hA h
    have e : t = .ptr := (arrCalls_stub A hA).2.2.2.2.1 _ hs
    exact ⟨h1, e ▸ h2⟩
  · exact B.ind s v m r (old hs' h)
  · exact (stub_below' hT hN hR F hA h).2
  · exact B.args s m r (old hs' h)
  · have := (stub_below' hT hN hR F hA h).1
    have := (arrCalls_stub A hA).1
    simp at *; omega
  · exact B.args3 s a m r h3 (old hs' h)
  · have := (stub_below' hT hN hR F hA h).1
    have := (arrCalls_stub A hA).2.1
    omega

/-- `linked_numRtA` with `OwnShapedT`. -/
theorem linked_numRtA' {lp : Bool} (hT : TOK T) (hN : NumHandlers M) (hR : OwnShapedT M T) (hK : KernelRuns (interpretSym M)) (F : Nat) :
    LinkedRt M T lp (numRtA M T F) := by
  refine ⟨numRtA_below' hT hN hR F, numRtA_nla F, rtNA (guardOracle (cntRuntime (checkedRun T) T F idealK)),
    .inl (rtNA_resp (cntRuntime_resp (cntKernels_runs hK) (cntKernels_arr M T) F)),
    rtCnt_rtNA (rtCnt_cntRuntime (checkedRun_ok T) hT.int hT.ptr F idealK_runs idealK_arrRuns), ?_⟩
  intro m e n hc
  unfold rtNA
  rw [ite_eq_left (.inl isRt_big)]
  exact okOrFail_guard.mpr fun _ => cntRuntime_freeOK (checkedRun_ok T) hT.ptr F idealK m e n hc

variable {on lp d : Bool} {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {fc : Nat}

/-- **`rcFrontP_big` with the shapes as propositions**: `hR` and `hS` in place of `ownShapesB` and `rcParsedL`. -/
theorem rcFrontP_shaped (hT : TOK T) (hM : RcHandlers M) (hN : NumHandlers M) (hR : OwnShapedT M T)
    (hK : KernelRuns (interpretSym M)) (hX : cntOf e root ds K = X)
    (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hJ : loopChk lp (tableSD d C root X) = true) (hO : rcOutL false on lp (tableSD d C root X) = true)
    (hS : ∀ fuel, RcBlink.RcShapedN M T (fueled fuel (tableLT false on lp (tableSD d C root X))))
    (hG : tagsRB X.dr = true) {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root List.nil = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r ∧ NLA r.1 ∧
      r.1.depth = m.depth) ∨
    ∀ F fi fuel n, ∃ op, knotP (numRtA M T F) T fi (fueled (fuel + 4) (tableLT false on lp (tableSD d C root X))) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  have hL : ∀ F, LinkedRt M T lp (numRtA M T F) := linked_numRtA' hT hN hR hK
  have h0 := h
  simp only [rcCheckR, Bool.and_eq_true] at h0
  obtain ⟨-, n1, n2, n3, n4⟩ := rootR h0.1.2
  rcases two_ways (M := M) (m := m) (P := fun r => RunFreed m.objects.size k r ∧ NLA r.1 ∧ r.1.depth = m.depth)
      (ι := Nat × Nat × Nat × Nat) (fun i => by
    rcases plain_level hT hM (hL i.1) (loopChk_sound hJ).1 hO hS (noBigSD h0.1.2 C) (by simp [sgRt, n1, n2, n3, n4]) hnla
      (fun rt' hC' hF => endsP hT hC' hF hX h hC hG hrun hinv hgl) i.2.1 i.2.2.1 i.2.2.2 with h | ⟨r, hr, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨r, hr, h1, h2, knotP_nla (hL i.1).nla _ _ _ _ _ _ hr hnla⟩) with h | h
  · exact .inl h
  · exact .inr fun i fi fuel n => h (i, fi, fuel, n)

end Middle.Inline.Checks
