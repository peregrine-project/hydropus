import Hydropus.IO.ReturnsModel

/-!
# The model of the module returns with the ideal kernels, those on arrays too

pure-veir's ideal run-time functions below `B` (`idealB`) have no kernel on arrays: a call of one fails there. Here they have them.

* `ArrReturns M B`: the kernels on arrays return a word, on good arguments in memories whose addresses end below `B`. `ArrRuns` does not say this.
* `idealBA T B F`: the run-time functions and the stubs (`rtNA`) over the ideal kernels below `B`. `numRtA_con`: what it returns, `numRtA` returns.
* `limIA T B t`: the limit of the knot over `idealBA`. **`final_conG`**: what the knot over `rt₂` returns, the limit over `rt₁` returns with the functions of the
  module. `drive_of_idealA` (`ReturnsDrive.lean`) is the use of it: what a driver gets from `limIA`, it gets from the model of the module at some bounds.
* `rtLimA_self`, `limIA_freeOK`, `limIA_cnt`: the run-time functions over the ideal kernels run their own code, as `rtLim`.
-/

set_option autoImplicit false
set_option linter.concreteInstances false

open Lean Lean.Compiler.LCNF
open Veir PureVeir PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open PureVeir.Proof.Loop PureVeir.Proof.Loop.Conv
open PureVeir.Proof.Mpn.Cnt (cntRuntime arrKernels cntFns limbFnsC ArrRuns not_arr baseOracleC baseOracleC_kernel baseOracleC_alloc baseOracleC_free)
open PureVeir.Proof.Mpn (checkedRun checkedRun_iff checkRes_iff kernelNames kernelOracle_models addName subName mulName shiftName)
open PureVeir.Proof.RcMain.Free (cntNames cntRep)
open PureVeir.Proof.RcMain.Free.CntLink (objK objK_iff cntKernels cntKernels_runs cntKernels_arr cntKernels_eq moduleCnt)
open PureVeir.Proof.RcNumR
open PureVeir.Proof.RcEval (EvalKernels)
open PureVeir.Proof.Arena (IsRt)
open PureVeir.Proof.RcRet.Bor (sne)
open Middle.Inline.Big (IsRtA rtNA numRtA isRtA_weak NumLink tableB)
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt)

namespace Hydropus.IO

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {B : Nat}

/-! ## The kernels -/

/-- **The kernels on arrays return**: on good arguments, in the memories of a run whose addresses end at most at `B`, each returns one word of 64 bits. Which
word is not said: the contract leaves it open, but the model checks that it is one. -/
def ArrReturns (M : ModuleEnv vctx) (B : Nat) : Prop :=
  ∀ A ∈ arrCalls, ∀ m dst x vs, HeapInv m → NLA m → m.nextBase ≤ B → Prim.Arr.domOf A x → (Prim.Arr.sigOf A).KernelPre m dst x vs →
    ∃ m' y, interpretSym M (sym A.kernel) ((Prim.Arr.sigOf A).dstArg dst ++ vs).toArray m = .ok (m', #[.int 64 y])

/-- **The ideal kernels in memories below `B`**, with those on arrays. -/
noncomputable def idealKA (B : Nat) : CallOracle := fun s a m => if m.nextBase ≤ B then idealK s a m else .fail none

theorem idealKA_ok {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue} (h : idealKA B s a m = .ok r) :
    m.nextBase ≤ B ∧ idealK s a m = .ok r := by
  unfold idealKA at h
  split at h
  · rename_i hb; exact ⟨hb, h⟩
  · cases h

theorem idealKA_eq {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState} (h : m.nextBase ≤ B) : idealKA B s a m = idealK s a m := by
  unfold idealKA; rw [ite_eq_left h]

/-- **The kernels of the module return where the ideal ones do.** -/
theorem kernels_retA (hT : TOK T) (hK : EvalKernels M B) (hA : ArrRuns (interpretSym M)) (hR : ArrReturns M B) {φ : Nat → Nat} {m₁ m₂ : MemoryState}
    {s : ByteArray} {a : Array RuntimeValue} {r : MemoryState × Array RuntimeValue} (h : MR φ m₁ m₂) (hr : idealKA B s a m₂ = .ok r) :
    ∃ r, objK (cntKernels M T) s a m₁ = .ok r := by
  obtain ⟨hb, hr⟩ := idealKA_ok hr
  by_cases hs : s ∈ arrKernels.map sym
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
    obtain ⟨A, hA', rfl⟩ := List.mem_map.1 hk
    rw [idealK_arr hA'] at hr
    unfold idealA at hr
    split at hr
    · rename_i hg
      obtain ⟨⟨hinv, dst, x, vs, hd, hp, rfl⟩, -⟩ := hg
      have hp₁ := h.kernelPre hp
      obtain ⟨m', y, e⟩ := hR A hA' m₁ dst x vs (h.heapInv hinv) h.nla (by rw [← h.nextBase]; exact hb) hd hp₁
      rcases Prim.StubSig.kernelSpec_guard.mp (hA A hA') m₁ (h.heapInv hinv) h.nla dst x vs hd hp₁ with ⟨e', he⟩ | ⟨r₁, e₁, w, -⟩
      · rw [he] at e; cases e
      · rw [e] at e₁; cases e₁
        refine ⟨_, objK_iff.2 ⟨?_, w.objects, w.depth⟩⟩
        rw [cntKernels_eq hA]
        exact checkRes_iff.2 ⟨e, int_conf hT _⟩
    · cases hr
  · exact kernels_ret hT hK h (by rw [idealKB_eq hs hb]; exact hr)

/-- **The kernels of the module return with the ideal ones below `B`.** -/
theorem kernel_conA (hT : TOK T) (hK : EvalKernels M B) (hA : ArrRuns (interpretSym M)) (hR : ArrReturns M B) :
    ConW (objK (cntKernels M T)) (idealKA B) := by
  have hW : RespW (objK (cntKernels M T)) idealK := kernel_resp (cntKernels_runs hK.runs) (cntKernels_arr M T)
  refine fun s => ⟨fun φ hφ a m₁ m₂ h b hb => ?_, fun hs φ hφ a m₁ m₂ h b hb => ?_⟩
  · exact Con.of_ref ((hW s).1 φ hφ a m₁ m₂ h) (fun _ _ => kernels_retA hT hK hA hR h hb) b (idealKA_ok hb).2
  · exact Con.of_ref ((hW s).2 hs φ hφ a m₁ m₂ h) (fun _ _ => kernels_retA hT hK hA hR h hb) b (idealKA_ok hb).2

/-! ## The run-time functions -/

/-- **The ideal run-time functions below `B`** at the fuel `F`, with the stubs. -/
noncomputable def idealBA (T : MTy → TypeAttr) (B F : Nat) : CallOracle := rtNA (cntRuntime (checkedRun T) T F (idealKA B))

theorem rtNA_con {c₁ c₂ : CallOracle} (h : ConW c₁ c₂) : RespC (rtNA c₁) (rtNA c₂) := by
  intro s
  unfold rtNA
  split
  · rename_i hs; exact (h s).2 (isRtA_weak hs)
  · exact fun _ _ _ _ _ _ => .fail

/-- **What the ideal run-time functions return, those of the module return.** -/
theorem numRtA_con (hT : TOK T) (hK : EvalKernels M B) (hA : ArrRuns (interpretSym M)) (hR : ArrReturns M B) (F : Nat) :
    RespC (numRtA M T F) (idealBA T B F) := rtNA_con (cntRuntime_con (kernel_conA hT hK hA hR) F)

/-- **The ideal run-time functions without fuel.** -/
noncomputable def rtLimA (T : MTy → TypeAttr) (B : Nat) : CallOracle := limC fun F => cntRuntime (checkedRun T) T F (idealKA B)

theorem rtLimA_kern {n : String} (h : n ∈ kernelNames) (h1 : n ≠ "pg_alloc") (h2 : n ≠ "pg_free") (a : Array RuntimeValue) (m : MemoryState) :
    rtLimA T B (sym n) a m = idealKA B (sym n) a m :=
  limC_const (cntRuntime_fle _) fun N => by
    dsimp only
    rw [cntRuntime_base _ _ (List.mem_append_right _ (List.mem_append_left _ h)), baseOracleC_kernel _ h h1 h2]

/-- **The ideal run-time functions run their own code**, below `lim ≤ B`: the kernels for numbers are those of `rtLim`. -/
theorem rtLimA_self {lim : Nat} (hB : lim ≤ B) : RcRet.CntSelf T lim (rtLimA T B) := by
  have hs := rtLim_self (T := T) hB
  have e : ∀ {n : String} {a : Array RuntimeValue} {m : MemoryState}, n ∈ kernelNames → n ≠ "pg_alloc" → n ≠ "pg_free" → n ∉ arrKernels → m.nextBase ≤ lim →
      rtLimA T B (sym n) a m = rtLim T B (sym n) a m := fun h h1 h2 h3 hn => by
    rw [rtLimA_kern h h1 h2, rtLim_kern h h1 h2, idealKA_eq (Nat.le_trans hn hB), idealKB_eq (not_arr h3) (Nat.le_trans hn hB)]
  obtain ⟨k1, k2, k3, k4, k5⟩ := hs.kern
  refine ⟨fun a m => ?_, fun a m => ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, fun fn hf a m Q ha hQ h => ?_⟩
  · exact limC_const (cntRuntime_fle _) fun N => by dsimp only; rw [cntRuntime_base _ _ (by decide), baseOracleC_alloc]
  · exact limC_const (cntRuntime_fle _) fun N => by dsimp only; rw [cntRuntime_base _ _ (by decide), baseOracleC_free]
  · intro m rp ap bp as bs n hn hp
    rw [e (by decide) (by decide) (by decide) (by decide) hn]; exact k1 m rp ap bp as bs n hn hp
  · intro m rp ap bp as bs n hn hp
    rw [e (by decide) (by decide) (by decide) (by decide) hn]; exact k2 m rp ap bp as bs n hn hp
  · intro m rp up vp us vs hn hp
    rw [e (by decide) (by decide) (by decide) (by decide) hn]; exact k3 m rp up vp us vs hn hp
  · intro m rp up us sh lo hn hp
    rw [e (by decide) (by decide) (by decide) (by decide) hn]; exact k4 m rp up us sh lo hn hp
  · intro o m rp ap bp as bs n hn hp
    rw [e (by cases o <;> decide) (by cases o <;> decide) (by cases o <;> decide) (by cases o <;> decide) hn]; exact k5 o m rp ap bp as bs n hn hp
  · obtain ⟨r, h1, h2⟩ := h
    obtain ⟨N, hN⟩ := run_limC (cntRuntime_fle _) h1
    refine ⟨r, limC_of_ok (N := N + 1) (cntRuntime_fle _) ?_, h2⟩
    exact (cntRuntime_fix N _ hf a m).ok_of (checkedRun_iff.2 ⟨ha.fit, hN _ _ (fun _ _ _ => .inr rfl) (Nat.le_refl _), (hQ r h2).conf⟩)

theorem idealBA_mono (B : Nat) : MonoC (idealBA T B) := fun h s a m => by
  unfold idealBA rtNA
  split
  · exact cntRuntime_fle _ h s a m
  · exact .inr rfl

theorem limC_idealBA (B : Nat) {s : ByteArray} (hs : IsRtA s) : limC (idealBA T B) s = rtLimA T B s := by
  funext a m
  exact limC_congr (idealBA_mono B) (cntRuntime_fle _) fun N => by unfold idealBA rtNA; rw [ite_eq_left hs]

/-! ## The knot -/

/-- **The oracle of the total simulation**: the limit of the knot over the ideal run-time functions with the stubs. -/
noncomputable def limIA (T : MTy → TypeAttr) (B : Nat) (t : List (ByteArray × MFunc)) : CallOracle := limP (idealBA T B) T t

theorem limIA_rt {t : List (ByteArray × MFunc)} (B : Nat) {n : String} (h1 : n ≠ "pg_inc" ∧ n ≠ "pg_dec" ∧ n ≠ "pg_free" ∧ n ≠ "pg_alloc")
    (hn : IsRtA (sym n)) (hf : ∀ N, (fueled N t).find? (fun q => q.1 == sym n) = none) : limIA T B t (sym n) = rtLimA T B (sym n) :=
  (limP_rt (idealBA_mono B) (sne h1.1) (sne h1.2.1) (sne h1.2.2.1) (sne h1.2.2.2) hf).trans (limC_idealBA B hn)

/-- A call gives no live object to a frame of its callers (as `limI_keepF`). -/
theorem limIA_keepF (B : Nat) (t : List (ByteArray × MFunc)) : KeepF (limIA T B t) := by
  have hk : KeepF (idealKA B) := fun s _ _ _ h hm => .of_resp (kernel_resp idealK_runs idealK_arrRuns s).1 (idealKA_ok h).2 hm
  have hi : ∀ F, KeepF (idealBA T B F) := fun F s a m r h hm => by
    unfold idealBA rtNA at h
    split at h
    · have hW := Mpn.checkedRun_ok T
      exact layer_keepF hW (layer_keepF hW (layer_keepF hW (layer_keepF hW (Mpn.Cnt.recRuntimeC_ind (P := KeepF)
        (layer_keepF hW (baseC_keepF hk) _) (fun _ h => layer_keepF hW h _) F) _) _) _) _ s a m r h hm
    · cases h
  intro s a m r h hm
  obtain ⟨N, hN⟩ := limP_ok (idealBA_mono B) h 0
  exact knotP_keepF (hi _) _ _ s a m r hN hm

section
attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode

theorem limIA_freeOK [Free.LiveB] {t : List (ByteArray × MFunc)} (hT : TOK T) (B : Nat)
    (hf : ∀ N, (fueled N t).find? (fun q => q.1 == sym "pg_free_big") = none) : RcRet.FreeOK (limIA T B t) :=
  ⟨limP_free (idealBA_mono B), fun _ => by
    rw [limIA_rt B (by decide) (.inl isRt_big) hf]; exact freeBigOK_self hT (rtLimA_self (Nat.le_refl B))⟩

/-- **The entry points return through the limit**, in memories below `lim ≤ B`. -/
theorem limIA_cnt [RcRet.LimB] {t : List (ByteArray × MFunc)} (hT : TOK T) (hB : RcRet.LimB.lim ≤ B)
    (hf : ∀ s ∈ "pg_free_big" :: cntNames, ∀ n, (fueled n t).find? (fun q => q.1 == sym s) = none) : RcRet.RtCnt cntRep (limIA T B t) := by
  have h := RcRet.entry_self hT (rtLimA_self (T := T) hB)
  have k : ∀ s, s ∈ "pg_free_big" :: cntNames ∧ s ∉ natKernels.map (·.sym) → limIA T B t (sym s) = rtLimA T B (sym s) := fun s hs => by
    refine limIA_rt B ((show ∀ n ∈ "pg_free_big" :: cntNames, n ≠ "pg_inc" ∧ n ≠ "pg_dec" ∧ n ≠ "pg_free" ∧ n ≠ "pg_alloc" by decide) s hs.1) (.inl ?_)
      (hf s hs.1)
    rcases List.mem_cons.1 hs.1 with rfl | h
    · exact isRt_big
    · exact cntNames_rt s h hs.2
  refine RcRet.rtCnt_of_entry ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun o => ?_, ?_, ?_, ?_⟩
  · rw [k _ (by decide)]; exact h.add
  · rw [k _ (by decide)]; exact h.sub
  · rw [k _ (by decide)]; exact h.mul
  · rw [k _ (by decide)]; exact h.div
  · rw [k _ (by decide)]; exact h.mod
  · rw [k _ (by decide)]; exact h.eq
  · rw [k _ (by decide)]; exact h.lt
  · rw [k _ (by decide)]; exact h.le
  · rw [k _ (by decide)]; exact h.word
  · rw [k _ (by decide)]; exact h.ovf
  · rw [k _ (by decide)]; exact h.pow
  · rw [k _ (by decide)]; exact h.shl
  · rw [k _ (by decide)]; exact h.shr
  · rw [k _ (by cases o <;> decide)]; exact h.bit o
  · rw [k _ (by decide)]; exact h.gcd
  · rw [k _ (by decide)]; exact h.log2
  · rw [k _ (by decide)]; exact h.freeBig
end

/-! ## From the knot over the ideal functions to that of the module -/

section
open PureVeir.Proof.Arena (rcGR rcGR_mono extR tabR knotR knotR_eq find_fueled)
open PureVeir.Proof.Ren (limF limF_eq chainF)
open PureVeir.Proof.RcMain.Free (decFnNLit)

/-- **What the knot over the run-time functions `rt₂` returns with the emitter's functions, the limit over `rt₁` returns with the functions of the module**, if
`rt₁` returns what `rt₂` returns. It is pure-veir's `final_con` for any two run-time functions. -/
theorem final_conG {rt₁ rt₂ : Nat → CallOracle} (hr : MonoC rt₁) (hnl : ∀ N, OracleNLA (rt₁ N)) {on lp : Bool} {t : List (ByteArray × MFunc)}
    (hck : loopOKT lp t = true) (hO : rcOutL false on lp t = true) (F fi fu : Nat) (hc : RespC (rt₁ F) (rt₂ F)) :
    ∀ N, RespC (limP rt₁ T (tableLT false on lp t)) (RcNumR.knotP (rt₂ F) T fi (fueled fu t) N) := by
  have hnl : OracleNLA (limP rt₁ T (tableLT false on lp t)) := limP_nla hr hnl
  simp only [rcOutL, Bool.and_eq_true] at hO
  obtain ⟨⟨⟨⟨hinl, -⟩, -⟩, -⟩, htag⟩ := hO
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  have hE : ∀ s, s ≠ sym "pg_dec" → s ≠ sym "pg_inc" → s ≠ sym "pg_free" → s ≠ sym "pg_alloc" →
      RespF (limP rt₁ T (tableLT false on lp t) s) (extR pgAlloc pgFreeModel (rt₂ F) (fun _ g => g) T fi (fueled fu t) N s) := by
    intro s h1 h2 h3 h4
    cases N with
    | zero => exact fun _ _ _ _ _ _ => .fail
    | succ L =>
      simp only [extR]
      cases hq : t.find? (fun q => q.1 == s) with
      | none =>
        rw [tabRL_none _ (by rw [find_fueled, hq]; rfl)]
        intro φ hφ a m₁ m₂ h
        refine (hc s φ hφ a m₁ m₂ h).left fun r hr1 => ?_
        rw [limP_rt hr h2 h1 h3 h4 fun N => by rw [find_fueled, find_tableLT, hq]; rfl]
        exact limC_of_ok hr hr1
      | some q =>
        have hmem := List.mem_of_find?_eq_some hq
        have hqs : q.1 = s := by simpa using List.find?_some hq
        have hf : (fueled fu t).find? (fun q => q.1 == s) = some (q.1, fu, q.2) := by rw [find_fueled, hq]; rfl
        rw [tabRL_some _ hf]
        dsimp only
        have key : RespF (RcRet.runFuncCFG T (limP rt₁ T (tableLT false on lp t)) 0 (loopFnIf lp q.2))
            (PureVeir.Proof.runFuncCFG T (RcNumR.knotP (rt₂ F) T fi (fueled fu t) L) fu q.2) := by
          cases lp with
          | false => exact Conv.runFunc_same (ih L (by omega)) fu q.2
          | true =>
            have hq2 := List.all_eq_true.1 (by simpa [loopOKT] using hck : (t.all fun q => decide (q.1 = sym q.2.name) && loopOK q.2) = true) q hmem
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hq2
            have hs : sym q.2.name = s := by rw [← hq2.1, hqs]
            exact loop_con (T := T) (O := fun L => RcNumR.knotP (rt₂ F) T fi (fueled fu t) L) (fu := fu) hq2.2 (L := L) (fun K hK => ih K (by omega))
              (fun _ L a m => by
                show knotR _ _ _ _ _ _ _ _ _ _ _ = _
                rw [hs, knotRL_ext (L + 1) h1 h2 h3 h4]
                simp only [extR]
                rw [tabRL_some _ hf]; rfl)
              (fun _ a m => by
                show knotR _ _ _ _ _ _ _ _ _ _ _ = _
                rw [hs, knotRL_ext 0 h1 h2 h3 h4]; rfl) fu
        intro φ hφ a m₁ m₂ h
        refine (key φ hφ a m₁ m₂ h).left fun r hr1 => ?_
        have hml : (q.1, loopFnIf lp q.2) ∈ loopT lp t := List.mem_map.2 ⟨q, hmem, rfl⟩
        obtain ⟨F1, e1⟩ := RcRet.runFuncCFG_lim hr1
        obtain ⟨F2, e2⟩ := inlineDec_ret (List.all_eq_true.1 hinl _ hml) (limP_decFast hr) (limP_decBad hr) hnl h.nla e1
        have e3 := RcTag.tagFn_ret (on := on) (fun ho => by
          subst ho
          exact List.all_eq_true.1 (show ((tableLA false lp t).all fun q => RcTag.tagOK q.2) = true from htag) _ (List.mem_map.2 ⟨_, hml, rfl⟩)) e2
        exact limP_tab hr h2 h1 h3 h4 (fun N => by rw [find_fueled, find_tableLT, hq, ← hqs]; rfl) (RcRet.runFuncCFG_of _ e3)
  show RespC _ (knotR _ _ _ _ _ _ _ _)
  rw [knotR_eq]
  have hk : ∀ k, RespC (limP rt₁ T (tableLT false on lp t))
      (chainF (rcGR pgAlloc pgFreeModel T fi (extR pgAlloc pgFreeModel (rt₂ F) (fun _ g => g) T fi (fueled fu t) N)) k) := by
    intro k
    induction k with
    | zero => exact fun _ _ _ _ _ _ _ => .fail
    | succ k ihk =>
      intro s φ hφ a m₁ m₂ h
      show Con _ _ (rcGR pgAlloc pgFreeModel T fi (extR pgAlloc pgFreeModel (rt₂ F) (fun _ g => g) T fi (fueled fu t) N) (chainF _ k) s a m₂)
      unfold rcGR
      split
      · rename_i e; subst e
        exact (Conv.runFunc_same ihk _ _ φ hφ a m₁ m₂ h).left fun r h1 => limP_dec hr h1
      split
      · rename_i e; subst e
        exact (Conv.runFunc_same ihk _ _ φ hφ a m₁ m₂ h).left fun r h1 => limP_inc hr h1
      split
      · rename_i e; subst e
        exact (pgFree_con φ hφ a m₁ m₂ h).left fun r h1 => by rw [limP_free hr]; exact h1
      split
      · rename_i e; subst e
        exact (pgAlloc_con φ hφ a m₁ m₂ h).left fun r h1 => by rw [limP_alloc hr]; exact h1
      · rename_i h1 h2 h3 h4
        exact hE s h1 h2 h3 h4 φ hφ a m₁ m₂ h
  intro s φ hφ a m₁ m₂ h
  by_cases hex : ∃ k, chainF (rcGR pgAlloc pgFreeModel T fi (extR pgAlloc pgFreeModel (rt₂ F) (fun _ g => g) T fi (fueled fu t) N)) k s a m₂ ≠ .fail none
  · obtain ⟨k, hn⟩ := hex
    rw [limF_eq rcGR_mono hn]; exact hk k s φ hφ a m₁ m₂ h
  · have e : limF (rcGR pgAlloc pgFreeModel T fi (extR pgAlloc pgFreeModel (rt₂ F) (fun _ g => g) T fi (fueled fu t) N)) s a m₂ = .fail none := by
      unfold limF; rw [dite_eq_right hex]
    rw [e]; exact .fail
end

end Hydropus.IO
