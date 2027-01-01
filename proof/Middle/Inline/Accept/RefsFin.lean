import Middle.Inline.Accept.Refs
import Middle.Inline.Big.Answered

/-!
# The names in the functions of the table

The later passes (`loopFnIf`, `inlineDec`, `tagFn`) add no name, except that a builtin on numbers gets another text. The functions that the compiler does not
generate (closures, `pg_apply_1`, reset, reuse, the builtins) name only functions of the reference counts and entry points of the number runtime.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Gate
open PureVeir.Proof.RcMain.Live.Reu (Sk skName skFn)
open Middle.Inline.Big
open Veir.Data PureVeir PureVeir.Proof.Arena

namespace Middle.Inline.Accept

variable {N : String → Prop} {on lp pl : Bool}

theorem fnRf_iff {fn : MFunc} : FnRf pl N fn ↔ (pl = true → plainFn fn = true) ∧ ∀ s ∈ fn.refs, N s := by
  simp only [FnRf, Rf, MFunc.refs, List.mem_flatMap, plainFn, List.all_eq_true]
  exact ⟨fun h => ⟨fun hp b hb o ho => (h b hb o ho).1 hp, fun s ⟨b, hb, o, ho, hs⟩ => (h b hb o ho).2 s hs⟩,
    fun h b hb o ho => ⟨fun hp => h.1 hp b hb o ho, fun s hs => h.2 s ⟨b, hb, o, ho, hs⟩⟩⟩

theorem FnRf.imp {N' : String → Prop} {fn : MFunc} (h : FnRf pl N fn) (hN : ∀ s, N s → N' s) : FnRf pl N' fn :=
  fun b hb o ho => ⟨(h b hb o ho).1, fun s hs => hN s ((h b hb o ho).2 s hs)⟩

/-! ## The passes -/

theorem FnRf.loop {fn : MFunc} (h : FnRf pl N fn) : FnRf pl N (loopFnIf lp fn) := by
  cases lp with
  | false => exact h
  | true =>
    show FnRf pl N (loopFn fn)
    rcases loopFn_cases fn with e | ⟨b, bs, -, e⟩
    · rw [e]; exact h
    · rw [e]
      intro c hc o ho
      rcases List.mem_cons.1 hc with rfl | hc
      · simp at ho
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
        exact h c' hc' o (loopBlock_ops ho)

theorem splitDec_rf {term : MTerm} : ∀ (ops : List MOp) (k : Nat) (lbl : String) (args : List MArg) (acc : List MOp), (∀ o ∈ ops, Rf pl N o) →
    (∀ o ∈ acc, Rf pl N o) → ∀ q ∈ (splitDec term k lbl args acc ops).2, ∀ o ∈ q.ops.toList, Rf pl N o
  | [], k, lbl, args, acc, _, h2, q, hq, o, ho => by
    rw [splitDec_nil, List.mem_singleton] at hq
    subst hq
    exact h2 o (by simpa [mkBlock] using ho)
  | x :: ops, k, lbl, args, acc, h1, h2, q, hq, o, ho => by
    cases hx : isDecCall x with
    | false =>
      rw [splitDec_cons_other term k lbl args acc hx] at hq
      refine splitDec_rf ops k lbl args (x :: acc) (fun o ho => h1 o (List.mem_cons_of_mem _ ho)) (fun o ho => ?_) q hq o ho
      rcases List.mem_cons.1 ho with rfl | ho
      · exact h1 _ List.mem_cons_self
      · exact h2 o ho
    | true =>
      obtain ⟨r, p, rfl⟩ := isDecCall_eq hx
      have h3 := h1 _ List.mem_cons_self
      rw [splitDec_cons_dec] at hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | hq
      · simp only [mkBlock, decTest, List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ho | rfl | rfl | rfl | rfl
        · exact h2 o ho
        · exact Rf.none rfl
        · exact Rf.none rfl
        · exact Rf.none rfl
        · exact Rf.none rfl
      · simp only [decObjB, mkBlock, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> exact Rf.none rfl
      · simp only [decDecrB, mkBlock, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl <;> exact Rf.none rfl
      · simp only [decLowB, mkBlock, List.mem_cons, List.not_mem_nil, or_false] at ho
        subst ho; exact Rf.none rfl
      · simp only [decSlowB, mkBlock, List.mem_cons, List.not_mem_nil, or_false] at ho
        subst ho; exact h3
      · exact splitDec_rf ops (k + 1) _ List.nil List.nil (fun o ho => h1 o (List.mem_cons_of_mem _ ho)) (fun o ho => by cases ho) q hq o ho

theorem foldl_inl_rf : ∀ (bs : List MBlock) (st : Nat × List MBlock), (∀ b ∈ bs, ∀ o ∈ b.ops.toList, Rf pl N o) →
    (∀ q ∈ st.2, ∀ o ∈ q.ops.toList, Rf pl N o) → ∀ q ∈ (bs.foldl inlStep st).2, ∀ o ∈ q.ops.toList, Rf pl N o
  | [], _, _, h2 => h2
  | b :: bs, st, h1, h2 => by
    rw [List.foldl_cons]
    refine foldl_inl_rf bs _ (fun c hc => h1 c (List.mem_cons_of_mem _ hc)) fun q hq => ?_
    rcases List.mem_append.1 hq with hq | hq
    · exact h2 q hq
    · exact splitDec_rf _ _ _ _ _ (h1 b List.mem_cons_self) (fun o ho => by cases ho) q hq

theorem FnRf.inl {fn : MFunc} (h : FnRf pl N fn) : FnRf pl N (inlineDec fn) :=
  foldl_inl_rf fn.blocks (0, List.nil) h fun q hq => by cases hq

/-- **The last function of the table names what the first one does**, if it is no builtin with a form on tagged words. -/
theorem FnRf.fin {fn : MFunc} (h : FnRf pl N fn) (hN : natN on fn.name) : FnRf pl N (finF on lp fn) := by
  rw [finF_id hN]; exact h.loop.inl

/-! ## The functions that are not generated -/

/-- The reference counts and the entry points of the runtime. -/
def RtN (s : String) : Prop := s ∈ countNames ∨ IsRtA (sym s)

theorem rf_clo {s : String} {n : Nat} : FnRf pl (· = s) (cloLitN s n) := by
  have h1 : ∀ n, ∀ o ∈ cloLoads n, Rf pl (· = s) o := by
    intro n
    induction n with
    | zero => exact fun o ho => by cases ho
    | succ n ih =>
      intro o ho
      rcases List.mem_append.1 ho with ho | ho
      · exact ih o ho
      · cases n <;> simp only [cloLoad, List.mem_cons, List.not_mem_nil, or_false] at ho
        · subst ho; exact Rf.none rfl
        · rcases ho with rfl | rfl <;> exact Rf.none rfl
  intro b hb o ho
  simp only [cloLitN, List.mem_singleton] at hb
  subst hb
  simp only [cloBlockN, List.mem_append, List.mem_singleton] at ho
  rcases ho with ho | rfl
  · exact h1 n o ho
  · exact Rf.call rfl

theorem rf_cloD {p : Nat → Nat} {s : String} {n : Nat} : FnRf pl (· = s) (Dir.cloD p s n) := by
  unfold Dir.cloD
  split
  · intro b hb o ho
    simp only [Dir.dirCloN, List.mem_singleton] at hb
    subst hb
    simp only [List.mem_singleton] at ho
    subst ho; exact Rf.call rfl
  · exact rf_clo

theorem rtN_cnt : RtN "pg_dec" ∧ RtN "pg_inc" ∧ RtN "pg_free" ∧ RtN "pg_alloc" := by
  refine ⟨.inl ?_, .inl ?_, .inl ?_, .inl ?_⟩ <;> decide

/-- The names of the count functions. -/
abbrev CntN (s : String) : Prop := s ∈ countNames

/-- `pg_apply_1` has operations of its own, so the flag is off. -/
theorem rf_applyLit : FnRf false CntN applyRCLit := by
  rw [fnRf_iff]
  have : (applyRCLit.refs.all fun s => decide (s ∈ countNames)) = true := by decide +kernel
  exact ⟨(by simp), fun s hs => of_decide_eq_true (List.all_eq_true.1 this s hs)⟩

theorem rf_applyDir {p : Nat → Nat} : FnRf false CntN (applyDir p applyRCLit) := by
  have d1 : CntN "pg_free" := by decide
  have d2 : CntN "pg_inc" := by decide
  have d3 : CntN "pg_dec" := by decide
  intro b hb o ho
  simp only [applyDir, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap] at hb
  rcases hb with ⟨c, hc, rfl⟩ | rfl | ⟨k, -, hb⟩
  · refine rf_applyLit c hc o ?_
    split at ho <;> exact ho
  · simp [dirSwitch, mkBlock] at ho
  · simp only [dirBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · simp only [mkBlock, dirLoad, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with ⟨i, -, rfl | rfl⟩ | rfl | rfl <;> exact Rf.none rfl
    · simp only [mkBlock, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact Rf.call d1
    · simp only [mkBlock, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with ⟨i, -, rfl⟩ | rfl
      · exact Rf.call d2
      · exact Rf.call d3
    · simp only [mkBlock, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact ⟨by simp, fun _ h => by cases h⟩

/-! ### Reset and reuse -/

theorem rf_rmOps {f : String} (hf : N f) {b : Bool} {M : Nat} : ∀ (ks : List Nat) (c : Nat), ∀ o ∈ rmOps f b M ks c, Rf pl N o
  | [], _, o, ho => by cases ho
  | k :: ks, c, o, ho => by
    simp only [rmOps] at ho
    split at ho
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (rfl | rfl | rfl) | ho
      · exact Rf.none rfl
      · exact Rf.none rfl
      · exact Rf.call hf
      · exact rf_rmOps hf ks _ o ho
    · exact rf_rmOps hf ks _ o ho

theorem rf_fill {x : String} {c j n : Nat} {hw : Int} : ∀ o ∈ reuseFill x c j n hw, Rf pl N o := by
  intro o ho
  simp only [reuseFill, reuseStoreOps, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | ⟨k, -, rfl | rfl⟩ <;> exact Rf.none rfl

theorem rf_hdr {n : Nat} : ∀ o ∈ hdrOps n, Rf pl N o := by
  intro o ho
  simp only [hdrOps, List.mem_cons, List.not_mem_nil, or_false] at ho
  casesm* _ ∨ _ <;> subst_vars <;> exact Rf.none rfl

theorem rf_chk {q : Int} : ∀ o ∈ reuseChkOps q, Rf pl N o := by
  intro o ho
  simp only [reuseChkOps, List.mem_cons, List.not_mem_nil, or_false] at ho
  casesm* _ ∨ _ <;> subst_vars <;> exact Rf.none rfl

theorem rf_sk (s : Sk) : FnRf pl CntN (skFn s) := by
  have d1 : CntN "pg_alloc" := by decide
  have d2 : CntN "pg_inc" := by decide
  have d3 : CntN "pg_dec" := by decide
  have hD : ∀ t n, FnRf pl CntN (reuseLitD t n) := by
    intro t n b hb o ho
    simp only [reuseLitD, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;> exact Rf.none rfl
    · exact rf_chk o ho
    · rcases List.mem_append.1 ho with ho | ho
      · exact rf_rmOps d3 _ _ o ho
      · exact rf_fill o ho
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact Rf.call d3
    · simp only [List.mem_cons] at ho
      rcases ho with rfl | rfl | ho
      · exact Rf.none rfl
      · exact Rf.call d1
      · exact rf_fill o ho
  cases s with
  | reset n M =>
    intro b hb o ho
    simp only [skFn, resetMLitH, resetMLitG, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;> exact Rf.none rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; exact Rf.none rfl
    · exact rf_hdr o ho
    · rcases List.mem_append.1 ho with ho | ho
      · exact rf_rmOps d3 _ _ o ho
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> exact Rf.none rfl
    · rcases List.mem_append.1 ho with ho | ho
      · exact rf_rmOps d2 _ _ o ho
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl
        · exact Rf.call d3
        · exact Rf.none rfl
        · exact Rf.none rfl
  | reuse t n =>
    intro b hb o ho
    simp only [skFn, reuseLit, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;> exact Rf.none rfl
    · exact rf_fill o ho
    · simp only [List.mem_cons] at ho
      rcases ho with rfl | rfl | ho
      · exact Rf.none rfl
      · exact Rf.call d1
      · exact rf_fill o ho
  | reuseD t n =>
    intro b hb o ho
    simp only [skFn, reuseLitDH, List.mem_map] at hb
    obtain ⟨c, hc, rfl⟩ := hb
    split at ho
    · exact rf_hdr o ho
    · exact hD t n c hc o ho

/-! ### The builtins on numbers -/

/-- The two kernels for which the model has no function. -/
def kernels : List Name := `Prim.subShift :: `Prim.subMulAddShift :: List.nil

def rtNB (s : String) : Bool := countNames.contains s || rtDecls.any (·.1 == sym s) || arrCalls.any (sym s == sym ·.sym)

theorem rtNB_iff {s : String} (h : rtNB s = true) : RtN s := by
  simp only [rtNB, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq] at h
  unfold RtN IsRtA IsRt
  rcases h with (h | ⟨q, h1, h2⟩) | ⟨A, h1, h2⟩
  · exact .inl h
  · exact .inr (.inl ⟨q, h1, h2⟩)
  · exact .inr (.inr ⟨A, h1, h2⟩)

/-- **Each builtin but the two kernels names only functions that the model has.** -/
theorem prims_rf : (natPrimsC.all fun f => kernels.contains f || [false, true].all fun on => [false, true].all fun lp =>
    (finF on lp ((primLit f).getD default)).refs.all rtNB) = true := by decide +kernel

/-- Each builtin has only plain operations. -/
theorem prims_plain : (natPrimsC.all fun f => [false, true].all fun on => [false, true].all fun lp =>
    plainFn (finF on lp ((primLit f).getD default))) = true := by decide +kernel

theorem prim_plain {f : Name} (hf : f ∈ natPrimsC) : plainFn (finF on lp ((primLit f).getD default)) = true :=
  List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 prims_plain f hf) on (by cases on <;> decide)) lp (by cases lp <;> decide)

theorem rf_prim {f : Name} (hf : f ∈ natPrimsC) (hk : f ∉ kernels) : FnRf pl RtN (finF on lp ((primLit f).getD default)) := by
  have h := List.all_eq_true.1 prims_rf f hf
  rw [Bool.or_eq_true] at h
  have h1 := List.all_eq_true.1 (h.resolve_left fun h => hk (List.contains_iff_mem.1 h)) on (by cases on <;> decide)
  have h2 := List.all_eq_true.1 h1 lp (by cases lp <;> decide)
  exact fnRf_iff.2 ⟨fun _ => prim_plain hf, fun s hs => rtNB_iff (List.all_eq_true.1 h2 s hs)⟩

end Middle.Inline.Accept
