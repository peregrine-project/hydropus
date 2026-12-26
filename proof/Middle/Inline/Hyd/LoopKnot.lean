import Middle.RouteRR.RcR.Link
import PureVeir.Proof.Loop.Cnt

/-!
# Self tail calls as jumps, for the runtime with a handler for the allocator

`PureVeir.Proof.Loop` proves the pass `loopMod` for the runtime that carries an arena and for the runtime
with counted numbers. The emitters of `RouteRR/RcM` and `RouteRR/RcR` are linked with handlers for `pg_alloc` and
`pg_free` (`RcHandlers`), and their knot is `knotRCN`. Here is the same step for that knot.

* `FrameFree f`: what the model takes from the linked function `f` (the multiplication of `Nat`) does not depend on the
  numbers of the stack frames. A run with jumps has fewer frames than the run with calls. `frameFree_ovfMulModel` and
  `frameFree_pure`: the handler of the tests, and every function that leaves the memory alone.
* `knotRCN_loop`: the knot over a table with jumps refines the knot over the table with calls, up to frame numbers.
* `loop_freed`: a run of the table with jumps fails, or returns the box of `k` and frees what it allocated, if this holds
  for the table with calls at every fuel and level.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Loop
open PureVeir.Proof.RcMain PureVeir.Proof.Ren PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink

namespace Middle.Inline.Hyd

/-! ## The linked multiplication -/

/-- A function on the memory, as the linked functions are. -/
abbrev MemFn := Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)

/-- **The good answers of `f` do not depend on the numbers of the stack frames**: in memories that differ in these
numbers only, the model takes the same answer from `f`, and the memories after it differ in these numbers only. -/
def FrameFree (f : MemFn) : Prop := Resp (@ovfRt ⟨f⟩) (@ovfRt ⟨f⟩)

theorem ovfRt_cases (f : MemFn) (a : Array RuntimeValue) (m : MemoryState) :
    @ovfRt ⟨f⟩ a m = .fail none ∨ ∃ r, @ovfRt ⟨f⟩ a m = .ok r ∧ f a m = .ok r ∧ OvfRes a m r := by
  by_cases h : ∃ r, @ovfRt ⟨f⟩ a m = .ok r
  · obtain ⟨r, h⟩ := h
    exact .inr ⟨r, h, (@ovfRt_iff ⟨f⟩ a m r).1 h⟩
  · refine .inl ?_
    unfold ovfRt at h ⊢
    split at h
    · split at h
      · exact absurd ⟨_, rfl⟩ h
      · rename_i hg; simp only [hg, ite_false]
    · rfl
    · rfl

/-- **A function that leaves the memory alone and answers by its arguments** is `FrameFree`. -/
theorem frameFree_pure {f : MemFn} (h : ∀ a m r, f a m = .ok r → r.1 = m ∧ ∀ m', f a m' = .ok (m', r.2)) :
    FrameFree f := by
  intro φ _ a m₁ m₂ hm
  rcases ovfRt_cases f a m₁ with he | ⟨⟨n, v⟩, he, h1, h2⟩
  · rw [he]; exact .fail
  · obtain ⟨h3, h4⟩ := h a m₁ _ h1
    dsimp only at h3 h4
    subst h3
    have h5 : OvfRes a m₂ (m₂, v) := ⟨h2.res, .refl _, rfl, id⟩
    rw [he, (@ovfRt_iff ⟨f⟩ a m₂ _).2 ⟨h4 m₂, h5⟩]
    exact .ok ⟨rfl, hm.res⟩

/-- The handler of the tests (`externalsRC`): the box of the product, or a failure. -/
theorem frameFree_ovfMulModel : FrameFree ovfMulModel := by
  refine frameFree_pure fun a m r h => ?_
  unfold ovfMulModel at h ⊢
  split at h
  · split at h
    · rename_i hlt
      cases h
      exact ⟨rfl, fun m' => by simp only [hlt, ite_true]⟩
    · cases h
  · cases h

/-! ## The knot -/

variable {T : MTy → TypeAttr} {fi : Nat}

theorem rcFN_resp {E₁ E₂ c₁ c₂ : CallOracle}
    (hE : ∀ s, s ≠ sym "pg_dec" → s ≠ sym "pg_inc" → s ≠ sym "pg_free" → s ≠ sym "pg_alloc" → Resp (E₁ s) (E₂ s))
    (hc : RespO c₁ c₂) : RespO (rcFN T fi E₁ c₁) (rcFN T fi E₂ c₂) := by
  intro s φ hφ a m₁ m₂ h
  simp only [rcFN, PureVeir.Proof.rcF, List.find?_nil]
  split
  · exact runFunc_same hc (Nat.le_refl _) decFnNLit φ hφ a m₁ m₂ h
  split
  · exact runFunc_same hc (Nat.le_refl _) incFnLit φ hφ a m₁ m₂ h
  split
  · exact pgFreeModel_resp φ hφ a m₁ m₂ h
  split
  · exact pgAlloc_resp φ hφ a m₁ m₂ h
  · rename_i h1 h2 h3 h4
    exact hE s h1 h2 h3 h4 φ hφ a m₁ m₂ h

theorem limN_resp {E₁ E₂ : CallOracle}
    (hE : ∀ s, s ≠ sym "pg_dec" → s ≠ sym "pg_inc" → s ≠ sym "pg_free" → s ≠ sym "pg_alloc" → Resp (E₁ s) (E₂ s)) :
    RespO (limF (rcFN T fi E₁)) (limF (rcFN T fi E₂)) := by
  have hfix : rcFN T fi E₂ (limF (rcFN T fi E₂)) = limF (rcFN T fi E₂) :=
    funext fun s => funext fun a => funext fun m => limF_fix rcFN_mono rcFN_cont s a m
  have hk : ∀ k, RespO (chainF (rcFN T fi E₁) k) (limF (rcFN T fi E₂)) := by
    intro k
    induction k with
    | zero => exact fun s => resp_fail _
    | succ k ih => rw [← hfix]; exact rcFN_resp hE ih
  intro s φ hφ a m₁ m₂ h
  by_cases hex : ∃ k, chainF (rcFN T fi E₁) k s a m₁ ≠ .fail none
  · obtain ⟨k, hn⟩ := hex
    rw [limF_eq rcFN_mono hn]; exact hk k s φ hφ a m₁ m₂ h
  · have e : limF (rcFN T fi E₁) s a m₁ = .fail none := by unfold limF; rw [dite_eq_right hex]
    rw [e]; exact .fail

/-- The answers of a level above 0. -/
noncomputable def extN (R : OvfRt) (T : MTy → TypeAttr) (fns : List (ByteArray × Nat × MFunc)) (c : CallOracle) :
    CallOracle := fun s a m =>
  match fns.find? (fun q => q.1 == s) with
  | some q => runFuncCFG T c q.2.1 q.2.2 a m
  | none => if s = sym "lean_nat_overflow_mul" then @ovfRt R a m else .fail none

theorem knotRCN_succ (R : OvfRt) (fns : List (ByteArray × Nat × MFunc)) (n : Nat) :
    @knotRCN R T fi fns (n + 1) = limF (rcFN T fi (extN R T fns (@knotRCN R T fi fns n))) := rfl

theorem extN_some {R : OvfRt} {c : CallOracle} {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray}
    {q : ByteArray × Nat × MFunc} (h : fns.find? (fun q => q.1 == s) = some q) :
    extN R T fns c s = runFuncCFG T c q.2.1 q.2.2 := by
  funext a m; simp only [extN, h]

theorem extN_none {R : OvfRt} {c : CallOracle} {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray}
    (h : fns.find? (fun q => q.1 == s) = none) :
    extN R T fns c s = fun a m => if s = sym "lean_nat_overflow_mul" then @ovfRt R a m else .fail none := by
  funext a m; simp only [extN, h]

/-- **The knot over the table with jumps** refines, up to the frame numbers, the knot over the table with calls. The two
knots may have different multiplications `f₁`, `f₂`; at `f₁ = f₂` the premise is `FrameFree`. -/
theorem knotRCN_loop {f₁ f₂ : MemFn} (hf : Resp (@ovfRt ⟨f₁⟩) (@ovfRt ⟨f₂⟩)) {lp : Bool} {t : List (ByteArray × MFunc)}
    (hck : loopOKT lp t = true) {g fu B : Nat} (hle : ∀ q ∈ t, q.2.blocks.length + 1 ≤ B) (hfu : g + B ≤ fu) :
    ∀ (n N : Nat), n * (g + 1) ≤ N →
      RespO (@knotRCN ⟨f₁⟩ T fi (fueled g (loopT lp t)) n) (@knotRCN ⟨f₂⟩ T fi (fueled fu t) N)
  | 0, N, _ => by
    cases N with
    | zero => exact limN_resp fun s _ _ _ _ => resp_fail _
    | succ N => rw [knotRCN_succ]; exact limN_resp fun s _ _ _ _ => resp_fail _
  | n + 1, N, hN => by
    have hN' : n * (g + 1) + g + 1 ≤ N := by rw [Nat.add_mul] at hN; omega
    obtain ⟨N, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
    have ih := knotRCN_loop hf hck hle hfu n
    rw [knotRCN_succ, knotRCN_succ]
    refine limN_resp fun s h1 h2 h3 h4 => ?_
    cases hq : t.find? (fun q => q.1 == s) with
    | none =>
      rw [extN_none (by rw [find_fueled, find_loopT_if, hq]; rfl), extN_none (by rw [find_fueled, hq]; rfl)]
      split
      · exact hf
      · exact resp_fail _
    | some q =>
      have hmem := List.mem_of_find?_eq_some hq
      have hqs : q.1 = s := by simpa using List.find?_some hq
      have hfd : (fueled fu t).find? (fun q => q.1 == s) = some (q.1, fu, q.2) := by rw [find_fueled, hq]; rfl
      rw [extN_some (q := (q.1, g, loopFnIf lp q.2)) (by rw [find_fueled, find_loopT_if, hq]; rfl), extN_some hfd]
      have hlen := hle q hmem
      cases lp with
      | false => exact runFunc_same (ih N (by omega)) (by dsimp only; omega) q.2
      | true =>
        have hq2 := List.all_eq_true.1 (by simpa [loopOKT] using hck : (t.all fun q =>
          decide (q.1 = sym q.2.name) && loopOK q.2) = true) q hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq2
        refine loop_resp (lev := n * (g + 1)) (O := fun L => @knotRCN ⟨f₂⟩ T fi (fueled fu t) L)
          (fu := fu) hq2.2 (fun L hL => ih L hL) (fun _ L _ a m => ?_) (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega)
        have hs : sym q.2.name = s := by rw [← hq2.1, hqs]
        show @knotRCN ⟨f₂⟩ T fi (fueled fu t) (L + 1) (sym q.2.name) a m = _
        rw [hs, knotRCN_succ]
        refine (limF_fix rcFN_mono rcFN_cont s a m).symm.trans ?_
        simp only [rcFN, PureVeir.Proof.rcF, List.find?_nil, ite_eq_right h1, ite_eq_right h2,
          ite_eq_right h3, ite_eq_right h4]
        rw [extN_some hfd]

/-! ## The result -/

/-- The conclusion of the run theorem goes from the run with calls to the run with jumps. -/
theorem runFreedN_mr {φ : Nat → Nat} {k : Nat} {m : MemoryState} {r₁ r₂ : MemoryState × Array RuntimeValue}
    (hv : r₁.2 = r₂.2) (h : MR φ r₁.1 r₂.1) (hr : RunFreed k m r₂) : RunFreed k m r₁ := by
  refine ⟨?_, fun i o ho hi hf => ?_⟩
  · -- the result is a box, so no object is referenced
    refine ⟨hr.1.1, hv.trans hr.1.2.1, List.nil, List.nil, (cHeap_init r₁.1).cons_odd (by omega), fun p hp => ?_⟩
    simp only [List.flatMap_nil, List.append_nil, List.mem_singleton] at hp
    exact .inl (by omega)
  · cases hl : o.live with
    | false => rfl
    | true =>
      obtain ⟨o', g1, -, -, g4, g5⟩ := h.get ho
      have := hr.2 i o' g1 hi (by rw [g5 hl, hf]; rfl)
      rw [g4, hl] at this; cases this

/-- **From the runs with calls to a run with jumps.** -/
theorem loop_freed {f₁ f₂ : MemFn} (hf : Resp (@ovfRt ⟨f₁⟩) (@ovfRt ⟨f₂⟩)) {lp : Bool} {t : List (ByteArray × MFunc)}
    (hck : loopOKT lp t = true)
    {s : ByteArray} {a : Array RuntimeValue} {k : Nat} {m : MemoryState} (hnla : NLA m) (g n : Nat)
    (h : ∀ g' n, g ≤ g' → OkOrFail (@knotRCN ⟨f₂⟩ T fi (fueled g' t) n s a m) (RunFreed k m)) :
    OkOrFail (@knotRCN ⟨f₁⟩ T fi (fueled g (loopT lp t)) n s a m) (RunFreed k m) := by
  have h0 := h (g + maxBlocks t) (n * (g + 1)) (Nat.le_add_right _ _)
  rcases knotRCN_loop (T := T) (fi := fi) hf hck (g := g) le_maxBlocks (Nat.le_refl _) n _ (Nat.le_refl _) s id
    (fun _ _ h => h) a m m (MR.start hnla) with ⟨e, he⟩ | ⟨e, he⟩ | ⟨r₁, r₂, h1, h2, h3, h4⟩
  · exact .inl ⟨e, he⟩
  · rw [he] at h0; rcases h0 with ⟨_, h⟩ | ⟨_, h, -⟩ <;> cases h
  · rw [h2] at h0
    rcases h0 with ⟨_, h⟩ | ⟨_, h, h5⟩
    · cases h
    · cases h; exact .inr ⟨r₁, h1, runFreedN_mr h3 h4.mr h5⟩

end Middle.Inline.Hyd
