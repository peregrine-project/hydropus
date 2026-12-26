import Middle.Inline.Hyd.LoopKnot
import PureVeir.Proof.RcTag.Main

/-!
# The flag `natTag` for the knot with the emitter's `pg_dec`

pure-veir proves that the `Nat` functions on the tagged words refine the emitted ones (`natTagLit_ref`), and lifts this to
the knot `knotRC` (`knotRC_tag`). The jumps of the loop pass are proved here for `knotRCN` (`Hyd/LoopKnot.lean`), so the flag is
needed on that knot, over any table.

* `limN_ref`: the limit of `rcFN` is monotone in its outer oracle, for the refinement `RefR Eq`.
* **`knotRCN_tag`**: every level of `knotRCN` over a table with the flag refines the level without it.
* `tagT_okOrFail`: so every `OkOrFail` result about the table holds with the flag.
* `pureMul f`: the answers of the linked multiplication `f` that are those of the pure one. `pureMul_resp`: they do not
  depend on frame numbers, for every `f`. With it the jumps need no premise on the linked side (`Tag/Link.lean`).
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcTag
open PureVeir.Proof.RcMain PureVeir.Proof.Ren

namespace Middle.Inline.Tag

open PureVeir.Proof.Loop (Resp)
open Middle.Inline.Hyd (MemFn extN knotRCN_succ extN_some extN_none ovfRt_cases frameFree_ovfMulModel)

variable {T : MTy → TypeAttr} {fi : Nat}

theorem rcFN_ref {E₁ E₂ c₁ c₂ : CallOracle} (hE : ORef E₁ E₂) (hc : ORef c₁ c₂) :
    ORef (rcFN T fi E₁ c₁) (rcFN T fi E₂ c₂) := by
  intro s a m
  simp only [rcFN, PureVeir.Proof.rcF, List.find?_nil]
  split
  · exact runFuncCFG_oref hc _ _ a m
  split
  · exact runFuncCFG_oref hc _ _ a m
  split
  · exact RefR.refl _
  split
  · exact RefR.refl _
  · exact hE s a m

theorem limN_ref {E₁ E₂ : CallOracle} (hE : ORef E₁ E₂) :
    ORef (limF (rcFN T fi E₁)) (limF (rcFN T fi E₂)) := by
  have hfix : rcFN T fi E₂ (limF (rcFN T fi E₂)) = limF (rcFN T fi E₂) :=
    funext fun s => funext fun a => funext fun m => limF_fix rcFN_mono rcFN_cont s a m
  have hk : ∀ k, ORef (chainF (rcFN T fi E₁) k) (limF (rcFN T fi E₂)) := by
    intro k
    induction k with
    | zero => exact fun s a m => trivial
    | succ k ih => rw [← hfix]; exact rcFN_ref hE ih
  intro s a m
  by_cases hex : ∃ k, chainF (rcFN T fi E₁) k s a m ≠ .fail none
  · obtain ⟨k, hn⟩ := hex
    rw [limF_eq rcFN_mono hn]; exact hk k s a m
  · have e : limF (rcFN T fi E₁) s a m = .fail none := by unfold limF; rw [dite_eq_right hex]
    rw [e]; exact trivial

/-- **Every level of the knot with the emitter's `pg_dec` over the table with the flag refines the level without it.** -/
theorem knotRCN_tag (R : OvfRt) {on : Bool} {fns : List (ByteArray × Nat × MFunc)}
    (h : on = true → ∀ q ∈ fns, tagOK q.2.2 = true) :
    ∀ n, ORef (@knotRCN R T fi (tagFns on fns) n) (@knotRCN R T fi fns n)
  | 0 => fun _ _ _ => RefR.refl _
  | n + 1 => by
    rw [knotRCN_succ, knotRCN_succ]
    refine limN_ref fun s a m => ?_
    have hf : (tagFns on fns).find? (fun q => q.1 == s) =
        (fns.find? fun q => q.1 == s).map fun q => (q.1, q.2.1, tagFn on q.2.2) := by
      unfold tagFns; rw [List.find?_map]; rfl
    cases hq : fns.find? fun q => q.1 == s with
    | none => rw [extN_none hq, extN_none (by rw [hf, hq]; rfl)]; exact RefR.refl _
    | some q =>
      rw [extN_some hq, extN_some (q := (q.1, q.2.1, tagFn on q.2.2)) (by rw [hf, hq]; rfl)]
      exact refR_trans (tagFn_ref T _ (fun ho => h ho q (List.mem_of_find?_eq_some hq)) _ a m)
        (runFuncCFG_oref (knotRCN_tag R h n) _ _ a m)

/-- **Every `OkOrFail` result about the knot over `t` holds with the flag.** -/
theorem tagT_okOrFail {R : OvfRt} {fuel n : Nat} {on : Bool} {t : List (ByteArray × MFunc)}
    (h : tagOKT on t = true) {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {Q : MemoryState × Array RuntimeValue → Prop} (hk : OkOrFail (@knotRCN R T fi (fueled fuel t) n s a m) Q) :
    OkOrFail (@knotRCN R T fi (fueled fuel (tagT on t)) n s a m) Q := by
  rw [← tagFns_fueled]
  exact (knotRCN_tag R (tagOKT_sound h fuel) n s a m).okOrFail hk

/-! ## The linked multiplication where it is the pure one -/

/-- **A knot whose multiplication refines another one** refines the knot with that one. -/
theorem knotRCN_mul {R₁ R₂ : OvfRt} (h : ∀ a m, RefR Eq (@ovfRt R₁ a m) (@ovfRt R₂ a m))
    (fns : List (ByteArray × Nat × MFunc)) : ∀ n, ORef (@knotRCN R₁ T fi fns n) (@knotRCN R₂ T fi fns n)
  | 0 => fun _ _ _ => RefR.refl _
  | n + 1 => by
    rw [knotRCN_succ, knotRCN_succ]
    refine limN_ref fun s a m => ?_
    cases hq : fns.find? fun q => q.1 == s with
    | none =>
      rw [extN_none hq, extN_none hq]
      dsimp only
      split
      · exact h a m
      · exact RefR.refl _
    | some q =>
      rw [extN_some hq, extN_some hq]
      exact runFuncCFG_oref (knotRCN_mul h fns n) _ _ a m

open Classical in
/-- **The answers of `f` that are those of the pure multiplication** (`ovfMulModel`): the box of a product below `2^63`,
with the memory unchanged. Every other answer is a failure of the model. -/
noncomputable def pureMul (f : MemFn) : MemFn := fun a m => if f a m = ovfMulModel a m then f a m else .fail none

/-- `pureMul` only removes answers. -/
theorem pureMul_ref (f : MemFn) (a : Array RuntimeValue) (m : MemoryState) :
    RefR Eq (@ovfRt ⟨pureMul f⟩ a m) (@ovfRt ⟨f⟩ a m) := by
  rcases ovfRt_cases (pureMul f) a m with he | ⟨r, he, h1, h2⟩
  · rw [he]; exact trivial
  · unfold pureMul at h1
    split at h1
    · rw [he, (@ovfRt_iff ⟨f⟩ a m r).2 ⟨h1, h2⟩]; exact rfl
    · cases h1

theorem pureMul_model (f : MemFn) (a : Array RuntimeValue) (m : MemoryState) :
    @ovfRt ⟨pureMul f⟩ a m = .fail none ∨ @ovfRt ⟨pureMul f⟩ a m = @ovfRt ⟨ovfMulModel⟩ a m := by
  rcases ovfRt_cases (pureMul f) a m with he | ⟨r, he, h1, h2⟩
  · exact .inl he
  · unfold pureMul at h1
    split at h1
    · rename_i hc
      rw [he, (@ovfRt_iff ⟨ovfMulModel⟩ a m r).2 ⟨hc.symm.trans h1, h2⟩]; exact .inr rfl
    · cases h1

/-- **The pure part of any linked multiplication** gives, up to frame numbers, the answers of the pure multiplication:
no premise on `f`. -/
theorem pureMul_resp (f : MemFn) : Resp (@ovfRt ⟨pureMul f⟩) (@ovfRt ⟨ovfMulModel⟩) := by
  intro φ hφ a m₁ m₂ hm
  rcases pureMul_model f a m₁ with h | h
  · rw [h]; exact .fail
  · rw [h]; exact frameFree_ovfMulModel φ hφ a m₁ m₂ hm

/-- For a multiplication that answers as the pure one or fails, `pureMul` removes nothing. -/
theorem pureMul_eq {f : MemFn} (h : ∀ a m r, f a m = .ok r → ovfMulModel a m = .ok r) :
    @ovfRt ⟨pureMul f⟩ = @ovfRt ⟨f⟩ := by
  funext a m
  rcases ovfRt_cases f a m with he | ⟨r, he, h1, h2⟩
  · rcases ovfRt_cases (pureMul f) a m with he' | ⟨r, he', h1, h2⟩
    · rw [he, he']
    · have := pureMul_ref f a m
      rw [he, he'] at this; exact this.elim
  · rw [he]
    have h3 : pureMul f a m = .ok r := by
      unfold pureMul; rw [ite_eq_left (by rw [h1, h a m r h1])]; exact h1
    exact (@ovfRt_iff ⟨pureMul f⟩ a m r).2 ⟨h3, h2⟩

end Middle.Inline.Tag
