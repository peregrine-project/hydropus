import LcnfProof.PassB4.Prog3
import EraseProof.Final
import LcnfProof.LBEnv.Correct
import Mathlib.Data.Finset.Card

/-!
# `inputCheck` holds for closed programs

`inputCheck lenv t` (`PassB4/Prog3.lean`) asks: `t` is closed, its constants are in
`reachable lenv t`, and every reachable constant with a body has a closed body whose constants are
reachable. The last part is a property of `reachable` alone: after `lenv.length + 1` rounds of
`reachStep` the list is closed under the constants of the bodies of its members
(`reachable_closed`). Each round that does not close the list adds a constant with a body in
`lenv`, and there are at most `lenv.length` of them (`iter_count_or_closed`). So `inputCheck` holds
for every closed term in an environment whose bodies are closed (`inputCheck_of_closed`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure
open Metalean (Defeq)

namespace LcnfProof.PassB5

open LcnfProof.LBEnv LcnfProof.PassB

/-! ## Insertion without duplicates -/

/-- The step of `reachStep` and `reachable`: append `r` unless it is present. -/
def addNew (acc : List Kername) (r : Kername) : List Kername :=
  if acc.contains r then acc else acc ++ [r]

theorem mem_foldl_addNew : ∀ (refs acc : List Kername) (x : Kername),
    x ∈ refs.foldl addNew acc ↔ x ∈ acc ∨ x ∈ refs
  | [], acc, x => by simp
  | r :: rs, acc, x => by
    rw [List.foldl_cons, mem_foldl_addNew rs]
    unfold addNew
    split
    · rename_i h
      have hr : r ∈ acc := List.contains_iff_mem.mp h
      constructor
      · rintro (h1 | h1)
        · exact .inl h1
        · exact .inr (List.mem_cons_of_mem _ h1)
      · rintro (h1 | h1)
        · exact .inl h1
        · rcases List.mem_cons.mp h1 with rfl | h1
          · exact .inl hr
          · exact .inr h1
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      tauto

/-! ## One round -/

/-- The constants of the body of `kn`, as `reachStep` reads them. -/
def refsOf (lenv : GlobalDeclarations) (kn : Kername) : List Kername :=
  match lookupConst lenv kn with
  | some { cst_body := some b } => constsOf b
  | _ => []

theorem reachStep_eq (lenv : GlobalDeclarations) (kns : List Kername) :
    reachStep lenv kns = kns.foldl (fun acc kn => (refsOf lenv kn).foldl addNew acc) kns := rfl

theorem mem_foldl_refs (lenv : GlobalDeclarations) : ∀ (kns acc : List Kername) (x : Kername),
    x ∈ kns.foldl (fun acc kn => (refsOf lenv kn).foldl addNew acc) acc ↔
      x ∈ acc ∨ ∃ kn ∈ kns, x ∈ refsOf lenv kn
  | [], acc, x => by simp
  | k :: ks, acc, x => by
    rw [List.foldl_cons, mem_foldl_refs lenv ks, mem_foldl_addNew]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

theorem mem_reachStep {lenv : GlobalDeclarations} {kns : List Kername} {x : Kername} :
    x ∈ reachStep lenv kns ↔ x ∈ kns ∨ ∃ kn ∈ kns, x ∈ refsOf lenv kn := by
  rw [reachStep_eq, mem_foldl_refs]

/-! ## Iteration -/

/-- `k` rounds of `reachStep`. -/
def iter (lenv : GlobalDeclarations) : Nat → List Kername → List Kername
  | 0, s => s
  | k + 1, s => reachStep lenv (iter lenv k s)

theorem foldl_range_eq_iter (lenv : GlobalDeclarations) (s : List Kername) :
    ∀ k, (List.range k).foldl (fun acc _ => reachStep lenv acc) s = iter lenv k s
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_range_eq_iter lenv s k]
    rfl

theorem iter_mono (lenv : GlobalDeclarations) (s : List Kername) :
    ∀ k, ∀ x ∈ s, x ∈ iter lenv k s
  | 0, _, h => h
  | k + 1, x, h => mem_reachStep.mpr (.inl (iter_mono lenv s k x h))

/-- Closed under the constants of the bodies. -/
def RClosed (lenv : GlobalDeclarations) (S : List Kername) : Prop :=
  ∀ kn ∈ S, ∀ x ∈ refsOf lenv kn, x ∈ S

/-- The constants with a body. -/
def HasBody (lenv : GlobalDeclarations) (kn : Kername) : Prop :=
  ∃ b, lookupConst lenv kn = some { cst_body := some b }

theorem hasBody_of_refs {lenv : GlobalDeclarations} {kn x : Kername} (h : x ∈ refsOf lenv kn) :
    HasBody lenv kn := by
  unfold refsOf at h
  split at h
  · rename_i b hb; exact ⟨b, hb⟩
  · simp at h

theorem key_of_hasBody {lenv : GlobalDeclarations} {kn : Kername} (h : HasBody lenv kn) :
    kn ∈ lenv.map (·.1) := by
  obtain ⟨b, hb⟩ := h
  unfold lookupConst at hb
  split at hb
  · rename_i k cb hf
    have hm := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    have hk' : k = kn := eq_of_beq hk
    subst hk'
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  · cases hb

open Classical in
/-- The number of constants of `S` that have a body. -/
noncomputable def count (lenv : GlobalDeclarations) (S : List Kername) : Nat :=
  ((lenv.map (·.1)).toFinset.filter fun kn => kn ∈ S ∧ HasBody lenv kn).card

open Classical in
theorem count_le (lenv : GlobalDeclarations) (S : List Kername) : count lenv S ≤ lenv.length := by
  unfold count
  calc _ ≤ (lenv.map (·.1)).toFinset.card := Finset.card_filter_le _ _
    _ ≤ (lenv.map (·.1)).length := List.toFinset_card_le _
    _ = lenv.length := List.length_map _

open Classical in
theorem count_mono {lenv : GlobalDeclarations} {S S' : List Kername} (h : ∀ x ∈ S, x ∈ S') :
    count lenv S ≤ count lenv S' := by
  unfold count
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, h _ hx.2.1, hx.2.2⟩

open Classical in
/-- A round that adds no constant with a body closes the list it produces. -/
theorem closed_of_count_eq {lenv : GlobalDeclarations} {S : List Kername}
    (h : count lenv (reachStep lenv S) ≤ count lenv S) : RClosed lenv (reachStep lenv S) := by
  have hsub : ∀ x ∈ S, x ∈ reachStep lenv S := fun x hx => mem_reachStep.mpr (.inl hx)
  have heq : ((lenv.map (·.1)).toFinset.filter fun kn => kn ∈ S ∧ HasBody lenv kn) =
      ((lenv.map (·.1)).toFinset.filter fun kn => kn ∈ reachStep lenv S ∧ HasBody lenv kn) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hsub _ hx.2.1, hx.2.2⟩
    · exact h
  intro kn hkn x hx
  have hb := hasBody_of_refs hx
  have hmem : kn ∈ ((lenv.map (·.1)).toFinset.filter
      fun kn => kn ∈ reachStep lenv S ∧ HasBody lenv kn) := by
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨key_of_hasBody hb, hkn, hb⟩
  rw [← heq] at hmem
  simp only [Finset.mem_filter] at hmem
  exact mem_reachStep.mpr (.inr ⟨kn, hmem.2.1, hx⟩)

theorem closed_step {lenv : GlobalDeclarations} {S : List Kername} (h : RClosed lenv S) :
    RClosed lenv (reachStep lenv S) := by
  have hiff : ∀ x, x ∈ reachStep lenv S ↔ x ∈ S := fun x => by
    rw [mem_reachStep]
    constructor
    · rintro (h1 | ⟨kn, hk, h1⟩)
      · exact h1
      · exact h kn hk x h1
    · exact fun h1 => .inl h1
  intro kn hkn x hx
  rw [hiff] at hkn ⊢
  exact h kn hkn x hx

/-- After `k` rounds, at least `k` constants with a body have been collected, or the list is
closed. -/
theorem iter_count_or_closed (lenv : GlobalDeclarations) (s : List Kername) :
    ∀ k, k ≤ count lenv (iter lenv k s) ∨ RClosed lenv (iter lenv k s)
  | 0 => .inl (Nat.zero_le _)
  | k + 1 => by
    rcases iter_count_or_closed lenv s k with h | h
    · by_cases hc : count lenv (iter lenv (k + 1) s) ≤ count lenv (iter lenv k s)
      · exact .inr (closed_of_count_eq hc)
      · exact .inl (by omega)
    · exact .inr (closed_step h)

/-- `reachable` is closed under the constants of the bodies of its members. -/
theorem reachable_closed (lenv : GlobalDeclarations) (t : LBTerm) :
    RClosed lenv (reachable lenv t) := by
  unfold reachable
  simp only
  rw [foldl_range_eq_iter]
  rcases iter_count_or_closed lenv _ (lenv.length + 1) with h | h
  · exact absurd h (Nat.not_le.mpr (Nat.lt_succ_of_le (count_le lenv _)))
  · exact h

/-- The constants of `t` are reachable. -/
theorem consts_reachable (lenv : GlobalDeclarations) (t : LBTerm) :
    ∀ x ∈ constsOf t, x ∈ reachable lenv t := by
  intro x hx
  unfold reachable
  simp only
  rw [foldl_range_eq_iter]
  apply iter_mono
  have := (mem_foldl_addNew (constsOf t) [] x).mpr (.inr hx)
  exact this

theorem memK_iff {kn : Kername} {l : List Kername} : memK kn l = true ↔ kn ∈ l := by
  unfold memK
  simp

/-! ## `inputCheck` -/

/-- **`inputCheck` holds for every closed term in an environment with closed bodies.** -/
theorem inputCheck_of_closed {lenv : GlobalDeclarations} {t : LBTerm} (ht : closedn 0 t = true)
    (hcl : BodiesClosedL lenv) : inputCheck lenv t = true := by
  unfold inputCheck
  simp only [Bool.and_eq_true, List.all_eq_true, memK_iff]
  refine ⟨⟨ht, consts_reachable lenv t⟩, fun kn hkn => ?_⟩
  split
  · rename_i b hb
    refine Bool.and_eq_true_iff.mpr ⟨hcl kn _ b hb rfl, List.all_eq_true.mpr fun x hx => ?_⟩
    rw [memK_iff]
    apply reachable_closed lenv t kn hkn
    simp [refsOf, hb, hx]
  · rfl

/-! ## The eraser's output -/

/-- **The eraser's output satisfies `inputCheck`**: under the hypotheses of `erase_correct` other
than the source evaluation, a successful run of `eraseEntry` returns an untyped program whose main
term is closed, whose constant bodies are closed, and which satisfies `inputCheck`. -/
theorem eraseEntry_inputCheck {P decls : List ConstantInfo} {ζ : Metalean.Sigs}
    {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView} {cfg : ErasureConfig} {lps : List Name}
    {e : Expr} {t : Metalean.Expr ζ lps.length 0} {p : Program} {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsOK E B view cfg P) (he : TrM E B lps .nil [] e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hfrag : collectDeps view cfg e = .ok decls) (hrun : eraseEntry view cfg e = pure (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧ closedn 0 tb = true ∧ BodiesClosedL lenv ∧
      inputCheck lenv tb = true := by
  obtain ⟨lenv, tb, hp, her, -, hlc⟩ :=
    erasePure_erases henv hwf hview hpre he hty hfrag (eraseEntry_pure hfrag hrun)
  have hc : closedn 0 tb = true := by simpa using Erases.closed he her
  have hb := LenvClosed.bodiesClosedL hlc
  exact ⟨lenv, tb, hp, hc, hb, inputCheck_of_closed hc hb⟩

end LcnfProof.PassB5
