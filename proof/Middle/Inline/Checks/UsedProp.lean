import PureVeir.Proof.Used.End

/-!
# pure-veir's theorems on a part of a module, with the comparison as a proposition

`UsedP K M M'` says that every function with a name in `K` is the same in `M` and `M'`, by pure-veir's comparison with some bound and some pairs. The
check `usedB` computes one bound and one list of pairs and implies it (`usedP_of_B`). The theorems are those of `PureVeir/Proof/Used` with `UsedP` as the
premise: `used_okP` (a run that returns), `whole_kernelP`, `whole_runsP`, `part_runP`.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof

namespace Middle.Inline.Checks

open PureVeir.Proof.Used Lean.Order
open PureVeir.Proof.Mpn (KernelRuns kernelNames kernelOracle)

variable {ctx ctx' : WfIRContext OpCode} {K : List ByteArray} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'}

/-- `usedB` with any pairs of values and blocks and any bound: what its soundness needs. -/
def UsedP (K : List ByteArray) (M : ModuleEnv ctx) (M' : ModuleEnv ctx') : Prop :=
  ∀ s ∈ K, match M.functions[s]?, M'.functions[s]? with
    | some f, some f' => ∃ n V B, funcSameLB K n V B f f' = true
    | none, none => True
    | _, _ => False

theorem usedP_of_B {n : Nat} (h : usedB K n M M' = true) : UsedP K M M' := fun s hs => by
  have hk := List.all_eq_true.mp h s hs
  cases e : M.functions[s]? <;> cases e' : M'.functions[s]? <;> rw [e, e'] at hk <;> dsimp only at hk ⊢
  · cases hk
  · cases hk
  · exact ⟨_, _, _, hk⟩

theorem used_oleP {f : Bool} (h : UsedP K M M') (hE : ExtLe f K M M') : OrLe f K (interpretSym M) (interpretSym M') := by
  refine interpretSym.fixpoint_induct M (fun F => OrLe f K F (interpretSym M')) ?_ ?_
  · refine admissible_pi_apply (β := fun _ => Array RuntimeValue → MemoryState →
        Interp (MemoryState × Array RuntimeValue))
      (fun s fs => s ∈ K → ∀ a m, GIn K m → OLe f (fun r r' => r = r' ∧ GIn K r.1) (fs a m) (interpretSym M' s a m))
      fun s => ?_
    refine admissible_pi _ fun _ => ?_
    refine admissible_pi_apply (β := fun _ => MemoryState → Interp (MemoryState × Array RuntimeValue))
      (fun a fa => ∀ m, GIn K m → OLe f (fun r r' => r = r' ∧ GIn K r.1) (fa m) (interpretSym M' s a m)) fun a => ?_
    refine admissible_pi_apply (β := fun _ => Interp (MemoryState × Array RuntimeValue))
      (fun m fm => GIn K m → OLe f (fun r r' => r = r' ∧ GIn K r.1) fm (interpretSym M' s a m)) fun m => ?_
    exact Interp.admissible_of_ub _ fun _ => trivial
  · intro F ih s hs a m hm
    have hk := h s hs
    rw [interpretSym.eq_1 M']
    dsimp only
    cases e : M.functions[s]? with
    | some q =>
      cases e' : M'.functions[s]? with
      | some q' =>
        rw [e, e'] at hk
        obtain ⟨n, V, B, hk⟩ := hk
        exact funcSame_run ih hk a hm
      | none => rw [e, e'] at hk; cases hk
    | none =>
      cases e' : M'.functions[s]? with
      | some q' => rw [e, e'] at hk; cases hk
      | none =>
        have := hE s hs e a m hm
        unfold extO at this
        cases h1 : M.externals s <;> cases h2 : M'.externals s <;> rw [h1, h2] at this <;> exact this

/-- **A run of `M` that returns is a run of `M'`.** -/
theorem used_okP (h : UsedP K M M') (hE : ExtBelow K M M') {s : ByteArray} (hs : s ∈ K) {a : Array RuntimeValue} {m : MemoryState}
    (hm : GIn K m) {r : MemoryState × Array RuntimeValue} (hr : interpretSym M s a m = .ok r) : interpretSym M' s a m = .ok r := by
  have hE' : ExtLe false K M M' := fun s hs hn a m hm => by
    rcases e : extO M s a m with o | (_ | o) | r
    · exact fun h => by cases h
    · trivial
    · exact fun h => by cases h
    · exact ⟨r, (hE s hs hn a m r e).1, rfl, gin_of_globals hm (hE s hs hn a m r e).2⟩
  have := used_oleP h hE' s hs a m hm
  rw [hr] at this
  obtain ⟨r', h1, h2, -⟩ := this
  rw [h1, ← h2]

theorem fun_iffP (h : UsedP K M M') {s : ByteArray} (hs : s ∈ K) : M.functions[s]? = none ↔ M'.functions[s]? = none := by
  have hk := h s hs
  cases e : M.functions[s]? <;> cases e' : M'.functions[s]? <;> rw [e, e'] at hk <;> simp at hk ⊢

theorem whole_kernelP {al fr : Hdl} (hu : UsedP K M M') (h : extsB M = true) {n : String} (hn : n ∈ kernelNames) :
    interpretSym (whole K (modelExt al fr) M M') (sym n) = keepG (keptO K (interpretSym M') (sym n)) := by
  have hf := extsB_none h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn))))
  obtain ⟨h1, h2, h3, h4⟩ := (show ∀ n ∈ kernelNames,
      n ≠ "pg_alloc" ∧ n ≠ "pg_free" ∧ n ≠ "pg_num_alloc" ∧ n ≠ "pg_num_free" by decide) n hn
  rw [interpretSym_ext (M := whole K (modelExt al fr) M M') hf]
  unfold keptO
  by_cases hs : sym n ∈ K
  · rw [ite_eq_left hs, interpretSym_ext ((fun_iffP hu hs).mp hf)]
    funext a m
    unfold extO keepG
    simp only [whole, ite_eq_left hs]
    cases M'.externals (sym n) with
    | none => rfl
    | some g => rfl
  · rw [ite_eq_right hs]
    funext a m
    unfold extO
    simp only [whole, ite_eq_right hs, modelExt, ite_eq_right (sym_ne h1), ite_eq_right (sym_ne h2),
      ite_eq_right (sym_ne h3), ite_eq_right (sym_ne h4)]

theorem whole_runsP {al fr : Hdl} (hu : UsedP K M M') (h : extsB M = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) : KernelRuns (interpretSym (whole K (modelExt al fr) M M')) :=
  Used.kernelRuns_congr (fun _ hn => whole_kernelP hu h hn) (kernelRuns_keepG hK)

/-- **A run of the whole module over the externals of the part gives that of the part.** -/
theorem part_runP {D : ByteArray → Option Hdl} {s : ByteArray} (h : UsedP K M M') (hs : s ∈ K) {m : MemoryState} (hm : GIn K m)
    {a : Array RuntimeValue} {Q : MemoryState × Array RuntimeValue → Prop}
    (hr : ∃ r, interpretSym (whole K D M M') s a m = .ok r ∧ Q r) : ∃ r, interpretSym M' s a m = .ok r ∧ Q r :=
  hr.imp fun _ h1 => ⟨used_okP (M := whole K D M M') h whole_below hs hm h1.1, h1.2⟩

end Middle.Inline.Checks
