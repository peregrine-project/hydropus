import PureVeir.Compiler.Used
import PureVeir.Proof.Used.End

/-!
# The names that `usedNames` gives are closed

`usedNames roots P` follows the references from `roots` with fuel. The fuel is enough: the names contain the roots (`usedNames_roots`) and every name that a
function with a name among them refers to (`usedNames_closed`). The measure is the number of references in the functions not yet visited (`restRefs`).
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof

namespace Middle.Inline.Checks

/-- The number of references in the functions whose names are not in `acc`. -/
def restRefs (fs : List MFunc) (acc : List String) : Nat := (fs.map fun f => if acc.contains f.name then 0 else f.refs.length).sum

theorem restRefs_cons {s : String} {acc : List String} (hs : acc.contains s = false) : ∀ fs : List MFunc,
    ((fs.filter (·.name == s)).flatMap MFunc.refs).length + restRefs fs (s :: acc) = restRefs fs acc
  | [] => rfl
  | f :: fs => by
    have ih := restRefs_cons hs fs
    by_cases h : f.name = s
    · subst h
      simp only [restRefs, List.map_cons, List.sum_cons, List.filter_cons, beq_self_eq_true, ite_true, List.flatMap_cons,
        List.length_append, List.contains_cons, Bool.true_or, hs, Bool.false_eq_true, ite_false] at ih ⊢
      omega
    · have h1 : (f.name == s) = false := by simpa using h
      simp only [restRefs, List.map_cons, List.sum_cons, List.filter_cons, h1, List.contains_cons, Bool.false_or,
        Bool.false_eq_true, ite_false] at ih ⊢
      omega

theorem restRefs_nil (fs : List MFunc) : restRefs fs List.nil = (fs.flatMap MFunc.refs).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp_all [restRefs]

theorem reachN_acc (P : MModule) : ∀ (n : Nat) (todo acc : List String), ∀ s ∈ acc, s ∈ reachN P n todo acc
  | 0, _, _, _, h => h
  | _ + 1, [], _, _, h => h
  | n + 1, t :: todo, acc, s, h => by
    unfold reachN
    split
    · exact reachN_acc P n todo acc s h
    · exact reachN_acc P n _ _ s (List.mem_cons_of_mem _ h)

theorem reachN_todo (P : MModule) : ∀ (n : Nat) (todo acc : List String), todo.length + restRefs P.funcs acc < n →
    ∀ s ∈ todo, s ∈ reachN P n todo acc
  | 0, _, _, h, _, _ => absurd h (by omega)
  | n + 1, [], _, _, _, h => by cases h
  | n + 1, t :: todo, acc, hn, s, h => by
    unfold reachN
    simp only [List.length_cons] at hn
    split
    · rename_i hc
      rcases List.mem_cons.1 h with rfl | h
      · exact reachN_acc P n todo acc s (by simpa using hc)
      · exact reachN_todo P n todo acc (by omega) s h
    · rename_i hc
      have h2 := restRefs_cons (by simpa using hc) P.funcs
      rcases List.mem_cons.1 h with rfl | h
      · exact reachN_acc P n _ _ s List.mem_cons_self
      · refine reachN_todo P n _ _ ?_ s (List.mem_append_right _ h)
        simp only [List.length_append, MModule.refsOf]
        omega

theorem reachN_closed (P : MModule) : ∀ (n : Nat) (todo acc : List String), todo.length + restRefs P.funcs acc < n →
    (∀ s ∈ acc, ∀ r ∈ P.refsOf s, r ∈ acc ∨ r ∈ todo) →
    ∀ s ∈ reachN P n todo acc, ∀ r ∈ P.refsOf s, r ∈ reachN P n todo acc
  | 0, _, _, h, _ => absurd h (by omega)
  | n + 1, [], acc, _, hI => fun s hs r hr => by
    rcases hI s hs r hr with h | h
    · exact h
    · cases h
  | n + 1, t :: todo, acc, hn, hI => by
    unfold reachN
    simp only [List.length_cons] at hn
    split
    · rename_i hc
      refine reachN_closed P n todo acc (by omega) fun s hs r hr => ?_
      rcases hI s hs r hr with h | h
      · exact .inl h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inl (by simpa using hc)
        · exact .inr h
    · rename_i hc
      have h2 := restRefs_cons (by simpa using hc) P.funcs
      refine reachN_closed P n _ _ (by simp only [List.length_append, MModule.refsOf]; omega) fun s hs r hr => ?_
      rcases List.mem_cons.1 hs with rfl | hs
      · exact .inr (List.mem_append_left _ hr)
      · rcases hI s hs r hr with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inl List.mem_cons_self
          · exact .inr (List.mem_append_right _ h)

/-- **The names that `usedNames` gives are closed**: the fuel is enough. -/
theorem usedNames_closed (roots : List String) (P : MModule) : ∀ s ∈ usedNames roots P, ∀ r ∈ P.refsOf s, r ∈ usedNames roots P :=
  reachN_closed P _ roots List.nil (by rw [restRefs_nil]; omega) (by simp)

theorem usedNames_roots (roots : List String) (P : MModule) : ∀ s ∈ roots, s ∈ usedNames roots P :=
  reachN_todo P _ roots List.nil (by rw [restRefs_nil]; omega)

end Middle.Inline.Checks
