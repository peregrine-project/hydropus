import Middle.Inline.Accept.SameFn
import Middle.Inline.Accept.Scoped
import Middle.Inline.Big.Used

/-!
# The part of the module that a run can reach passes its check

`partOf q` prunes the module, builds the smaller one and compares the two (`partB`). **`partOf_some`: it gives a module** for every built `q` whose text has `modW` and that
has no function with the name of a linked one (`extsB`). There is no bound on its size.

* `usedNames_closed`: the fuel of `usedNames` is enough, so the names are closed under the calls of the functions.
* `partB` compares at most `partFuel` operations of a block, and is false for a longer one; `partFuel` is computed from the module and suffices (`partFuel_ok`).
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.Used
open Middle.RouteRR.RcM
open Middle.Inline.Big

namespace Middle.Inline.Accept

/-! ## The names are closed -/

/-- The number of names in the functions whose name is not in `acc`. -/
def costR (fs : List MFunc) (acc : List String) : Nat := ((fs.filter fun f => !acc.contains f.name).flatMap MFunc.refs).length

theorem costR_cons {s : String} {acc : List String} (hs : acc.contains s = false) : ∀ fs : List MFunc,
    costR fs acc = costR fs (s :: acc) + ((fs.filter (·.name == s)).flatMap MFunc.refs).length
  | [] => rfl
  | f :: fs => by
    have ih := costR_cons hs fs
    unfold costR at ih ⊢
    by_cases h1 : f.name = s
    · subst h1
      have h2 : (List.contains (f.name :: acc) f.name) = true := by simp
      have h3 : (f.name == f.name) = true := by simp
      simp only [List.filter_cons, hs, h2, h3, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.flatMap_cons, List.length_append]
      omega
    · have h2 : (List.contains (s :: acc) f.name) = acc.contains f.name := by simp [h1]
      have h3 : (f.name == s) = false := by simpa using h1
      simp only [List.filter_cons, h2, h3, Bool.false_eq_true, ite_false]
      split
      · simp only [List.flatMap_cons, List.length_append]; omega
      · exact ih

theorem reachN_closed (P : MModule) : ∀ (n : Nat) (todo acc : List String), todo.length + costR P.funcs acc ≤ n →
    (∀ s ∈ acc, ∀ r ∈ P.refsOf s, r ∈ acc ∨ r ∈ todo) →
      (∀ s ∈ acc, s ∈ reachN P n todo acc) ∧ (∀ s ∈ todo, s ∈ reachN P n todo acc) ∧ ∀ s ∈ reachN P n todo acc, ∀ r ∈ P.refsOf s, r ∈ reachN P n todo acc
  | 0, todo, acc, h, hc => by
    obtain rfl : todo = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨fun _ h => h, by simp, fun s hs r hr => (hc s hs r hr).resolve_right (by simp)⟩
  | n + 1, [], acc, _, hc => ⟨fun _ h => h, by simp, fun s hs r hr => (hc s hs r hr).resolve_right (by simp)⟩
  | n + 1, s :: todo, acc, h, hc => by
    rw [List.length_cons] at h
    rw [reachN]
    split
    · rename_i hs
      have hs' : s ∈ acc := List.contains_iff_mem.1 hs
      obtain ⟨h1, h2, h3⟩ := reachN_closed P n todo acc (by omega) fun x hx r hr => (hc x hx r hr).elim .inl fun h => by
        rcases List.mem_cons.1 h with rfl | h
        · exact .inl hs'
        · exact .inr h
      exact ⟨h1, fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h1 _ hs'
        · exact h2 _ hx, h3⟩
    · rename_i hs
      have hs' : acc.contains s = false := by simpa using hs
      have h4 := costR_cons hs' P.funcs
      obtain ⟨h1, h2, h3⟩ := reachN_closed P n (P.refsOf s ++ todo) (s :: acc) (by
        rw [List.length_append]
        unfold MModule.refsOf
        omega) fun x hx r hr => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact .inr (List.mem_append_left _ hr)
          · rcases hc x hx r hr with h | h
            · exact .inl (List.mem_cons_of_mem _ h)
            · rcases List.mem_cons.1 h with rfl | h
              · exact .inl (List.mem_cons_self ..)
              · exact .inr (List.mem_append_right _ h)
      exact ⟨fun x hx => h1 x (List.mem_cons_of_mem _ hx), fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h1 _ (List.mem_cons_self ..)
        · exact h2 _ (List.mem_append_right _ hx), h3⟩

/-- **The names that a run can reach have the roots and are closed under the calls.** -/
theorem usedNames_closed (roots : List String) (P : MModule) :
    (∀ s ∈ roots, s ∈ usedNames roots P) ∧ ∀ fn ∈ P.funcs, fn.name ∈ usedNames roots P → ∀ r ∈ fn.refs, r ∈ usedNames roots P := by
  have h0 : costR P.funcs List.nil = (P.funcs.flatMap MFunc.refs).length := by simp [costR]
  obtain ⟨-, h1, h2⟩ := reachN_closed P (roots.length + (P.funcs.flatMap MFunc.refs).length + 1) roots List.nil (by rw [h0]; omega) (by simp)
  exact ⟨h1, fun fn hf hn r hr => h2 _ hn r (List.mem_flatMap.2 ⟨fn, List.mem_filter.2 ⟨hf, by simp⟩, hr⟩)⟩

/-! ## The check -/

/-- The functions of a built module have the names of functions with a body. -/
theorem functions_name {m : MModule} {b : Built} (h : buildModule m = some b) {s : ByteArray} (hs : s ∈ b.functions) :
    ∃ fn ∈ m.funcs, fn.blocks ≠ [] ∧ sym fn.name = s := by
  unfold Built.functions at hs
  rw [Std.HashMap.mem_ofList, List.contains_iff_mem, List.map_map] at hs
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hs
  have h1 : q.1 ∈ b.fs.map (·.1) := List.mem_map.2 ⟨q, hq, rfl⟩
  rw [(buildModule_spec h).2.1] at h1
  obtain ⟨fn, hfn, hn⟩ := List.mem_map.1 h1
  have h2 := List.mem_filter.1 hfn
  exact ⟨fn, h2.1, by simpa using h2.2, congrArg sym hn⟩

/-- **The two built modules agree on the names of the part.** -/
theorem part_used {m : MModule} {b b' : Built} {roots : List String} {n : Nat} (hb : buildModule m = some b) (hb' : buildModule (pruneMod roots m) = some b')
    (hs : ∀ f ∈ m.funcs, f.blocks.length ≤ n ∧ ∀ β ∈ f.blocks, β.ops.size < n) {M : ModuleEnv b.ctx} {M' : ModuleEnv b'.ctx} (hM : M.functions = b.functions)
    (hM' : M'.functions = b'.functions) : usedB ((usedNames roots m).map sym) n M M' = true := by
  refine List.all_eq_true.2 fun s hsK => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hsK
  rw [hM, hM']
  have hin : ∀ fn ∈ m.funcs, fn.name = t → fn ∈ (pruneMod roots m).funcs := fun fn hf e => by
    rw [pruneMod_funcs]; exact List.mem_filter.2 ⟨hf, List.contains_iff_mem.2 (e ▸ ht)⟩
  by_cases hex : ∃ fn ∈ m.funcs, fn.name = t ∧ fn.blocks ≠ []
  · obtain ⟨fn, hf, rfl, hne⟩ := hex
    obtain ⟨f, h1, L, P, β0, βs, h2⟩ := buildModule_are hb fn hf hne
    obtain ⟨f', h1', L', P', β0', βs', h2'⟩ := buildModule_are hb' fn (hin fn hf rfl) hne
    rw [h1, h1']
    exact h2.same h2' (fun r hr => List.mem_map_of_mem ((usedNames_closed roots m).2 fn hf ht r hr)) (hs fn hf).1 (hs fn hf).2
  · have h0 : ∀ fn ∈ m.funcs, fn.name = t → fn.blocks = [] := fun fn hf e => by
      by_contra hne
      exact hex ⟨fn, hf, e, hne⟩
    rw [build_noBody hb h0, build_noBody hb' fun fn hf => h0 fn (List.mem_of_mem_filter hf)]

/-- **`partOf` gives the smaller module.** -/
theorem partOf_some {C : Compiled} {q : VBuilt} (hq : buildC C = some q) (hm : modW q.C.module = true) (he : extsB (bare q) = true) :
    ∃ q', partOf q = some q' := by
  have hb := (buildC_ok hq).2
  have hm' : modW (partC q.C).module = true := modW_sub hm List.filter_sublist
  obtain ⟨b', hb'⟩ := buildModule_ok hm'
  have hq' : buildC (partC q.C) = some ⟨partC q.C, b'⟩ := by unfold buildC; rw [hb']
  have hu : usedB (partNames q.C) (partFuel q.C) (bare q) (bare (⟨partC q.C, b'⟩ : VBuilt)) = true :=
    part_used hb hb' (fun _ => partFuel_ok) rfl rfl
  have ho : onlyB (partNames q.C) (bare (⟨partC q.C, b'⟩ : VBuilt)) = true := by
    simp only [onlyB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun s hsk => ?_, fun g hg => by cases hg⟩
    obtain ⟨fn, hf, -, rfl⟩ := functions_name hb' (Std.HashMap.mem_keys.1 hsk)
    exact List.mem_map_of_mem (List.contains_iff_mem.1 (List.mem_filter.1 hf).2)
  have hr : E2E.rootSym ∈ partNames q.C := List.mem_map_of_mem ((usedNames_closed partRoots q.C.module).1 _ (by simp [partRoots]))
  refine ⟨⟨partC q.C, b'⟩, ?_⟩
  unfold partOf
  rw [hq']
  dsimp only
  rw [ite_eq_left]
  simp only [partB, hu, he, ho, decide_eq_true hr, Bool.and_self]

/-- The checks of the built module give the condition on the linked functions. -/
theorem exts_of_linked {q : VBuilt} (h : linkedB q = true) : extsB (bare q) = true := by
  refine List.all_eq_true.2 fun n hn => List.all_eq_true.1 h n ?_
  simp only [List.mem_cons, List.mem_append] at hn ⊢
  tauto

end Middle.Inline.Accept
