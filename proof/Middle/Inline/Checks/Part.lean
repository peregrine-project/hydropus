import Middle.Inline.Checks.BuildSame
import Middle.Inline.Checks.UsedNames
import Middle.Inline.Checks.UsedProp
import Middle.Inline.Big.Used

/-!
# The part of a module has the functions of the module

These theorems are what the check `partB` is used for, for every module that builds and whose part builds.

* `part_same`: the functions with the names of the part are the same in both built modules (`UsedP`).
* `part_onlyB`: the smaller built module has no other names.
* `linkedL`: the linked functions have no body in the emitted module, a condition on the list of functions; `linkedB_of` gives the condition on the
  built module.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open E2E (Tm)
open Middle.RouteRR.RcM

namespace Middle.Inline.Checks

open Middle.Inline.Big

/-! ## The functions by symbol -/

theorem built_none_iff {m : MModule} {b : Built} (h : buildModule m = some b) (s : String) :
    b.functions[sym s]? = none ↔ ∀ fn ∈ m.funcs, fn.name = s → fn.blocks = [] := by
  constructor
  · intro hn fn hfn he
    by_contra hne
    obtain ⟨f, hf, -⟩ := (buildModule_spec h).2.2 fn hfn hne
    rw [← he, Built.lookup_mem h hf] at hn
    cases hn
  · exact build_noBody h

theorem built_key {m : MModule} {b : Built} (h : buildModule m = some b) {s : ByteArray} (hs : b.functions[s]? ≠ none) :
    ∃ fn ∈ m.funcs, sym fn.name = s := by
  by_contra hn
  apply hs
  unfold Built.functions
  refine Std.HashMap.getElem?_ofList_of_contains_eq_false ?_
  rw [← Bool.not_eq_true, List.contains_iff_mem]
  intro hm
  simp only [List.map_map, List.mem_map] at hm
  obtain ⟨q, hq, he⟩ := hm
  have h1 : q.1 ∈ b.fs.map (·.1) := List.mem_map.2 ⟨q, hq, rfl⟩
  rw [(buildModule_spec h).2.1] at h1
  obtain ⟨fn, hfn, hname⟩ := List.mem_map.1 h1
  exact hn ⟨fn, (List.mem_filter.1 hfn).1, by rw [hname]; exact he⟩

/-! ## The part -/

/-- **The part of a module has the functions of the module**: what the check `usedB` was for, without a bound on the sizes. -/
theorem part_same {m : MModule} {roots : List String} {b b' : Built} (h : buildModule m = some b)
    (h' : buildModule (pruneMod roots m) = some b') {ex ex'} :
    UsedP ((usedNames roots m).map sym) ({ functions := b.functions, externals := ex } : ModuleEnv b.ctx)
      ({ functions := b'.functions, externals := ex' } : ModuleEnv b'.ctx) := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  have hmem : ∀ fn : MFunc, fn.name = t → (fn ∈ (pruneMod roots m).funcs ↔ fn ∈ m.funcs) := fun fn he => by
    rw [pruneMod_funcs, List.mem_filter, he]
    simp [ht]
  have hiff : b.functions[sym t]? = none ↔ b'.functions[sym t]? = none := by
    rw [built_none_iff h, built_none_iff h']
    exact ⟨fun H fn hfn he => H fn ((hmem fn he).1 hfn) he, fun H fn hfn he => H fn ((hmem fn he).2 hfn) he⟩
  dsimp only
  cases e : b.functions[sym t]? with
  | none => rw [hiff.1 e]; trivial
  | some f =>
    cases e' : b'.functions[sym t]? with
    | none => rw [hiff.2 e'] at e; cases e
    | some f' =>
      have hex : ¬ ∀ fn ∈ m.funcs, fn.name = t → fn.blocks = [] := fun H => by
        rw [(built_none_iff h t).2 H] at e; cases e
      push Not at hex
      obtain ⟨fn, hfn, rfl, hne⟩ := hex
      refine build_same h h' hfn ((hmem fn rfl).2 hfn) hne (fun r hr => ?_) e e'
      exact List.mem_map.2 ⟨r, usedNames_closed roots m _ ht r
        (List.mem_flatMap.2 ⟨fn, List.mem_filter.2 ⟨hfn, by simp⟩, hr⟩), rfl⟩

theorem part_onlyB {m : MModule} {roots : List String} {b' : Built} (h' : buildModule (pruneMod roots m) = some b') {ex} :
    Used.onlyB ((usedNames roots m).map sym) ({ functions := b'.functions, externals := ex } : ModuleEnv b'.ctx) = true := by
  simp only [Used.onlyB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun s hs => ?_, fun g hg => by cases hg⟩
  have h1 : b'.functions[s]? ≠ none := by
    have := Std.HashMap.mem_keys.1 hs
    simpa using this
  obtain ⟨fn, hfn, rfl⟩ := built_key h' h1
  rw [pruneMod_funcs, List.mem_filter] at hfn
  exact List.mem_map.2 ⟨fn.name, by simpa using hfn.2, rfl⟩

/-! ## The linked functions -/

/-- The linked functions have no body in the emitted module: a condition on the list of functions. -/
def linkedL (C : Compiled) : Bool :=
  ("pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: (PureVeir.Proof.Mpn.kernelNames ++ PureVeir.Proof.Mpn.Cnt.arrKernels)).all fun n =>
    C.module.funcs.all fun f => f.name != n || f.blocks.isEmpty

/-- `linkedB` needs no built module. -/
theorem linkedB_of {q : VBuilt} (h : buildModule q.C.module = some q.b) (hl : linkedL q.C = true) : linkedB q = true := by
  refine List.all_eq_true.2 fun n hn => ?_
  rw [Option.isNone_iff_eq_none]
  refine (built_none_iff h n).2 fun fn hfn he => ?_
  have := List.all_eq_true.1 (List.all_eq_true.1 hl n hn) fn hfn
  simpa [he] using this

end Middle.Inline.Checks
