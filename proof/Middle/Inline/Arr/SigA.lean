import Middle.Inline.Arr.Prim

/-!
# The signatures of the builtins for arrays

`sigA b` for each builtin `b` of `arrNames`: the kinds of the arguments, the tag of the result, and the obligation (`arr_typed`): the elements of the
result are those of the arguments. The meaning of the builtin is pure-veir's (`arrO`), and so is what the flow check says of it (`arrG`).
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.ArrFront PureVeir.Proof.ArrFront.Fl

namespace Middle.Inline.Arr

/-- The builtins for arrays. -/
def arrNames : List Name :=
  [``Array.size, ``Array.getInternal, ``Array.get!Internal, ``Array.set, ``Array.set!, ``Array.push, ``Array.pop, ``Array.replicate, ``Array.mkEmpty,
   ``Array.emptyWithCapacity]

/-- The kinds of the arguments. The first one is the type of the elements. -/
def arrKinds : Name → List Kd
  | ``Array.size => [.any, .opq arrR]
  | ``Array.getInternal => [.any, .opq arrR, .num, .any]
  | ``Array.get!Internal => [.any, .any, .opq arrR, .num]
  | ``Array.set => [.any, .opq arrR, .num, .any, .any]
  | ``Array.set! => [.any, .opq arrR, .num, .any]
  | ``Array.push => [.any, .opq arrR, .any]
  | ``Array.pop => [.any, .opq arrR]
  | ``Array.replicate => [.any, .num, .any]
  | ``Array.mkEmpty => [.any, .any]
  | ``Array.emptyWithCapacity => [.any, .any]
  | _ => []

/-- The tag of the result: these return a number or an element, the others an array. -/
def arrRes (b : Name) : Option Name := if b ∈ [``Array.size, ``Array.getInternal, ``Array.get!Internal] then none else some arrN

/-- **The result is typed.** -/
theorem arr_typed {b : Name} (hb : b ∈ arrNames) {P : IProg} {A : Tab} {s : Sites} {f : Name} {y : FVarId} {Ss : List (List It)} {vs : List IVal}
    {w : IVal} [Knows s.reps arrR] (hv : ListRel (VT P A s) Ss vs) (hg : Holds A (arrG A f y b Ss)) (hs : ∀ o, arrRes b = some o → s.tag f y = o)
    (h : arrO b vs = some w) : VT P A s (A (.var f y)) w := by
  simp only [arrNames, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [arrO] at h <;> split at h <;> try (cases h; done)
  -- `size`
  · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
    simp only [arrG] at hg
    obtain ⟨us, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .num _ _ (hg _ List.mem_cons_self)
  -- `getInternal`
  · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with | cons h4 hv => cases hv with | nil =>
    simp only [arrG] at hg
    obtain ⟨us, ho, h⟩ := Option.bind_eq_some_iff.1 h
    cases opqOf?_some ho
    obtain ⟨g, z, h5, h6⟩ := h2.elems (r := arrR) rfl opN_arr
    exact eltsT hg h5 h6 _ (List.mem_of_getElem? h)
  -- `get!Internal`
  · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with | cons h4 hv => cases hv with | nil =>
    simp only [arrG] at hg
    obtain ⟨us, ho, rfl⟩ := Option.map_eq_some_iff.1 h
    cases opqOf?_some ho
    obtain ⟨g, z, h5, h6⟩ := h3.elems (r := arrR) rfl opN_arr
    refine (?_ : ∀ o : Option IVal, (∀ u, o = some u → VT P A s (A (.var f y)) u) → VT P A s (A (.var f y)) (o.getD _)) _
      fun u hu => eltsT hg.right h5 h6 u (List.mem_of_getElem? hu)
    intro o ho
    cases o with
    | none => exact h2.mono hg.left.sub
    | some u => exact ho u rfl
  -- `set`
  · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with | cons h4 hv => cases hv with
      | cons h5 hv => cases hv with | nil =>
    simp only [arrG] at hg
    obtain ⟨us, ho, rfl⟩ := Option.map_eq_some_iff.1 h
    cases opqOf?_some ho
    obtain ⟨g, z, h6, h7⟩ := h2.elems (r := arrR) rfl opN_arr
    refine .ofElems (r := arrR) rfl opN_arr (hg _ List.mem_cons_self) (hs _ rfl) fun o ho => ?_
    rcases List.mem_or_eq_of_mem_set ho with ho | rfl
    · exact eltsT hg.tail.right h6 h7 o ho
    · exact h4.mono hg.tail.left.sub
  -- `set!`
  · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with | cons h4 hv => cases hv with | nil =>
    simp only [arrG] at hg
    obtain ⟨us, ho, rfl⟩ := Option.map_eq_some_iff.1 h
    cases opqOf?_some ho
    obtain ⟨g, z, h6, h7⟩ := h2.elems (r := arrR) rfl opN_arr
    refine .ofElems (r := arrR) rfl opN_arr (hg _ List.mem_cons_self) (hs _ rfl) fun o ho => ?_
    rcases List.mem_or_eq_of_mem_set ho with ho | rfl
    · exact eltsT hg.tail.right h6 h7 o ho
    · exact h4.mono hg.tail.left.sub
  -- `push`
  · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with | nil =>
    simp only [arrG] at hg
    obtain ⟨us, ho, rfl⟩ := Option.map_eq_some_iff.1 h
    cases opqOf?_some ho
    obtain ⟨g, z, h6, h7⟩ := h2.elems (r := arrR) rfl opN_arr
    refine .ofElems (r := arrR) rfl opN_arr (hg _ List.mem_cons_self) (hs _ rfl) fun o ho => ?_
    rcases List.mem_append.1 ho with ho | ho
    · exact eltsT hg.tail.right h6 h7 o ho
    · cases List.mem_singleton.1 ho
      exact h3.mono hg.tail.left.sub
  -- `pop`
  · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
    simp only [arrG] at hg
    obtain ⟨us, ho, rfl⟩ := Option.map_eq_some_iff.1 h
    cases opqOf?_some ho
    obtain ⟨g, z, h6, h7⟩ := h2.elems (r := arrR) rfl opN_arr
    exact .ofElems (r := arrR) rfl opN_arr (hg _ List.mem_cons_self) (hs _ rfl) fun o ho => eltsT hg.tail h6 h7 o (List.dropLast_subset _ ho)
  -- `replicate`
  · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with | nil =>
    simp only [arrG] at hg
    cases h
    refine .ofElems (r := arrR) rfl opN_arr (hg _ List.mem_cons_self) (hs _ rfl) fun o ho => ?_
    rw [List.eq_of_mem_replicate ho]
    exact h3.mono hg.tail.sub
  -- `mkEmpty`
  · cases h
    simp only [arrG] at hg
    exact .ofElems (r := arrR) rfl opN_arr (hg _ List.mem_cons_self) (hs _ rfl) fun o ho => by cases ho
  -- `emptyWithCapacity`
  · cases h
    simp only [arrG] at hg
    exact .ofElems (r := arrR) rfl opN_arr (hg _ List.mem_cons_self) (hs _ rfl) fun o ho => by cases ho

theorem arrNames_isA : ∀ b ∈ arrNames, isA b = true := by decide

/-- **The signature of a builtin for arrays.** -/
def sigA (b : Name) (hb : b ∈ arrNames := by decide) : PrimSig where
  b := b
  kinds := arrKinds b
  res := arrRes b
  uses := [arrR]
  isA := arrNames_isA b hb
  typed hu hv hg hs h := by
    haveI := hu arrR List.mem_cons_self
    exact arr_typed hb hv hg hs h

end Middle.Inline.Arr
