import Middle.MachineFrag.PassBX

/-!
# The value relation of `Array` and the realised operations against Lean

The realiser table `aiOps` (`Middle/MachineFrag/ArrayInt.lean`) gives each `@[extern]` `Array` operation a function on first-order values
(`FV`). This file states the value relation of `Array` and proves, for every entry of the table and
every argument, that the entry computes Lean's operation (the definitions of `Init/Prelude.lean` and
`Init/Data/Array/{Basic,Set}.lean` of Lean v4.36.0) on the encodings of the arguments.

* The value relation (`ARel`): a Lean array `xs : Array α`, with an encoding `enc : α → FV` of its
  elements, is the first-order value `arrE enc xs = arrV (xs.toList.map enc)`, the constructor spine
  `Array.mk □ (List.cons □ x₀ (… List.nil □))` that the eraser builds (`arrV`, `listV`).
* Per operation (`op_push`, `op_set`, …): the table's function on the encodings of the arguments
  returns the encoding of Lean's result. The type argument and the erased proofs are arbitrary
  values (`t`, `p`, `q`), as in the λ□ program.
* The λ□ step (`rai_step`, `rai_arr`, …): the realizer `RAI sig` of the kernel front, on the λ□
  values of the arguments, returns the λ□ value of Lean's result, when the values are in the
  signature `sig` (`FV.ok`, decidable). This is the simulation step of a realised `Array`
  operation for the passes that hold for every well-formed realizer.
* The λpure step (`prim_arr`): pass B's builtin table `primsAI sig` (`MachineFrag/PassBX.lean`,
  which reads the same table) on the λpure encodings returns the λpure encoding of the result.

Nothing here assumes that an index is in bounds beyond Lean's own preconditions: `getInternal`,
`set` and `swap` take the proof of `i < xs.size` that their Lean declarations take.
-/

open Lean EraseProof
open LcnfProof.Sim (Realizer)

namespace Middle.Feat.Array

open Middle.MachineFrag

/-! ## The value relation -/

/-- The first-order value of a Lean array, for an encoding `enc` of its elements. -/
def arrE {α : Type} (enc : α → FV) (xs : Array α) : FV := arrV (xs.toList.map enc)

/-- **The value relation of `Array`**: the first-order value `w` represents the array `xs`. -/
def ARel {α : Type} (enc : α → FV) (xs : Array α) (w : FV) : Prop := w = arrE enc xs

/-- The first-order value of an `Inhabited` instance with default `d`. -/
def inhV (d : FV) : FV := .ctor inhInd 0 (.box :: d :: List.nil)

theorem indEq_self (a : InductiveId) : indEq a a = true := by
  simp [indEq]

theorem asList_listV' : ∀ (xs : List FV), asList (listV xs) = some xs
  | List.nil => by simp [listV, asList, indEq_self]
  | x :: xs => by simp [listV, asList, indEq_self, asList_listV' xs]

theorem asArr_arrV' (xs : List FV) : asArr (arrV xs) = some xs := by
  simp [arrV, asArr, indEq_self, asList_listV']

theorem asArr_arrE {α : Type} (enc : α → FV) (xs : Array α) :
    asArr (arrE enc xs) = some (xs.toList.map enc) :=
  asArr_arrV' _

theorem asInh_inhV (d : FV) : asInh (inhV d) = some d := by
  simp [inhV, asInh, indEq_self]

theorem nth?_eq : ∀ {β : Type} (l : List β) (n : Nat), nth? l n = l[n]?
  | _, List.nil, _ => rfl
  | _, _ :: _, 0 => rfl
  | _, _ :: l, n + 1 => by simp [nth?, nth?_eq l n]

/-! ## The operations against Lean's definitions, for every argument -/

section
variable {α : Type} (enc : α → FV)

theorem op_mk (t : FV) (l : List α) :
    opArrMk (t :: listV (l.map enc) :: List.nil) = some (arrE enc (Array.mk l)) := by
  simp [opArrMk, asList_listV', arrE]

theorem op_toList (t : FV) (xs : Array α) :
    opArrToList (t :: arrE enc xs :: List.nil) = some (listV (xs.toList.map enc)) := by
  simp only [arrE, opArrToList, asArr_arrV', Option.map_some]

theorem op_size (t : FV) (xs : Array α) :
    opArrSize (t :: arrE enc xs :: List.nil) = some (.nat xs.size) := by
  simp [arrE, opArrSize, asArr_arrV']

theorem op_push (t : FV) (xs : Array α) (v : α) :
    opArrPush (t :: arrE enc xs :: enc v :: List.nil) = some (arrE enc (xs.push v)) := by
  simp [arrE, opArrPush, asArr_arrV']

theorem op_emptyWithCapacity (t : FV) (c : Nat) :
    opArrEmpty (t :: .nat c :: List.nil) = some (arrE enc (Array.emptyWithCapacity c : Array α)) := by
  simp [opArrEmpty, asNat, arrE]

theorem op_mkEmpty (t : FV) (c : Nat) :
    opArrEmpty (t :: .nat c :: List.nil) = some (arrE enc (Array.mkEmpty c : Array α)) := by
  simp [opArrEmpty, asNat, arrE, Array.mkEmpty]

theorem op_getInternal (t p : FV) (xs : Array α) (i : Nat) (h : i < xs.size) :
    opArrGet (t :: arrE enc xs :: .nat i :: p :: List.nil) = some (enc (xs.getInternal i h)) := by
  simp [arrE, opArrGet, asArr_arrV', asNat, nth?_eq, Array.getInternal, h]

theorem op_get!Internal [Inhabited α] (t : FV) (xs : Array α) (i : Nat) :
    opArrGetBang (t :: inhV (enc default) :: arrE enc xs :: .nat i :: List.nil) =
      some (enc (xs.get!Internal i)) := by
  simp [arrE, opArrGetBang, asInh_inhV, asArr_arrV', asNat, nth?_eq, Array.get!Internal]

theorem op_set! (t : FV) (xs : Array α) (i : Nat) (v : α) :
    opArrSetBang (t :: arrE enc xs :: .nat i :: enc v :: List.nil) = some (arrE enc (xs.set! i v)) := by
  simp [arrE, opArrSetBang, asArr_arrV', asNat, List.map_set]

theorem op_set (t p : FV) (xs : Array α) (i : Nat) (v : α) (h : i < xs.size) :
    opArrSet (t :: arrE enc xs :: .nat i :: enc v :: p :: List.nil) =
      some (arrE enc (xs.set i v h)) := by
  simp [arrE, opArrSet, asArr_arrV', asNat, List.map_set, h]

theorem op_swap (t p q : FV) (xs : Array α) (i j : Nat) (hi : i < xs.size) (hj : j < xs.size) :
    opArrSwap (t :: arrE enc xs :: .nat i :: .nat j :: p :: q :: List.nil) =
      some (arrE enc (xs.swap i j hi hj)) := by
  simp [arrE, opArrSwap, asArr_arrV', asNat, nth?_eq, hi, hj, Array.toList_swap, List.map_set]

theorem op_swapIfInBounds (t : FV) (xs : Array α) (i j : Nat) :
    opArrSwapIf (t :: arrE enc xs :: .nat i :: .nat j :: List.nil) =
      some (arrE enc (xs.swapIfInBounds i j)) := by
  simp only [arrE, opArrSwapIf, asArr_arrV', asNat, nth?_eq, List.getElem?_map]
  unfold Array.swapIfInBounds
  by_cases hi : i < xs.size <;> by_cases hj : j < xs.size <;>
    simp [hi, hj, Array.toList_swap, List.map_set]

theorem op_pop (t : FV) (xs : Array α) :
    opArrPop (t :: arrE enc xs :: List.nil) = some (arrE enc xs.pop) := by
  simp [arrE, opArrPop, asArr_arrV', List.map_dropLast]

theorem op_replicate (t : FV) (n : Nat) (v : α) :
    opArrReplicate (t :: .nat n :: enc v :: List.nil) = some (arrE enc (Array.replicate n v)) := by
  simp [opArrReplicate, asNat, arrE, List.map_replicate]

end

/-! ## The table's entries -/

/-- The entries of the realiser table for the `Array` operations. -/
def arrEntries : List (Name × Nat × (List FV → Option FV)) :=
  (``Array.mk, 2, opArrMk) :: (``Array.size, 2, opArrSize) :: (``Array.toList, 2, opArrToList) ::
    (``Array.push, 3, opArrPush) :: (``Array.getInternal, 4, opArrGet) ::
    (``Array.get!Internal, 4, opArrGetBang) :: (``Array.set!, 4, opArrSetBang) ::
    (``Array.swap, 6, opArrSwap) :: (``Array.emptyWithCapacity, 2, opArrEmpty) ::
    (``Array.mkEmpty, 2, opArrEmpty) :: (``Array.set, 5, opArrSet) :: (``Array.pop, 2, opArrPop) ::
    (``Array.replicate, 3, opArrReplicate) :: (``Array.swapIfInBounds, 4, opArrSwapIf) :: List.nil

/-- Every `Array` entry is the entry that the table finds for its name, both by Lean name (pass B's
builtins, `aiPrimsB`) and by kernel name (the realizer, `aiTable`). -/
theorem arrEntries_find : ∀ e ∈ arrEntries,
    aiOps.find? (fun e' => e'.1 == e.1) = some e ∧ aiTable (toKername e.1) = some e.2 := by
  intro e he
  simp only [arrEntries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl⟩

/-! ## The λ□ step: the realizer of the kernel front -/

/-- **The realizer on a table operation**: at an entry `(k, ar, f)` of the table, `RAI sig` has
arity `ar` and, on the λ□ values of first-order arguments in the signature, returns the λ□ value
of `f`'s result when it is in the signature. -/
theorem rai_step {sig : Sig} {k : Kername} {ar : Nat} {f : List FV → Option FV} {vs : List FV}
    {r : FV} (hT : aiTable k = some (ar, f)) (hf : f vs = some r)
    (hvs : ∀ v ∈ vs, v.ok sig = true) (hr : r.ok sig = true) :
    ∃ g, RAI sig k = some (ar, g) ∧ g (vs.map FV.toLB) = some r.toLB := by
  refine ⟨gFO sig f, ?_, gFO_toLB hvs hf hr⟩
  simp [RAI, RFON, Middle.LBoxNat.orR, RFO, hT]

/-- `rai_step` at an `Array` entry. -/
theorem rai_arr {sig : Sig} {e : Name × Nat × (List FV → Option FV)} (he : e ∈ arrEntries)
    {vs : List FV} {r : FV} (hf : e.2.2 vs = some r) (hvs : ∀ v ∈ vs, v.ok sig = true)
    (hr : r.ok sig = true) :
    ∃ g, RAI sig (toKername e.1) = some (e.2.1, g) ∧ g (vs.map FV.toLB) = some r.toLB :=
  rai_step (arrEntries_find e he).2 hf hvs hr

/-! ## The λpure step: pass B's builtins -/

/-- **Pass B's builtin on a table operation**: at an `Array` entry, `primsAI sig` has the entry's
arity and, on the λpure values of first-order arguments, returns the λpure value of the result
(for a signature whose constructors have distinct `CtorInfo`s, `SigInj`). -/
theorem prim_arr {sig : Sig} (hinj : SigInj sig) {e : Name × Nat × (List FV → Option FV)}
    (he : e ∈ arrEntries) {vs : List FV} {r : FV} (hf : e.2.2 vs = some r)
    (hvs : ∀ v ∈ vs, v.ok sig = true) :
    ∃ g, primsAI sig e.1 = some (e.2.1, g) ∧ g (vs.map FV.toI) = some r.toI := by
  have hfind := (arrEntries_find e he).1
  refine ⟨gFOI sig e.2.2, ?_, gFOI_toI hinj hvs hf⟩
  have : aiPrimsB sig e.1 = some (e.2.1, gFOI sig e.2.2) := by
    simp [aiPrimsB, hfind]
  simp [primsAI, this]

end Middle.Feat.Array
