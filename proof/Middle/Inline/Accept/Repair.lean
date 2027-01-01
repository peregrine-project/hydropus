import Middle.Inline.Accept.Few

/-!
# A pass costs no program

No theorem says that a pass on λpure keeps the class `classB`. Two general repairs, for every list of passes:

* **`emitAny`** (today's code): `emit` at the options `c`, and if it gives no text, `emit` at `c.bare`, the options without a pass on λpure. The result names the options, as
  that of `emitFile`, so the theorems about `emit` apply (`emitAny_ok`). `emitAny_of_class`: it gives a text for every program of the class.
* **`keepClass`**: the program after the passes, or the one before them if the passes leave the class. It has the theorems of `Route.pureDs` (`keepClass_num`,
  `keepClass_wcheck`), and it keeps the class (`keepClass_class`). As the definition of `Route.pureDs` it makes `emit` itself succeed on the class.
-/

open Lean Lean.Compiler.LCNF
open E2E.NatW (wcheck)
open Pipeline.Spec
open Middle.Inline.Hyd Middle.Inline.Big

namespace Middle.Inline.Accept

/-! ## The options without a pass -/

/-- **The options `c` without a pass on λpure.** The passes on λ□, the module and the kind of the emitter are those of `c`. -/
def bare (c : Hydropus.Config) : Hydropus.Config :=
  { c with inline := false, borrowLast := false, without := List.cons copyprop.name (List.cons Passes.trap.name c.without) }

theorem bare_box (c : Hydropus.Config) : (bare c).route.box = c.route.box := by
  unfold Hydropus.Config.route bare; dsimp only; split <;> rfl

theorem bare_natTag (c : Hydropus.Config) : (bare c).route.natTag = c.route.natTag := by
  unfold Hydropus.Config.route bare; dsimp only; split <;> rfl

/-- The options have no pass. -/
theorem bare_pureDs (c : Hydropus.Config) (ds : Array (Decl .impure)) : (bare c).route.pureDs ds = ds := by
  have h : (bare c).route.items = List.nil := by
    unfold Hydropus.Config.route bare
    dsimp only
    split <;> simp [Route.items, Route.allItems, Passes.backItems, Passes.without]
  unfold Route.pureDs
  rw [h]
  rfl

/-- **`emit`, and if it gives no text, `emit` without the passes on λpure**, with the options of the text. -/
def emitAny (c : Hydropus.Config) (ds : Array (Decl .impure)) : Except Hydropus.Refusal (Hydropus.Config × Hydropus.Output) :=
  match Hydropus.emit c ds with
  | .ok o => .ok (c, o)
  | .error m => match Hydropus.emit (bare c) ds with
    | .ok o => .ok (bare c, o)
    | .error _ => .error m

theorem emitAny_ok {c c' : Hydropus.Config} {ds : Array (Decl .impure)} {o : Hydropus.Output} (h : emitAny c ds = .ok (c', o)) :
    Hydropus.emit c' ds = .ok o ∧ (c' = c ∨ c' = bare c) := by
  unfold emitAny at h
  split at h
  · rename_i o' ho; cases h; exact ⟨ho, .inl rfl⟩
  · split at h
    · rename_i o' ho; cases h; exact ⟨ho, .inr rfl⟩
    · cases h

/-- **A program of the class gets a text**, whatever the passes do, if VeIR reads the module back. -/
theorem emitAny_of_class {c : Hydropus.Config} {ds : Array (Decl .impure)} (h : classB c.route.natTag ds = true) (hR : Reads (bare c).route ds) :
    ∃ c' o, emitAny c ds = .ok (c', o) := by
  obtain ⟨o, ho⟩ := emits_of_class' (c := bare c) (ds := ds) (by rw [bare_pureDs, bare_natTag]; exact h) (by rw [bare_pureDs]; exact hR)
  unfold emitAny
  rcases h1 : Hydropus.emit c ds with m | o'
  · rw [ho]; exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-! ## The passes with the class as a check -/

/-- **The program `ds'` after the passes, or `ds` if the passes leave the class.** A program that is not of the class keeps the result of the passes. -/
def keepClass (on : Bool) (ds ds' : Array (Decl .impure)) : Array (Decl .impure) := if classB on ds' || !classB on ds then ds' else ds

theorem keepClass_ind {on : Bool} {ds ds' : Array (Decl .impure)} {M : Array (Decl .impure) → Prop} (h : M ds) (h' : M ds') : M (keepClass on ds ds') := by
  unfold keepClass; split
  · exact h'
  · exact h

theorem keepClass_num {on : Bool} {r : Route} {ds : Array (Decl .impure)} {n : Nat} (h : PureN.Eval ds n) : PureN.Eval (keepClass on ds (r.pureDs ds)) n :=
  keepClass_ind (M := fun d => PureN.Eval d n) h (Route.pureDs_num h)

theorem keepClass_wcheck {on : Bool} {r : Route} {ds : Array (Decl .impure)} (h : wcheck ds = true) : wcheck (keepClass on ds (r.pureDs ds)) = true :=
  keepClass_ind (M := fun d => wcheck d = true) h (Route.pureDs_wcheck h)

/-- **The class stays.** -/
theorem keepClass_class {on : Bool} {ds ds' : Array (Decl .impure)} (h : classB on ds = true) : classB on (keepClass on ds ds') = true := by
  unfold keepClass
  split
  · rename_i h'
    simpa [h] using h'
  · exact h

/-- Where the passes keep the class nothing changes. -/
theorem keepClass_same {on : Bool} {ds ds' : Array (Decl .impure)} (h : classB on ds' = true) : keepClass on ds ds' = ds' := by
  unfold keepClass; simp [h]

end Middle.Inline.Accept
