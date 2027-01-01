import NaturalModel.EraseSim2.Closed

/-!
# Slots of constructors that hold `□`

The eraser puts `□` into a slot of a constructor (a parameter or a field) if the *declared* type of the slot, before instantiation, is a sort, a
proposition or a function into one. The relation of the eraser (`RGtG`, `Er/Gen/Blocks.lean`) does not say this. Here it is a property of the
emitted program, beside the relation, which a computation checks.

* `SlotFlags`: for each constructor, which slots must hold `□`.
* `slotsB F t bs`: in `t`, applied to arguments of which `bs` says whether they are `□`, each constructor has `□` in its marked slots. A constructor
  with too few arguments for a marked slot is refused.
* `slots_eval`: **evaluation keeps the property.** So each value of a checked program has `□` in each marked slot.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open EraseProof NaturalModel.EraseSim2

/-- For each constructor: which of its slots, parameters and then fields in the emitted order, must hold `□`. -/
abbrev SlotFlags : Type := InductiveId → Nat → List Bool

/-- The marked positions `fs` hold `□`. -/
def marksB : List Bool → List Bool → Bool
  | [], _ => true
  | f :: fs, [] => !f && marksB fs []
  | f :: fs, b :: bs => (!f || b) && marksB fs bs

theorem marksB_iff : ∀ {fs bs : List Bool}, marksB fs bs = true ↔ ∀ i : Nat, fs[i]? = some true → bs[i]? = some true
  | [], bs => by simp [marksB]
  | f :: fs, [] => by
    simp only [marksB, Bool.and_eq_true, Bool.not_eq_true', marksB_iff (fs := fs)]
    constructor
    · rintro ⟨rfl, h⟩ i hi
      cases i with
      | zero => simp at hi
      | succ i => have := h i (by simpa using hi); simp at this
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · cases f with
        | false => rfl
        | true => have := h 0 rfl; simp at this
      · have := h (i + 1) (by simpa using hi); simp at this
  | f :: fs, b :: bs => by
    simp only [marksB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', marksB_iff (fs := fs)]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi ⊢
        subst hi
        rcases h0 with h0 | h0
        · cases h0
        · exact h0
      | succ i => simpa using h i (by simpa using hi)
    · intro h
      refine ⟨?_, fun i hi => by simpa using h (i + 1) (by simpa using hi)⟩
      cases f with
      | false => exact .inl rfl
      | true => exact .inr (by simpa using h 0 rfl)

mutual
/-- **Each constructor has `□` in its marked slots.** `bs` says which arguments of the term are `□`. -/
def slotsB (F : SlotFlags) : LBTerm → List Bool → Bool
  | .box, _ => true
  | .bvar _, _ => true
  | .fvar _, _ => true
  | .const _, _ => true
  | .prim _, _ => true
  | .lambda _ b, _ => slotsB F b []
  | .letIn _ b b', _ => slotsB F b [] && slotsB F b' []
  | .app u v, bs => slotsB F u (isBoxT v :: bs) && slotsB F v []
  | .construct i c args, bs => args.isEmpty && marksB (F i c) bs
  | .case _ c brs, _ => slotsB F c [] && slotsBr F brs
  | .proj _ c, _ => slotsB F c []
  | .fix defs _, _ => slotsD F defs
/-- `slotsB` on the branches of a `case`. -/
def slotsBr (F : SlotFlags) : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => slotsB F b [] && slotsBr F bs
/-- `slotsB` on the bodies of a fixpoint. -/
def slotsD (F : SlotFlags) : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => slotsB F b [] && slotsD F ds
end

/-- The declarations have the property. -/
def slotsEnv (F : SlotFlags) (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun d => match d.2 with
    | .constantDecl cb => match cb.cst_body with
      | some b => slotsB F b []
      | none => true
    | .inductiveDecl _ => true

variable {F : SlotFlags}

/-- `cs` has `□` where `bs` has it. -/
def BoxLe (bs cs : List Bool) : Prop := ∀ i : Nat, bs[i]? = some true → cs[i]? = some true

theorem BoxLe.refl (bs : List Bool) : BoxLe bs bs := fun _ h => h

theorem BoxLe.nil (bs : List Bool) : BoxLe [] bs := fun i h => by simp at h

theorem BoxLe.cons {b c : Bool} {bs cs : List Bool} (h : b = true → c = true) (h' : BoxLe bs cs) : BoxLe (b :: bs) (c :: cs) := by
  intro i hi
  cases i with
  | zero => simpa using h (by simpa using hi)
  | succ i => simpa using h' i (by simpa using hi)

/-- More `□` among the arguments keeps the property. -/
theorem slotsB_mono : ∀ (t : LBTerm) {bs cs : List Bool}, BoxLe bs cs → slotsB F t bs = true → slotsB F t cs = true
  | .box, _, _, _, h => h
  | .bvar _, _, _, _, h => h
  | .fvar _, _, _, _, h => h
  | .const _, _, _, _, h => h
  | .prim _, _, _, _, h => h
  | .lambda _ _, _, _, _, h => h
  | .letIn _ _ _, _, _, _, h => h
  | .app u v, bs, cs, hl, h => by
    simp only [slotsB, Bool.and_eq_true] at h ⊢
    exact ⟨slotsB_mono u (.cons id hl) h.1, h.2⟩
  | .construct i c args, bs, cs, hl, h => by
    simp only [slotsB, Bool.and_eq_true, marksB_iff] at h ⊢
    exact ⟨h.1, fun i hi => hl i (h.2 i hi)⟩
  | .case _ _ _, _, _, _, h => h
  | .proj _ _, _, _, _, h => h
  | .fix _ _, _, _, _, h => h

theorem slotsB_any {t : LBTerm} (h : slotsB F t [] = true) (bs : List Bool) : slotsB F t bs = true := slotsB_mono t (.nil bs) h

/-! ## Substitution -/

theorem isBox_csubst {a : LBTerm} {k : Nat} {t : LBTerm} (h : isBoxT t = true) : isBoxT (csubst a k t) = true := by
  cases t <;> simp [isBoxT] at h
  simp [csubst, isBoxT]

mutual
theorem slotsB_csubst {a : LBTerm} (ha : slotsB F a [] = true) :
    ∀ (t : LBTerm) (k : Nat) (bs : List Bool), slotsB F t bs = true → slotsB F (csubst a k t) bs = true
  | .box, _, _, h => by simpa only [csubst] using h
  | .bvar n, k, bs, h => by
    simp only [csubst]
    split
    · exact slotsB_any ha bs
    · split <;> rfl
  | .fvar _, _, _, h => by simpa only [csubst] using h
  | .const _, _, _, h => by simpa only [csubst] using h
  | .prim _, _, _, h => by simpa only [csubst] using h
  | .lambda _ b, k, _, h => by
    simp only [csubst, slotsB] at h ⊢
    exact slotsB_csubst ha b _ _ h
  | .letIn _ b b', k, _, h => by
    simp only [csubst, slotsB, Bool.and_eq_true] at h ⊢
    exact ⟨slotsB_csubst ha b _ _ h.1, slotsB_csubst ha b' _ _ h.2⟩
  | .app u v, k, bs, h => by
    simp only [csubst, slotsB, Bool.and_eq_true] at h ⊢
    exact ⟨slotsB_mono _ (.cons isBox_csubst (.refl bs)) (slotsB_csubst ha u _ _ h.1), slotsB_csubst ha v _ _ h.2⟩
  | .construct i c args, k, bs, h => by
    simp only [slotsB, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, h⟩ := h
    simp only [csubst, csubstL, slotsB, List.isEmpty_nil, h, Bool.and_self]
  | .case _ c brs, k, _, h => by
    simp only [csubst, slotsB, Bool.and_eq_true] at h ⊢
    exact ⟨slotsB_csubst ha c _ _ h.1, slotsBr_csubst ha brs _ h.2⟩
  | .proj _ c, k, _, h => by
    simp only [csubst, slotsB] at h ⊢
    exact slotsB_csubst ha c _ _ h
  | .fix defs _, k, _, h => by
    simp only [csubst, slotsB] at h ⊢
    exact slotsD_csubst ha defs _ h
theorem slotsBr_csubst {a : LBTerm} (ha : slotsB F a [] = true) :
    ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), slotsBr F bs = true → slotsBr F (csubstB a k bs) = true
  | [], _, _ => by simp only [csubstB, slotsBr]
  | (_, b) :: bs, k, h => by
    simp only [csubstB, slotsBr, Bool.and_eq_true] at h ⊢
    exact ⟨slotsB_csubst ha b _ _ h.1, slotsBr_csubst ha bs _ h.2⟩
theorem slotsD_csubst {a : LBTerm} (ha : slotsB F a [] = true) :
    ∀ (ds : List (@FixDef LBTerm)) (k : Nat), slotsD F ds = true → slotsD F (csubstD a k ds) = true
  | [], _, _ => by simp only [csubstD, slotsD]
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [csubstD, slotsD, Bool.and_eq_true] at h ⊢
    exact ⟨slotsB_csubst ha b _ _ h.1, slotsD_csubst ha ds _ h.2⟩
end

theorem slotsB_substl : ∀ {ts : List LBTerm} {b : LBTerm}, (∀ t ∈ ts, slotsB F t [] = true) → slotsB F b [] = true →
    slotsB F (substl ts b) [] = true
  | [], _, _, h => h
  | t :: ts, b, ht, h => by
    show slotsB F (substl ts (csubst t 0 b)) [] = true
    exact slotsB_substl (fun u hu => ht u (List.mem_cons_of_mem _ hu)) (slotsB_csubst (ht t List.mem_cons_self) b 0 [] h)

/-! ## Spines -/

theorem slotsB_mkApps : ∀ {as : List LBTerm} {t : LBTerm} {bs : List Bool},
    slotsB F (mkApps t as) bs = true ↔ slotsB F t (as.map isBoxT ++ bs) = true ∧ ∀ a ∈ as, slotsB F a [] = true
  | [], t, bs => by simp [mkApps]
  | a :: as, t, bs => by
    rw [mkApps, slotsB_mkApps]
    simp only [slotsB, Bool.and_eq_true, List.map_cons, List.cons_append, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem slotsBr_get : ∀ {brs : List (List BinderName × LBTerm)} {c : Nat} {br : List BinderName × LBTerm},
    slotsBr F brs = true → brs[c]? = some br → slotsB F br.2 [] = true
  | [], _, _, _, h => by simp at h
  | (_, _) :: _, 0, _, hs, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    simp only [slotsBr, Bool.and_eq_true] at hs
    subst h; exact hs.1
  | (_, _) :: _, c + 1, _, hs, h => by
    simp only [slotsBr, Bool.and_eq_true] at hs
    exact slotsBr_get hs.2 (by simpa using h)

theorem slotsD_get : ∀ {ds : List (@FixDef LBTerm)} {i : Nat} {d : @FixDef LBTerm},
    slotsD F ds = true → ds[i]? = some d → slotsB F d.body [] = true
  | [], _, _, _, h => by simp at h
  | ⟨_, _, _⟩ :: _, 0, _, hs, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    simp only [slotsD, Bool.and_eq_true] at hs
    subst h; exact hs.1
  | ⟨_, _, _⟩ :: _, i + 1, _, hs, h => by
    simp only [slotsD, Bool.and_eq_true] at hs
    exact slotsD_get hs.2 (by simpa using h)

theorem slotsB_cunfoldFix {mfix : List (@FixDef LBTerm)} {idx narg : Nat} {fn : LBTerm} (hs : slotsD F mfix = true)
    (h : cunfoldFix mfix idx = some (narg, fn)) : slotsB F fn [] = true := by
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hd, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  refine slotsB_substl (fun t ht => ?_) (slotsD_get hs hd)
  simp only [fixSubst, List.mem_map] at ht
  obtain ⟨i, -, rfl⟩ := ht
  simpa only [slotsB] using hs

theorem slotsEnv_get {lenv : GlobalDeclarations} (h : slotsEnv F lenv = true) {k : Kername} {cb : ConstantBody} {b : LBTerm}
    (h1 : lookupConst lenv k = some cb) (h2 : cb.cst_body = some b) : slotsB F b [] = true := by
  unfold lookupConst at h1
  split at h1
  · rename_i hf
    simp only [Option.some.injEq] at h1
    subst h1
    have := List.all_eq_true.1 h _ (List.mem_of_find?_eq_some hf)
    simpa only [h2] using this
  · cases h1

/-! ## Evaluation -/

/-- **Evaluation keeps the property**, and `□` stays `□`. -/
theorem slots_eval {fl : WcbvFlags} {lenv : GlobalDeclarations} (hl : slotsEnv F lenv = true) (hfl : fl.with_constructor_as_block = false)
    {t v : LBTerm} (h : LBEval fl lenv t v) :
    (isBoxT t = true → isBoxT v = true) ∧ ∀ bs, slotsB F t bs = true → slotsB F v bs = true := by
  induction h using LBEval.ind with
  | box => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | beta _ _ _ ih₁ ih₂ ih₃ =>
    refine ⟨fun h => by simp [isBoxT] at h, fun bs hs => ?_⟩
    simp only [slotsB, Bool.and_eq_true] at hs
    have h1 := ih₁.2 _ hs.1
    simp only [slotsB] at h1
    exact ih₃.2 bs (slotsB_any (slotsB_csubst (ih₂.2 _ hs.2) _ 0 [] h1) bs)
  | zeta _ _ ih₁ ih₂ =>
    refine ⟨fun h => by simp [isBoxT] at h, fun bs hs => ?_⟩
    simp only [slotsB, Bool.and_eq_true] at hs
    exact ih₂.2 bs (slotsB_any (slotsB_csubst (ih₁.2 _ hs.1) _ 0 [] hs.2) bs)
  | iota _ _ _ h₄ _ _ _ ih₁ ih₂ =>
    refine ⟨fun h => by simp [isBoxT] at h, fun bs hs => ?_⟩
    simp only [slotsB, Bool.and_eq_true] at hs
    have hd := (slotsB_mkApps.1 (ih₁.2 _ hs.1)).2
    exact ih₂.2 bs (slotsB_any (slotsB_substl (fun t ht => hd t (List.mem_of_mem_drop (List.mem_reverse.1 ht))) (slotsBr_get hs.2 h₄)) bs)
  | iotaBlock h₁ => rw [hfl] at h₁; cases h₁
  | iotaSing _ _ _ h₄ _ _ ih₂ =>
    refine ⟨fun h => by simp [isBoxT] at h, fun bs hs => ?_⟩
    simp only [slotsB, Bool.and_eq_true] at hs
    subst h₄
    refine ih₂.2 bs (slotsB_any (slotsB_substl (fun t ht => ?_) (slotsBr_get (c := 0) hs.2 rfl)) bs)
    rw [List.eq_of_mem_replicate ht]; rfl
  | fix _ _ _ h₄ _ ih₁ ih₂ ih₃ =>
    refine ⟨fun h => by simp [isBoxT] at h, fun bs hs => ih₃.2 bs ?_⟩
    simp only [slotsB, Bool.and_eq_true] at hs ⊢
    obtain ⟨h1, h2⟩ := slotsB_mkApps.1 (ih₁.2 _ hs.1)
    simp only [slotsB] at h1
    exact ⟨slotsB_mkApps.2 ⟨slotsB_any (slotsB_cunfoldFix h1 h₄) _, h2⟩, ih₂.2 _ hs.2⟩
  | fixValue _ _ _ _ _ ih₁ ih₂ =>
    refine ⟨fun h => by simp [isBoxT] at h, fun bs hs => ?_⟩
    simp only [slotsB, Bool.and_eq_true] at hs ⊢
    exact ⟨slotsB_mono _ (.cons ih₂.1 (.refl bs)) (ih₁.2 _ hs.1), ih₂.2 _ hs.2⟩
  | fix' _ _ h₃ _ _ ih₁ ih₂ ih₃ =>
    refine ⟨fun h => by simp [isBoxT] at h, fun bs hs => ih₃.2 bs ?_⟩
    simp only [slotsB, Bool.and_eq_true] at hs ⊢
    have h1 := ih₁.2 _ hs.1
    simp only [slotsB] at h1
    exact ⟨slotsB_any (slotsB_cunfoldFix h1 h₃) _, ih₂.2 _ hs.2⟩
  | delta h₁ h₂ _ ih => exact ⟨fun h => by simp [isBoxT] at h, fun bs _ => ih.2 bs (slotsB_any (slotsEnv_get hl h₁ h₂) bs)⟩
  | proj _ _ _ _ h₅ _ ih₁ ih₂ =>
    refine ⟨fun h => by simp [isBoxT] at h, fun bs hs => ?_⟩
    simp only [slotsB] at hs
    exact ih₂.2 bs (slotsB_any ((slotsB_mkApps.1 (ih₁.2 _ hs)).2 _ (List.mem_of_getElem? h₅)) bs)
  | projBlock h₁ => rw [hfl] at h₁; cases h₁
  | projProp => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | construct _ _ _ _ _ ih₁ ih₂ =>
    refine ⟨fun h => by simp [isBoxT] at h, fun bs hs => ?_⟩
    simp only [slotsB, Bool.and_eq_true] at hs ⊢
    exact ⟨slotsB_mono _ (.cons ih₂.1 (.refl bs)) (ih₁.2 _ hs.1), ih₂.2 _ hs.2⟩
  | constructBlock h₁ => rw [hfl] at h₁; cases h₁
  | appCong _ _ _ ih₁ ih₂ =>
    refine ⟨fun h => by simp [isBoxT] at h, fun bs hs => ?_⟩
    simp only [slotsB, Bool.and_eq_true] at hs ⊢
    exact ⟨slotsB_mono _ (.cons ih₂.1 (.refl bs)) (ih₁.2 _ hs.1), ih₂.2 _ hs.2⟩
  | prim => exact ⟨id, fun _ => id⟩
  | atom => exact ⟨id, fun _ => id⟩

end NaturalModel.E4.Gen
