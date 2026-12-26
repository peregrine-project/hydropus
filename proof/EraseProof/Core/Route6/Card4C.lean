import EraseProof.Core.Route6.Card4B
import EraseProof.Core.SpineG

/-!
# The decision of the Lean-side sort condition

`ctorSortFieldsB P rv ivs cvs` decides `CtorSortFieldsL P rv ivs cvs` (`Card4B.lean`): for every
constructor of the block, found in `P` by name, with the minor that `recShape` reads from the
recursor's type at its position, the universe parameters are distinct and every field that no
induction hypothesis of the minor is about has type `Sort 0`, `Sort (u + 1)`, or an inductive
type of the program without indices, applied to its parameters, that has a constructor without
fields, an inductive type without indices (alone in its block or in a block of inductive types
without indices) with a constructor without recursive fields whose fields have such types, or a
function type into such a type (`sortFieldB`, `leanFieldInhB`, `leanBaseInhB`, `nestedInhB`,
`ctorNoRecLB`, `ctorNoRecLMB`, `indInhB`), or a
definition whose value is such a type (`abbrInhB`).
`ctorSortFieldsB_sound` is its soundness. Counterpart: none in MetaRocq.
-/

open Lean Erasure EraseProof

namespace Middle.Feat.BrecOn

/-- The head constant, its levels and the arguments of an application spine. -/
def constSpine? : Lean.Expr → Option (Name × List Level × List Lean.Expr)
  | .const I us => some (I, us, [])
  | .app f a => (constSpine? f).map fun r => (r.1, r.2.1, r.2.2 ++ [a])
  | _ => none

theorem constSpine?_eq : ∀ {e : Lean.Expr} {I : Name} {us : List Level} {as : List Lean.Expr},
    constSpine? e = some (I, us, as) → e = mkAppN (.const I us) as.toArray
  | .const _ _, _, _, _, h => by
    simp only [constSpine?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | .app f a, _, _, _, h => by
    simp only [constSpine?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨I', us', as'⟩, hf, rfl, rfl, rfl⟩ := h
    have ih := constSpine?_eq hf
    rw [mkAppN_eq_foldl] at ih
    rw [mkAppN_eq_foldl, List.foldl_append]
    show f.app a = (List.foldl Expr.app (Expr.const I' us') as').app a
    rw [← ih]
  | .bvar _, _, _, _, h | .fvar _, _, _, _, h | .mvar _, _, _, _, h | .sort _, _, _, _, h
  | .lam .., _, _, _, h | .forallE .., _, _, _, h | .letE .., _, _, _, h | .lit _, _, _, _, h
  | .mdata .., _, _, _, h | .proj .., _, _, _, h => by simp [constSpine?] at h

/-- The inductive type named `I` is in the program, has `nargs` parameters and no indices, and
has a constructor without fields. -/
def indInhB (P : List ConstantInfo) (I : Name) (nargs : Nat) : Bool :=
  match findDecl P I with
  | some (.inductInfo iv) =>
    nargs == iv.numParams && iv.numIndices == 0 && iv.ctors.any fun cn =>
      match findDecl P cn with
      | some (.ctorInfo cv) => cv.numFields == 0
      | _ => false
  | _ => false

theorem indInhB_sound {P : List ConstantInfo} {I : Name} (us : List Level)
    (args : List Lean.Expr) (h : indInhB P I args.length = true) :
    LeanFieldInh P (mkAppN (.const I us) args.toArray) := by
  unfold indInhB at h
  split at h
  · rename_i iv hI
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
    obtain ⟨⟨hp, hi⟩, cn, hcn, hc⟩ := h
    split at hc
    · rename_i cv hcv
      exact .ind I us args iv cn cv hI hp hi hcn hcv (by simpa using hc)
    · cases hc
  · cases h

/-- The Lean type `A` is `Sort 0`, `Sort (u + 1)`, or an inductive type accepted by `indInhB`
applied to its parameters. -/
def leanBaseInhB (P : List ConstantInfo) (A : Lean.Expr) : Bool :=
  match A with
  | .sort .zero => true
  | .sort (.succ _) => true
  | A =>
    match constSpine? A with
    | some (I, _, as) => indInhB P I as.length
    | none => false

theorem leanBaseInhB_sound {P : List ConstantInfo} {A : Lean.Expr}
    (h : leanBaseInhB P A = true) : LeanFieldInh P A := by
  unfold leanBaseInhB at h
  split at h
  · exact .sort _ (.inl rfl)
  · exact .sort _ (.inr ⟨_, rfl⟩)
  · split at h
    · rename_i I us as hsp
      rw [constSpine?_eq hsp]
      exact indInhB_sound us as h
    · cases h

/-- The decision of `CtorNoRecL`. -/
def ctorNoRecLB (P : List ConstantInfo) (iv : InductiveVal) (k : Nat) : Bool :=
  decide (iv.all = [iv.name]) && iv.numIndices == 0 &&
    (iv.ctors.all fun c =>
      match findDecl P c with
      | some (.ctorInfo _) => true
      | _ => false) &&
    match findDecl P (mkRecName iv.name) with
    | some (.recInfo rv) =>
      match recShape rv.numParams rv.numMotives rv.type (iv.ctors.map (ctorNumFields P)) with
      | some (_, minors) =>
        match minors[k]? with
        | some mi => mi.ihs.isEmpty
        | none => false
      | none => false
    | _ => false

theorem ctorNoRecLB_sound {P : List ConstantInfo} {iv : InductiveVal} {k : Nat}
    (h : ctorNoRecLB P iv k = true) : CtorNoRecL P iv k := by
  unfold ctorNoRecLB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hall, hni⟩, hctors⟩, h⟩ := h
  have hctors' : ∀ c ∈ iv.ctors, ∃ cv, findDecl P c = some (.ctorInfo cv) := by
    intro c hc
    have h1 := hctors c hc
    split at h1
    · rename_i cv hcv
      exact ⟨cv, hcv⟩
    · cases h1
  split at h
  · rename_i rv hrv
    split at h
    · rename_i motives minors hsh
      split at h
      · rename_i mi hmi
        exact ⟨hall, hni, hctors', rv, motives, minors, mi, hrv, hsh, hmi, List.isEmpty_iff.1 h⟩
      · cases h
    · cases h
  · cases h

/-- The codomain of a function type (the type itself when it is not one). -/
def piTarget : Lean.Expr → Lean.Expr
  | .forallE _ _ b _ => piTarget b
  | A => A

theorem leanFieldInh_of_piTarget {P : List ConstantInfo} {A : Lean.Expr}
    (h : LeanFieldInh P (piTarget A)) : LeanFieldInh P A := by
  induction A with
  | forallE x A b bi _ ih =>
    simp only [piTarget] at h
    exact .pi x A bi (ih h)
  | _ => simpa only [piTarget] using h

/-- The field type `A'` of field `f` of a constructor with `np` parameters is the bound variable
of a parameter whose argument in `as` the test `rec` accepts. -/
def paramFieldB (rec : Lean.Expr → Bool) (as : List Lean.Expr) (np f : Nat) (A' : Lean.Expr) :
    Bool :=
  match A' with
  | .bvar i =>
    decide (f ≤ i) && decide (i < f + np) &&
      match as[np - 1 - (i - f)]? with
      | some a => rec a
      | none => false
  | _ => false

/-- The Lean type `A` is an inductive type of the program without indices (alone in its block,
`ctorNoRecLB`, or in a block of inductive types without indices, `ctorNoRecLMB`), applied to its parameters,
with a constructor without recursive fields and with distinct universe parameters each of whose field types `rec` accepts
or is the type of a parameter whose argument `rec` accepts (`paramFieldB`). -/
def nestedInhB (P : List ConstantInfo) (rec : Lean.Expr → Bool) (A : Lean.Expr) : Bool :=
  match constSpine? A with
  | some (I, _, as) =>
    match findDecl P I with
    | some (.inductInfo iv) =>
      as.length == iv.numParams && (List.range iv.ctors.length).any fun k =>
        match iv.ctors[k]? with
        | some cn =>
          match findDecl P cn with
          | some (.ctorInfo cv) =>
            decide cv.levelParams.Nodup && (ctorNoRecLB P iv k || ctorNoRecLMB P iv k) &&
              (List.range cv.numFields).all fun f =>
                match peelForalls (cv.numParams + f) cv.type with
                | some (.forallE _ A' _ _) => rec A' || paramFieldB rec as cv.numParams f A'
                | _ => false
          | _ => false
        | none => false
    | _ => false
  | none => false

theorem nestedInhB_sound {P : List ConstantInfo} {rec : Lean.Expr → Bool}
    (hrec : ∀ A, rec A = true → LeanFieldInh P A) {A : Lean.Expr}
    (h : nestedInhB P rec A = true) : LeanFieldInh P A := by
  unfold nestedInhB at h
  split at h
  · rename_i I us as hsp
    split at h
    · rename_i iv hI
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at h
      obtain ⟨hlen, k, hk, h⟩ := h
      split at h
      · rename_i cn hcn
        split at h
        · rename_i cv hcv
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
          obtain ⟨⟨hnd, hNR⟩, hall⟩ := h
          have hf : ∀ f : Fin cv.numFields, ∃ (A' : Lean.Expr) (x : Name) (b : Lean.Expr)
              (bi : BinderInfo), peelForalls (cv.numParams + f.val) cv.type =
                some (.forallE x A' b bi) ∧
                (rec A' = true ∨ paramFieldB rec as cv.numParams f.val A' = true) := by
            intro f
            have h1 := hall f.val f.isLt
            split at h1
            · rename_i x A' b bi hp
              exact ⟨A', x, b, bi, hp, by simpa only [Bool.or_eq_true] using h1⟩
            · cases h1
          choose A' x b bi hp hr using hf
          rw [constSpine?_eq hsp]
          refine .indF I us as iv k cn cv A' (fun f => !rec (A' f))
            (fun w => ∃ a, as[w]? = some a ∧ rec a = true) hI hlen hcn hcv hnd
            ((Bool.or_eq_true_iff.1 hNR).imp ctorNoRecLB_sound ctorNoRecLMB_sound) (fun f => ⟨x f, b f, bi f, hp f⟩) (fun f hP => ?_)
            (fun f hP => hrec _ (by simpa using hP)) (fun w ⟨a, ha, hra⟩ => ?_)
          · have hnr : rec (A' f) = false := by simpa using hP
            rcases hr f with h1 | h1
            · rw [hnr] at h1; cases h1
            · unfold paramFieldB at h1
              split at h1
              · rename_i i heq
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                obtain ⟨⟨h2, h3⟩, h4⟩ := h1
                split at h4
                · rename_i a ha
                  exact ⟨i, heq, h2, h3, a, ha, h4⟩
                · cases h4
              · cases h1
          · rw [List.getElem?_eq_getElem w.isLt, Option.some.injEq] at ha
            rw [Fin.getElem_fin, ha]
            exact hrec _ hra
        · cases h
      · cases h
    · cases h
  · cases h

/-- The Lean type `A` is a definition of the program whose value `rec` accepts. -/
def abbrInhB (P : List ConstantInfo) (rec : Lean.Expr → Bool) (A : Lean.Expr) : Bool :=
  match A with
  | .const d _ =>
    match findDecl P d with
    | some (.defnInfo dv) => rec dv.value
    | _ => false
  | _ => false

theorem abbrInhB_sound {P : List ConstantInfo} {rec : Lean.Expr → Bool}
    (hrec : ∀ A, rec A = true → LeanFieldInh P A) {A : Lean.Expr}
    (h : abbrInhB P rec A = true) : LeanFieldInh P A := by
  unfold abbrInhB at h
  split at h
  · rename_i d us
    split at h
    · rename_i dv hd
      exact .abbr d us dv hd (hrec _ h)
    · cases h
  · cases h

/-- The Lean type `A` is in `LeanFieldInh`: the codomain of `A` (`piTarget`) is accepted by
`leanBaseInhB`, or by `nestedInhB` or `abbrInhB` with the test at a smaller fuel on the fields
or on the value. -/
def leanFieldInhB (P : List ConstantInfo) : Nat → Lean.Expr → Bool
  | 0, A => leanBaseInhB P (piTarget A)
  | fuel + 1, A =>
    leanBaseInhB P (piTarget A) || nestedInhB P (leanFieldInhB P fuel) (piTarget A) ||
      abbrInhB P (leanFieldInhB P fuel) (piTarget A)

theorem leanFieldInhB_sound {P : List ConstantInfo} :
    ∀ {fuel : Nat} {A : Lean.Expr}, leanFieldInhB P fuel A = true → LeanFieldInh P A
  | 0, A, h =>
    leanFieldInh_of_piTarget (leanBaseInhB_sound (by simpa only [leanFieldInhB] using h))
  | fuel + 1, A, h => by
    simp only [leanFieldInhB, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact leanFieldInh_of_piTarget (leanBaseInhB_sound h)
    · exact leanFieldInh_of_piTarget
        (nestedInhB_sound (fun A' hA' => leanFieldInhB_sound (fuel := fuel) hA') h)
    · exact leanFieldInh_of_piTarget
        (abbrInhB_sound (fun A' hA' => leanFieldInhB_sound (fuel := fuel) hA') h)

/-- The Lean type `A` is a sort `Sort u` that is also the type of a parameter binder of the
constructor `cv` (`LeanFieldInhP`'s second case). -/
def paramSortB (cv : ConstructorVal) (A : Lean.Expr) : Bool :=
  match A with
  | .sort u => (List.range cv.numParams).any fun q =>
      match peelForalls q cv.type with
      | some (.forallE _ (.sort u') _ _) => EraseProof.SpineKI.levelEqB u' u
      | _ => false
  | _ => false

theorem paramSortB_sound {cv : ConstructorVal} {A : Lean.Expr} (h : paramSortB cv A = true) :
    ∃ (q : Nat) (u : Level) (x' : Name) (b' : Lean.Expr) (bi' : BinderInfo),
      q < cv.numParams ∧ A = .sort u ∧ peelForalls q cv.type = some (.forallE x' (.sort u) b' bi') := by
  unfold paramSortB at h
  split at h
  · rename_i u
    obtain ⟨q, hq, h1⟩ := List.any_eq_true.1 h
    split at h1
    · rename_i x' u' b' bi' hp
      have hu := EraseProof.SpineKI.levelEqB_sound h1
      subst hu
      exact ⟨q, u', x', b', bi', List.mem_range.1 hq, rfl, hp⟩
    · cases h1
  · cases h

/-- The binder of field `f` of a constructor's Lean type passes the Lean-side inhabitation
condition on field types (`leanFieldInhB`
with the length of the program as fuel or with the eraser's fuel `fieldFuelE`, `paramSortB`, or the
eraser's `closedConstE`). -/
def sortFieldB (P : List ConstantInfo) (cv : ConstructorVal) (f : Nat) : Bool :=
  match peelForalls (cv.numParams + f) cv.type with
  | some (.forallE _ A _ _) =>
    leanFieldInhB P P.length A || leanFieldInhB P (fieldFuelE P A) A || paramSortB cv A ||
      closedConstE P cv A
  | _ => false

theorem sortFieldB_sound {P : List ConstantInfo} {cv : ConstructorVal} {f : Nat}
    (h : sortFieldB P cv f = true) :
    ∃ (x : Name) (A b : Lean.Expr) (bi : BinderInfo),
      peelForalls (cv.numParams + f) cv.type = some (.forallE x A b bi) ∧
        LeanFieldInhPC P cv A := by
  unfold sortFieldB at h
  split at h
  · rename_i x A b bi hp
    rcases Bool.or_eq_true_iff.1 h with h | h
    · rcases Bool.or_eq_true_iff.1 h with h | h
      · rcases Bool.or_eq_true_iff.1 h with h | h
        · exact ⟨x, A, b, bi, hp, .inl (.inl (leanFieldInhB_sound h))⟩
        · exact ⟨x, A, b, bi, hp, .inl (.inl (leanFieldInhB_sound h))⟩
      · exact ⟨x, A, b, bi, hp, .inl (.inr (paramSortB_sound h))⟩
    · exact ⟨x, A, b, bi, hp, .inr (closedConstE_sound h)⟩
  · cases h

/-- The check of one constructor against its minor. -/
def ctorSortB (P : List ConstantInfo) (cv : ConstructorVal) (mi : RecMinor) : Bool :=
  decide cv.levelParams.Nodup &&
    (List.range cv.numFields).all fun f => mi.ihs.any (·.field == f) || sortFieldB P cv f

theorem ctorSortB_sound {P : List ConstantInfo} {cv : ConstructorVal} {mi : RecMinor}
    (h : ctorSortB P cv mi = true) :
    cv.levelParams.Nodup ∧ ∀ f < cv.numFields, (∀ h ∈ mi.ihs, h.field ≠ f) →
      ∃ (x : Name) (A b : Lean.Expr) (bi : BinderInfo),
        peelForalls (cv.numParams + f) cv.type = some (.forallE x A b bi) ∧
          LeanFieldInhPC P cv A := by
  unfold ctorSortB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun f hf hne => ?_⟩
  rcases h.2 f hf with ⟨h', hh', hf'⟩ | hs
  · exact absurd hf' (hne h' hh')
  · exact sortFieldB_sound hs

/-- **The decision of `CtorSortFieldsL`.** -/
def ctorSortFieldsB (P : List ConstantInfo) (rv : RecursorVal) (ivs : List InductiveVal)
    (cvs : List ConstructorVal) : Bool :=
  match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
  | none => true
  | some (_, minors) =>
    (List.range ivs.length).all fun j =>
      match ivs[j]? with
      | none => true
      | some iv =>
        (List.range iv.ctors.length).all fun k =>
          match iv.ctors[k]? with
          | none => true
          | some cn =>
            match findDecl P cn with
            | some (.ctorInfo cv) =>
              match minors[((ivs.take j).map (·.ctors.length)).sum + k]? with
              | none => true
              | some mi => ctorSortB P cv mi
            | _ => true

/-- **Soundness of the decision.** -/
theorem ctorSortFieldsB_sound {P : List ConstantInfo} {rv : RecursorVal}
    {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (h : ctorSortFieldsB P rv ivs cvs = true) : CtorSortFieldsL P rv ivs cvs := by
  intro motives minors hsh j iv hiv k cn hcn cv hcv mi hmi
  unfold ctorSortFieldsB at h
  rw [hsh] at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h1 := h j (List.getElem?_eq_some_iff.1 hiv).1
  rw [hiv] at h1
  simp only [List.all_eq_true, List.mem_range] at h1
  have h2 := h1 k (List.getElem?_eq_some_iff.1 hcn).1
  rw [hcn] at h2
  simp only [hcv, hmi] at h2
  exact ctorSortB_sound h2

end Middle.Feat.BrecOn
