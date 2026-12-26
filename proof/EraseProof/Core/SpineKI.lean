import EraseProof.Core.Steps
import EraseProof.Source.Value

/-!
# Decidable recognition of recursor spines of an indexed inductive type

The side conditions, not mentioning evaluation, of the source rules for recursors of one inductive
type with indices whose induction hypotheses are about the last fields, as functions with
soundness lemmas: `recSpineKI?` (a saturated spine of such a recursor, split into parameters,
motives, minors, indices and major), `ctorValueKI?` (`CtorValue`), `srcValueB` (a sufficient
condition for `SrcValue`), `ihIndices` (the indices of a recursive field's inferred type,
`Pure.inferType`). Counterpart: none (decidable side conditions of an evaluator; CertiRocq's
`L6/eval.v` checks them inline).
-/

open Lean Erasure EraseProof

namespace EraseProof.SpineKI

/-! ## Recognition of a spine of a recursor of an indexed inductive type -/

/-- The data of a saturated spine of a recursor of one inductive type with indices whose minor
premises have induction hypotheses about their last fields: the recursor `c` with universe levels
`us`, its value `rv`, the inductive `T` and its value `iv`, the constructors `cvs`, the minor
premises' shapes `minors`, and the arguments split as parameters, motives, minors, indices and
major. -/
structure RecSpineKI where
  c : Name
  us : List Level
  rv : RecursorVal
  T : Name
  iv : InductiveVal
  cvs : List ConstructorVal
  motives : List (List Name)
  minors : List RecMinor
  ps : List Lean.Expr
  ms : List Lean.Expr
  mins : List Lean.Expr
  is : List Lean.Expr
  maj : Lean.Expr

/-- The shape condition on the minors (`recShapeIdxIhInFragment`'s): the induction hypotheses take
no arguments and are about the last fields, in order. -/
def ihsTrailing (minors : List RecMinor) : Prop :=
  ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
    (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])

instance (minors : List RecMinor) : Decidable (ihsTrailing minors) := by
  unfold ihsTrailing; infer_instance

/-- **Recognition of a saturated spine of a recursor of an indexed inductive type.** -/
def recSpineKI? (σ : EvalEnv) (e : Lean.Expr) : Option RecSpineKI :=
  match e.getAppFn with
  | .const c us =>
    match findDecl σ.decls c with
    | some (.recInfo rv) =>
      match rv.all with
      | [T] =>
        if c = mkRecName T ∧ 0 < rv.numIndices then
          match σ.recBlock? rv with
          | some ([iv], cvs) =>
            match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
            | some (motives, minors) =>
              if ihsTrailing minors then
                let as := Steps.spineArgs e
                let np := rv.numParams
                let nm := rv.numMotives
                let nn := rv.numMinors
                let ni := rv.numIndices
                if as.length = np + nm + nn + ni + 1 then
                  match (as.drop (np + nm + nn + ni)) with
                  | [maj] =>
                    some ⟨c, us, rv, T, iv, cvs, motives, minors, as.take np,
                      (as.drop np).take nm, (as.drop (np + nm)).take nn,
                      (as.drop (np + nm + nn)).take ni, maj⟩
                  | _ => none
                else none
              else none
            | none => none
          | _ => none
        else none
      | _ => none
    | _ => none
  | _ => none

/-- The five parts of a list of the right length. -/
theorem split5_eq {α : Type} (as : List α) (np nm nn ni : Nat) (maj : α)
    (hmaj : as.drop (np + nm + nn + ni) = [maj]) :
    as.take np ++ (as.drop np).take nm ++ (as.drop (np + nm)).take nn ++
      (as.drop (np + nm + nn)).take ni ++ [maj] = as := by
  rw [← hmaj]; simp only [List.append_assoc, ← List.drop_drop, List.take_append_drop]

/-- **Soundness of the recognition**: the premises of the indexed recursor's source rules that
do not mention evaluation. -/
theorem recSpineKI?_sound {σ : EvalEnv} {e : Lean.Expr} {s : RecSpineKI}
    (h : recSpineKI? σ e = some s) :
    findDecl σ.decls s.c = some (.recInfo s.rv) ∧ s.rv.all = [s.T] ∧ s.c = mkRecName s.T ∧
      σ.recBlock? s.rv = some ([s.iv], s.cvs) ∧ 0 < s.rv.numIndices ∧
      recShape s.rv.numParams s.rv.numMotives s.rv.type (s.cvs.map (·.numFields)) =
        some (s.motives, s.minors) ∧
      ihsTrailing s.minors ∧
      s.ps.length = s.rv.numParams ∧ s.ms.length = s.rv.numMotives ∧
      s.mins.length = s.rv.numMinors ∧ s.is.length = s.rv.numIndices ∧
      e = mkAppN (.const s.c s.us) (s.ps ++ s.ms ++ s.mins ++ s.is ++ [s.maj]).toArray := by
  unfold recSpineKI? at h
  split at h
  case h_2 => cases h
  rename_i c us hfn
  split at h
  case h_2 => cases h
  rename_i rv hrv
  split at h
  case h_2 => cases h
  rename_i T hall
  split at h
  case isFalse => cases h
  rename_i hc
  split at h
  case h_2 => cases h
  rename_i iv cvs hblk
  split at h
  case h_2 => cases h
  rename_i motives minors hsh
  split at h
  case isFalse => cases h
  rename_i htr
  simp only [] at h
  split at h
  case isFalse => cases h
  rename_i hlen
  split at h
  case h_2 => cases h
  rename_i maj hmaj
  cases h
  have hsp := Steps.mkAppN_spine e
  rw [hfn] at hsp
  refine ⟨hrv, hall, hc.1, hblk, hc.2, hsh, htr, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_take]; omega
  · simp only [List.length_take, List.length_drop]; omega
  · simp only [List.length_take, List.length_drop]; omega
  · simp only [List.length_take, List.length_drop]; omega
  · dsimp only
    rw [split5_eq _ _ _ _ _ _ hmaj]
    exact hsp.symm

/-! ## Values -/

/-- **Recognition of a constructor value of `T`** (`CtorValue`): the constructor's index and the
fields. -/
def ctorValueKI? (σ : EvalEnv) (T : Name) (m : Lean.Expr) : Option (Nat × List Lean.Expr) :=
  match m.getAppFn with
  | .const C _ =>
    match findDecl σ.decls C with
    | some (.ctorInfo cv) =>
      let as := Steps.spineArgs m
      if cv.induct = T ∧ as.length = cv.numParams + cv.numFields then
        some (cv.cidx, as.drop cv.numParams)
      else none
    | _ => none
  | _ => none

theorem ctorValueKI?_sound {σ : EvalEnv} {T : Name} {m : Lean.Expr} {k : Nat}
    {fs : List Lean.Expr} (h : ctorValueKI? σ T m = some (k, fs)) : CtorValue σ T m k fs := by
  unfold ctorValueKI? at h
  split at h
  case h_2 => cases h
  rename_i C us hfn
  split at h
  case h_2 => cases h
  rename_i cv hcv
  simp only [] at h
  split at h
  case isFalse => cases h
  rename_i hc
  cases h
  have hsp := Steps.mkAppN_spine m
  rw [hfn] at hsp
  refine ⟨C, us, cv, (Steps.spineArgs m).take cv.numParams, hcv, hc.1, rfl, ?_, ?_, ?_⟩
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega
  · rw [List.take_append_drop]; exact hsp.symm

/-- **A decidable sufficient condition for `SrcValue`**: a λ, a sort, a `Π`, a Nat literal, or a
saturated constructor spine. -/
def srcValueB (σ : EvalEnv) (e : Lean.Expr) : Bool :=
  match e with
  | .lam .. => true
  | .sort _ => true
  | .forallE .. => true
  | .lit (.natVal _) => true
  | _ =>
    match e.getAppFn with
    | .const c _ =>
      match findDecl σ.decls c with
      | some (.ctorInfo cv) => (Steps.spineArgs e).length == cv.numParams + cv.numFields
      | _ => false
    | _ => false

theorem srcValueB_sound {σ : EvalEnv} {e : Lean.Expr} (h : srcValueB σ e = true) :
    SrcValue σ e := by
  unfold srcValueB at h
  split at h
  · exact .lam
  · exact .sort
  · exact .forallE
  · exact .lit
  · split at h
    · rename_i c us hfn
      split at h
      · rename_i cv hcv
        have hsp := Steps.mkAppN_spine e
        rw [hfn] at hsp
        rw [← hsp]
        exact .ctor hcv (by simpa using h)
      · cases h
    · cases h

/-! ## The evaluator -/

/-- The indices of the inferred type of a recursive field: `Pure.inferType` gives
`T vs qs isj` with `qs` of the parameters' length and `isj` of the indices'. -/
def ihIndices (cx : Pure.Ctx) (ifuel : Nat) (T : Name) (np ni : Nat) (rf : Lean.Expr) :
    Option (List Lean.Expr) :=
  match Pure.inferType cx ifuel List.nil List.nil rf with
  | .ok ty =>
    match ty.getAppFn with
    | .const T' _ =>
      let as := Steps.spineArgs ty
      if T' = T ∧ as.length = np + ni then some (as.drop np) else none
    | _ => none
  | .error _ => none

theorem ihIndices_sound {cx : Pure.Ctx} {ifuel : Nat} {T : Name} {np ni : Nat} {rf : Lean.Expr}
    {isj : List Lean.Expr} (h : ihIndices cx ifuel T np ni rf = some isj) :
    ∃ (vs : List Level) (qs : List Lean.Expr), qs.length = np ∧ isj.length = ni ∧
      Pure.inferType cx ifuel List.nil List.nil rf =
        .ok (mkAppN (.const T vs) (qs ++ isj).toArray) := by
  unfold ihIndices at h
  split at h
  · rename_i ty hty
    split at h
    · rename_i T' vs hfn
      simp only [] at h
      split at h
      · rename_i hc
        cases h
        have hsp := Steps.mkAppN_spine ty
        rw [hfn, hc.1] at hsp
        refine ⟨vs, (Steps.spineArgs ty).take np, ?_, ?_, ?_⟩
        · simp only [List.length_take]; omega
        · simp only [List.length_drop]; omega
        · rw [hty, List.take_append_drop, hsp]
      · cases h
    · cases h
  · cases h

/-! ## Lists -/

/-- A successful `mapM` in `Option` keeps the length and relates the elements at each index. -/
theorem mapM_some_get {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM g = some l' →
      l'.length = l.length ∧ ∀ (i : Nat) a b, l[i]? = some a → l'[i]? = some b → g a = some b
  | [], l', h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i a b h1 _ => by simp at h1⟩
  | x :: l, l', h => by
    rw [List.mapM_cons] at h
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨hl, hp⟩ := mapM_some_get hbs
    refine ⟨by simp [hl], fun i a c h1 h2 => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1 h2; exact hb
    | succ i =>
      simp only [List.getElem?_cons_succ] at h1 h2
      exact hp i a c h1 h2

/-- The pair of the elements at one index is the element of the zipped list there. -/
theorem zip_getElem? {α β : Type} {l₁ : List α} {l₂ : List β} {i : Nat} {a : α} {b : β}
    (h1 : l₁[i]? = some a) (h2 : l₂[i]? = some b) : (l₁.zip l₂)[i]? = some (a, b) := by
  rw [List.getElem?_zip_eq_some]; exact ⟨h1, h2⟩

end EraseProof.SpineKI
