import LcnfProof.ProgModel.BlockGen
import LcnfProof.ProgModel.LeanEq
import LcnfProof.ProgModel.TrGenT

/-!
# The side conditions of `ProgEnv`, decided

`ProgEnv P ζ E B` relates a Lean program `P` to a Metalean environment `E` with name table `B`. This
file gives Boolean forms of its side conditions, each with a proof that `true` implies the condition.
`buildEnv` (`EnvBuild.lean`) uses them to compute an environment together with its `ProgEnv` proof.

* `constsInB`, `constAtB`: every constant of a term satisfies a predicate; every occurrence of a
  constant has given level arguments.
* `bindIndB`, `bindCtorB`, `bindRecrB`: the name table binds a name to an inductive type, a
  constructor or a recursor.
* `IndBlockD`: a decidable proposition that implies `IndBlock` (`indBlock_of_D`), the relation
  between the Lean declarations of an inductive block and its Metalean form.
-/

open Lean Metalean Erasure

namespace EraseProof.ProgModel.Gen

open EraseProof.ProgModel.SlowF EraseProof.ProgModel.QEnv EraseProof.ProgModel

/-! ## Boolean forms of the syntactic side conditions -/

/-- `ConstsIn` with a Boolean predicate. -/
def constsInB (p : Name → Bool) : Lean.Expr → Bool
  | .const c _ => p c
  | .app f a => constsInB p f && constsInB p a
  | .lam _ t b _ | .forallE _ t b _ => constsInB p t && constsInB p b
  | .letE _ t v b _ => constsInB p t && constsInB p v && constsInB p b
  | .mdata _ e => constsInB p e
  | .proj S _ e => p S && constsInB p e
  | _ => true

theorem constsIn_of_B {p : Name → Bool} {q : Name → Prop} (hpq : ∀ c, p c = true → q c) :
    ∀ {e : Lean.Expr}, constsInB p e = true → ConstsIn q e
  | .const c _, h => hpq c h
  | .app f a, h => by
    simp only [constsInB, Bool.and_eq_true] at h
    exact ⟨constsIn_of_B hpq h.1, constsIn_of_B hpq h.2⟩
  | .lam _ t b _, h => by
    simp only [constsInB, Bool.and_eq_true] at h
    exact ⟨constsIn_of_B hpq h.1, constsIn_of_B hpq h.2⟩
  | .forallE _ t b _, h => by
    simp only [constsInB, Bool.and_eq_true] at h
    exact ⟨constsIn_of_B hpq h.1, constsIn_of_B hpq h.2⟩
  | .letE _ t v b _, h => by
    simp only [constsInB, Bool.and_eq_true] at h
    exact ⟨constsIn_of_B hpq h.1.1, constsIn_of_B hpq h.1.2, constsIn_of_B hpq h.2⟩
  | .mdata _ e, h => constsIn_of_B hpq (e := e) h
  | .proj S _ e, h => by
    simp only [constsInB, Bool.and_eq_true] at h
    exact ⟨hpq S h.1, constsIn_of_B hpq h.2⟩
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .lit _, _ => trivial

/-- `ConstAt` as a Boolean. -/
def constAtB (c : Name) (us : List Level) : Lean.Expr → Bool
  | .const c' us' => c' != c || levelsEqL us' us
  | .app f a => constAtB c us f && constAtB c us a
  | .lam _ t b _ | .forallE _ t b _ => constAtB c us t && constAtB c us b
  | .letE _ t v b _ => constAtB c us t && constAtB c us v && constAtB c us b
  | .mdata _ e | .proj _ _ e => constAtB c us e
  | _ => true

theorem constAt_of_B {c : Name} {us : List Level} :
    ∀ {e : Lean.Expr}, constAtB c us e = true → ConstAt c us e
  | .const c' us', h => by
    intro hc
    simp only [constAtB, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | h
    · exact absurd hc h
    · exact levelsEqL_sound h
  | .app f a, h => by
    simp only [constAtB, Bool.and_eq_true] at h
    exact ⟨constAt_of_B h.1, constAt_of_B h.2⟩
  | .lam _ t b _, h => by
    simp only [constAtB, Bool.and_eq_true] at h
    exact ⟨constAt_of_B h.1, constAt_of_B h.2⟩
  | .forallE _ t b _, h => by
    simp only [constAtB, Bool.and_eq_true] at h
    exact ⟨constAt_of_B h.1, constAt_of_B h.2⟩
  | .letE _ t v b _, h => by
    simp only [constAtB, Bool.and_eq_true] at h
    exact ⟨constAt_of_B h.1.1, constAt_of_B h.1.2, constAt_of_B h.2⟩
  | .mdata _ e, h => constAt_of_B (e := e) h
  | .proj _ _ e, h => constAt_of_B (e := e) h
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .lit _, _ => trivial

/-! ## Name-table entries as Booleans -/

variable {ζ : Sigs}

/-- `b` is `some (.ind η s)`. -/
def bindIndB {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) :
    Option (MBinding ζ) → Bool
  | some (.ind (ι := ι') η' s') =>
    if h : ι' = ι then by subst h; exact decide (η' = η) && decide (s' = s) else false
  | _ => false

theorem bindIndB_sound {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {b : Option (MBinding ζ)} (h : bindIndB η s b = true) : b = some (.ind η s) := by
  match b, h with
  | some (.ind (ι := ι') η' s'), h =>
    by_cases hι : ι' = ι
    · subst hι
      rw [bindIndB, dif_pos rfl] at h
      change (decide (η' = η) && decide (s' = s)) = true at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1, h.2]
    · rw [bindIndB, dif_neg hι] at h; cases h

/-- `b` is `some (.ctor η s c o)`. -/
def bindCtorB {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (o : List Nat) : Option (MBinding ζ) → Bool
  | some (.ctor (ι := ι') η' s' c' o') =>
    if h : ι' = ι then by
      subst h
      exact if hs : s' = s then by subst hs; exact decide (η' = η) && decide (c' = c) && o' == o
        else false
    else false
  | _ => false

theorem bindCtorB_sound {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {o : List Nat} {b : Option (MBinding ζ)}
    (h : bindCtorB η s c o b = true) : b = some (.ctor η s c o) := by
  match b, h with
  | some (.ctor (ι := ι') η' s' c' o'), h =>
    by_cases hι : ι' = ι
    · subst hι
      rw [bindCtorB, dif_pos rfl] at h
      change (if hs : s' = s then _ else false) = true at h
      by_cases hs : s' = s
      · subst hs
        rw [dif_pos rfl] at h
        change (decide (η' = η) && decide (c' = c) && o' == o) = true at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        rw [h.1.1, h.1.2, h.2]
      · rw [dif_neg hs] at h; cases h
    · rw [bindCtorB, dif_neg hι] at h; cases h

/-- `b` is `some (.recr η s os)`. -/
def bindRecrB {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (os : List (List (List Nat))) : Option (MBinding ζ) → Bool
  | some (.recr (ι := ι') η' s' os') =>
    if h : ι' = ι then by subst h; exact decide (η' = η) && decide (s' = s) && os' == os
    else false
  | _ => false

theorem bindRecrB_sound {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {os : List (List (List Nat))} {b : Option (MBinding ζ)}
    (h : bindRecrB η s os b = true) : b = some (.recr η s os) := by
  match b, h with
  | some (.recr (ι := ι') η' s' os'), h =>
    by_cases hι : ι' = ι
    · subst hι
      rw [bindRecrB, dif_pos rfl] at h
      change (decide (η' = η) && decide (s' = s) && os' == os) = true at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rw [h.1.1, h.1.2, h.2]
    · rw [bindRecrB, dif_neg hι] at h; cases h

/-! ## `IndBlock`, decided -/

/-- `MetaOrderOK` as a Boolean (the ordinary positions are the first `nf`). -/
def metaOrderB (order : List Nat) (nf nr : Nat) : Bool :=
  decide ((order.take nf).length = nf ∧ (order.drop nf).length = nr ∧
    (order.take nf).Pairwise (· < ·) ∧ (order.drop nf).Pairwise (· < ·) ∧
    order.Perm (List.range (nf + nr)))

theorem metaOrderOK_of_B {order : List Nat} {nf nr : Nat} (h : metaOrderB order nf nr = true) :
    MetaOrderOK order nf nr := by
  simp only [metaOrderB, decide_eq_true_eq] at h
  exact ⟨_, _, (List.take_append_drop nf order).symm, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- `IndBlock.ctorType` of one constructor as a Boolean. -/
def ctorTypeB (np ni : Nat) (I : Name) (lps : List Name) (cv : ConstructorVal) : Bool :=
  match peelForalls (np + cv.numFields) cv.type with
  | some body =>
    let idx := body.getAppArgs.toList.drop np
    idx.length == ni && exprEqL body (mkAppN (.const I (lps.map .param))
      ((List.range np).reverse.map (fun i => Lean.Expr.bvar (i + cv.numFields)) ++ idx).toArray)
  | none => false

theorem ctorType_of_B {np ni : Nat} {I : Name} {lps : List Name} {cv : ConstructorVal}
    (h : ctorTypeB np ni I lps cv = true) : ∃ body idx,
      peelForalls (np + cv.numFields) cv.type = some body ∧ idx.length = ni ∧
      body = mkAppN (.const I (lps.map .param))
        ((List.range np).reverse.map (fun i => .bvar (i + cv.numFields)) ++ idx).toArray := by
  unfold ctorTypeB at h
  split at h
  · rename_i body hb
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨body, _, hb, h.1, exprEqL_sound h.2⟩
  · cases h

/-- `IndBlock.recrType` of one recursor as a Boolean. -/
def recrTypeB (k m ni : Nat) (ty : Lean.Expr) : Bool :=
  match peelForalls k ty with
  | some b => exprEqL b (mkAppN (Lean.Expr.bvar (k - 1 - m)) ((List.range (ni + 1)).reverse.map Lean.Expr.bvar).toArray)
  | none => false

theorem recrType_of_B {k m ni : Nat} {ty : Lean.Expr} (h : recrTypeB k m ni ty = true) :
    peelForalls k ty = some (mkAppN (Lean.Expr.bvar (k - 1 - m))
      ((List.range (ni + 1)).reverse.map Lean.Expr.bvar).toArray) := by
  unfold recrTypeB at h
  split at h
  · rename_i b hb
    rw [hb, exprEqL_sound h]
  · cases h

/-- `IndBlock.recMajor` of one recursor as a Boolean. -/
def recMajorB (k : Nat) (I : Name) (ty : Lean.Expr) : Bool :=
  match peelForalls k ty with
  | some (.forallE _ dom _ _) =>
    match dom.getAppFn with
    | .const c _ => c == I
    | _ => false
  | _ => false

theorem recMajor_of_B {k : Nat} {I : Name} {ty : Lean.Expr} (h : recMajorB k I ty = true) :
    ∃ x dom body bi us, peelForalls k ty = some (.forallE x dom body bi) ∧
      dom.getAppFn = .const I us := by
  unfold recMajorB at h
  split at h
  · rename_i x dom body bi hp
    split at h
    · rename_i c us hc
      simp only [beq_iff_eq] at h
      subst h
      exact ⟨x, dom, body, bi, us, hp, hc⟩
    · cases h
  · cases h

/-- The level parameters of a large-eliminating recursor. -/
def recLpsB (l lps : List Name) : Bool :=
  match l with
  | _ :: r => decide (r = lps)
  | [] => false

theorem recLps_of_B {l lps : List Name} (h : recLpsB l lps = true) : ∃ u, l = u :: lps := by
  unfold recLpsB at h
  split at h
  · rename_i u r
    simp only [decide_eq_true_eq] at h
    exact ⟨u, by rw [h]⟩
  · cases h

/-- `IndBlock.recIHs` of one recursor as a Boolean. -/
def recIHsB (ι : IndSig) (orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat)
    (ty : Lean.Expr) : Bool :=
  match recShape ι.nparams ι.nsorts ty
      (List.ofFn fun t => List.ofFn fun c =>
        (ι.ctors t c).nfields + (ι.ctors t c).nrecFields).flatten with
  | some (motives, mins) =>
    decide (motives.map List.length = List.ofFn (fun t => ι.nindices t + 1) ∧
      ∀ t c, (mins[((List.ofFn fun t => ι.nctors t).take t.val).sum + c.val]?).map
        (fun mi => (mi.fields.length, mi.ihs.map fun h => (h.member, h.field, h.binders.length))) =
        some ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields, List.ofFn fun k =>
          (((ι.ctors t c).recursiveTarget k).val,
            (orders t c).getD ((ι.ctors t c).nfields + k.val) 0, (ι.ctors t c).recursiveArity k)))
  | none => false

theorem recIHs_of_B {ι : IndSig} {orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat}
    {ty : Lean.Expr} (h : recIHsB ι orders ty = true) :
    ∃ motives mins, recShape ι.nparams ι.nsorts ty
      (List.ofFn fun t => List.ofFn fun c =>
        (ι.ctors t c).nfields + (ι.ctors t c).nrecFields).flatten = some (motives, mins) ∧
    motives.map List.length = List.ofFn (fun t => ι.nindices t + 1) ∧
    ∀ t c, (mins[((List.ofFn fun t => ι.nctors t).take t.val).sum + c.val]?).map
      (fun mi => (mi.fields.length, mi.ihs.map fun h => (h.member, h.field, h.binders.length))) =
      some ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields, List.ofFn fun k =>
        (((ι.ctors t c).recursiveTarget k).val,
          (orders t c).getD ((ι.ctors t c).nfields + k.val) 0, (ι.ctors t c).recursiveArity k)) := by
  unfold recIHsB at h
  split at h
  · rename_i motives mins hr
    simp only [decide_eq_true_eq] at h
    exact ⟨motives, mins, hr, h.1, h.2⟩
  · cases h

/-- `IndBlock` with the name-table entries and the shapes of the Lean types as Booleans: a
decidable proposition (`IndBlockD.dec`) that implies `IndBlock` (`indBlock_of_D`). -/
def IndBlockD (E : Env ζ) (B : Binds ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (lps : List Name) (Is : Fin ι.nsorts → InductiveVal)
    (Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal) (Rs : Fin ι.nsorts → RecursorVal)
    (orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat) : Prop :=
  lps.length = ι.nlevels ∧
  (∀ s, bindIndB η s (B (Is s).name) = true ∧ (Is s).levelParams = lps ∧
    (Is s).all = List.ofFn (fun t => (Is t).name) ∧ (Is s).numParams = ι.nparams ∧
    (Is s).numIndices = ι.nindices s ∧ (Is s).ctors = List.ofFn (fun c => (Cs s c).name) ∧
    (Is s).isUnsafe = false ∧ (Is s).numNested = 0) ∧
  (∀ s c, bindCtorB η s c (orders s c) (B (Cs s c).name) = true ∧
    (Cs s c).levelParams = lps ∧ (Cs s c).induct = (Is s).name ∧ (Cs s c).cidx = c.val ∧
    (Cs s c).numParams = ι.nparams ∧
    (Cs s c).numFields = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields ∧
    (Cs s c).isUnsafe = false ∧
    metaOrderB (orders s c) (ι.ctors s c).nfields (ι.ctors s c).nrecFields = true) ∧
  (∀ s c, ctorTypeB ι.nparams (ι.nindices s) (Is s).name lps (Cs s c) = true) ∧
  (∀ s, (Rs s).name = mkRecName (Is s).name ∧
    bindRecrB η s (List.ofFn fun t => List.ofFn fun c => orders t c) (B (Rs s).name) = true ∧
    (LeanLargeElim (E.get η).block → recLpsB (Rs s).levelParams lps = true) ∧
    (¬ LeanLargeElim (E.get η).block → (Rs s).levelParams = lps) ∧ (Rs s).isUnsafe = false ∧
    (Rs s).all = (Is s).all ∧ (Rs s).numParams = ι.nparams ∧ (Rs s).numMotives = ι.nsorts ∧
    (Rs s).numMinors = (List.ofFn fun t => ι.nctors t).sum ∧ (Rs s).numIndices = ι.nindices s) ∧
  (∀ s, recrTypeB (ι.recrEnd s) (ι.nparams + s.val) (ι.nindices s) (Rs s).type = true) ∧
  (∀ s, recMajorB (ι.recrEnd s - 1) (Is s).name (Rs s).type = true) ∧
  (∀ s t c, minorArity (Rs s).type
      (ι.nparams + ι.nsorts + ((List.ofFn fun t => ι.nctors t).take t.val).sum + c.val) =
    (ι.ctors t c).nfields + 2 * (ι.ctors t c).nrecFields) ∧
  (∀ s, recIHsB ι orders (Rs s).type = true) ∧
  (∀ s c, (∃ (i : Fin (ι.nindices s)) (f : Fin (ι.ctors s c).nfields),
      (((E.get η).block.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) →
    (indexFields ι.nparams (Cs s c).type).any Option.isSome = true)

instance IndBlockD.dec (E : Env ζ) (B : Binds ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (lps : List Name) (Is : Fin ι.nsorts → InductiveVal)
    (Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal) (Rs : Fin ι.nsorts → RecursorVal)
    (orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat) :
    Decidable (IndBlockD E B η lps Is Cs Rs orders) := by
  unfold IndBlockD
  infer_instance

theorem indBlock_of_D {E : Env ζ} {B : Binds ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {lps : List Name} {Is : Fin ι.nsorts → InductiveVal}
    {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal} {Rs : Fin ι.nsorts → RecursorVal}
    {orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat}
    (h : IndBlockD E B η lps Is Cs Rs orders) : IndBlock E B η lps Is Cs Rs orders where
  levels := h.1
  ind s := have h := h.2.1 s; ⟨bindIndB_sound h.1, h.2⟩
  ctor s c := have h := h.2.2.1 s c
    ⟨bindCtorB_sound h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      metaOrderOK_of_B h.2.2.2.2.2.2.2⟩
  ctorType s c := ctorType_of_B (h.2.2.2.1 s c)
  recr s := have h := h.2.2.2.2.1 s
    ⟨h.1, bindRecrB_sound h.2.1, fun hl => recLps_of_B (h.2.2.1 hl), h.2.2.2.1, h.2.2.2.2⟩
  recrType s := recrType_of_B (h.2.2.2.2.2.1 s)
  recMajor s := recMajor_of_B (h.2.2.2.2.2.2.1 s)
  minors := h.2.2.2.2.2.2.2.1
  recIHs s := recIHs_of_B (h.2.2.2.2.2.2.2.2.1 s)
  indexVars := h.2.2.2.2.2.2.2.2.2

end EraseProof.ProgModel.Gen
