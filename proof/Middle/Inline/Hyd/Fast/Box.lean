import LcnfProof.PassB5.Input
import Middle.Inline.Hyd.Fast.Front

/-!
# Pass B and its checks

* `reachable` runs a round for each declaration of the environment, and each round reads the bodies of all constants found so far. `reachF`
  reads each body once, and stops when a round finds nothing: `reachable_csimp`.
* `wfE3B` computes `reachable` four times, and looks up each constant in the list of declarations: `wfE3B_csimp`.
* `inputCheck_csimp`: the same for `inputCheck`, a part of `natChecks`.

The run of the kernel route is in `Run.lean`.
-/

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof.PassB LcnfProof.PassB5

namespace Middle.Inline.Hyd.Fast

/-! ## The constants that a program reaches -/

theorem find?_map_lookup {α β : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ l : List (α × β), (l.find? (·.1 == x)).map (·.2) = l.lookup x
  | [] => rfl
  | (k, v) :: l => by
    rw [List.find?_cons, List.lookup_cons]
    by_cases h : k = x
    · subst h; simp
    · have h' : (x == k) = false := by simpa using fun e => h e.symm
      simp only [beq_eq_false_iff_ne.2 h, h', find?_map_lookup x l]

/-- `lookupConst` for a table `T` of the environment. -/
def lookT (T : Std.HashMap Kername GlobalDecl) (kn : Kername) : Option ConstantBody :=
  match T[kn]? with
  | some (.constantDecl cb) => some cb
  | _ => none

theorem lookT_eq (lenv : GlobalDeclarations) (kn : Kername) : lookT (assocTab lenv) kn = lookupConst lenv kn := by
  unfold lookT lookupConst
  rw [assocTab_get, ← find?_map_lookup]
  cases lenv.find? (·.1 == kn) with
  | none => rfl
  | some q => obtain ⟨k, d⟩ := q; cases d <;> rfl

/-- The constants of the body of `kn`, by the table. -/
def refsT (T : Std.HashMap Kername GlobalDecl) (kn : Kername) : List Kername :=
  match lookT T kn with
  | some { cst_body := some b } => constsOf b
  | _ => []

theorem refsT_eq (lenv : GlobalDeclarations) (kn : Kername) : refsT (assocTab lenv) kn = refsOf lenv kn := by
  simp only [refsT, refsOf, lookT_eq]
  rfl

/-- `addNew` with the new constants `R` in reverse order and the set `S` of all of them. -/
def addS (q : List Kername × Std.HashSet Kername) (r : Kername) : List Kername × Std.HashSet Kername :=
  if q.2.contains r then q else (r :: q.1, q.2.insert r)

/-- `S` is the set of the elements of `l`. -/
def SetOf (S : Std.HashSet Kername) (l : List Kername) : Prop := ∀ x, S.contains x = l.contains x

theorem addS_foldl (old : List Kername) : ∀ (rs : List Kername) (q : List Kername × Std.HashSet Kername),
    SetOf q.2 (old ++ q.1.reverse) →
      rs.foldl addNew (old ++ q.1.reverse) = old ++ (rs.foldl addS q).1.reverse ∧
        SetOf (rs.foldl addS q).2 (old ++ (rs.foldl addS q).1.reverse)
  | [], _, h => ⟨rfl, h⟩
  | r :: rs, q, h => by
    rw [List.foldl_cons, List.foldl_cons]
    have e : addNew (old ++ q.1.reverse) r = old ++ (addS q r).1.reverse := by
      unfold addNew addS
      rw [← h r]
      split <;> simp
    have h' : SetOf (addS q r).2 (old ++ (addS q r).1.reverse) := by
      unfold addS
      split
      · exact h
      · intro x
        have hx := h x
        rw [Bool.eq_iff_iff] at hx ⊢
        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hx, List.contains_iff_mem, List.mem_append,
          List.mem_reverse, List.mem_cons]
        grind
    rw [e]
    exact addS_foldl old rs _ h'

/-- One round: the constants of the bodies of `f` that are new. -/
def roundF (T : Std.HashMap Kername GlobalDecl) (f : List Kername) (S : Std.HashSet Kername) : List Kername × Std.HashSet Kername :=
  f.foldl (fun q kn => (refsT T kn).foldl addS q) ([], S)

theorem roundF_eq (lenv : GlobalDeclarations) (old : List Kername) : ∀ (f : List Kername) (q : List Kername × Std.HashSet Kername),
    SetOf q.2 (old ++ q.1.reverse) →
      f.foldl (fun acc kn => (refsOf lenv kn).foldl addNew acc) (old ++ q.1.reverse) =
          old ++ (f.foldl (fun q kn => (refsT (assocTab lenv) kn).foldl addS q) q).1.reverse ∧
        SetOf (f.foldl (fun q kn => (refsT (assocTab lenv) kn).foldl addS q) q).2
          (old ++ (f.foldl (fun q kn => (refsT (assocTab lenv) kn).foldl addS q) q).1.reverse)
  | [], _, h => ⟨rfl, h⟩
  | kn :: f, q, h => by
    rw [List.foldl_cons, List.foldl_cons, refsT_eq]
    obtain ⟨h1, h2⟩ := addS_foldl old (refsOf lenv kn) q h
    rw [h1]
    exact roundF_eq lenv old f _ h2

/-- `n` rounds from the constants `R` (in reverse order), of which `f` are those whose bodies are not read yet, and `S` the set. -/
def reachGo (T : Std.HashMap Kername GlobalDecl) : Nat → List Kername → List Kername → Std.HashSet Kername → List Kername
  | 0, R, _, _ => R.reverse
  | n + 1, R, f, S =>
    if f.isEmpty then R.reverse else
    let (new, S) := roundF T f S
    reachGo T n (new ++ R) new.reverse S

/-- A constant whose references are in the list changes nothing in a round. -/
theorem foldl_old (lenv : GlobalDeclarations) (acc : List Kername) : ∀ old : List Kername,
    (∀ kn ∈ old, ∀ x ∈ refsOf lenv kn, x ∈ acc) →
      old.foldl (fun acc kn => (refsOf lenv kn).foldl addNew acc) acc = acc
  | [], _ => rfl
  | kn :: old, h => by
    have h1 : ∀ rs : List Kername, (∀ x ∈ rs, x ∈ acc) → rs.foldl addNew acc = acc := by
      intro rs
      induction rs with
      | nil => exact fun _ => rfl
      | cons r rs ih =>
        intro hr
        rw [List.foldl_cons, addNew, ite_eq_left (List.contains_iff_mem.2 (hr r (.head _)))]
        exact ih fun x hx => hr x (.tail _ hx)
    rw [List.foldl_cons, h1 _ (h kn (.head _))]
    exact foldl_old lenv acc old fun k hk => h k (.tail _ hk)

theorem iter_fixed (lenv : GlobalDeclarations) {s : List Kername} (h : reachStep lenv s = s) : ∀ n, iter lenv n s = s
  | 0 => rfl
  | n + 1 => by rw [iter, iter_fixed lenv h n, h]

theorem iter_succ' (lenv : GlobalDeclarations) (s : List Kername) : ∀ n, iter lenv (n + 1) s = iter lenv n (reachStep lenv s)
  | 0 => rfl
  | n + 1 => by rw [iter, iter_succ' lenv s n]; rfl

theorem reachGo_eq (lenv : GlobalDeclarations) : ∀ (n : Nat) (old f : List Kername) (S : Std.HashSet Kername),
    (∀ kn ∈ old, ∀ x ∈ refsOf lenv kn, x ∈ old ++ f) → SetOf S (old ++ f) →
      reachGo (assocTab lenv) n (old ++ f).reverse f S = iter lenv n (old ++ f)
  | 0, old, f, S, _, _ => by simp [reachGo, iter]
  | n + 1, old, f, S, h, hS => by
    have e : reachStep lenv (old ++ f) = f.foldl (fun acc kn => (refsOf lenv kn).foldl addNew acc) (old ++ f) := by
      rw [reachStep_eq, List.foldl_append, foldl_old lenv _ old h]
    rw [reachGo]
    split
    · next hf =>
      have hf := List.isEmpty_iff.1 hf
      subst hf
      rw [List.reverse_reverse, iter_fixed lenv e]
    · obtain ⟨h1, h2⟩ := roundF_eq lenv (old ++ f) f ([], S) (by simpa using hS)
      simp only [List.reverse_nil, List.append_nil] at h1
      rw [iter_succ', e, h1]
      have h3 : (roundF (assocTab lenv) f S).1 ++ (old ++ f).reverse =
          ((old ++ f) ++ (roundF (assocTab lenv) f S).1.reverse).reverse := by simp
      show reachGo _ n ((roundF (assocTab lenv) f S).1 ++ (old ++ f).reverse) (roundF (assocTab lenv) f S).1.reverse
        (roundF (assocTab lenv) f S).2 = iter lenv n ((old ++ f) ++ (roundF (assocTab lenv) f S).1.reverse)
      rw [h3]
      refine reachGo_eq lenv n (old ++ f) _ _ (fun kn hk x hx => ?_) h2
      have hm : x ∈ reachStep lenv (old ++ f) := mem_reachStep.2 (.inr ⟨kn, hk, hx⟩)
      rw [e, h1] at hm
      exact hm

/-- `reachable` with a table and a set, for a table of the environment. -/
def reachT (T : Std.HashMap Kername GlobalDecl) (n : Nat) (t : LBTerm) : List Kername :=
  let (R, S) := (constsOf t).foldl addS ([], {})
  reachGo T (n + 1) R R.reverse S

theorem reachT_eq (lenv : GlobalDeclarations) (t : LBTerm) : reachT (assocTab lenv) lenv.length t = reachable lenv t := by
  obtain ⟨h1, h2⟩ := addS_foldl [] (constsOf t) ([], {}) (fun x => by simp)
  simp only [List.reverse_nil, List.append_nil, List.nil_append] at h1 h2
  have h3 : reachGo (assocTab lenv) (lenv.length + 1) ((constsOf t).foldl addS ([], {})).1.reverse.reverse _ _ = _ :=
    reachGo_eq lenv (lenv.length + 1) List.nil _ _ (by simp) h2
  rw [List.reverse_reverse] at h3
  show reachGo _ _ _ _ _ = (List.range (lenv.length + 1)).foldl (fun acc _ => reachStep lenv acc) ((constsOf t).foldl addNew List.nil)
  rw [foldl_range_eq_iter, h1]
  exact h3

/-- `reachable` that reads each body once. -/
def reachF (lenv : GlobalDeclarations) (t : LBTerm) : List Kername := reachT (assocTab lenv) lenv.length t

@[csimp] theorem reachable_csimp : @reachable = @reachF := by
  funext lenv t; exact (reachT_eq lenv t).symm

/-! ## The check before pass B -/

open LcnfProof.PassB.N.WfB in
/-- `wfE3B` that finds the constants and their bodies once. -/
def wfE3BF (p : Pipeline.Spec.LProg) : Bool :=
  let T := assocTab p.1
  let R := (reachT T p.1.length p.2).map fun kn => (kn, lookT T kn)
  R.all (fun q => match q.2 with
    | some { cst_body := none } => match LcnfProof.PassB.N.natOpOf q.1 with
      | some op => E2E.NatW.goodW.contains op.name
      | none => true
    | _ => true) &&
  (sizeOK p.2 &&
    R.all (fun q => match q.2 with
      | some { cst_body := some b } => sizeOK b
      | _ => true) && ctorArB p.1) &&
  (ctorB p.1 && casesOK p.2 && R.all fun q => match q.2 with
    | some { cst_body := some b } => casesOK b
    | _ => true) &&
  R.all fun q => match q.2 with
    | some { cst_body := some b } => !(topC b).contains q.1
    | _ => true

@[csimp] theorem wfE3B_csimp : @LcnfProof.PassB.N.WfB.wfE3B = @wfE3BF := by
  funext p
  simp only [wfE3BF, reachT_eq, lookT_eq, List.all_map]
  rfl

theorem memK_set (kn : Kername) (l : List Kername) : (Std.HashSet.ofList l).contains kn = LcnfProof.PassB.N.memK kn l := by
  rw [Std.HashSet.contains_ofList, Bool.eq_iff_iff, List.contains_iff_mem, LcnfProof.PassB.N.memK_iff]

/-- `inputCheck` that finds the constants and their bodies once. -/
def inputCheckF (lenv : GlobalDeclarations) (t : LBTerm) : Bool :=
  let T := assocTab lenv
  let R := reachT T lenv.length t
  let S := Std.HashSet.ofList R
  closedn 0 t && (constsOf t).all (fun kn => S.contains kn) &&
  R.all fun kn => match lookT T kn with
    | some { cst_body := some b } => closedn 0 b && (constsOf b).all (fun kn' => S.contains kn')
    | _ => true

@[csimp] theorem inputCheck_csimp : @LcnfProof.PassB.N.inputCheck = @inputCheckF := by
  funext lenv t
  simp only [inputCheckF, memK_set, reachT_eq, lookT_eq]
  rfl

def natChecksF : GlobalDeclarations → LBTerm → Bool := unfolded% LcnfProof.PassB.N.natChecks []
@[csimp] theorem natChecks_csimp : @LcnfProof.PassB.N.natChecks = @natChecksF := rfl

/-! ## Pass B -/

/-- `compileProgramM` as Lean compiles it here. -/
def compileProgramMF := unfolded% LcnfProof.PassB.N.compileProgramM [LcnfProof.PassB.N.compileProgramM]

@[csimp] theorem compileProgramM_csimp : @LcnfProof.PassB.N.compileProgramM = @compileProgramMF := rfl

/-- `passBOut` as Lean compiles it here. -/
def passBOutF := unfolded% LcnfProof.PassB.N.passBOut [LcnfProof.PassB.N.passBOut]

@[csimp] theorem passBOut_csimp : @LcnfProof.PassB.N.passBOut = @passBOutF := rfl

end Middle.Inline.Hyd.Fast
