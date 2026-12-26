import Middle.InstSpec.Redirect
import EraseProof.Machine.Trav.M.NoLimbsT
import EraseProof.Machine.Iface3.SatSubst
import EraseProof.Machine.NV.Progs
import Pipeline.Spec.StatementsLE
import EraseProof.Machine.Iface4.Assemble
import EraseProof.Machine.LimbsName

/-!
# `noLimbs` of the terms the eraser builds

`Middle.LBoxNat.noLimbs t` says that no λ of the λ□ term `t` has the binder `limbs`. The machine
encoding of literals reserves this binder, so the output of the eraser must not use it. The eraser
names its λs by
`binderNameOf`, which never returns `limbs` (`binderNameOf_ne_limbs`), by `.anon`
(`etaExpandClosed`), or by the fixed names of `natRecMachineBody`; it moves terms under binders by
`toBvar`/`abstract`, which keep the binders. This file proves these facts about the builders:

* `isLimbs_binderNameOf`, `noLimbs_toBvar` (with the list, branch and fixpoint forms),
  `noLimbs_abstract`, `noLimbs_etaExpandClosed`, `noLimbs_natRecMachineBody`,
  `noLimbs_lambdas` (a fold of λs named by `binderNameOf`), `noLimbs_recFix` (the recursor's
  fixpoint), with the fold lemmas `noLimbs_foldl_app_eq`, `noLimbs_foldr_lambda`.

This file does not contain the induction over the traversal that combines them.

Counterpart: none.
-/

open Lean Erasure EraseProof
open Middle.LBoxNat (noLimbs noLimbsL noLimbsB noLimbsD isLimbs)

namespace EraseProof.Machine.Iface6

/-- **`binderNameOf` never names a binder `limbs`.** -/
theorem isLimbs_binderNameOf (x : Name) : isLimbs (binderNameOf x) = false := by
  cases h : binderNameOf x with
  | anon => rfl
  | named s =>
    simp only [isLimbs, beq_eq_false_iff_ne]
    rintro rfl
    exact binderNameOf_ne_limbs x h

mutual
/-- **`toBvar` keeps the binders**, so `noLimbs`. -/
theorem noLimbs_toBvar (x : FVarId) : ∀ (lvl : Nat) (t : LBTerm),
    noLimbs (toBvar x lvl t) = noLimbs t
  | _, .box => rfl
  | _, .bvar _ => rfl
  | _, .fvar y => by
    simp only [toBvar]
    split <;> rfl
  | lvl, .lambda na b => by
    simp only [toBvar, noLimbs, noLimbs_toBvar x (lvl + 1) b]
  | lvl, .letIn na b c => by
    simp only [toBvar, noLimbs, noLimbs_toBvar x lvl b, noLimbs_toBvar x (lvl + 1) c]
  | lvl, .app f a => by
    simp only [toBvar, noLimbs, noLimbs_toBvar x lvl f, noLimbs_toBvar x lvl a]
  | _, .const _ => rfl
  | lvl, .construct _ _ as => by
    simp only [toBvar, noLimbs, noLimbsL_toBvarList x lvl as]
  | lvl, .case (_, _) d bs => by
    simp only [toBvar, noLimbs, noLimbs_toBvar x lvl d, noLimbsB_toBvarAlts x lvl bs]
  | lvl, .proj _ d => by
    simp only [toBvar, noLimbs, noLimbs_toBvar x lvl d]
  | lvl, .fix ds _ => by
    simp only [toBvar, noLimbs, noLimbsD_toBvarDefs x (lvl + ds.length) ds]
  | _, .prim _ => rfl

theorem noLimbsL_toBvarList (x : FVarId) : ∀ (lvl : Nat) (as : List LBTerm),
    noLimbsL (toBvarList x lvl as) = noLimbsL as
  | _, [] => rfl
  | lvl, a :: as => by
    simp only [toBvarList, noLimbsL, noLimbs_toBvar x lvl a, noLimbsL_toBvarList x lvl as]

theorem noLimbsB_toBvarAlts (x : FVarId) : ∀ (lvl : Nat) (bs : List (List BinderName × LBTerm)),
    noLimbsB (toBvarAlts x lvl bs) = noLimbsB bs
  | _, [] => rfl
  | lvl, (ns, b) :: bs => by
    simp only [toBvarAlts, noLimbsB, noLimbs_toBvar x (lvl + ns.length) b,
      noLimbsB_toBvarAlts x lvl bs]

theorem noLimbsD_toBvarDefs (x : FVarId) : ∀ (lvl : Nat) (ds : List (@FixDef LBTerm)),
    noLimbsD (toBvarDefs x lvl ds) = noLimbsD ds
  | _, [] => rfl
  | lvl, ⟨_, b, _⟩ :: ds => by
    simp only [toBvarDefs, noLimbsD, noLimbs_toBvar x lvl b, noLimbsD_toBvarDefs x lvl ds]
end

theorem noLimbs_abstract (x : FVarId) (t : LBTerm) : noLimbs (abstract x t) = noLimbs t :=
  noLimbs_toBvar x 0 t

/-- **The η-expansion of a fixpoint body keeps `noLimbs`**: its λs are anonymous. -/
theorem noLimbs_etaExpandClosed (k : Nat) (t : LBTerm) :
    noLimbs (etaExpandClosed k t) = noLimbs t := by
  unfold etaExpandClosed
  have happ : ∀ (l : List Nat) (f : LBTerm), noLimbs (l.foldl (fun f i => .app f (.bvar (k - 1 - i))) f)
      = noLimbs f := by
    intro l
    induction l with
    | nil => intro f; rfl
    | cons i l ih =>
      intro f
      rw [List.foldl_cons, ih]
      simp [noLimbs]
  have hlam : ∀ (l : List Nat) (b : LBTerm),
      noLimbs (l.foldl (fun b _ => .lambda .anon b) b) = noLimbs b := by
    intro l
    induction l with
    | nil => intro b; rfl
    | cons i l ih =>
      intro b
      rw [List.foldl_cons, ih]
      simp [noLimbs, isLimbs]
  rw [hlam, happ]

/-- **A fold of λs named by `binderNameOf` keeps `noLimbs`.** -/
theorem noLimbs_lambdas (xs : List Name) (b : LBTerm) :
    noLimbs (xs.foldr (fun x b => .lambda (binderNameOf x) b) b) = noLimbs b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons]
    simp [noLimbs, isLimbs_binderNameOf, ih]

/-- **The machine `Nat.rec` body has no binder `limbs`** (its binders are `motive`, `z`, `s`, `n`,
and the let-bound `p`). -/
theorem noLimbs_natRecMachineBody (beq sub : Kername) (bool : InductiveId) :
    noLimbs (natRecMachineBody beq sub bool) = true := by
  simp [natRecMachineBody, noLimbs, noLimbsD, noLimbsB, isLimbs]

/-- A left fold of applications has `noLimbs` when the head and the arguments have. -/
theorem noLimbs_foldl_app : ∀ (args : List LBTerm) (f : LBTerm), noLimbs f = true →
    (∀ a ∈ args, noLimbs a = true) → noLimbs (args.foldl .app f) = true
  | [], _, hf, _ => hf
  | a :: as, f, hf, ha => by
    rw [List.foldl_cons]
    refine noLimbs_foldl_app as _ ?_ fun b hb => ha b (List.mem_cons_of_mem _ hb)
    simp [noLimbs, hf, ha a List.mem_cons_self]

/-- A right fold of λs whose binders are not `limbs` keeps `noLimbs`. -/
theorem noLimbs_foldr_lambda : ∀ (xs : List BinderName) (b : LBTerm),
    (∀ x ∈ xs, isLimbs x = false) → noLimbs (xs.foldr .lambda b) = noLimbs b
  | [], _, _ => rfl
  | x :: xs, b, hx => by
    rw [List.foldr_cons]
    simp [noLimbs, hx x List.mem_cons_self,
      noLimbs_foldr_lambda xs b fun y hy => hx y (List.mem_cons_of_mem _ hy)]

theorem noLimbsB_map {α : Type} (f : α → List BinderName × LBTerm) :
    ∀ (l : List α), (∀ a ∈ l, noLimbs (f a).2 = true) → noLimbsB (l.map f) = true
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons]
    rcases hfa : f a with ⟨ns, b⟩
    have := h a List.mem_cons_self
    rw [hfa] at this
    simp only [noLimbsB, this, noLimbsB_map f l fun b hb => h b (List.mem_cons_of_mem _ hb),
      Bool.and_self]

theorem noLimbsD_map {α : Type} (f : α → @FixDef LBTerm) :
    ∀ (l : List α), (∀ a ∈ l, noLimbs (f a).body = true) → noLimbsD (l.map f) = true
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons]
    rcases hfa : f a with ⟨n, b, k⟩
    have := h a List.mem_cons_self
    rw [hfa] at this
    simp only [noLimbsD, this, noLimbsD_map f l fun b hb => h b (List.mem_cons_of_mem _ hb),
      Bool.and_self]

theorem noLimbs_foldl_app_eq : ∀ (args : List LBTerm) (f : LBTerm),
    noLimbs (args.foldl .app f) = (noLimbs f && args.all noLimbs)
  | [], f => by simp
  | a :: as, f => by
    rw [List.foldl_cons, noLimbs_foldl_app_eq as]
    simp [noLimbs, Bool.and_assoc]

theorem noLimbs_foldr_lambda_map (xs : List Name) (b : LBTerm) :
    noLimbs ((xs.map binderNameOf).foldr .lambda b) = noLimbs b := by
  rw [List.foldr_map]
  exact noLimbs_lambdas xs b

theorem noLimbs_foldl_appBvar (g : Nat → Nat) : ∀ (l : List Nat) (f : LBTerm),
    noLimbs (l.foldl (fun a y => .app a (.bvar (g y))) f) = noLimbs f
  | [], _ => rfl
  | y :: l, f => by
    rw [List.foldl_cons, noLimbs_foldl_appBvar g l]
    simp [noLimbs]

theorem noLimbs_foldr_lambda_mapf {α : Type} (g : α → Name) (l : List α) (b : LBTerm) :
    noLimbs ((l.map fun a => binderNameOf (g a)).foldr .lambda b) = noLimbs b :=
  noLimbs_foldr_lambda _ b fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact isLimbs_binderNameOf _

/-- **The recursor's fixpoint has no binder `limbs`** (`recFix`, `LeanToLambdaBox/Erasure.lean:996`):
its λs are named by `binderNameOf` (the members' binders, the induction hypotheses' binders, the
kept fields of a direct alternative), its other subterms are applications of bound variables and
□. -/
theorem noLimbs_recFix (N npars : Nat) (direct : Bool) (members : List RecMember) (j : Nat) :
    noLimbs (recFix N npars direct members j) = true := by
  unfold recFix
  simp only [noLimbs]
  refine noLimbsD_map _ members fun mem _ => ?_
  dsimp only
  rw [noLimbs_lambdas]
  split
  · simp [noLimbs_foldl_app_eq, noLimbs]
    rw [noLimbs_foldr_lambda_mapf]
    simp [noLimbs_foldl_app_eq, noLimbs, noLimbs_lambdas]
    exact ⟨fun x _ => by split <;> rfl, fun h _ => by rw [noLimbs_foldl_appBvar]; split <;> rfl⟩
  · simp only [noLimbs]
    refine noLimbsB_map _ _ fun c _ => ?_
    simp [noLimbs_foldl_app_eq, noLimbs_lambdas, noLimbs]
    exact ⟨fun x _ => by split <;> rfl, fun h _ => by rw [noLimbs_foldl_appBvar]; split <;> rfl⟩

end EraseProof.Machine.Iface6
