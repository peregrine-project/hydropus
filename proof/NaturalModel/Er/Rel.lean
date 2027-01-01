import NaturalModel.Er.Names

/-!
# The erasure relation

`Er Ep pf ty A Cv Γ s e tb`: the term `tb` of λ□ is an erasure of `e.subst s` in `Γ`. The function
`erS`, the traversal of the shipped eraser and its optimisations are to be instances.

* A kept `let` is a node of `e` whose variable is replaced by `s`, since Metalean has no `let` in
  contexts.
* `pf` is the oracle for proofs, `ty` the oracle for terms of an arity, `A` the heads that may be
  kept, `Cv` the conversion that the rule `conv` uses: `CvE E`, or `CvNone` for the relation that is
  directed by the syntax.

`Er.closed`: an erasure of a term with `m` variables is closed at `m`, when the erasures of the heads
are closed.
-/

set_option autoImplicit false

namespace NaturalModel.E4

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3

variable {ζ : Sigs}

section Rel

variable (Ep : ErParamsZ ζ) (pf ty : ProofOracle ζ) (A : Allow ζ)
  (Cv : ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop)

/-- **The erasure relation.** `Er Γ s e tb`: `tb` is an erasure of `e.subst s` in `Γ`. The scope
`m` of `e` counts the `λ`s and the kept `let`s above the node, `Γ` the `λ`s only, and `s` gives the
value of a `let`-bound variable; `tb` has `m` free variables. The oracles are asked at `e.subst s`.

* `box`: a proof (`pf`) or a term of an arity (`ty`) may be boxed.
* `conv`: an erasure of a convertible term (`Cv`) is an erasure: inlined and dropped `let`, unfolded
  definitions, `casesOn` and matchers as recursors, literals, projections.
* `var`, `lamP`, `ctor`, `letE` have no condition on `pf`: an unboxed proof of these forms halts.
* `app`, `lam`, `const`, `recr` are for nodes that are no proofs.
-/
inductive Er : {m n : Nat} → Ctx ζ 0 0 n → Subst ζ 0 m n → Expr ζ 0 m → LBTerm → Prop
  | box {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n} {e : Expr ζ 0 m} :
      (pf Γ (e.subst s) || ty Γ (e.subst s)) = true → Er Γ s e .box
  | conv {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n} {e e' : Expr ζ 0 m} {tb : LBTerm} :
      Cv Γ (e.subst s) (e'.subst s) → Er Γ s e' tb → Er Γ s e tb
  | var {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n} (v : Var m) :
      Er Γ s (.var v) (.bvar (m - 1 - v.val))
  | app {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n} {f a : Expr ζ 0 m} {tf ta : LBTerm} :
      pf Γ ((Expr.app f a).subst s) = false → Er Γ s f tf → Er Γ s a ta →
      Er Γ s (.app f a) (.app tf ta)
  | lam {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n} {t : Expr ζ 0 m}
      {b : Expr ζ 0 (m + 1)} {tb : LBTerm} :
      pf Γ ((Expr.lam t b).subst s) = false → Er (Γ.snoc (t.subst s)) s.lift b tb →
      Er Γ s (.lam t b) (.lambda .anon tb)
  | lamP {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n} {t : Expr ζ 0 m}
      {b : Expr ζ 0 (m + 1)} {tb : LBTerm} :
      pf Γ ((Expr.lam t b).subst s) = true → closedn (m + 1) tb = true →
      Er Γ s (.lam t b) (.lambda .anon tb)
  | letE {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n} {t v : Expr ζ 0 m}
      {b : Expr ζ 0 (m + 1)} {va tb : LBTerm} :
      Er Γ s v va → Er Γ (s.extend (v.subst s)) b tb → Er Γ s (.letE t v b) (.letIn .anon va tb)
  | const {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n} {kind : ConstKind} {nl : Nat}
      (η : Head ζ (.const kind nl)) (ls : Fin nl → Level 0) :
      pf Γ (.const η ls) = false → A.const η → Er Γ s (.const η ls) (Ep.cst η (zpat ls))
  | ctor {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n} {ι : IndSig}
      (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (c : Fin (ι.nctors si))
      (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 m)
      (fds : Fin (ι.ctors si c).nfields → Expr ζ 0 m)
      (recFds : Fin (ι.ctors si c).nrecFields → Expr ζ 0 m)
      (tf : Fin (ι.ctors si c).nfields → LBTerm) (tr : Fin (ι.ctors si c).nrecFields → LBTerm) :
      A.ctor η → (∀ f, Er Γ s (fds f) (tf f)) → (∀ f, Er Γ s (recFds f) (tr f)) →
      Er Γ s (.ctor η si c ls ps fds recFds)
        (Ep.ctor η si.val c.val (List.ofFn tf ++ List.ofFn tr))
  | recr {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n} {ι : IndSig}
      (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (ls : Fin ι.nlevels → Level 0)
      (l : Level 0) (ps : Fin ι.nparams → Expr ζ 0 m) (ms : Fin ι.nsorts → Expr ζ 0 m)
      (mins : (s' : Fin ι.nsorts) → Fin (ι.nctors s') → Expr ζ 0 m)
      (is : Fin (ι.nindices si) → Expr ζ 0 m) (maj : Expr ζ 0 m)
      (tm : (s' : Fin ι.nsorts) → Fin (ι.nctors s') → LBTerm) (tmaj : LBTerm) :
      pf Γ ((Expr.recr η si ls l ps ms mins is maj).subst s) = false → A.recr η →
      (∀ s' c, Er Γ s (mins s' c) (tm s' c)) → Er Γ s maj tmaj →
      Er Γ s (.recr η si ls l ps ms mins is maj)
        (Ep.recr η si.val (List.flatten (List.ofFn fun s' => List.ofFn fun c => tm s' c)) tmaj)
  | quotMk {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n} (η : Head ζ .quot) (l : Level 0)
      (α r a : Expr ζ 0 m) {ta : LBTerm} :
      A.quot η → Er Γ s a ta → Er Γ s (.quotMk η l α r a) ta
  | quotLift {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n} (η : Head ζ .quot)
      (l₁ l₂ : Level 0) (α r β f h a : Expr ζ 0 m) {tf ta : LBTerm} :
      pf Γ ((Expr.quotLift η l₁ l₂ α r β f h a).subst s) = false → A.quot η →
      Er Γ s f tf → Er Γ s a ta → Er Γ s (.quotLift η l₁ l₂ α r β f h a) (.app tf ta)

end Rel

/-- No conversion: the relation is directed by the syntax of the term. -/
def CvNone : ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop := fun _ _ _ => False

/-- Conversion in the environment. -/
def CvE (E : Env ζ) : ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop :=
  fun Γ a b => ∃ T, E[Γ] ⊢ a ≡ b : T

variable {Ep : ErParamsZ ζ} {pf ty : ProofOracle ζ} {A : Allow ζ}
  {Cv : ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop}

/-- **An erasure has the free variables of the term**, when the erasures of the heads are closed. -/
theorem Er.closed (hc : Ep.Closed) {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n}
    {e : Expr ζ 0 m} {tb : LBTerm} (h : Er Ep pf ty A Cv Γ s e tb) : closedn m tb = true := by
  induction h with
  | box _ => rfl
  | conv _ _ ih => exact ih
  | var v => have := v.isLt; simp only [closedn]; exact decide_eq_true (by omega)
  | app _ _ _ ihf iha => simp only [closedn, ihf, iha, Bool.and_self]
  | lam _ _ ih => exact ih
  | lamP _ hb => exact hb
  | letE _ _ ihv ihb => simp only [closedn, ihv, ihb, Bool.and_self]
  | const η ls _ _ => exact TargetLift.closedn_mono _ 0 _ (hc.cst η _) (Nat.zero_le _)
  | ctor η si c ls ps fds recFds tf tr _ _ _ ihf ihr =>
    refine hc.ctor _ _ _ _ _ fun a ha => ?_
    simp only [List.mem_append, List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [ihf i, ihr i]
  | recr η si ls l ps ms mins is maj tm tmaj _ _ _ _ ihm ihmaj =>
    refine hc.recr _ _ _ _ _ (fun a ha => ?_) ihmaj
    obtain ⟨l, hl, hal⟩ := List.mem_flatten.mp ha
    obtain ⟨s', rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨c', rfl⟩ := List.mem_ofFn.mp hal
    exact ihm s' c'
  | quotMk _ _ _ _ _ _ _ ih => exact ih
  | quotLift _ _ _ _ _ _ _ _ _ _ _ _ _ ihf iha => simp only [closedn, ihf, iha, Bool.and_self]

/-! ### Tests on small terms -/

section Tests

variable {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n}

/-- Holds: a kept `let x := y; x`. -/
example (t : Expr ζ 0 m) (y : Var m) :
    Er Ep pf ty A CvNone Γ s (.letE t (.var y) (.var (Fin.last m)))
      (.letIn .anon (.bvar (m - 1 - y.val)) (.bvar (m + 1 - 1 - (Fin.last m).val))) :=
  .letE (.var y) (.var _)

/-- Holds at both patterns (`q_univ`): `fun a => a` is erased to `λ. 0` where it is data and where
it is a proof. One emitted body serves the pattern `u = 0` and the pattern `u ≠ 0`. -/
example (t : Expr ζ 0 m) (b : Bool) (h : pf Γ ((Expr.lam t (.var (Fin.last m))).subst s) = b) :
    Er Ep pf ty A CvNone Γ s (.lam t (.var (Fin.last m)))
      (.lambda .anon (.bvar (m + 1 - 1 - (Fin.last m).val))) := by
  cases b with
  | false => exact .lam h (.var _)
  | true => exact .lamP h (by simp [closedn])

/-- Does not hold: a variable that is neither a proof nor of an arity is not boxed. -/
example (v : Var m) (h₁ : pf Γ ((Expr.var v).subst s) = false)
    (h₂ : ty Γ ((Expr.var v).subst s) = false) :
    ¬ Er Ep pf ty A CvNone Γ s (.var v) .box := by
  intro h
  cases h with
  | box hb => rw [h₁, h₂] at hb; exact absurd hb (by decide)
  | conv hc _ => exact hc

/-- Does not hold: an application that is a proof at this pattern is not left unboxed. This is the
case in which the generic body of a universe polymorphic definition is no erasure at a pattern with
a zero, and the eraser has to emit a second body. -/
example (f a : Expr ζ 0 m) (tf ta : LBTerm) (h₁ : pf Γ ((Expr.app f a).subst s) = true) :
    ¬ Er Ep pf ty A CvNone Γ s (.app f a) (.app tf ta) := by
  intro h
  cases h with
  | conv hc _ => exact hc
  | app hp _ _ => rw [h₁] at hp; exact absurd hp (by decide)

end Tests

end NaturalModel.E4
