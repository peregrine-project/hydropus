import Metalean.Typing.Defs

/-!
# Case trees over a Metalean signature

A case tree over `n` variables is a right-hand side (`leaf`) or a split (`split`) of the last
variable of the context, of type `.ind η s ls ps is`, into the constructors of the inductive block
`η`. The branch for constructor `c` of sort `s'` lives in the context extended by the fields of `c`,
ordinary fields first and recursive fields last (Metalean's order, `Ctor.fieldTele`), and the split
variable is replaced in the result type by the constructor applied to the fields (`ctorSubst`).
A split on a type without constructors has no branches (`absurd`).

A split of a variable that is not the last one (`splitAt`), in a context `Γ.snoc A ++ Θ`,
generalises the motive over the `r` later variables `Θ` (the motive's result type is
`Ctx.pi T Θ`, as Lean's `casesOn` with the later variables reverted); the branch of constructor `c`
lives in `Γ ++ fields ++ Θ[c fields/x]` and the pattern substitution is the branch's
`ctorSubst` lifted over `Θ`.

The case trees cover blocks with one sort and without indices; the typing rules `Typed.split`
and `Typed.splitAt` ask for the first (`∀ s', s' = s`) and the index premises of the motive. The split node records the
result type `T` (over the context including the split variable), from which the elaboration computes
the motive (`motiveFor`).

The clauses (`clauses`) are one per leaf: the context `Δ` of the pattern variables, the pattern
substitution `σ : Subst n m` (the patterns of the `n` variables, as Metalean terms over `Δ`) and the
right-hand side.
-/

namespace CaseTrees

open Metalean

variable {ζ : Sigs} {ℓ : Nat}

/-- Case trees over `n` variables. A split binds the fields of each constructor of the block
(branches are given for every sort of the block, as the recursor takes minor premises for all of
them; `Typed` restricts to blocks with one sort). -/
inductive CaseTree (ζ : Sigs) (ℓ : Nat) : Nat → Type where
  | leaf {n : Nat} (rhs : Expr ζ ℓ n) : CaseTree ζ ℓ n
  | split {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
      (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n)
      (T : Expr ζ ℓ (n + 1))
      (br : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
        CaseTree ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields)) :
      CaseTree ζ ℓ (n + 1)
  /-- A split of the variable at position `n` of a context `Γ.snoc A ++ Θ` with `r` variables
  `Θ` after it. The result type `T` lives over the whole context; the motive generalises over `Θ`
  (`Ctx.pi T Θ`, Lean's `casesOn` with the later variables reverted). The branch of constructor
  `c` lives in `Γ ++ fields ++ Θ[c fields/x]`. -/
  | splitAt {n r : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
      (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n)
      (Θ : Ctx ζ ℓ (n + 1) (n + 1 + r)) (T : Expr ζ ℓ (n + 1 + r))
      (br : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
        CaseTree ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields + r)) :
      CaseTree ζ ℓ (n + 1 + r)

/-- The weakening of the variables of `Γ` past the fields of a constructor. -/
def wkSubst (n a b : Nat) : Subst ζ ℓ n (n + a + b) :=
  fun v => ((Expr.var v).wkN a).wkN b

/-- Constructor `c` applied to the parameters and to the field variables. -/
def ctorTerm {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) :
    Expr ζ ℓ (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) :=
  .ctor η s c ls ((ι.ctors s c).fieldParams ps) (ι.ctors s c).fieldOrdinary
    (ι.ctors s c).fieldRecursive

/-- The pattern substitution of a branch: the split variable (the last one) becomes the
constructor applied to the fields, the other variables are weakened. -/
def ctorSubst {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) :
    Subst ζ ℓ (n + 1) (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) :=
  Subst.extend (wkSubst n _ _) (ctorTerm η s c ls ps)

/-- The body of the motive: the result type over the index variables and the major premise
(the indices are bound and ignored, which is type-correct for blocks without indices). -/
def motiveBody {n : Nat} (k : Nat) (T : Expr ζ ℓ (n + 1)) : Expr ζ ℓ (n + k + 1) :=
  T.subst (Subst.lift fun v => .var (v.castAdd k))

/-- The motive computed from the result type `T`: `fun is x => T[x]`. -/
def motiveFor (E : Env ζ) {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) (T : Expr ζ ℓ (n + 1)) :
    Expr ζ ℓ n :=
  Ctx.lam (motiveBody (ι.nindices s) T) ((E.get η).block.motiveTele η ls ps s)

/-- A split on a type without constructors (an absurd pattern). -/
def CaseTree.absurd {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    (T : Expr ζ ℓ (n + 1)) (h : ∀ s', ι.nctors s' = 0) : CaseTree ζ ℓ (n + 1) :=
  .split η s ls l ps is T fun s' c => (Nat.not_lt_zero _ (lt_of_lt_of_eq c.isLt (h s'))).elim

/-- Typing of case trees: `Typed E Γ ct T`, the tree `ct` over the context `Γ` has result type
`T`. -/
inductive Typed (E : Env ζ) : {n : Nat} → Ctx ζ ℓ 0 n → CaseTree ζ ℓ n → Expr ζ ℓ n → Prop
  | leaf {n : Nat} {Γ : Ctx ζ ℓ 0 n} {rhs T : Expr ζ ℓ n} :
      E[Γ] ⊢ rhs : T → Typed E Γ (.leaf rhs) T
  | conv {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ct : CaseTree ζ ℓ n} {T T' : Expr ζ ℓ n} {u : Level ℓ} :
      Typed E Γ ct T → E[Γ] ⊢ T ≡ T' : .sort u → Typed E Γ ct T'
  | split {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
      {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n}
      {T : Expr ζ ℓ (n + 1)}
      {br : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
        CaseTree ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields)} :
      (∀ s', s' = s) →
      ι.nindices s = 0 →
      (E.get η).block.RecAllowed l →
      (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
      (∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i) →
      E[Γ] ⊢ motiveFor E η s ls ps T : (E.get η).block.motiveType η ls ps l s →
      E[Γ.snoc (.ind η s ls ps is)] ⊢
        Inductive.motiveResult (motiveFor E η s ls ps T).wk (fun i => (is i).wk)
          (.var (Fin.last n)) ≡ T : .sort l →
      (∀ s' c, Typed E (Γ ++ ((E.get η).block.ctors s' c).fieldTele η ls ps) (br s' c)
        (T.subst (ctorSubst η s' c ls ps))) →
      Typed E (Γ.snoc (.ind η s ls ps is)) (.split η s ls l ps is T br) T
  | splitAt {n r : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {l u : Level ℓ}
      {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n}
      {Θ : Ctx ζ ℓ (n + 1) (n + 1 + r)} {T : Expr ζ ℓ (n + 1 + r)}
      {br : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
        CaseTree ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields + r)} :
      (∀ s', s' = s) →
      ι.nindices s = 0 →
      (E.get η).block.RecAllowed l →
      (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
      TeleWF E (fun _ => True) (Γ.snoc (.ind η s ls ps is)) Θ →
      E[Γ.snoc (.ind η s ls ps is) ++ Θ] ⊢ T : .sort u →
      E[Γ.snoc (.ind η s ls ps is)] ⊢ Ctx.pi T Θ : .sort l →
      (∀ s' c, Typed E (Γ ++ ((E.get η).block.ctors s' c).fieldTele η ls ps ++
          Θ.substN (ctorSubst η s' c ls ps) r) (br s' c)
        (T.subst ((ctorSubst η s' c ls ps).liftN r))) →
      Typed E (Γ.snoc (.ind η s ls ps is) ++ Θ) (.splitAt η s ls l ps is Θ T br) T

/-- A clause: the context of the pattern variables, the patterns of the variables of the tree's
context (a substitution), and the right-hand side. -/
structure Clause (ζ : Sigs) (ℓ n : Nat) where
  m : Nat
  Δ : Ctx ζ ℓ 0 m
  σ : Subst ζ ℓ n m
  rhs : Expr ζ ℓ m

/-- The first `n` entries of a context of length `n + r`. -/
def ctxPrefix {n : Nat} : (r : Nat) → Ctx ζ ℓ 0 (n + r) → Ctx ζ ℓ 0 n
  | 0, Γ => Γ
  | r + 1, .snoc Γ _ => ctxPrefix r Γ

/-- The context before the split variable of a `splitAt` node. -/
def splitCtx {n : Nat} (r : Nat) (Γ : Ctx ζ ℓ 0 (n + 1 + r)) : Ctx ζ ℓ 0 n :=
  match ctxPrefix r Γ with
  | .snoc Γ₀ _ => Γ₀

theorem ctxPrefix_append {n r : Nat} (Γ : Ctx ζ ℓ 0 n) (Θ : Ctx ζ ℓ n (n + r)) :
    ctxPrefix r (Γ ++ Θ) = Γ := by
  induction Θ using Tele.addInduction with
  | nil => rfl
  | snoc k Θ t ih => exact ih

@[simp] theorem splitCtx_append {n r : Nat} (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n)
    (Θ : Ctx ζ ℓ (n + 1) (n + 1 + r)) : splitCtx r (Γ.snoc A ++ Θ) = Γ := by
  unfold splitCtx
  rw [ctxPrefix_append]
  rfl

/-- The clauses of a case tree over the context `Γ`, one per leaf, in the order of the
constructors. -/
def clauses (E : Env ζ) {n : Nat} (Γ : Ctx ζ ℓ 0 n) (ct : CaseTree ζ ℓ n) :
    List (Clause ζ ℓ n) :=
  match n, ct, Γ with
  | _, .leaf rhs, Γ => [⟨_, Γ, Subst.id, rhs⟩]
  | _, .split (ι := ι) η s ls _ ps _ _ br, .snoc Γ₀ _ =>
    (List.finRange (ι.nctors s)).flatMap fun c =>
      (clauses E (Γ₀ ++ ((E.get η).block.ctors s c).fieldTele η ls ps) (br s c)).map fun q =>
        ⟨q.m, q.Δ, fun v => (ctorSubst η s c ls ps v).subst q.σ, q.rhs⟩
  | _, .splitAt (ι := ι) (r := r) η s ls _ ps _ Θ _ br, Γ =>
    (List.finRange (ι.nctors s)).flatMap fun c =>
      (clauses E (splitCtx r Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps ++
          Θ.substN (ctorSubst η s c ls ps) r) (br s c)).map fun q =>
        ⟨q.m, q.Δ, fun v => ((ctorSubst η s c ls ps).liftN r v).subst q.σ, q.rhs⟩

end CaseTrees
