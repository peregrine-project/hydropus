import CaseTrees.Indexed.Unify

/-!
# Case trees over indexed families

`ICT ζ ℓ n` extends the case trees `CaseTrees.CaseTree` to inductive families with one index.
A split of the last variable `x : D ps is` (over `Γ₀`) gives, for each constructor `c`, the
context of the constructor's fields followed by the equation of its result index with the split
variable's index,

  `Δ_c = Γ₀, fields(c), e : tᵢ(c) = is`        (`branchCtx`)

a unifier `U c : Δ_c ⇝ Δ'_c` (Cockx–Devriese–Piessens: a composite of the steps of
`CaseTrees/Indexed/Unify.lean`), and the subtree over the unified context `Δ'_c`. A branch whose
unification reaches a conflict uses the identity unifier and the subtree `absurd t`, where `t`
is the inhabitant of the goal over the absurd telescope (`Conflict.absurd`); it has no clauses.

Scope (premises of `ITyped.split`): blocks with one sort; each sort with exactly one index; the
result type `T` of the split does not depend on the split variable (it may depend on the index
variables, which unification instantiates). The node records the index type `A : Sort u` (over
`Γ₀`), the motive `M` that the elaboration passes to the recursor, the result type `T` and its
level `lT` (which the unifiers' eliminators take).

The typing rule takes as premises the facts about the motive that the elaboration needs: its type,
its β-reduct at the split variable (`Π (e : is = is), T`), and its β-reduct at each constructor
(`Π (e : tᵢ(c) = is), T`), as `Typed.split` does for the non-indexed motive. The canonical
motive is `imotive` (`fun j y => Π (e : j = is), T`).
-/

namespace CaseTrees.Indexed

open Metalean

variable {ζ : Sigs} {ℓ : Nat}

/-- The index of a sort with exactly one index. -/
def idx0 {ι : IndSig} (hidx : ∀ s', ι.nindices s' = 1) (s' : Fin ι.nsorts) :
    Fin (ι.nindices s') :=
  ⟨0, by rw [hidx s']; omega⟩

/-- Number of variables of the field telescope of a constructor. -/
abbrev nfr (ι : IndSig) (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) : Nat :=
  (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields

/-- Case trees over an inductive family with one index. -/
inductive ICT (ζ : Sigs) (ℓ : Nat) : Nat → Type where
  | leaf {n : Nat} (rhs : Expr ζ ℓ n) : ICT ζ ℓ n
  /-- a branch whose unification problem reached a conflict: the inhabitant of the goal -/
  | absurd {n : Nat} (t : Expr ζ ℓ n) : ICT ζ ℓ n
  | split {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (hidx : ∀ s', ι.nindices s' = 1)
      (ls : Fin ι.nlevels → Level ℓ) (l u lT : Level ℓ)
      (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n)
      (A : Expr ζ ℓ n) (M : Expr ζ ℓ n) (T : Expr ζ ℓ n)
      (m : (s' : Fin ι.nsorts) → Fin (ι.nctors s') → Nat)
      (Δ' : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) → Ctx ζ ℓ 0 (m s' c))
      (U : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
        Unifier ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields + 1) (m s' c))
      (br : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) → ICT ζ ℓ (m s' c)) :
      ICT ζ ℓ (n + 1)

def ICT.isAbsurd {n : Nat} : ICT ζ ℓ n → Bool
  | .absurd _ => true
  | _ => false

/-- The index of the split variable. -/
def ICT.splitIdx {n : Nat} {ι : IndSig} {s : Fin ι.nsorts} (hidx : ∀ s', ι.nindices s' = 1)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) : Expr ζ ℓ n :=
  is (idx0 hidx s)

/-- The result index of constructor `c`, over `Γ₀` and the fields. -/
def ctorIdx (E : Env ζ) {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s' : Fin ι.nsorts)
    (hidx : ∀ s', ι.nindices s' = 1) (c : Fin (ι.nctors s')) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) :
    Expr ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields) :=
  ((E.get η).block.ctors s' c).targetIndex ls ((ι.ctors s' c).fieldParams ps)
    (ι.ctors s' c).fieldOrdinary (idx0 hidx s')

/-- The equation of a branch, over `Γ₀` and the fields: `tᵢ(c) = is`. -/
def branchEq (E : Env ζ) (Q : EqPkg E ℓ) {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι))
    (s' : Fin ι.nsorts) (hidx : ∀ s', ι.nindices s' = 1) (c : Fin (ι.nctors s'))
    (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (i A : Expr ζ ℓ n) :
    Expr ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields) :=
  Q.eq u ((A.wkN _).wkN _) (ctorIdx E η s' hidx c ls ps) ((i.wkN _).wkN _)

/-- The context of a branch: `Γ₀, fields(c), e : tᵢ(c) = is`. -/
def branchCtx (E : Env ζ) (Q : EqPkg E ℓ) {n : Nat} (Γ₀ : Ctx ζ ℓ 0 n) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (s' : Fin ι.nsorts) (hidx : ∀ s', ι.nindices s' = 1)
    (c : Fin (ι.nctors s')) (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (i A : Expr ζ ℓ n) :
    Ctx ζ ℓ 0 (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields + 1) :=
  (Γ₀ ++ ((E.get η).block.ctors s' c).fieldTele η ls ps).snoc
    (branchEq E Q η s' hidx c ls u ps i A)

/-- The result type of a branch, over its context. -/
def branchType {n : Nat} (nf nr : Nat) (T : Expr ζ ℓ n) : Expr ζ ℓ (n + nf + nr + 1) :=
  ((T.wkN nf).wkN nr).wk

/-- The canonical motive `fun j y => Π (e : j = is), T` (over `Γ₀`). -/
def imotive (E : Env ζ) (Q : EqPkg E ℓ) {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (hidx : ∀ s', ι.nindices s' = 1) (ls : Fin ι.nlevels → Level ℓ)
    (u : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) (i A T : Expr ζ ℓ n) : Expr ζ ℓ n :=
  Ctx.lam
    (.forallE
      (Q.eq u ((A.wkN (ι.nindices s)).wk) (.var ⟨n, by have := hidx s; omega⟩)
        ((i.wkN (ι.nindices s)).wk))
      ((T.wkN (ι.nindices s)).wk.wk))
    ((E.get η).block.motiveTele η ls ps s)

/-- Typing of indexed case trees. -/
inductive ITyped (E : Env ζ) (Q : EqPkg E ℓ) :
    {n : Nat} → Ctx ζ ℓ 0 n → ICT ζ ℓ n → Expr ζ ℓ n → Prop
  | leaf {n : Nat} {Γ : Ctx ζ ℓ 0 n} {rhs T : Expr ζ ℓ n} :
      E[Γ] ⊢ rhs : T → ITyped E Q Γ (.leaf rhs) T
  | absurd {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t T : Expr ζ ℓ n} :
      E[Γ] ⊢ t : T → ITyped E Q Γ (.absurd t) T
  | conv {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ct : ICT ζ ℓ n} {T T' : Expr ζ ℓ n} {v : Level ℓ} :
      ITyped E Q Γ ct T → E[Γ] ⊢ T ≡ T' : .sort v → ITyped E Q Γ ct T'
  | split {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {s : Fin ι.nsorts} {hidx : ∀ s', ι.nindices s' = 1}
      {ls : Fin ι.nlevels → Level ℓ} {l u lT : Level ℓ}
      {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n}
      {A M T : Expr ζ ℓ n}
      {m : (s' : Fin ι.nsorts) → Fin (ι.nctors s') → Nat}
      {Δ' : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) → Ctx ζ ℓ 0 (m s' c)}
      {U : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
        Unifier ζ ℓ (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields + 1) (m s' c)}
      {br : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) → ICT ζ ℓ (m s' c)} :
      (∀ s', s' = s) →
      (E.get η).block.RecAllowed l →
      (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
      (∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i) →
      E[Γ] ⊢ A : .sort u →
      E[Γ] ⊢ ICT.splitIdx hidx is : A →
      E[Γ] ⊢ A ≡ (E.get η).block.indexType ls s ps is (idx0 hidx s) : .sort u →
      E[Γ] ⊢ T : .sort lT →
      -- the motive
      E[Γ] ⊢ M : (E.get η).block.motiveType η ls ps l s →
      E[Γ.snoc (.ind η s ls ps is)] ⊢
        Inductive.motiveResult M.wk (fun i => (is i).wk) (.var (Fin.last n)) ≡
          .forallE (Q.eq u A.wk (ICT.splitIdx hidx is).wk (ICT.splitIdx hidx is).wk) T.wk.wk :
          .sort l →
      (∀ s' c, E[Γ ++ (E.get η).block.caseTele η ls ps (fun _ => M) s' c] ⊢
        (E.get η).block.caseType η ls ps (fun _ => M) s' c ≡
          (Expr.forallE (branchEq E Q η s' hidx c ls u ps (ICT.splitIdx hidx is) A)
            (branchType _ _ T)).wkN (ι.ctors s' c).nrecFields : .sort l) →
      (∀ s' c, E[Γ ++ ((E.get η).block.ctors s' c).fieldTele η ls ps] ⊢
        ctorIdx E η s' hidx c ls ps : (A.wkN _).wkN _) →
      -- the unifiers and the branches
      (∀ s' c, (U s' c).OK E
        (branchCtx E Q Γ η s' hidx c ls u ps (ICT.splitIdx hidx is) A) (Δ' s' c)) →
      (∀ s' c, (br s' c).isAbsurd = false →
        E[Δ' s' c] ⊢ (ctorIdx E η s' hidx c ls ps).wk.subst (U s' c).g ≡
          ((((ICT.splitIdx hidx is).wkN _).wkN _).wk).subst (U s' c).g :
          ((((A.wkN _).wkN _).wk).subst (U s' c).g)) →
      (∀ s' c, ITyped E Q (Δ' s' c) (br s' c)
        ((branchType (ι.ctors s' c).nfields (ι.ctors s' c).nrecFields T).subst (U s' c).g)) →
      ITyped E Q (Γ.snoc (.ind η s ls ps is))
        (.split η s hidx ls l u lT ps is A M T m Δ' U br) T.wk

/-- The pattern substitution of a branch into its context `Δ_c` (the split variable becomes the
constructor applied to the fields; the equation variable is not used). -/
def ictorSubst {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) :
    Subst ζ ℓ (n + 1) (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + 1) :=
  fun v => (ctorSubst η s c ls ps v).wk

/-- The clauses of an indexed case tree, one per leaf; absurd branches have none. The patterns of
a branch are `ictorSubst` followed by the unifier `g` (which instantiates the variables of `Γ₀`
solved by unification: the inaccessible, forced patterns) and the patterns of the subtree. -/
def iclauses (E : Env ζ) : {n : Nat} → Ctx ζ ℓ 0 n → ICT ζ ℓ n → List (Clause ζ ℓ n)
  | _, Γ, .leaf rhs => [⟨_, Γ, Subst.id, rhs⟩]
  | _, _, .absurd _ => []
  | _, _, .split (ι := ι) η s _ ls _ _ _ ps _ _ _ _ _ Δ' U br =>
    (List.finRange (ι.nctors s)).flatMap fun c =>
      (iclauses E (Δ' s c) (br s c)).map fun q =>
        ⟨q.m, q.Δ, fun v => ((ictorSubst η s c ls ps v).subst (U s c).g).subst q.σ, q.rhs⟩

end CaseTrees.Indexed
