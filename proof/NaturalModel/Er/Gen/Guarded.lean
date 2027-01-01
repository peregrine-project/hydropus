import NaturalModel.Er.Gen.Rec
import NaturalModel.Er.Gen.Run

/-!
# The recursive calls of a pre-definition

The eraser emits a recursive definition as the fixpoint of its compiled pre-definition `pre`
(`Erasure.preDef?`). The relation `ErG` accepts a call only at smaller arguments, and this does not follow from
the typing of `pre`: it is what Lean's termination checker found.

* `Grd E X C e`: every recursive call in `e` is a full call at smaller arguments (`X.Dc`), or stands
  where the guards contradict each other, or in a term that is erased. The relation follows the term as the
  traversal does. It unfolds a constant whose arguments contain a call, for example a matcher. It does
  not mention λ□.
* `RecOK`: a recursive definition satisfies its unfolding equation, and the calls in its body are `Grd`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 NaturalModel.E4

variable {ζ : Sigs} {L : Type}

/-- The head `θ` does not occur in the term. -/
def NoHead {s : Sig} (θ : Head ζ s) {ℓ : Nat} : {n : Nat} → Expr ζ ℓ n → Prop
  | _, .var _ | _, .sort _ => True
  | _, .const η _ => headPos η ≠ headPos θ
  | _, .ind η _ _ ps is => headPos η ≠ headPos θ ∧ (∀ i, NoHead θ (ps i)) ∧ ∀ i, NoHead θ (is i)
  | _, .ctor η _ _ _ ps fds recFds => headPos η ≠ headPos θ ∧ (∀ i, NoHead θ (ps i)) ∧
      (∀ i, NoHead θ (fds i)) ∧ ∀ i, NoHead θ (recFds i)
  | _, .recr η _ _ _ ps ms mins is maj => headPos η ≠ headPos θ ∧ (∀ i, NoHead θ (ps i)) ∧
      (∀ i, NoHead θ (ms i)) ∧ (∀ i j, NoHead θ (mins i j)) ∧ (∀ i, NoHead θ (is i)) ∧ NoHead θ maj
  | _, .quot η _ a b => headPos η ≠ headPos θ ∧ NoHead θ a ∧ NoHead θ b
  | _, .quotMk η _ a b c => headPos η ≠ headPos θ ∧ NoHead θ a ∧ NoHead θ b ∧ NoHead θ c
  | _, .quotLift η _ _ a b c d e f => headPos η ≠ headPos θ ∧ NoHead θ a ∧ NoHead θ b ∧
      NoHead θ c ∧ NoHead θ d ∧ NoHead θ e ∧ NoHead θ f
  | _, .quotInd η _ a b c d e => headPos η ≠ headPos θ ∧ NoHead θ a ∧ NoHead θ b ∧
      NoHead θ c ∧ NoHead θ d ∧ NoHead θ e
  | _, .app a b | _, .lam a b | _, .forallE a b => NoHead θ a ∧ NoHead θ b
  | _, .letE a b c => NoHead θ a ∧ NoHead θ b ∧ NoHead θ c

/-- **No marked variable occurs in the term**: its instances depend on the other variables only. -/
def Unmarked {m n : Nat} (C : Cx ζ L m n) (e : Expr ζ 0 m) : Prop :=
  ∀ {k : Nat} (σ τ : Subst ζ 0 m k), (∀ v, C.mk v = none → σ v = τ v) → e.subst σ = e.subst τ

/-- The terms that `β` may substitute: the emitted argument is a value. -/
def IsValS {ℓ n : Nat} : Expr ζ ℓ n → Prop
  | .var _ | .lam _ _ => True
  | _ => False

/-- The field `f` of a constructor as a variable of the scope of the branch: the fields stand in the order
`ord`. -/
def scopeField (m : Nat) (ord : List Nat) (f : Nat) : Expr ζ 0 (m + ord.length) :=
  if h : ord.idxOf f < ord.length then .var (Fin.natAdd m ⟨ord.idxOf f, h⟩) else .sort .zero

/-- **Every recursive call in `e` is a full call at smaller arguments.** -/
inductive Grd (E : Env ζ) (X : Sys ζ L) : {m n : Nat} → Cx ζ L m n → Expr ζ 0 m → Prop
  /-- No recursive call. -/
  | leaf {m n : Nat} {C : Cx ζ L m n} {e : Expr ζ 0 m} : Unmarked C e → Grd E X C e
  /-- The term is erased. -/
  | box {m n : Nat} {C : Cx ζ L m n} {e : Expr ζ 0 m} :
      (X.pf C.Γ (e.subst C.s) || X.ty C.Γ (e.subst C.s)) = true → Grd E X C e
  /-- The branch cannot be reached. -/
  | absurd {m n : Nat} {C : Cx ζ L m n} {e : Expr ζ 0 m} : X.Ab C.Γ C.eqs → Grd E X C e
  /-- A call with all arguments, at smaller arguments. -/
  | call {m n : Nat} {C : Cx ζ L m n} (v : Var m) (μ : Mark ζ L n) (as : Fin μ.nargs → Expr ζ 0 m) :
      C.mk v = some μ → X.Dc C.Γ C.eqs μ (List.ofFn fun a => (as a).subst C.s) →
      (∀ a, Grd E X C (as a)) → Grd E X C ((Expr.var v).apps as)
  | app {m n : Nat} {C : Cx ζ L m n} {f a : Expr ζ 0 m} : Grd E X C f → Grd E X C a → Grd E X C (.app f a)
  | lam {m n : Nat} {C : Cx ζ L m n} {t : Expr ζ 0 m} {b : Expr ζ 0 (m + 1)} :
      Grd E X (C.ext (t.subst C.s)) b → Grd E X C (.lam t b)
  | letE {m n : Nat} {C : Cx ζ L m n} {t v : Expr ζ 0 m} {b : Expr ζ 0 (m + 1)} :
      Grd E X C v → Grd E X (C.letv (v.subst C.s)) b → Grd E X C (.letE t v b)
  | ctor {m n : Nat} {C : Cx ζ L m n} {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts)
      (c : Fin (ι.nctors si)) (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 m)
      (fds : Fin (ι.ctors si c).nfields → Expr ζ 0 m) (recFds : Fin (ι.ctors si c).nrecFields → Expr ζ 0 m) :
      (∀ p, Grd E X C (ps p)) → (∀ f, Grd E X C (fds f)) → (∀ f, Grd E X C (recFds f)) →
      Grd E X C (.ctor η si c ls ps fds recFds)
  | quotMk {m n : Nat} {C : Cx ζ L m n} (η : Head ζ .quot) (l : Level 0) (α r a : Expr ζ 0 m) :
      Grd E X C a → Grd E X C (.quotMk η l α r a)
  | quotLift {m n : Nat} {C : Cx ζ L m n} (η : Head ζ .quot) (l₁ l₂ : Level 0)
      (α r β f h a : Expr ζ 0 m) : Grd E X C f → Grd E X C a →
      Grd E X C (.quotLift η l₁ l₂ α r β f h a)
  /-- The unfolding of a constant, for example of a matcher or of `casesOn`. -/
  | delta {m n : Nat} {C : Cx ζ L m n} {nl : Nat} (η : Head ζ (.const .def nl)) (ls : Fin nl → Level 0)
      (as : List (Expr ζ 0 m)) : Grd E X C (((E.get η).defValue{ls}.wkClosed).appList as) →
      Grd E X C ((Expr.const η ls).appList as)
  /-- `β`, if the argument is emitted as a value. -/
  | beta {m n : Nat} {C : Cx ζ L m n} (t a : Expr ζ 0 m) (b : Expr ζ 0 (m + 1)) (as : List (Expr ζ 0 m)) :
      IsValS a → Grd E X C ((b.subst (Subst.id.extend a)).appList as) →
      Grd E X C ((Expr.app (.lam t b) a).appList as)
  /-- `β`, if the variable does not occur: the induction hypotheses of a case split. -/
  | betaDrop {m n : Nat} {C : Cx ζ L m n} (t a : Expr ζ 0 m) (b : Expr ζ 0 (m + 1)) (as : List (Expr ζ 0 m)) :
      (∀ x y : Expr ζ 0 m, b.subst (Subst.id.extend x) = b.subst (Subst.id.extend y)) →
      Grd E X C ((b.subst (Subst.id.extend (.sort .zero))).appList as) →
      Grd E X C ((Expr.app (.lam t b) a).appList as)
  /-- `β` for any other argument: the argument is evaluated first, as in a `let`. -/
  | betaLet {m n : Nat} {C : Cx ζ L m n} (t a : Expr ζ 0 m) (b : Expr ζ 0 (m + 1)) (as : List (Expr ζ 0 m)) :
      Grd E X C a → Grd E X (C.letv (a.subst C.s)) (b.appList (as.map Expr.wk)) →
      Grd E X C ((Expr.app (.lam t b) a).appList as)
  /-- A case split: each branch with the guards of its constructor. -/
  | cas {m n : Nat} {C : Cx ζ L m n} {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Level 0) (l : Level 0) (ps : Fin ι.nparams → Expr ζ 0 m)
      (ms : Fin ι.nsorts → Expr ζ 0 m) (mins : (s' : Fin ι.nsorts) → Fin (ι.nctors s') → Expr ζ 0 m)
      (is : Fin (ι.nindices si) → Expr ζ 0 m) (maj : Expr ζ 0 m) :
      Grd E X C maj →
      (∀ c : Fin (ι.nctors si), Grd E X
        (C.branch E η si c ls (fun p => (ps p).subst C.s) (fun i => (is i).subst C.s) (maj.subst C.s)
          (X.N.ctor η si.val c.val).order)
        ((E.get η).block.iotaRhs η ls l (fun p => (ps p).wkN _) (fun s' => (ms s').wkN _)
          (fun s' c' => (mins s' c').wkN _) si c
          (fun f => scopeField m (X.N.ctor η si.val c.val).order f.val)
          (fun f => scopeField m (X.N.ctor η si.val c.val).order ((ι.ctors si c).nfields + f.val)))) →
      Grd E X C (.recr η si ls l ps ms mins is maj)

/-- **A recursive definition is accepted.** `q` is the kernel form of the pre-definition of the constant `η`,
at the levels `ls`. It is `λ Δ, p[η]`, where `p` has a variable at every call; `η` satisfies the unfolding
equation, and the calls in `p` are at smaller arguments, for some measure. -/
def RecOK (E : Env ζ) (X : Sys ζ (Lab ζ)) {nl : Nat} (η : Head ζ (.const .def nl)) (ls : Fin nl → Level 0)
    (q : Expr ζ 0 0) : Prop :=
  ∃ (D : RecDef E 1 nl) (lab : Lab ζ), D.η 0 = η ∧ D.ls = ls ∧ 0 < D.k 0 ∧
    q = Ctx.lam ((D.p 0).subst (recSubst D.η D.ls (D.k 0))) (D.Δ 0) ∧ NoHead η (D.p 0) ∧
    Grd E X (D.cx lab 0) (D.p 0)

end NaturalModel.E4.Gen
