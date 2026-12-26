import NaturalModel.Norm.Norm2Whnf
import MetaleanExt.Compat.Typing.Inversion
import Metalean.Checker.Slow.Eta
import Metalean.Syntax.Structure.Projection

/-!
# Weak-head reduction with structure η at recursor majors

Lean's kernel reduces a recursor of a structure-like inductive whose major is not a constructor
application by first η-expanding the major into the constructor applied to its projections
(the kernel's `toCtorWhenStructure`), and then by ι. Metalean's fast checker does the same.
Metalean's declarative `WHRed` has no such step, so the recursor
`Unit.rec (fun _ => Type) Prop x` on a variable `x : Unit` is irreducible for it, although it is
`≡` to `Prop`.

`WHRedX` is Metalean's weak-head reduction with one more rule, `WHRedX.eta`: a recursor of a
structure (`IsStructure s c`, at every level, so also `True` and `And`) whose major is not a
constructor application reduces to the same recursor on the η-expansion `rebuildTerm` of the
major. Unlike the kernel, the major is not first reduced: the major of such a recursor is never
reduced (`FrameOK`, `MajRed`), so that the reduct needs nothing of the major but its
projections; nor is the major of a recursor of a sort without constructors.
The rule does not fire when the minor premise is a *selector*, a λ-telescope returning one of
its bound variables (`Sel`): the projections of Metalean are recursors with such minors, and
the rule would otherwise reduce a projection, through ι and β, back to itself. The exception is
made only for blocks that are not propositions at the recursor's levels: there projections of
neutrals stay neutral; a projection of a proof is a proof.

This file defines the relation and its reflexive-transitive closure `WHRedXS`; it proves nothing
about them.
-/

namespace NaturalModel.Norm

open Metalean Relation

variable {ζ : Sigs}

/-! ## Selector minors -/

/-- `Sel n₀ k e`: `e` is a telescope of `k` λ's over a context of length `n₀` whose body is one of
variables the telescope binds. -/
inductive Sel {ℓ : Nat} (n₀ : Nat) : Nat → {n : Nat} → Expr ζ ℓ n → Prop
  | var {n : Nat} (v : Var n) : n₀ ≤ v.val → Sel n₀ 0 (.var v)
  | lam {k n : Nat} (A : Expr ζ ℓ n) (b : Expr ζ ℓ (n + 1)) : Sel n₀ k b →
      Sel n₀ (k + 1) (.lam A b)

/-- A recursor of the sort `s` of the block `η` at the levels `ls` with minors `mins` is not reduced
by η: either the sort is not a structure, or the block is not a proposition at `ls` and the minor
is a selector. -/
def StuckMin (E : Env ζ) {ℓ n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n) :
    Prop :=
  ∀ c, (E.get η).block.IsStructure s c → (E.get η).block.level{ls} ≠ .zero ∧ Sel n (ι.ctors s c).nfields (mins s c)

/-- `e` is a constructor application of the sort `s` of the block `η`. -/
def CtorOf {ℓ n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (e : Expr ζ ℓ n) : Prop :=
  ∃ (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n), e = .ctor η s c ls ps fds recFds

/-- The major of a recursor is reduced (by the recursor frame) when the η-rule does not fire and
the sort has a constructor. -/
def MajRed (E : Env ζ) {ℓ n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n) :
    Prop :=
  StuckMin E η s ls mins ∧ 0 < ι.nctors s

/-- The frames in which `WHRedX` reduces: applications, quotient eliminators, and recursors whose
major is reduced (`MajRed`). -/
def FrameOK (E : Env ζ) {ℓ n : Nat} : Frame ζ ℓ n → Prop
  | .app _ => True
  | .recr η s ls _ _ _ mins _ => MajRed E η s ls mins
  | .quotLift .. => True
  | .quotInd .. => True

/-! ## Weak-head neutrals and normal forms -/

/-- Weak-head neutrals of `WHRedX`: as `IsNe2`, with a recursor head only when the η-rule does not
fire (`StuckMin`). -/
inductive IsNeX (E : Env ζ) {ℓ : Nat} : {n : Nat} → Expr ζ ℓ n → Prop
  | var {n : Nat} (v : Var n) : IsNeX E (.var v)
  | opaque {n k : Nat} (η : Head ζ (.const .opaque k)) (ls : Fin k → Level ℓ) :
      IsNeX E (.const η ls : Expr ζ ℓ n)
  | app {n : Nat} {f : Expr ζ ℓ n} (a : Expr ζ ℓ n) : IsNeX E f → IsNeX E (.app f a)
  | recr {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
      (ms : Fin ι.nsorts → Expr ζ ℓ n) {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
      (is : Fin (ι.nindices s) → Expr ζ ℓ n) {maj : Expr ζ ℓ n} :
      StuckMin E η s ls mins → IsNeX E maj → IsNeX E (.recr η s ls l ps ms mins is maj)
  /-- A recursor of a sort without constructors: its major is never reduced. -/
  | recrE {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
      (ms : Fin ι.nsorts → Expr ζ ℓ n) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n)
      (is : Fin (ι.nindices s) → Expr ζ ℓ n) (maj : Expr ζ ℓ n) :
      ι.nctors s = 0 → IsNeX E (.recr η s ls l ps ms mins is maj)
  | quotLift {n : Nat} (η : Head ζ .quot) (l₁ l₂ : Level ℓ) (α r β f h : Expr ζ ℓ n)
      {a : Expr ζ ℓ n} : IsNeX E a → IsNeX E (.quotLift η l₁ l₂ α r β f h a)
  | quotInd {n : Nat} (η : Head ζ .quot) (l : Level ℓ) (α r β f : Expr ζ ℓ n) {a : Expr ζ ℓ n} :
      IsNeX E a → IsNeX E (.quotInd η l α r β f a)

/-- Weak-head normal forms of `WHRedX`. -/
inductive WhnfX (E : Env ζ) {ℓ : Nat} : {n : Nat} → Expr ζ ℓ n → Prop
  | sort {n : Nat} (l : Level ℓ) : WhnfX E (.sort l : Expr ζ ℓ n)
  | forallE {n : Nat} (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1)) : WhnfX E (.forallE A B)
  | lam {n : Nat} (A : Expr ζ ℓ n) (b : Expr ζ ℓ (n + 1)) : WhnfX E (.lam A b)
  | ind {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
      (is : Fin (ι.nindices s) → Expr ζ ℓ n) : WhnfX E (.ind η s ls ps is)
  | ctor {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
      (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
      (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n) :
      WhnfX E (.ctor η s c ls ps fds recFds)
  | quot {n : Nat} (η : Head ζ .quot) (l : Level ℓ) (α r : Expr ζ ℓ n) :
      WhnfX E (.quot η l α r)
  | quotMk {n : Nat} (η : Head ζ .quot) (l : Level ℓ) (α r a : Expr ζ ℓ n) :
      WhnfX E (.quotMk η l α r a)
  | ne {n : Nat} {e : Expr ζ ℓ n} : IsNeX E e → WhnfX E e

/-! ## The reduction -/

set_option hygiene false in
notation:65 E " ⊢ " e₁ " ⤳ₓ " e₂:lead => WHRedX E e₁ e₂

/-- Metalean's weak-head reduction with structure η at the major of a recursor (`eta`); the
major of a recursor is reduced only when the η-rule does not fire and the sort has a constructor
(`FrameOK`). -/
inductive WHRedX (E : Env ζ) {ℓ : Nat} : {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n → Prop
  | frame {n : Nat} {e₁ e₂ : Expr ζ ℓ n} {K : Frame ζ ℓ n} :
      FrameOK E K → WHRedX E e₁ e₂ → WHRedX E (K.plug e₁) (K.plug e₂)
  | beta {n : Nat} {t a : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)} :
      WHRedX E (.app (.lam t e') a) (e'.inst a)
  | zeta {n : Nat} {t v : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)} :
      WHRedX E (.letE t v e') (e'.inst v)
  | delta {n nlevels : Nat} {η : Head ζ (.const .def nlevels)} {ls : Fin nlevels → Level ℓ} :
      WHRedX E (.const η (n := n) ls) ((E.get η).defValue{ls}.wkClosed)
  | iota {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {ls₁ ls₂ : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
      {ms : Fin ι.nsorts → Expr ζ ℓ n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
      {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {is : Fin (ι.nindices s) → Expr ζ ℓ n}
      {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
      {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} :
      WHRedX E (.recr η s ls₁ l ps₁ ms mins is (.ctor η s c ls₂ ps₂ fds recFds))
        ((E.get η).block.iotaRhs η ls₁ l ps₁ ms mins s c fds recFds)
  | quotIota {n : Nat} {η : Head ζ .quot} {l₁ l₁' l₂ : Level ℓ} {α α' r r' β f h a : Expr ζ ℓ n} :
      WHRedX E (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁' α' r' a)) (f.app a)
  | quotIndIota {n : Nat} {η : Head ζ .quot} {l l' : Level ℓ} {α α' r r' β f a : Expr ζ ℓ n} :
      WHRedX E (.quotInd η l α r β f (.quotMk η l' α' r' a)) (f.app a)
  /-- **Structure η at the major**: the recursor of a structure, on a major that is not a
  constructor application, reduces to the recursor on the η-expansion of the major (the next
  step is ι), unless the block is not a proposition and the minor is a selector (a projection).
  The major is not reduced first: its projections carry what the minor needs. -/
  | eta {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {c : Fin (ι.nctors s)} (h : (E.get η).block.IsStructure s c)
      {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
      {ms : Fin ι.nsorts → Expr ζ ℓ n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
      {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj : Expr ζ ℓ n} :
      ¬ ((E.get η).block.level{ls} ≠ .zero ∧ Sel n (ι.ctors s c).nfields (mins s c)) → ¬ CtorOf η s maj →
      WHRedX E (.recr η s ls l ps ms mins is maj)
        (.recr η s ls l ps ms mins is (h.rebuildTerm η ls ps maj))

/-- The reflexive-transitive closure of `WHRedX`. -/
def WHRedXS (E : Env ζ) {ℓ n : Nat} : Expr ζ ℓ n → Expr ζ ℓ n → Prop :=
  ReflTransGen (WHRedX E)

set_option hygiene false in
notation:65 E " ⊢ " e₁ " ⤳ₓ* " e₂:lead => WHRedXS E e₁ e₂

section
variable {E : Env ζ} {ℓ : Nat}

theorem WHRedXS.frame {n : Nat} {e₁ e₂ : Expr ζ ℓ n} (K : Frame ζ ℓ n) (hK : FrameOK E K)
    (h : E ⊢ e₁ ⤳ₓ* e₂) : E ⊢ K.plug e₁ ⤳ₓ* K.plug e₂ :=
  h.lift K.plug fun _ _ => .frame hK

theorem WHRedXS.app {n : Nat} {f f' a : Expr ζ ℓ n} (h : E ⊢ f ⤳ₓ* f') :
    E ⊢ .app f a ⤳ₓ* .app f' a :=
  WHRedXS.frame (.app a) trivial h

theorem WHRedXS.recr {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {ms : Fin ι.nsorts → Expr ζ ℓ n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj maj' : Expr ζ ℓ n} (hm : MajRed E η s ls mins)
    (h : E ⊢ maj ⤳ₓ* maj') :
    E ⊢ .recr η s ls l ps ms mins is maj ⤳ₓ* .recr η s ls l ps ms mins is maj' :=
  WHRedXS.frame (.recr η s ls l ps ms mins is) hm h

/-! ## Soundness -/

variable {n : Nat} {Γ : Ctx ζ ℓ 0 n}

/-- **The η-step is sound**: a recursor of a structure is `≡` to the same recursor on the
η-expansion of its major (`etaStruct` under the recursor frame). -/
theorem WHRedX.eta_defeq {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} (h : (E.get η).block.IsStructure s c)
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {ms : Fin ι.nsorts → Expr ζ ℓ n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj t : Expr ζ ℓ n} (hE : EnvWF E)
    (hΓ : E[Γ] ⊢ ok) (hty : E[Γ] ⊢ .recr η s ls l ps ms mins is maj : t) :
    E[Γ] ⊢ .recr η s ls l ps ms mins is maj ≡
      .recr η s ls l ps ms mins is (h.rebuildTerm η ls ps maj) : t := by
  have hB := (hE.entryWF η).block
  have ⟨ps₁, _, _, is₁, _, _, hps, _, _, _, hmaj, _, _⟩ := Defeq.recr_inv hty
  have hpsu p := Inductive.paramType_conv hB p hps
  have hind : E[Γ] ⊢ .ind η s ls ps₁ is₁ ≡ .ind η s ls ps h.indices typ :=
    .ofDefEq (Defeq.indDF hps fun i => h.no_indices.elim i)
  have heta := Checker.Slow.structure_eta h hE hΓ hpsu (hind.conv hmaj.right)
  exact (Frame.recr η s ls l ps ms mins is).plug_defeq
    (fun ht₁ => Defeq.retype hE hΓ heta ht₁) hty

/-- **`WHRedX` is sound** for the declarative judgement. -/
theorem WHRedX.defeq (hE : EnvWF E) {e₁ e₂ t : Expr ζ ℓ n} (hred : E ⊢ e₁ ⤳ₓ e₂)
    (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ e₁ : t) : E[Γ] ⊢ e₁ ≡ e₂ : t := by
  induction hred generalizing Γ t with
  | @frame _ _ K _ _ ih => exact K.plug_defeq (ih hΓ) h
  | beta => exact WHRed.beta_defeq hE hΓ h
  | zeta => exact WHRed.zeta_defeq h
  | delta => exact WHRed.delta_defeq hE h
  | iota => exact WHRed.iota_defeq hE hΓ h
  | quotIota => exact WHRed.quotIota_defeq hE hΓ h
  | quotIndIota => exact WHRed.quotIndIota_defeq hE hΓ h
  | eta hs _ _ => exact WHRedX.eta_defeq hs hE hΓ h

theorem WHRedXS.defeq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e₁ e₂ t : Expr ζ ℓ n}
    (hred : E ⊢ e₁ ⤳ₓ* e₂) (hty : E[Γ] ⊢ e₁ : t) : E[Γ] ⊢ e₁ ≡ e₂ : t := by
  induction hred generalizing t with
  | refl => exact hty
  | tail _ hstep ih =>
    have h := ih hty
    exact h.trans (hstep.defeq hE hΓ h.right)

theorem whredXS_sort {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {T w : Expr ζ ℓ n} {u : Level ℓ} (hT : E[Γ] ⊢ T : .sort u) (h : E ⊢ T ⤳ₓ* w) :
    E[Γ] ⊢ T ≡ w : .sort u :=
  WHRedXS.defeq hE hΓ h hT

end

/-! ## Inversion -/

section
variable {E : Env ζ} {ℓ : Nat}

/-- The terms that reduce: applications, recursors, quotient eliminators, `let`s and constants. -/
def RedHead {n : Nat} : Expr ζ ℓ n → Prop
  | .app .. => True
  | .recr .. => True
  | .quotLift .. => True
  | .quotInd .. => True
  | .letE .. => True
  | .const .. => True
  | _ => False

theorem WHRedX.redHead {n : Nat} {e y : Expr ζ ℓ n} (h : E ⊢ e ⤳ₓ y) : RedHead e := by
  cases h with
  | @frame _ _ K _ _ => cases K <;> trivial
  | _ => trivial

theorem WHRedX.app_inv {n : Nat} {f a y : Expr ζ ℓ n} (h : E ⊢ .app f a ⤳ₓ y) :
    (∃ f', E ⊢ f ⤳ₓ f' ∧ y = .app f' a) ∨
      ∃ (t : Expr ζ ℓ n) (b : Expr ζ ℓ (n + 1)), f = .lam t b ∧ y = b.inst a := by
  generalize hx : Expr.app f a = x at h
  cases h with
  | @frame _ _ K _ h' =>
    cases K with
    | app a' =>
      simp only [Frame.plug, Expr.app.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact .inl ⟨_, h', rfl⟩
    | recr => simp only [Frame.plug] at hx; cases hx
    | quotLift => simp only [Frame.plug] at hx; cases hx
    | quotInd => simp only [Frame.plug] at hx; cases hx
  | beta =>
    simp only [Expr.app.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact .inr ⟨_, _, rfl, rfl⟩
  | zeta => cases hx
  | delta => cases hx
  | iota => cases hx
  | quotIota => cases hx
  | quotIndIota => cases hx
  | eta => cases hx

/-- The reducts of a recursor: a step of the major, ι at a constructor major, or η at a neutral
major of a structure. -/
theorem WHRedX.recr_inv {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {ms : Fin ι.nsorts → Expr ζ ℓ n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj y : Expr ζ ℓ n}
    (h : E ⊢ .recr η s ls l ps ms mins is maj ⤳ₓ y) :
    (∃ maj', MajRed E η s ls mins ∧ E ⊢ maj ⤳ₓ maj' ∧ y = .recr η s ls l ps ms mins is maj') ∨
      (∃ (c : Fin (ι.nctors s)) (ls₂ : Fin ι.nlevels → Level ℓ)
        (ps₂ : Fin ι.nparams → Expr ζ ℓ n) (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
        (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n),
        maj = .ctor η s c ls₂ ps₂ fds recFds ∧
          y = (E.get η).block.iotaRhs η ls l ps ms mins s c fds recFds) ∨
      ∃ (c : Fin (ι.nctors s)) (hs : (E.get η).block.IsStructure s c),
        ¬ ((E.get η).block.level{ls} ≠ .zero ∧ Sel n (ι.ctors s c).nfields (mins s c)) ∧ ¬ CtorOf η s maj ∧
          y = .recr η s ls l ps ms mins is (hs.rebuildTerm η ls ps maj) := by
  generalize hx : Expr.recr η s ls l ps ms mins is maj = x at h
  cases h with
  | @frame _ _ K hK h' =>
    cases K with
    | app => simp only [Frame.plug] at hx; cases hx
    | recr =>
      simp only [Frame.plug] at hx
      cases hx
      exact .inl ⟨_, hK, h', rfl⟩
    | quotLift => simp only [Frame.plug] at hx; cases hx
    | quotInd => simp only [Frame.plug] at hx; cases hx
  | iota =>
    cases hx
    exact .inr (.inl ⟨_, _, _, _, _, rfl, rfl⟩)
  | eta hs hsel hne =>
    cases hx
    exact .inr (.inr ⟨_, hs, hsel, hne, rfl⟩)
  | beta => cases hx
  | zeta => cases hx
  | delta => cases hx
  | quotIota => cases hx
  | quotIndIota => cases hx

theorem WHRedX.quotLift_inv {n : Nat} {η : Head ζ .quot} {l₁ l₂ : Level ℓ}
    {α r β f hh a y : Expr ζ ℓ n} (h : E ⊢ .quotLift η l₁ l₂ α r β f hh a ⤳ₓ y) :
    (∃ a', E ⊢ a ⤳ₓ a' ∧ y = .quotLift η l₁ l₂ α r β f hh a') ∨
      ∃ (l' : Level ℓ) (α' r' b : Expr ζ ℓ n), a = .quotMk η l' α' r' b ∧ y = f.app b := by
  generalize hx : Expr.quotLift η l₁ l₂ α r β f hh a = x at h
  cases h with
  | @frame _ _ K _ h' =>
    cases K with
    | app => simp only [Frame.plug] at hx; cases hx
    | recr => simp only [Frame.plug] at hx; cases hx
    | quotLift =>
      simp only [Frame.plug] at hx
      cases hx
      exact .inl ⟨_, h', rfl⟩
    | quotInd => simp only [Frame.plug] at hx; cases hx
  | quotIota =>
    cases hx
    exact .inr ⟨_, _, _, _, rfl, rfl⟩
  | beta => cases hx
  | zeta => cases hx
  | delta => cases hx
  | iota => cases hx
  | quotIndIota => cases hx
  | eta => cases hx

theorem WHRedX.quotInd_inv {n : Nat} {η : Head ζ .quot} {l : Level ℓ}
    {α r β f a y : Expr ζ ℓ n} (h : E ⊢ .quotInd η l α r β f a ⤳ₓ y) :
    (∃ a', E ⊢ a ⤳ₓ a' ∧ y = .quotInd η l α r β f a') ∨
      ∃ (l' : Level ℓ) (α' r' b : Expr ζ ℓ n), a = .quotMk η l' α' r' b ∧ y = f.app b := by
  generalize hx : Expr.quotInd η l α r β f a = x at h
  cases h with
  | @frame _ _ K _ h' =>
    cases K with
    | app => simp only [Frame.plug] at hx; cases hx
    | recr => simp only [Frame.plug] at hx; cases hx
    | quotLift => simp only [Frame.plug] at hx; cases hx
    | quotInd =>
      simp only [Frame.plug] at hx
      cases hx
      exact .inl ⟨_, h', rfl⟩
  | quotIndIota =>
    cases hx
    exact .inr ⟨_, _, _, _, rfl, rfl⟩
  | beta => cases hx
  | zeta => cases hx
  | delta => cases hx
  | iota => cases hx
  | quotIota => cases hx
  | eta => cases hx

theorem WHRedX.opaque_irred {n k : Nat} {η : Head ζ (.const .opaque k)} {ls : Fin k → Level ℓ}
    {y : Expr ζ ℓ n} (h : E ⊢ .const η ls ⤳ₓ y) : False := by
  generalize hx : Expr.const η ls = x at h
  cases h with
  | @frame _ _ K _ _ => cases K <;> simp only [Frame.plug] at hx <;> cases hx
  | delta => cases hx
  | beta => cases hx
  | zeta => cases hx
  | iota => cases hx
  | quotIota => cases hx
  | quotIndIota => cases hx
  | eta => cases hx

/-- **Weak-head neutrals are irreducible.** -/
theorem IsNeX.irred {n : Nat} {e y : Expr ζ ℓ n} (hn : IsNeX E e) : ¬ E ⊢ e ⤳ₓ y := by
  intro h
  induction hn generalizing y with
  | var v => exact h.redHead
  | «opaque» η ls => exact h.opaque_irred
  | app a hf ih =>
    rcases WHRedX.app_inv h with ⟨f', hf', rfl⟩ | ⟨t, b, rfl, rfl⟩
    · exact ih hf'
    · cases hf
  | recr η s ls l ps ms is hst hm ih =>
    rcases WHRedX.recr_inv h with ⟨m', _, hm', rfl⟩ | ⟨c, _, _, _, _, rfl, rfl⟩ |
      ⟨c, hs, hsel, _, rfl⟩
    · exact ih hm'
    · cases hm
    · exact hsel (hst c hs)
  | recrE η s ls l ps ms mins is maj h0 =>
    rcases WHRedX.recr_inv h with ⟨m', hK, _, rfl⟩ | ⟨c, _, _, _, _, rfl, rfl⟩ |
      ⟨c, _, _, _, rfl⟩
    · exact absurd hK.2 (by omega)
    · exact (Fin.cast h0 c).elim0
    · exact (Fin.cast h0 c).elim0
  | quotLift η l₁ l₂ α r β f hh ha ih =>
    rcases WHRedX.quotLift_inv h with ⟨a', ha', rfl⟩ | ⟨l', α', r', b, rfl, rfl⟩
    · exact ih ha'
    · cases ha
  | quotInd η l α r β f ha ih =>
    rcases WHRedX.quotInd_inv h with ⟨a', ha', rfl⟩ | ⟨l', α', r', b, rfl, rfl⟩
    · exact ih ha'
    · cases ha

theorem WHRedX.ctor_irred {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} {y : Expr ζ ℓ n}
    (h : E ⊢ .ctor η s c ls ps fds recFds ⤳ₓ y) : False := h.redHead

theorem WHRedX.lam_irred {n : Nat} {t : Expr ζ ℓ n} {b : Expr ζ ℓ (n + 1)} {y : Expr ζ ℓ n}
    (h : E ⊢ .lam t b ⤳ₓ y) : False := h.redHead

theorem WHRedX.quotMk_irred {n : Nat} {η : Head ζ .quot} {l : Level ℓ} {α r a y : Expr ζ ℓ n}
    (h : E ⊢ .quotMk η l α r a ⤳ₓ y) : False := h.redHead

/-- **Weak-head normal forms are irreducible.** -/
theorem WhnfX.irred {n : Nat} {e y : Expr ζ ℓ n} (hw : WhnfX E e) : ¬ E ⊢ e ⤳ₓ y := by
  intro h
  cases hw with
  | ne hn => exact hn.irred h
  | lam => exact h.lam_irred
  | ctor => exact h.ctor_irred
  | quotMk => exact h.quotMk_irred
  | sort => exact h.redHead
  | forallE => exact h.redHead
  | ind => exact h.redHead
  | quot => exact h.redHead

/-! ## Determinism -/

/-- **`WHRedX` is deterministic.** The η-rule fires only on a neutral major, which neither
reduces nor is a constructor, and the constructor of a structure is unique. -/
theorem WHRedX.det : ∀ {n : Nat} {e x y : Expr ζ ℓ n}, E ⊢ e ⤳ₓ x → E ⊢ e ⤳ₓ y → x = y := by
  intro n e x y h₁ h₂
  induction h₁ generalizing y with
  | @frame _ _ K hK h ih =>
    cases K with
    | app a =>
      rcases WHRedX.app_inv h₂ with ⟨f', hf, rfl⟩ | ⟨t, b, rfl, rfl⟩
      · simp only [Frame.plug, ih hf]
      · exact h.lam_irred.elim
    | recr η s ls l ps ms mins is =>
      rcases WHRedX.recr_inv h₂ with ⟨m', _, hm, rfl⟩ | ⟨c, _, _, _, _, rfl, rfl⟩ |
        ⟨c, hs, hsel, _, rfl⟩
      · simp only [Frame.plug, ih hm]
      · exact h.ctor_irred.elim
      · exact (hsel (hK.1 c hs)).elim
    | quotLift η l₁ l₂ α r β f hh =>
      rcases WHRedX.quotLift_inv h₂ with ⟨a', ha, rfl⟩ | ⟨l', α', r', b, rfl, rfl⟩
      · simp only [Frame.plug, ih ha]
      · exact h.quotMk_irred.elim
    | quotInd η l α r β f =>
      rcases WHRedX.quotInd_inv h₂ with ⟨a', ha, rfl⟩ | ⟨l', α', r', b, rfl, rfl⟩
      · simp only [Frame.plug, ih ha]
      · exact h.quotMk_irred.elim
  | beta =>
    rcases WHRedX.app_inv h₂ with ⟨f', hf, rfl⟩ | ⟨t, b, h, rfl⟩
    · exact hf.lam_irred.elim
    · simp only [Expr.lam.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | zeta =>
    generalize hx : Expr.letE _ _ _ = x at h₂
    cases h₂ with
    | @frame _ _ K _ _ => cases K <;> simp only [Frame.plug] at hx <;> cases hx
    | zeta =>
      simp only [Expr.letE.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      rfl
    | beta => cases hx
    | delta => cases hx
    | iota => cases hx
    | quotIota => cases hx
    | quotIndIota => cases hx
    | eta => cases hx
  | delta =>
    generalize hx : Expr.const _ _ = x at h₂
    cases h₂ with
    | @frame _ _ K _ _ => cases K <;> simp only [Frame.plug] at hx <;> cases hx
    | delta => cases hx; rfl
    | zeta => cases hx
    | beta => cases hx
    | iota => cases hx
    | quotIota => cases hx
    | quotIndIota => cases hx
    | eta => cases hx
  | iota =>
    rcases WHRedX.recr_inv h₂ with ⟨m', _, hm, rfl⟩ | ⟨c, ls₂, ps₂, fds, recFds, hc, rfl⟩ |
      ⟨c, hs, _, hne, rfl⟩
    · exact hm.ctor_irred.elim
    · cases hc
      rfl
    · exact (hne ⟨_, _, _, _, _, rfl⟩).elim
  | quotIota =>
    rcases WHRedX.quotLift_inv h₂ with ⟨a', ha, rfl⟩ | ⟨l', α', r', b, hb, rfl⟩
    · exact ha.quotMk_irred.elim
    · cases hb
      rfl
  | quotIndIota =>
    rcases WHRedX.quotInd_inv h₂ with ⟨a', ha, rfl⟩ | ⟨l', α', r', b, hb, rfl⟩
    · exact ha.quotMk_irred.elim
    · cases hb
      rfl
  | eta hs hsel hne =>
    rcases WHRedX.recr_inv h₂ with ⟨m', hK, _, rfl⟩ | ⟨c, _, _, _, _, rfl, rfl⟩ |
      ⟨c', hs', _, _, rfl⟩
    · exact (hsel (hK.1 _ hs)).elim
    · exact (hne ⟨_, _, _, _, _, rfl⟩).elim
    · obtain rfl := hs.ctor_unique c'
      rfl

/-- A reduction sequence to a weak-head normal form passes through every reduct. -/
theorem WHRedXS.to_whnf {n : Nat} {t s w : Expr ζ ℓ n} (hw : WhnfX E w) (htw : E ⊢ t ⤳ₓ* w)
    (hts : E ⊢ t ⤳ₓ* s) : E ⊢ s ⤳ₓ* w := by
  induction hts using ReflTransGen.head_induction_on generalizing w with
  | refl => exact htw
  | head h _ ih =>
    rcases ReflTransGen.cases_head htw with rfl | ⟨c, hc, hcw⟩
    · exact (hw.irred h).elim
    · rw [← WHRedX.det h hc] at hcw; exact ih hw hcw

/-- **The weak-head normal form of a term is unique.** -/
theorem WhNfX.det {n : Nat} {t w w' : Expr ζ ℓ n} (hw : WhnfX E w) (hw' : WhnfX E w')
    (h : E ⊢ t ⤳ₓ* w) (h' : E ⊢ t ⤳ₓ* w') : w = w' := by
  have h2 := WHRedXS.to_whnf hw h h'
  rcases ReflTransGen.cases_head h2 with h3 | ⟨c, hc, _⟩
  · exact h3.symm
  · exact (hw'.irred hc).elim

end

/-! ## Selectors under renamings, and projections -/

/-- A renaming that maps the variables below `n₀` to variables below `m₀` and the others to
variables at least `m₀`. -/
def RenAdm (n₀ m₀ : Nat) {a b : Nat} (ρ : Ren a b) : Prop :=
  n₀ ≤ a ∧ m₀ ≤ b ∧ ∀ v : Var a, (n₀ ≤ v.val ↔ m₀ ≤ (ρ v).val)

theorem RenAdm.base {n m : Nat} (ρ : Ren n m) : RenAdm n m ρ :=
  ⟨le_rfl, le_rfl, fun v => ⟨fun h => absurd v.isLt (by omega),
    fun h => absurd (ρ v).isLt (by omega)⟩⟩

theorem RenAdm.lift {n₀ m₀ a b : Nat} {ρ : Ren a b} (h : RenAdm n₀ m₀ ρ) :
    RenAdm n₀ m₀ ρ.lift := by
  obtain ⟨ha, hb, hv⟩ := h
  refine ⟨by omega, by omega, fun v => ?_⟩
  cases v using Fin.lastCases with
  | last => simp only [Ren.lift_last, Fin.val_last]; omega
  | cast v => simp only [Ren.lift_castSucc, Fin.val_castSucc]; exact hv v

theorem renS_liftX {m n : Nat} (ρ : Ren m n) :
    ((renS ρ).lift : Subst ζ 0 (m + 1) (n + 1)) = renS ρ.lift := by
  funext v
  cases v using Fin.lastCases with
  | last => simp [renS]
  | cast v => simp [renS, Expr.wk]

theorem Sel.ren {n₀ m₀ k : Nat} : ∀ {a : Nat} {e : Expr ζ 0 a}, Sel n₀ k e →
    ∀ {b : Nat} (ρ : Ren a b), RenAdm n₀ m₀ ρ → Sel m₀ k (Norm.ren ρ e) := by
  intro a e h
  induction h with
  | var v hv => intro b ρ hρ; exact .var _ ((hρ.2.2 v).1 hv)
  | lam A b' _ ih =>
    intro b ρ hρ
    simp only [Norm.ren, Expr.subst]
    rw [renS_liftX]
    exact .lam _ _ (ih ρ.lift hρ.lift)

theorem Sel.of_ren {n₀ m₀ k : Nat} : ∀ {b : Nat} {e' : Expr ζ 0 b}, Sel m₀ k e' →
    ∀ {a : Nat} (ρ : Ren a b) (e : Expr ζ 0 a), RenAdm n₀ m₀ ρ → e' = Norm.ren ρ e →
      Sel n₀ k e := by
  intro b e' h
  induction h with
  | var w hw =>
    intro a ρ e hρ he
    cases e <;> simp only [Norm.ren, Expr.subst, renS, reduceCtorEq] at he
    rename_i v
    simp only [Expr.var.injEq] at he
    subst he
    exact .var v ((hρ.2.2 v).2 hw)
  | lam A b' _ ih =>
    intro a ρ e hρ he
    cases e <;> simp only [Norm.ren, Expr.subst, renS, reduceCtorEq] at he
    rename_i A₀ b₀
    simp only [Expr.lam.injEq] at he
    obtain ⟨-, hb⟩ := he
    rw [renS_liftX] at hb
    exact .lam _ _ (ih ρ.lift b₀ hρ.lift hb)

theorem sel_ren_iff {n m k : Nat} (ρ : Ren n m) (e : Expr ζ 0 n) :
    Sel m k (ren ρ e) ↔ Sel n k e :=
  ⟨fun h => h.of_ren ρ e (RenAdm.base ρ) rfl, fun h => h.ren ρ (RenAdm.base ρ)⟩

theorem StuckMin.ren {E : Env ζ} {n m : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    (ρ : Ren n m) (h : StuckMin E η s ls mins) :
    StuckMin E η s ls (fun s c => ren ρ (mins s c)) :=
  fun c hs => ⟨(h c hs).1, (sel_ren_iff ρ _).2 (h c hs).2⟩

theorem StuckMin.of_ren {E : Env ζ} {n m : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    (ρ : Ren n m) (h : StuckMin E η s ls (fun s c => Norm.ren ρ (mins s c))) :
    StuckMin E η s ls mins :=
  fun c hs => ⟨(h c hs).1, (sel_ren_iff ρ _).1 (h c hs).2⟩

/-- A λ-telescope of length `j` over a selector body is a selector with `j` more λ's. -/
theorem Sel.ctxLam {ℓ n₀ a j : Nat} {Δ : Ctx ζ ℓ a (a + j)} {e : Expr ζ ℓ (a + j)} {k : Nat}
    (h : Sel n₀ k e) : Sel n₀ (k + j) (Ctx.lam e Δ) := by
  induction Δ using Tele.addInduction generalizing k with
  | nil => simpa using h
  | snoc j₀ Δ₀ t₁ ih =>
    have := ih (e := .lam t₁ e) (.lam _ _ h)
    rwa [show k + 1 + j₀ = k + (j₀ + 1) by omega] at this

/-- The minor of a projection is a selector. -/
theorem Sel.projectionCases {ℓ n : Nat} {ι : IndSig} {I : Inductive ζ ι} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} (h : I.IsStructure s c) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (f : Fin (ι.ctors s c).nfields) (ms : Fin ι.nsorts → Expr ζ ℓ n) :
    Sel n (ι.ctors s c).nfields (h.projectionCases η ls ps f ms s c) := by
  rw [h.projectionCases_self]
  have := Sel.ctxLam (n₀ := n) (Δ := (I.ctors s c).ordinaryFieldTele η ls ps) (k := 0)
    (e := Expr.boundVars n (ι.ctors s c).nfields 0 f) (.var _ (by simp))
  rwa [Nat.zero_add] at this

/-- A projection of a structure that is not a proposition is not reduced by the η-rule. -/
theorem StuckMin.projection {E : Env ζ} {ℓ n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (h : (E.get η).block.IsStructure s c)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (f : Fin (ι.ctors s c).nfields) (hl : (E.get η).block.level{ls} ≠ .zero) :
    StuckMin E η s ls (h.projectionCases η ls ps f (h.projectionMotives η ls ps f)) := by
  intro c' hs'
  obtain rfl := h.ctor_unique c'
  exact ⟨hl, Sel.projectionCases h η ls ps f _⟩

/-- The projection of a weak-head neutral of a structure that is not a proposition is a weak-head
neutral. -/
theorem IsNeX.proj {E : Env ζ} {ℓ n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (h : (E.get η).block.IsStructure s c)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (f : Fin (ι.ctors s c).nfields) (hl : (E.get η).block.level{ls} ≠ .zero) {maj : Expr ζ ℓ n}
    (hm : IsNeX E maj) : IsNeX E (h.projTerm η ls ps f maj) := by
  rw [Inductive.IsStructure.projTerm_eq_recr]
  exact .recr _ _ _ _ _ _ _ (StuckMin.projection h ls ps f hl) hm

/-! ## Renamings -/

section
variable {E : Env ζ}

theorem IsNeX.rename {m n : Nat} (ρ : Ren m n) : ∀ {e : Expr ζ 0 m}, IsNeX E e → IsNeX E (ren ρ e)
  | _, .var v => .var (ρ v)
  | _, .opaque η ls => .opaque η ls
  | _, .app a h => .app _ (h.rename ρ)
  | _, .recr η s ls l ps ms is hst h => .recr _ _ _ _ _ _ _ (hst.ren ρ) (h.rename ρ)
  | _, .recrE η s ls l ps ms mins is maj h0 => .recrE _ _ _ _ _ _ _ _ _ h0
  | _, .quotLift η l₁ l₂ α r β f hh h => .quotLift _ _ _ _ _ _ _ _ (h.rename ρ)
  | _, .quotInd η l α r β f h => .quotInd _ _ _ _ _ _ (h.rename ρ)

theorem CtorOf.of_ren {m n : Nat} (ρ : Ren m n) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {e : Expr ζ 0 m} (h : CtorOf η s (ren ρ e)) : CtorOf η s e := by
  obtain ⟨c, ls, ps, fds, recFds, h⟩ := h
  cases e <;> simp only [Norm.ren, Expr.subst, renS, reduceCtorEq] at h
  rename_i ι' η' s' c' ls' ps' fds' recFds'
  injection h with _ h2 h3 h4 h5
  subst h2
  cases h3; cases h4; cases h5
  exact ⟨_, _, _, _, _, rfl⟩

theorem MajRed.ren {n m : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    (ρ : Ren n m) (h : MajRed E η s ls mins) : MajRed E η s ls (fun s c => ren ρ (mins s c)) :=
  ⟨h.1.ren ρ, h.2⟩

/-- **`WHRedX` is stable under renamings.** -/
theorem WHRedX.ren : ∀ {n m : Nat} {e e' : Expr ζ 0 n} (ρ : Ren n m), E ⊢ e ⤳ₓ e' →
    E ⊢ Norm.ren ρ e ⤳ₓ Norm.ren ρ e' := by
  intro n m e e' ρ h
  induction h generalizing m with
  | @frame _ _ K hK _ ih =>
    cases K with
    | app a => exact WHRedX.frame (K := .app (Norm.ren ρ a)) trivial (ih ρ)
    | recr η s ls l ps ms mins is =>
      exact WHRedX.frame (K := .recr η s ls l (fun p => Norm.ren ρ (ps p))
        (fun s => Norm.ren ρ (ms s)) (fun s c => Norm.ren ρ (mins s c))
        (fun i => Norm.ren ρ (is i))) (MajRed.ren ρ hK) (ih ρ)
    | quotLift η l₁ l₂ α r β f hh =>
      exact WHRedX.frame (K := .quotLift η l₁ l₂ (Norm.ren ρ α) (Norm.ren ρ r) (Norm.ren ρ β)
        (Norm.ren ρ f) (Norm.ren ρ hh)) trivial (ih ρ)
    | quotInd η l α r β f =>
      exact WHRedX.frame (K := .quotInd η l (Norm.ren ρ α) (Norm.ren ρ r) (Norm.ren ρ β)
        (Norm.ren ρ f)) trivial (ih ρ)
  | beta =>
    simp only [Norm.ren, Expr.subst, Expr.inst_subst]
    exact .beta
  | zeta =>
    simp only [Norm.ren, Expr.subst, Expr.inst_subst]
    exact .zeta
  | delta =>
    simp only [Norm.ren, Expr.subst, Expr.wkClosed_subst]
    exact .delta
  | iota =>
    simp only [Norm.ren, Expr.subst, Inductive.iotaRhs_subst]
    exact .iota
  | quotIota =>
    simp only [Norm.ren, Expr.subst]
    exact .quotIota
  | quotIndIota =>
    simp only [Norm.ren, Expr.subst]
    exact .quotIndIota
  | eta hs hsel hne =>
    simp only [Norm.ren, Expr.subst, Inductive.IsStructure.rebuildTerm_subst]
    exact .eta hs (fun h' => hsel ⟨h'.1, (sel_ren_iff ρ _).1 h'.2⟩)
      (fun h' => hne (CtorOf.of_ren ρ h'))

theorem WHRedXS.ren {n m : Nat} {e e' : Expr ζ 0 n} (ρ : Ren n m) (h : E ⊢ e ⤳ₓ* e') :
    E ⊢ Norm.ren ρ e ⤳ₓ* Norm.ren ρ e' := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (WHRedX.ren ρ h)

end

/-! ## Spine comparison of neutrals -/

/-- `NeEq2` over the neutrals of `WHRedX`: a recursor head on each side carries `StuckMin`. -/
inductive NeEqX (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) : Expr ζ 0 n → Expr ζ 0 n → Prop
  | var (v : Var n) : NeEqX E Γ (.var v) (.var v)
  | opaque {k : Nat} (η : Head ζ (.const .opaque k)) (ls : Fin k → Level 0) :
      NeEqX E Γ (.const η ls) (.const η ls)
  | app {f f' a a' A : Expr ζ 0 n} : NeEqX E Γ f f' → E[Γ] ⊢ a ≡ a' : A →
      NeEqX E Γ (.app f a) (.app f' a')
  | recr {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps ps' : Fin ι.nparams → Expr ζ 0 n}
      {ms ms' : Fin ι.nsorts → Expr ζ 0 n}
      {mins mins' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
      {is is' : Fin (ι.nindices s) → Expr ζ 0 n} {maj maj' : Expr ζ 0 n} :
      StuckMin E η s ls mins → StuckMin E η s ls mins' →
      (∀ p, ∃ A, E[Γ] ⊢ ps p ≡ ps' p : A) → (∀ s, ∃ A, E[Γ] ⊢ ms s ≡ ms' s : A) →
      (∀ s c, ∃ A, E[Γ] ⊢ mins s c ≡ mins' s c : A) → (∀ i, ∃ A, E[Γ] ⊢ is i ≡ is' i : A) →
      (∃ T, E[Γ] ⊢ maj ≡ maj' : T) → NeEqX E Γ maj maj' →
      NeEqX E Γ (.recr η s ls l ps ms mins is maj) (.recr η s ls l ps' ms' mins' is' maj')
  | recrP {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps ps' : Fin ι.nparams → Expr ζ 0 n}
      {ms ms' : Fin ι.nsorts → Expr ζ 0 n}
      {mins mins' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
      {is is' : Fin (ι.nindices s) → Expr ζ 0 n} {maj maj' P : Expr ζ 0 n} :
      StuckMin E η s ls mins → StuckMin E η s ls mins' →
      (∀ p, ∃ A, E[Γ] ⊢ ps p ≡ ps' p : A) → (∀ s, ∃ A, E[Γ] ⊢ ms s ≡ ms' s : A) →
      (∀ s c, ∃ A, E[Γ] ⊢ mins s c ≡ mins' s c : A) → (∀ i, ∃ A, E[Γ] ⊢ is i ≡ is' i : A) →
      IsNeX E maj → IsNeX E maj' → E[Γ] ⊢ P : .prop → E[Γ] ⊢ maj ≡ maj' : P →
      NeEqX E Γ (.recr η s ls l ps ms mins is maj) (.recr η s ls l ps' ms' mins' is' maj')
  /-- Recursors of a sort without constructors, with `≡` majors. -/
  | recrE {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps ps' : Fin ι.nparams → Expr ζ 0 n}
      {ms ms' : Fin ι.nsorts → Expr ζ 0 n}
      {mins mins' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
      {is is' : Fin (ι.nindices s) → Expr ζ 0 n} {maj maj' : Expr ζ 0 n} :
      ι.nctors s = 0 →
      (∀ p, ∃ A, E[Γ] ⊢ ps p ≡ ps' p : A) → (∀ s, ∃ A, E[Γ] ⊢ ms s ≡ ms' s : A) →
      (∀ s c, ∃ A, E[Γ] ⊢ mins s c ≡ mins' s c : A) → (∀ i, ∃ A, E[Γ] ⊢ is i ≡ is' i : A) →
      (∃ T, E[Γ] ⊢ maj ≡ maj' : T) →
      NeEqX E Γ (.recr η s ls l ps ms mins is maj) (.recr η s ls l ps' ms' mins' is' maj')

section
variable {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n}

theorem NeEq.toNeEqX {e e' : Expr ζ 0 n} (h : NeEq E Γ e e') : NeEqX E Γ e e' := by
  induction h with
  | var v => exact .var v
  | «opaque» η ls => exact .opaque η ls
  | app _ ha ih => exact .app ih ha

theorem NeEqX.isNe {e e' : Expr ζ 0 n} (h : NeEqX E Γ e e') : IsNeX E e ∧ IsNeX E e' := by
  induction h with
  | var v => exact ⟨.var v, .var v⟩
  | «opaque» η ls => exact ⟨.opaque η ls, .opaque η ls⟩
  | app _ _ ih => exact ⟨.app _ ih.1, .app _ ih.2⟩
  | recr h1 h2 _ _ _ _ _ _ ih => exact ⟨.recr _ _ _ _ _ _ _ h1 ih.1, .recr _ _ _ _ _ _ _ h2 ih.2⟩
  | recrP h1 h2 _ _ _ _ m1 m2 _ _ => exact ⟨.recr _ _ _ _ _ _ _ h1 m1, .recr _ _ _ _ _ _ _ h2 m2⟩
  | recrE h0 _ _ _ _ _ => exact ⟨.recrE _ _ _ _ _ _ _ _ _ h0, .recrE _ _ _ _ _ _ _ _ _ h0⟩

private theorem symmExX {α : Type} {x x' : α → Expr ζ 0 n}
    (h : ∀ a, ∃ A, E[Γ] ⊢ x a ≡ x' a : A) : ∀ a, ∃ A, E[Γ] ⊢ x' a ≡ x a : A :=
  fun a => let ⟨A, h⟩ := h a; ⟨A, h.symm⟩

theorem NeEqX.symm {e e' : Expr ζ 0 n} (h : NeEqX E Γ e e') : NeEqX E Γ e' e := by
  induction h with
  | var v => exact .var v
  | «opaque» η ls => exact .opaque η ls
  | app _ ha ih => exact .app ih ha.symm
  | recr h1 h2 hp hm hmin hi hT _ ih =>
    exact .recr h2 h1 (symmExX hp) (symmExX hm) (fun s => symmExX (hmin s)) (symmExX hi)
      (let ⟨T, h⟩ := hT; ⟨T, h.symm⟩) ih
  | recrP h1 h2 hp hm hmin hi m1 m2 hP hmaj =>
    exact .recrP h2 h1 (symmExX hp) (symmExX hm) (fun s => symmExX (hmin s)) (symmExX hi) m2 m1
      hP hmaj.symm
  | recrE h0 hp hm hmin hi hT =>
    exact .recrE h0 (symmExX hp) (symmExX hm) (fun s => symmExX (hmin s)) (symmExX hi)
      (let ⟨T, h⟩ := hT; ⟨T, h.symm⟩)

private theorem transExX (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {α : Type} {x x' x'' : α → Expr ζ 0 n}
    (h : ∀ a, ∃ A, E[Γ] ⊢ x a ≡ x' a : A) (h' : ∀ a, ∃ A, E[Γ] ⊢ x' a ≡ x'' a : A) :
    ∀ a, ∃ A, E[Γ] ⊢ x a ≡ x'' a : A := fun a =>
  let ⟨A, h⟩ := h a
  let ⟨_, h'⟩ := h' a
  ⟨A, h.trans ((Defeq.uniqTy hE hΓ h'.left h.right).conv h')⟩

theorem NeEqX.trans (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e e' e'' : Expr ζ 0 n}
    (h : NeEqX E Γ e e') (h' : NeEqX E Γ e' e'') : NeEqX E Γ e e'' := by
  induction h generalizing e'' with
  | var v => exact h'
  | «opaque» η ls => exact h'
  | app _ ha ih =>
    cases h' with
    | app hf' ha' =>
      exact .app (ih hf') (ha.trans ((Defeq.uniqTy hE hΓ ha'.left ha.right).conv ha'))
  | recr h1 _ hp hm hmin hi hT hmaj ih =>
    obtain ⟨T, hT⟩ := hT
    cases h' with
    | recr _ h2' hp' hm' hmin' hi' hT' hmaj' =>
      obtain ⟨T', hT'⟩ := hT'
      exact .recr h1 h2' (transExX hE hΓ hp hp') (transExX hE hΓ hm hm')
        (fun s => transExX hE hΓ (hmin s) (hmin' s)) (transExX hE hΓ hi hi')
        ⟨T, hT.trans ((Defeq.uniqTy hE hΓ hT'.left hT.right).conv hT')⟩ (ih hmaj')
    | recrP _ h2' hp' hm' hmin' hi' _ m2 hP hmaj' =>
      exact .recrP h1 h2' (transExX hE hΓ hp hp') (transExX hE hΓ hm hm')
        (fun s => transExX hE hΓ (hmin s) (hmin' s)) (transExX hE hΓ hi hi') hmaj.isNe.1 m2 hP
        (((Defeq.uniqTy hE hΓ hT.right hmaj'.left).conv hT).trans hmaj')
    | recrE h0 hp' hm' hmin' hi' hT' =>
      obtain ⟨T', hT'⟩ := hT'
      exact .recrE h0 (transExX hE hΓ hp hp') (transExX hE hΓ hm hm')
        (fun s => transExX hE hΓ (hmin s) (hmin' s)) (transExX hE hΓ hi hi')
        ⟨T, hT.trans ((Defeq.uniqTy hE hΓ hT'.left hT.right).conv hT')⟩
  | recrP h1 _ hp hm hmin hi m1 _ hP hmaj =>
    cases h' with
    | recr _ h2' hp' hm' hmin' hi' hT' hmaj' =>
      obtain ⟨T', hT'⟩ := hT'
      exact .recrP h1 h2' (transExX hE hΓ hp hp') (transExX hE hΓ hm hm')
        (fun s => transExX hE hΓ (hmin s) (hmin' s)) (transExX hE hΓ hi hi') m1 hmaj'.isNe.2 hP
        (hmaj.trans ((Defeq.uniqTy hE hΓ hT'.left hmaj.right).conv hT'))
    | recrP _ h2' hp' hm' hmin' hi' _ m2' hP' hmaj' =>
      exact .recrP h1 h2' (transExX hE hΓ hp hp') (transExX hE hΓ hm hm')
        (fun s => transExX hE hΓ (hmin s) (hmin' s)) (transExX hE hΓ hi hi') m1 m2' hP
        (hmaj.trans ((Defeq.uniqTy hE hΓ hmaj'.left hmaj.right).conv hmaj'))
    | recrE h0 hp' hm' hmin' hi' hT' =>
      obtain ⟨T', hT'⟩ := hT'
      exact .recrE h0 (transExX hE hΓ hp hp') (transExX hE hΓ hm hm')
        (fun s => transExX hE hΓ (hmin s) (hmin' s)) (transExX hE hΓ hi hi')
        ⟨_, hmaj.trans ((Defeq.uniqTy hE hΓ hT'.left hmaj.right).conv hT')⟩
  | recrE h0 hp hm hmin hi hT =>
    obtain ⟨T, hT⟩ := hT
    cases h' with
    | recr _ _ hp' hm' hmin' hi' hT' _ =>
      obtain ⟨T', hT'⟩ := hT'
      exact .recrE h0 (transExX hE hΓ hp hp') (transExX hE hΓ hm hm')
        (fun s => transExX hE hΓ (hmin s) (hmin' s)) (transExX hE hΓ hi hi')
        ⟨T, hT.trans ((Defeq.uniqTy hE hΓ hT'.left hT.right).conv hT')⟩
    | recrP _ _ hp' hm' hmin' hi' _ _ _ hmaj' =>
      exact .recrE h0 (transExX hE hΓ hp hp') (transExX hE hΓ hm hm')
        (fun s => transExX hE hΓ (hmin s) (hmin' s)) (transExX hE hΓ hi hi')
        ⟨T, hT.trans ((Defeq.uniqTy hE hΓ hmaj'.left hT.right).conv hmaj')⟩
    | recrE _ hp' hm' hmin' hi' hT' =>
      obtain ⟨T', hT'⟩ := hT'
      exact .recrE h0 (transExX hE hΓ hp hp') (transExX hE hΓ hm hm')
        (fun s => transExX hE hΓ (hmin s) (hmin' s)) (transExX hE hΓ hi hi')
        ⟨T, hT.trans ((Defeq.uniqTy hE hΓ hT'.left hT.right).conv hT')⟩

private theorem renExX {m : Nat} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m} (hρ : TRen E Δ Γ ρ) {α : Type}
    {x x' : α → Expr ζ 0 n} (h : ∀ a, ∃ A, E[Γ] ⊢ x a ≡ x' a : A) :
    ∀ a, ∃ A, E[Δ] ⊢ ren ρ (x a) ≡ ren ρ (x' a) : A :=
  fun a => let ⟨_, h⟩ := h a; ⟨_, hρ.defeq h⟩

theorem NeEqX.ren {m : Nat} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m} (hρ : TRen E Δ Γ ρ)
    {e e' : Expr ζ 0 n} (h : NeEqX E Γ e e') : NeEqX E Δ (Norm.ren ρ e) (Norm.ren ρ e') := by
  induction h with
  | var v => exact .var (ρ v)
  | «opaque» η ls => exact .opaque η ls
  | app _ ha ih => exact .app ih (hρ.defeq ha)
  | recr h1 h2 hp hm hmin hi hT _ ih =>
    obtain ⟨T, hT⟩ := hT
    exact .recr (h1.ren ρ) (h2.ren ρ) (renExX hρ hp) (renExX hρ hm)
      (fun s => renExX hρ (hmin s)) (renExX hρ hi) ⟨_, hρ.defeq hT⟩ ih
  | recrP h1 h2 hp hm hmin hi m1 m2 hP hmaj =>
    exact .recrP (h1.ren ρ) (h2.ren ρ) (renExX hρ hp) (renExX hρ hm)
      (fun s => renExX hρ (hmin s)) (renExX hρ hi) (m1.rename ρ) (m2.rename ρ) (hρ.defeq hP)
      (hρ.defeq hmaj)
  | recrE h0 hp hm hmin hi hT =>
    obtain ⟨T, hT⟩ := hT
    exact .recrE h0 (renExX hρ hp) (renExX hρ hm) (fun s => renExX hρ (hmin s)) (renExX hρ hi)
      ⟨_, hρ.defeq hT⟩

end

/-- Both terms reduce (`WHRedX`) to weak-head neutrals with comparable spines. -/
def NeRX (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (t t' : Expr ζ 0 n) : Prop :=
  ∃ e e', E ⊢ t ⤳ₓ* e ∧ E ⊢ t' ⤳ₓ* e' ∧ NeEqX E Γ e e'

section
variable {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n}

theorem NeRX.symm {t t' : Expr ζ 0 n} (h : NeRX E Γ t t') : NeRX E Γ t' t := by
  obtain ⟨e, e', h1, h2, h3⟩ := h
  exact ⟨e', e, h2, h1, h3.symm⟩

theorem NeRX.trans (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {t t' t'' : Expr ζ 0 n}
    (h : NeRX E Γ t t') (h' : NeRX E Γ t' t'') : NeRX E Γ t t'' := by
  obtain ⟨e, e', h1, h2, h3⟩ := h
  obtain ⟨f, f', g1, g2, g3⟩ := h'
  have := WhNfX.det (.ne h3.isNe.2) (.ne g3.isNe.1) h2 g1
  subst this
  exact ⟨e, f', h1, g2, h3.trans hE hΓ g3⟩

theorem NeRX.ren {m : Nat} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m} (hρ : TRen E Δ Γ ρ)
    {t t' : Expr ζ 0 n} (h : NeRX E Γ t t') : NeRX E Δ (ren ρ t) (ren ρ t') := by
  obtain ⟨e, e', h1, h2, h3⟩ := h
  exact ⟨_, _, WHRedXS.ren ρ h1, WHRedXS.ren ρ h2, h3.ren hρ⟩

theorem NeRX.head {t s t' : Expr ζ 0 n} (hts : E ⊢ t ⤳ₓ* s) (h : NeRX E Γ s t') :
    NeRX E Γ t t' := by
  obtain ⟨e, e', h1, h2, h3⟩ := h
  exact ⟨e, e', hts.trans h1, h2, h3⟩

/-- A recursor with stuck minors whose major reduces to a weak-head neutral reduces to a
weak-head neutral with a recursor head. -/
theorem NeRX.recr {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps ps' : Fin ι.nparams → Expr ζ 0 n}
    {ms ms' : Fin ι.nsorts → Expr ζ 0 n}
    {mins mins' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {is is' : Fin (ι.nindices s) → Expr ζ 0 n} {maj maj' : Expr ζ 0 n} (hE : EnvWF E)
    (hΓ : E[Γ] ⊢ ok) (h1 : StuckMin E η s ls mins) (h2 : StuckMin E η s ls mins')
    (hp : ∀ p, ∃ A, E[Γ] ⊢ ps p ≡ ps' p : A) (hm : ∀ s, ∃ A, E[Γ] ⊢ ms s ≡ ms' s : A)
    (hmin : ∀ s c, ∃ A, E[Γ] ⊢ mins s c ≡ mins' s c : A)
    (hi : ∀ i, ∃ A, E[Γ] ⊢ is i ≡ is' i : A) {T : Expr ζ 0 n} (hT : E[Γ] ⊢ maj ≡ maj' : T)
    (h : NeRX E Γ maj maj') :
    NeRX E Γ (.recr η s ls l ps ms mins is maj) (.recr η s ls l ps' ms' mins' is' maj') := by
  by_cases h0 : ι.nctors s = 0
  · exact ⟨_, _, .refl, .refl, .recrE h0 hp hm hmin hi ⟨T, hT⟩⟩
  obtain ⟨e, e', r1, r2, r3⟩ := h
  refine ⟨_, _, WHRedXS.recr ⟨h1, by omega⟩ r1, WHRedXS.recr ⟨h2, by omega⟩ r2,
    .recr h1 h2 hp hm hmin hi ?_ r3⟩
  exact ⟨T, ((WHRedXS.defeq hE hΓ r1 hT.left).symm.trans hT).trans
    (WHRedXS.defeq hE hΓ r2 hT.right)⟩

end

end NaturalModel.Norm
