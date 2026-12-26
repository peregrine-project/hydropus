import MetaleanExt.Compat.OldSet.SetSemantics.Soundness
import Metalean.SetTheory.ZFC.Aczel.Universe

open Metalean.OldSet

/-!
# Metalean's soundness scheme over a model presented in ZF

Metalean's set-model soundness (`Metalean.soundness`) interprets an expression by a set
(`Expr.denote`): sorts by `S_ ℓ`, `∀` by Aczel's `pi`, `λ` and application by Aczel's `lam` and
`app`, the environment's constants, inductive types, constructors, recursors and quotient
operations by an atom map `ε`; it proves that typing derivations send `≡` to equality and terms
into the denotations of their types, with the environment's rules as hypotheses (`SemDecls`,
`SemDeclRules`).

Of these, only the clauses for `Sort` and `∀` and the membership of a term in a type use the set
model; `λ`, application, `let`, variables and atoms are model-independent. `ZModel` abstracts the
model-specific part: a type denotes a set `T` whose elements are the members of a carrier
`car T`; `sort ℓ` and `pi A F` are the denotations of `Sort ℓ` and `∀`; functions are Aczel's
functions on carriers (`car_pi`). The laws used by the core rules are `sort_mem`, `pi_congr`,
`car_pi`, `pi_mem` and `prop_irrel`.

`zden Z` is the raw interpretation, total as Metalean's, with the same clauses up to these
operations; `zden_rename`, `zden_subst`, `zden_inst`, `zden_wk` are Metalean's proofs.
`zsoundness` is Metalean's induction with every core rule its own lemma (`zs_var`, `zs_app`, …);
the rules of the environment are the fields of `ZRules`, which are Metalean's `SemDecls`/`SemDeclRules`
restated for `zden`. For the set model (`setZ`: `car = id`, `sort = S_`, `pi = Aczel.pi`) the
raw interpretation is Metalean's (`zden_setZ`) and `ZRules setZ` follows from Metalean's
hypotheses (`zrules_setZ`).
-/

namespace NaturalModel.ZSem

open Metalean ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- A model of Lean's type theory presented in ZF (see the module docstring). -/
structure ZModel where
  /-- The carrier of the denotation of a type. -/
  car : ZFSet.{u} → ZFSet.{u}
  /-- The denotation of `Sort ℓ`. -/
  sort : Nat → ZFSet.{u}
  /-- The denotation of `∀`. -/
  pi : ZFSet.{u} → (ZFSet.{u} → ZFSet.{u}) → ZFSet.{u}
  sort_mem : ∀ l, sort l ∈ car (sort (l + 1))
  pi_congr : ∀ A F G, (∀ x ∈ car A, F x = G x) → pi A F = pi A G
  car_pi : ∀ l₁ l₂ A F, A ∈ car (sort l₁) → (∀ x ∈ car A, F x ∈ car (sort l₂)) →
    car (pi A F) = Aczel.pi (car A) fun x => car (F x)
  pi_mem : ∀ l₁ l₂ A F, A ∈ car (sort l₁) → (∀ x ∈ car A, F x ∈ car (sort l₂)) →
    pi A F ∈ car (sort (Nat.imax l₁ l₂))
  prop_irrel : ∀ p, p ∈ car (sort 0) → ∀ a ∈ car p, ∀ b ∈ car p, a = b

variable (Z : ZModel.{u}) {ζ ζ₁ ζ₂ : Sigs} {ℓ : Nat}

/-- The raw interpretation of expressions in `Z`. -/
noncomputable def zden {n : Nat} (ε : Atom ζ ℓ → ZFSet.{u}) (ν : Param ℓ → Nat)
    (γ : Fin n → ZFSet.{u}) : Expr ζ ℓ n → ZFSet.{u}
  | .var v => γ v
  | .sort l => Z.sort (l.eval ν)
  | .const η ls => ε <| .const η ls
  | .ind η s ls ps is => ε <| .ind η s ls (zden ε ν γ <| ps ·) (zden ε ν γ <| is ·)
  | .ctor η s c ls ps fds recFds =>
    ε <| .ctor η s c ls (zden ε ν γ <| ps ·) (zden ε ν γ <| fds ·) (zden ε ν γ <| recFds ·)
  | .recr η s ls l ps ms mins is maj =>
    ε <| .recr η s ls l (zden ε ν γ <| ps ·) (zden ε ν γ <| ms ·) (zden ε ν γ <| mins · ·)
      (zden ε ν γ <| is ·) (zden ε ν γ maj)
  | .quot η l α r => ε <| .quot η l (zden ε ν γ α) (zden ε ν γ r)
  | .quotMk η l α r a => ε <| .quotMk η l (zden ε ν γ α) (zden ε ν γ r) (zden ε ν γ a)
  | .quotLift η l₁ l₂ α r β f h a =>
    ε <| .quotLift η l₁ l₂ (zden ε ν γ α) (zden ε ν γ r) (zden ε ν γ β) (zden ε ν γ f)
      (zden ε ν γ h) (zden ε ν γ a)
  | .quotInd η l α r β f a =>
    ε <| .quotInd η l (zden ε ν γ α) (zden ε ν γ r) (zden ε ν γ β) (zden ε ν γ f) (zden ε ν γ a)
  | .app f a => Aczel.app (zden ε ν γ f) (zden ε ν γ a)
  | .lam t body => Aczel.lam (Z.car (zden ε ν γ t)) fun x => zden ε ν (Fin.snoc γ x) body
  | .forallE t body => Z.pi (zden ε ν γ t) fun x => zden ε ν (Fin.snoc γ x) body
  | .letE _ value body => zden ε ν (Fin.snoc γ (zden ε ν γ value)) body

variable {Z} {ε : Atom ζ ℓ → ZFSet.{u}} {ν : Param ℓ → Nat}

section Subst

private theorem snoc_lift {m n : Nat} (γ : Fin n → ZFSet.{u}) (ρ : Ren m n) (x : ZFSet.{u}) :
    Fin.snoc γ x ∘ ρ.lift = Fin.snoc (γ ∘ ρ) x := by
  funext v
  cases v using Fin.lastCases <;> simp

@[simp] theorem zden_rename {m n : Nat} (γ : Fin n → ZFSet.{u}) (ρ : Ren m n) (e : Expr ζ ℓ m) :
    zden Z ε ν γ (e.rename ρ) = zden Z ε ν (γ ∘ ρ) e := by
  induction e generalizing n <;> simp! [snoc_lift, *]

@[simp] theorem zden_wkFrom {n : Nat} (γ : Fin (n + 1) → ZFSet.{u}) (cut : Nat)
    (e : Expr ζ ℓ n) :
    zden Z ε ν γ (e.wkFrom cut) = zden Z ε ν (fun v => γ (Ren.wkFrom cut v)) e :=
  zden_rename γ (Ren.wkFrom cut) e

@[simp] theorem zden_wk {n : Nat} (γ : Fin n → ZFSet.{u}) (x : ZFSet.{u}) (e : Expr ζ ℓ n) :
    zden Z ε ν (Fin.snoc γ x) e.wk = zden Z ε ν γ e := by
  rw [Expr.wk, zden_wkFrom]
  congr 1
  funext v
  simp

@[simp] theorem zden_wkClosed {n : Nat} (γ : Fin n → ZFSet.{u}) (e : Expr ζ ℓ 0) :
    zden Z ε ν γ e.wkClosed = zden Z ε ν ![] e := by
  induction n with
  | zero => simp! [Subsingleton.elim γ ![]]
  | succ n ih =>
    rw [Expr.wkClosed, ← Fin.snoc_init_self γ, zden_wk]
    exact ih _

private theorem substLift {m n : Nat} (γ : Fin n → ZFSet.{u}) (σ : Subst ζ ℓ m n)
    (x : ZFSet.{u}) :
    (zden Z ε ν (Fin.snoc γ x) <| σ.lift ·) = Fin.snoc (zden Z ε ν γ <| σ ·) x := by
  funext v
  cases v using Fin.lastCases <;> simp!

@[simp] theorem zden_subst {m n : Nat} (γ : Fin n → ZFSet.{u}) (σ : Subst ζ ℓ m n)
    (e : Expr ζ ℓ m) :
    zden Z ε ν γ (e.subst σ) = zden Z ε ν (zden Z ε ν γ <| σ ·) e := by
  induction e generalizing n <;> simp! [substLift, *]

@[simp] theorem zden_inst {n : Nat} (γ : Fin n → ZFSet.{u}) (e : Expr ζ ℓ n)
    (e' : Expr ζ ℓ (n + 1)) :
    zden Z ε ν γ (e'.inst e) = zden Z ε ν (Fin.snoc γ (zden Z ε ν γ e)) e' := by
  rw [Expr.inst, zden_subst]
  congr 1
  funext v
  cases v using Fin.lastCases <;> simp! [Subst.id]

end Subst

/-! ## Signature maps and universe-level instantiation (Metalean's proofs) -/

@[simp] theorem zden_map {ε₁ : Atom ζ₁ ℓ → ZFSet.{u}} {ε₂ : Atom ζ₂ ℓ → ZFSet.{u}}
    (pre : ζ₁ ⟶ ζ₂) (hatoms : AtomsMap pre ε₁ ε₂)
    {n : Nat} (γ : Fin n → ZFSet.{u}) (e : Expr ζ₁ ℓ n) :
    zden Z ε₂ ν γ (e.map pre) = zden Z ε₁ ν γ e := by
  subst hatoms
  induction e <;> simp! [*]

@[simp] theorem zden_instL {ℓ' n : Nat} (ε : Atom ζ ℓ' → ZFSet.{u})
    (ν : Param ℓ' → Nat) (ls : Param ℓ → Level ℓ') (γ : Fin n → ZFSet.{u}) (e : Expr ζ ℓ n) :
    zden Z ε ν γ e{ls} = zden Z (fun a : Atom ζ ℓ => ε a{ls}) (Level.eval ν ∘ ls) γ e := by
  induction e <;> simp! [Level.eval_inst, *] <;> rfl

/-! ## The judgement and the rules of the environment -/

variable (Z) in
/-- A valuation of a context. -/
def ZCtx {n : Nat} (ε : Atom ζ ℓ → ZFSet.{u}) (ν : Param ℓ → Nat) (γ : Fin n → ZFSet.{u})
    (Γ : Ctx ζ ℓ 0 n) : Prop :=
  ∀ v, γ v ∈ Z.car (zden Z ε ν γ (Γ.get v))

variable (Z) in
/-- The semantic judgement: equal denotations, in the carrier of the type. -/
structure ZDefeq {n : Nat} (ε : Atom ζ ℓ → ZFSet.{u}) (ν : Param ℓ → Nat) (γ : Fin n → ZFSet.{u})
    (e₁ e₂ t : Expr ζ ℓ n) : Prop where
  eq : zden Z ε ν γ e₁ = zden Z ε ν γ e₂
  mem : zden Z ε ν γ e₁ ∈ Z.car (zden Z ε ν γ t)

set_option hygiene false in
local notation:65 ε:max "[" ν "; " γ "]" " ⊫ " e₁ " ≡ " e₂ " : " t:lead => ZDefeq Z ε ν γ e₁ e₂ t

theorem ZCtx.snoc {n : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Fin n → ZFSet.{u}} {t : Expr ζ ℓ n}
    {x : ZFSet.{u}} (hΓ : ZCtx Z ε ν γ Γ) (hx : x ∈ Z.car (zden Z ε ν γ t)) :
    ZCtx Z ε ν (Fin.snoc γ x) (Γ.snoc t) := by
  intro v
  cases v using Fin.lastCases with
  | last => simpa using hx
  | cast v => simpa using hΓ v

theorem ZDefeq.symm {n : Nat} {γ : Fin n → ZFSet.{u}} {e₁ e₂ t : Expr ζ ℓ n} :
    ε[ν; γ] ⊫ e₁ ≡ e₂ : t → ε[ν; γ] ⊫ e₂ ≡ e₁ : t
  | ⟨heq, hmem⟩ => ⟨heq.symm, heq ▸ hmem⟩

theorem ZDefeq.trans {n : Nat} {γ : Fin n → ZFSet.{u}} {e₁ e₂ e₃ t : Expr ζ ℓ n} :
    ε[ν; γ] ⊫ e₁ ≡ e₂ : t → ε[ν; γ] ⊫ e₂ ≡ e₃ : t → ε[ν; γ] ⊫ e₁ ≡ e₃ : t
  | ⟨heq₁, hmem₁⟩, ⟨heq₂, _⟩ => ⟨heq₁.trans heq₂, hmem₁⟩

variable (Z)

structure ZIndRules (ε : Atom ζ ℓ → ZFSet.{u}) (ν : Param ℓ → Nat)
    {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) : Prop where
  ind : ∀ {n : Nat} {γ : Slots n} {s ps₁ ps₂ is₁ is₂},
    (∀ p, ε[ν; γ] ⊫ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    (∀ i, ε[ν; γ] ⊫ is₁ i ≡ is₂ i : I.indexType ls s ps₁ is₁ i) →
    ε[ν; γ] ⊫ .ind η s ls ps₁ is₁ ≡ .ind η s ls ps₂ is₂ : .sort I.level{ls}
  ctor : ∀ {n : Nat} {γ : Slots n}
      {s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂},
    (∀ p, ε[ν; γ] ⊫ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    (∀ f, ε[ν; γ] ⊫ fds₁ f ≡ fds₂ f : (I.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f) →
    (∀ f, ε[ν; γ] ⊫ recFds₁ f ≡ recFds₂ f : (I.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f) →
    ε[ν; γ] ⊫ .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ :
      .ind η s ls ps₁ (fun i => (I.ctors s c).targetIndex ls ps₁ fds₁ i)
  recr : ∀ {n : Nat} {γ : Slots n}
      {s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂},
    I.RecAllowed l →
    (∀ p, ε[ν; γ] ⊫ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    (∀ s, ε[ν; γ] ⊫ ms₁ s ≡ ms₂ s : I.motiveType η ls ps₁ l s) →
    (∀ s c, ε[ν; γ] ⊫ mins₁ s c ≡ mins₂ s c : I.caseFnType η ls ps₁ ms₁ s c) →
    (∀ i, ε[ν; γ] ⊫ is₁ i ≡ is₂ i : I.indexType ls s ps₁ is₁ i) →
    ε[ν; γ] ⊫ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁ →
    ε[ν; γ] ⊫ .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ ≡ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ :
      Inductive.motiveResult (ms₁ s) is₁ maj₁
  iota : ∀ {n : Nat} {γ : Slots n} {l ps ms mins s c fds recFds},
    I.LargeElim →
    (∀ p, ε[ν; γ] ⊫ ps p ≡ ps p : I.paramType ls ps p) →
    (∀ s, ε[ν; γ] ⊫ ms s ≡ ms s : I.motiveType η ls ps l s) →
    (∀ s c, ε[ν; γ] ⊫ mins s c ≡ mins s c : I.caseFnType η ls ps ms s c) →
    (∀ f, ε[ν; γ] ⊫ fds f ≡ fds f : (I.ctors s c).ordinaryFieldExpr ls ps fds f) →
    (∀ f, ε[ν; γ] ⊫ recFds f ≡ recFds f : (I.ctors s c).recursiveFieldExpr η ls ps fds f) →
    ε[ν; γ] ⊫ I.iotaLhs η ls l ps ms mins s c fds recFds ≡
      I.iotaRhs η ls l ps ms mins s c fds recFds :
      I.iotaType η ls ps ms s c fds recFds
  etaStruct : ∀ {n : Nat} {γ : Slots n}
      {s c ps is maj} (h : I.IsStructure s c),
    (∀ p, ε[ν; γ] ⊫ ps p ≡ ps p : I.paramType ls ps p) →
    ε[ν; γ] ⊫ maj ≡ maj : .ind η s ls ps is →
    ε[ν; γ] ⊫ h.rebuildTerm η ls ps maj ≡ maj : .ind η s ls ps is

structure ZQuotRules (ε : Atom ζ ℓ → ZFSet.{u}) (ν : Param ℓ → Nat)
    (η : Head ζ .quot) (eqHead : Head ζ (.inductive Eq.sig)) : Prop where
  quot : ∀ {n : Nat} {γ : Slots n} {l α₁ α₂ r₁ r₂},
    ε[ν; γ] ⊫ α₁ ≡ α₂ : .sort l →
    ε[ν; γ] ⊫ r₁ ≡ r₂ : Quot.relType α₁ →
    ε[ν; γ] ⊫ .quot η l α₁ r₁ ≡ .quot η l α₂ r₂ : .sort (.max .one l)
  quotMk : ∀ {n : Nat} {γ : Slots n} {l α₁ α₂ r₁ r₂ a₁ a₂},
    ε[ν; γ] ⊫ α₁ ≡ α₂ : .sort l →
    ε[ν; γ] ⊫ r₁ ≡ r₂ : Quot.relType α₁ →
    ε[ν; γ] ⊫ a₁ ≡ a₂ : α₁ →
    ε[ν; γ] ⊫ .quotMk η l α₁ r₁ a₁ ≡ .quotMk η l α₂ r₂ a₂ : .quot η l α₁ r₁
  quotLift : ∀ {n : Nat} {γ : Slots n} {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂},
    ε[ν; γ] ⊫ α₁ ≡ α₂ : .sort l₁ →
    ε[ν; γ] ⊫ r₁ ≡ r₂ : Quot.relType α₁ →
    ε[ν; γ] ⊫ β₁ ≡ β₂ : .sort l₂ →
    ε[ν; γ] ⊫ f₁ ≡ f₂ : .forallE α₁ β₁.wk →
    ε[ν; γ] ⊫ h₁ ≡ h₂ : Quot.compatType eqHead l₂ α₁ r₁ β₁ f₁ →
    ε[ν; γ] ⊫ a₁ ≡ a₂ : .quot η l₁ α₁ r₁ →
    ε[ν; γ] ⊫ .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ ≡ .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : β₁
  quotInd : ∀ {n : Nat} {γ : Slots n} {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂},
    ε[ν; γ] ⊫ α₁ ≡ α₂ : .sort l →
    ε[ν; γ] ⊫ r₁ ≡ r₂ : Quot.relType α₁ →
    ε[ν; γ] ⊫ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁ →
    ε[ν; γ] ⊫ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁ →
    ε[ν; γ] ⊫ a₁ ≡ a₂ : .quot η l α₁ r₁ →
    ε[ν; γ] ⊫ .quotInd η l α₁ r₁ β₁ f₁ a₁ ≡ .quotInd η l α₂ r₂ β₂ f₂ a₂ : .app β₁ a₁
  quotIota : ∀ {n : Nat} {γ : Slots n} {l₁ l₂ α r β f h a},
    ε[ν; γ] ⊫ α ≡ α : .sort l₁ →
    ε[ν; γ] ⊫ r ≡ r : Quot.relType α →
    ε[ν; γ] ⊫ β ≡ β : .sort l₂ →
    ε[ν; γ] ⊫ f ≡ f : .forallE α β.wk →
    ε[ν; γ] ⊫ h ≡ h : Quot.compatType eqHead l₂ α r β f →
    ε[ν; γ] ⊫ a ≡ a : α →
    ε[ν; γ] ⊫ .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) ≡
      .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) : β →
    ε[ν; γ] ⊫ .app f a ≡ .app f a : β →
    ε[ν; γ] ⊫ .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) ≡ .app f a : β

structure ZRules (E : Env ζ) (ε : Atom ζ ℓ → ZFSet.{u}) (ν : Param ℓ → Nat) : Prop where
  decls : ∀ {kind : ConstKind} {nlevels : Nat} (η : Head ζ (.const kind nlevels))
    (ls : Fin nlevels → Level ℓ),
    ε (.const η ls) ∈ Z.car (zden Z ε ν ![] (E.get η).constType{ls})
  inductiveRules : EnvWF E → ∀ {ι} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ),
    ZIndRules Z ε ν (E.get η).block η ls
  quotientRules : EnvWF E → ∀ η : Head ζ .quot, ZQuotRules Z ε ν η (E.get η).eqHead
  delta : ∀ {n : Nat} {γ : Slots n} {nlevels} {η : Head ζ (.const .def nlevels)} {ls},
    EnvWF E →
    ε[ν; γ] ⊫ .const η ls ≡ (E.get η).defValue{ls}.wkClosed :
      (E.get η).constType{ls}.wkClosed


/-! ## The core rules, one lemma each -/

section Core

variable {Z} {n : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Fin n → ZFSet.{u}}

theorem zs_var (hγ : ZCtx Z ε ν γ Γ) (v : Fin n) : ε[ν; γ] ⊫ .var v ≡ .var v : Γ.get v :=
  ⟨rfl, hγ v⟩

theorem zs_sort (l : Level ℓ) : ε[ν; γ] ⊫ .sort l ≡ .sort l : .sort (.succ l) := by
  refine ⟨rfl, ?_⟩
  simpa! using Z.sort_mem (l.eval ν)

theorem zs_defeq {l : Level ℓ} {e₁ e₂ t₁ t₂ : Expr ζ ℓ n}
    (ht : ε[ν; γ] ⊫ t₁ ≡ t₂ : .sort l) (he : ε[ν; γ] ⊫ e₁ ≡ e₂ : t₁) :
    ε[ν; γ] ⊫ e₁ ≡ e₂ : t₂ :=
  ⟨he.eq, ht.eq ▸ he.mem⟩

theorem zs_proofIrrel {p h₁ h₂ : Expr ζ ℓ n} (hp : ε[ν; γ] ⊫ p ≡ p : .prop)
    (h1 : ε[ν; γ] ⊫ h₁ ≡ h₁ : p) (h2 : ε[ν; γ] ⊫ h₂ ≡ h₂ : p) : ε[ν; γ] ⊫ h₁ ≡ h₂ : p := by
  have hp' : zden Z ε ν γ p ∈ Z.car (Z.sort 0) := by simpa! using hp.mem
  exact ⟨Z.prop_irrel _ hp' _ h1.mem _ h2.mem, h1.mem⟩

/-- The carrier of a `∀`, at a well-typed domain and codomain. -/
theorem car_forallE {l₁ l₂ : Level ℓ} {t : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)}
    (ht : zden Z ε ν γ t ∈ Z.car (zden Z ε ν γ (.sort l₁)))
    (ht' : ∀ x ∈ Z.car (zden Z ε ν γ t),
      zden Z ε ν (Fin.snoc γ x) t' ∈ Z.car (zden Z ε ν (Fin.snoc γ x) (.sort l₂))) :
    Z.car (zden Z ε ν γ (.forallE t t')) =
      Aczel.pi (Z.car (zden Z ε ν γ t)) fun x => Z.car (zden Z ε ν (Fin.snoc γ x) t') := by
  simp only [zden] at ht ht' ⊢
  exact Z.car_pi _ _ _ _ ht ht'

theorem zs_forallE {l₁ l₂ : Level ℓ} {t₁ t₂ : Expr ζ ℓ n} {t₁' t₂' : Expr ζ ℓ (n + 1)}
    (ht : ε[ν; γ] ⊫ t₁ ≡ t₂ : .sort l₁)
    (hbody : ∀ x ∈ Z.car (zden Z ε ν γ t₁), ε[ν; Fin.snoc γ x] ⊫ t₁' ≡ t₂' : .sort l₂) :
    ε[ν; γ] ⊫ .forallE t₁ t₁' ≡ .forallE t₂ t₂' : .sort (.imax l₁ l₂) := by
  constructor
  · change Z.pi _ _ = Z.pi _ _
    rw [← ht.eq]
    exact Z.pi_congr _ _ _ fun x hx => (hbody x hx).eq
  · have h1 : zden Z ε ν γ t₁ ∈ Z.car (Z.sort (l₁.eval ν)) := by simpa! using ht.mem
    have h2 : ∀ x ∈ Z.car (zden Z ε ν γ t₁),
        zden Z ε ν (Fin.snoc γ x) t₁' ∈ Z.car (Z.sort (l₂.eval ν)) := fun x hx => by
      simpa! using (hbody x hx).mem
    simpa! using Z.pi_mem _ _ _ _ h1 h2

theorem zs_lam {l₁ l₂ : Level ℓ} {t₁ t₂ : Expr ζ ℓ n} {e₁ e₂ t' : Expr ζ ℓ (n + 1)}
    (ht : ε[ν; γ] ⊫ t₁ ≡ t₂ : .sort l₁)
    (ht' : ∀ x ∈ Z.car (zden Z ε ν γ t₁), ε[ν; Fin.snoc γ x] ⊫ t' ≡ t' : .sort l₂)
    (hbody : ∀ x ∈ Z.car (zden Z ε ν γ t₁), ε[ν; Fin.snoc γ x] ⊫ e₁ ≡ e₂ : t') :
    ε[ν; γ] ⊫ .lam t₁ e₁ ≡ .lam t₂ e₂ : .forallE t₁ t' := by
  constructor
  · change Aczel.lam _ _ = Aczel.lam _ _
    rw [← ht.eq]
    exact Aczel.lam_congr fun x hx => (hbody x hx).eq
  · rw [car_forallE ht.mem fun x hx => (ht' x hx).mem]
    exact Aczel.lam_mem_pi fun x hx => (hbody x hx).mem

theorem zs_app {l₁ l₂ : Level ℓ} {f₁ f₂ a₁ a₂ t : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)}
    (ht : ε[ν; γ] ⊫ t ≡ t : .sort l₁)
    (ht' : ∀ x ∈ Z.car (zden Z ε ν γ t), ε[ν; Fin.snoc γ x] ⊫ t' ≡ t' : .sort l₂)
    (hf : ε[ν; γ] ⊫ f₁ ≡ f₂ : .forallE t t') (ha : ε[ν; γ] ⊫ a₁ ≡ a₂ : t) :
    ε[ν; γ] ⊫ .app f₁ a₁ ≡ .app f₂ a₂ : t'.inst a₁ := by
  constructor
  · exact congr(Aczel.app $hf.eq $ha.eq)
  · have hfm := hf.mem
    rw [car_forallE ht.mem fun x hx => (ht' x hx).mem] at hfm
    have h := Aczel.app_mem hfm ha.mem
    rw [zden_inst]
    exact h

theorem zs_beta {e t : Expr ζ ℓ n} {e' t' : Expr ζ ℓ (n + 1)}
    (he : ε[ν; γ] ⊫ e ≡ e : t)
    (hres : ε[ν; γ] ⊫ e'.inst e ≡ e'.inst e : t'.inst e) :
    ε[ν; γ] ⊫ .app (.lam t e') e ≡ e'.inst e : t'.inst e := by
  have heq : zden Z ε ν γ (.app (.lam t e') e) = zden Z ε ν γ (e'.inst e) := by
    simpa! using Aczel.app_lam he.mem
  exact ⟨heq, heq ▸ hres.mem⟩

theorem zs_zeta {t v r : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)}
    (hres : ε[ν; γ] ⊫ e'.inst v ≡ e'.inst v : r) :
    ε[ν; γ] ⊫ .letE t v e' ≡ e'.inst v : r := by
  refine ⟨?_, ?_⟩
  · simp!
  · simpa! using hres.mem

theorem zs_eta {l₁ l₂ : Level ℓ} {e t : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)}
    (ht : ε[ν; γ] ⊫ t ≡ t : .sort l₁)
    (ht' : ∀ x ∈ Z.car (zden Z ε ν γ t), ε[ν; Fin.snoc γ x] ⊫ t' ≡ t' : .sort l₂)
    (he : ε[ν; γ] ⊫ e ≡ e : .forallE t t') :
    ε[ν; γ] ⊫ .lam t (.app e.wk (.var (Fin.last n))) ≡ e : .forallE t t' := by
  have hfm := he.mem
  rw [car_forallE ht.mem fun x hx => (ht' x hx).mem] at hfm
  have heq : zden Z ε ν γ (.lam t (.app e.wk (.var (Fin.last n)))) = zden Z ε ν γ e := by
    simpa! using Aczel.lam_app hfm
  exact ⟨heq, heq ▸ he.mem⟩

end Core

/-! ## Soundness -/

/-- **Soundness of Metalean for a ZF-presented model**: derivable judgements are valid at every
valuation, with the environment's rules as the hypotheses `ZRules`. -/
theorem zsoundness {E : Env ζ} (hrule : ZRules Z E ε ν) (hE : EnvWF E) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n} (h : E[Γ] ⊢ e₁ ≡ e₂ : t) :
    ∀ γ, ZCtx Z ε ν γ Γ → ZDefeq Z ε ν γ e₁ e₂ t := by
  induction h with
  | @var n Γ v _ _ _ => exact fun γ hγ => zs_var hγ v
  | symm _ ih => exact fun γ hγ => (ih γ hγ).symm
  | trans _ _ ih₁ ih₂ => exact fun γ hγ => (ih₁ γ hγ).trans (ih₂ γ hγ)
  | sortDF => exact fun γ _ => zs_sort _
  | defeqDF _ _ iht ihe => exact fun γ hγ => zs_defeq (iht γ hγ) (ihe γ hγ)
  | proofIrrel _ _ _ ihp ih₁ ih₂ => exact fun γ hγ => zs_proofIrrel (ihp γ hγ) (ih₁ γ hγ) (ih₂ γ hγ)
  | forallEDF _ _ _ iht ihbody _ =>
    exact fun γ hγ => zs_forallE (iht γ hγ) fun x hx => ihbody _ (hγ.snoc hx)
  | lamDF _ _ _ _ _ iht iht' _ ihbody _ =>
    exact fun γ hγ => zs_lam (iht γ hγ) (fun x hx => iht' _ (hγ.snoc hx))
      fun x hx => ihbody _ (hγ.snoc hx)
  | appDF _ _ _ _ _ iht iht' ihf iha _ =>
    exact fun γ hγ => zs_app (iht γ hγ) (fun x hx => iht' _ (hγ.snoc hx)) (ihf γ hγ) (iha γ hγ)
  | beta _ _ _ _ _ _ _ _ _ ihe _ ihres => exact fun γ hγ => zs_beta (ihe γ hγ) (ihres γ hγ)
  | zeta _ _ _ _ _ _ _ ihres => exact fun γ hγ => zs_zeta (ihres γ hγ)
  | eta _ _ _ _ _ iht iht' _ _ ihe =>
    exact fun γ hγ => zs_eta (iht γ hγ) (fun x hx => iht' _ (hγ.snoc hx)) (ihe γ hγ)
  | @constDF n ℓ' kind Γ η ls _ _ _ =>
    intro γ _
    refine ⟨rfl, ?_⟩
    simpa! using hrule.decls η ls
  | indDF _ _ ihps ihis =>
    exact fun γ hγ => (hrule.inductiveRules hE _ _).ind (fun p => ihps p γ hγ) fun i => ihis i γ hγ
  | ctorDF _ _ _ _ _ _ ihps ihfields ihrecFields _ _ _ =>
    exact fun γ hγ => (hrule.inductiveRules hE _ _).ctor (fun p => ihps p γ hγ)
      (fun f => ihfields f γ hγ) fun f => ihrecFields f γ hγ
  | recrDF hallowed _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj _ =>
    exact fun γ hγ => (hrule.inductiveRules hE _ _).recr hallowed (fun p => ihps p γ hγ)
      (fun s => ihms s γ hγ) (fun s c => ihmins s c γ hγ) (fun i => ihis i γ hγ) (ihmaj γ hγ)
  | quotDF _ _ ihα ihr => exact fun γ hγ => (hrule.quotientRules hE _).quot (ihα γ hγ) (ihr γ hγ)
  | quotMkDF _ _ _ ihα ihr iha =>
    exact fun γ hγ => (hrule.quotientRules hE _).quotMk (ihα γ hγ) (ihr γ hγ) (iha γ hγ)
  | quotLiftDF _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact fun γ hγ => (hrule.quotientRules hE _).quotLift (ihα γ hγ) (ihr γ hγ) (ihβ γ hγ)
      (ihf γ hγ) (ihh γ hγ) (iha γ hγ)
  | quotIndDF _ _ _ _ _ _ ihα ihr ihβ ihf iha _ =>
    exact fun γ hγ => (hrule.quotientRules hE _).quotInd (ihα γ hγ) (ihr γ hγ) (ihβ γ hγ)
      (ihf γ hγ) (iha γ hγ)
  | quotIota _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha ihlhs ihrhs =>
    exact fun γ hγ => (hrule.quotientRules hE _).quotIota (ihα γ hγ) (ihr γ hγ) (ihβ γ hγ)
      (ihf γ hγ) (ihh γ hγ) (iha γ hγ) (ihlhs γ hγ) (ihrhs γ hγ)
  | iota hallowed _ _ _ _ _ _ _ _ ihps ihms ihmins ihfields ihrecFields _ _ _ =>
    exact fun γ hγ => (hrule.inductiveRules hE _ _).iota hallowed (fun p => ihps p γ hγ)
      (fun s => ihms s γ hγ) (fun s c => ihmins s c γ hγ) (fun f => ihfields f γ hγ)
      fun f => ihrecFields f γ hγ
  | etaStruct h _ _ _ ihps ihmaj _ =>
    exact fun γ hγ => (hrule.inductiveRules hE _ _).etaStruct h (fun p => ihps p γ hγ) (ihmaj γ hγ)
  | delta => exact fun γ _ => hrule.delta hE


end NaturalModel.ZSem
