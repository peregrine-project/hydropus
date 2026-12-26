import NaturalModel.RelSem
import NaturalModel.Disp2Set

open Metalean.OldSet

/-!
# The abstraction theorem for the relational denotation

`relSoundness`: for every derivable `Γ ⊢ e₁ ≡ e₂ : t` and valuations `γ₁`, `γ₂` (sound for
`ε₁`, `ε₂`) with a relational valuation `ρ` of witnesses for the context (`RelCtx`), the
relational denotations of `e₁` and `e₂` are equal and that of `e₁` is a witness that the two
denotations of `e₁` are related at `t`:

  `tmR e₁ = tmR e₂ ∧ tmR e₁ ∈ app (app (tmR t) ⟦e₁⟧₁) ⟦e₁⟧₂`.

The proof is by induction on `Defeq`, one lemma per rule (`rcase_var`, `rcase_app`, …). The rules
of the atoms (constants, inductive types, constructors, recursors, quotients, and the conversions `delta`,
`etaStruct`, `iota`, `quotIota` whose left-hand sides are atoms) are the hypotheses
`RelAtomRules`: they are the relational counterpart of Metalean's `SemDecls`/`SemDeclRules`
for the relational interpretation `εR` of the atoms.
-/

namespace NaturalModel.SetModel

open Metalean ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

/-! ## Helpers on Aczel's functions and on codes of relations -/

theorem aczel_app_mem_pi {a x f : ZFSet.{u}} {fn : ZFSet.{u} → ZFSet.{u}}
    (hf : f ∈ Aczel.pi a fn) (hx : x ∈ a) : Aczel.app f x ∈ fn x := by
  have h := Aczel.app_mem hf hx
  exact h

theorem aczel_lam_mem_pi {a : ZFSet.{u}} {g fn : ZFSet.{u} → ZFSet.{u}}
    (h : ∀ x ∈ a, g x ∈ fn x) : Aczel.lam a g ∈ Aczel.pi a fn :=
  Aczel.lam_mem_pi fun x hx => h x hx

theorem aczel_pi_mem_sort {lA lB : Nat} {a : ZFSet.{u}} {fn : ZFSet.{u} → ZFSet.{u}}
    (ha : a ∈ S_ lA) (h : ∀ x ∈ a, fn x ∈ S_ lB) : Aczel.pi a fn ∈ S_ (Nat.imax lA lB) :=
  pi_mem_sort_imax ha fun x hx => h x hx

theorem relSet_mem_sort (l : Nat) {a₁ a₂ : ZFSet.{u}} (h₁ : a₁ ∈ S_ l) (h₂ : a₂ ∈ S_ l) :
    relSet l a₁ a₂ ∈ S_ (l + 1) := by
  have h := aczel_pi_mem_sort h₁ fun _ _ => aczel_pi_mem_sort h₂ fun _ _ => sort_mem_succ l
  have e : Nat.imax l (Nat.imax l (l + 1)) = l + 1 := by
    simp only [Nat.imax, Nat.max_def]; split_ifs <;> omega
  rwa [e] at h

theorem app_relU {l : Nat} {a₁ a₂ : ZFSet.{u}} (h₁ : a₁ ∈ S_ l) (h₂ : a₂ ∈ S_ l) :
    Aczel.app (Aczel.app (relU l) a₁) a₂ = relSet l a₁ a₂ := by
  rw [relU, Aczel.app_lam h₁, Aczel.app_lam h₂]

theorem app_app_mem_relSet {l : Nat} {a₁ a₂ R x₁ x₂ : ZFSet.{u}} (hR : R ∈ relSet l a₁ a₂)
    (hx₁ : x₁ ∈ a₁) (hx₂ : x₂ ∈ a₂) : Aczel.app (Aczel.app R x₁) x₂ ∈ S_ l := by
  unfold relSet at hR
  have h1 : Aczel.app R x₁ ∈ Aczel.pi a₂ (fun _ => S_ l) := aczel_app_mem_pi hR hx₁
  exact aczel_app_mem_pi h1 hx₂

theorem aczel_lam_app {a f : ZFSet.{u}} {fn : ZFSet.{u} → ZFSet.{u}}
    (hf : f ∈ Aczel.pi a fn) : Aczel.lam a (Aczel.app f) = f :=
  Aczel.lam_app hf

theorem imax_three (a b : Nat) : Nat.imax a (Nat.imax a (Nat.imax a b)) = Nat.imax a b := by
  simp only [Nat.imax, Nat.max_def]; split_ifs <;> omega

/-! ## Witnesses, relational contexts, the motive -/

variable (ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u})

/-- The set of witnesses that `x₁` and `x₂` are related at `A`. -/
noncomputable def wit {n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (A : Expr ζ 0 n)
    (x₁ x₂ : ZFSet.{u}) : ZFSet.{u} :=
  Aczel.app (Aczel.app (tmR ε₁ ε₂ εR γ₁ γ₂ ρ A) x₁) x₂

/-- A relational valuation of a context: a witness for each variable. -/
def RelCtx {n : Nat} (Γ : Ctx ζ 0 0 n) (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) : Prop :=
  ∀ v, ρ v ∈ wit ε₁ ε₂ εR γ₁ γ₂ ρ (Γ.get v) (γ₁ v) (γ₂ v)

theorem RelCtx.snoc {n : Nat} {Γ : Ctx ζ 0 0 n} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}}
    {t : Expr ζ 0 n} {x₁ x₂ r : ZFSet.{u}} (hρ : RelCtx ε₁ ε₂ εR Γ γ₁ γ₂ ρ)
    (hr : r ∈ wit ε₁ ε₂ εR γ₁ γ₂ ρ t x₁ x₂) :
    RelCtx ε₁ ε₂ εR (Γ.snoc t) (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (Fin.snoc ρ r) := by
  intro v
  cases v using Fin.lastCases with
  | last => simpa [wit, tmR_wk] using hr
  | cast v => simpa [wit, tmR_wk] using hρ v

theorem tmR_wkClosed {n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (e : Expr ζ 0 0) :
    tmR ε₁ ε₂ εR γ₁ γ₂ ρ (e.wkClosed) = tmR ε₁ ε₂ εR ![] ![] ![] e := by
  induction n with
  | zero =>
    rw [Subsingleton.elim γ₁ ![], Subsingleton.elim γ₂ ![], Subsingleton.elim ρ ![]]
    rfl
  | succ n ih =>
    rw [Expr.wkClosed, ← Fin.snoc_init_self γ₁, ← Fin.snoc_init_self γ₂,
      ← Fin.snoc_init_self ρ, tmR_wk]
    exact ih _ _ _

/-- The relational semantic judgement at valuations `γ₁`, `γ₂` and witnesses `ρ`: equal relational
denotations, and the relational denotation of `e₁` is a witness at `t`. -/
abbrev RSem {n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (e₁ e₂ t : Expr ζ 0 n) : Prop :=
  tmR ε₁ ε₂ εR γ₁ γ₂ ρ e₁ = tmR ε₁ ε₂ εR γ₁ γ₂ ρ e₂ ∧
    tmR ε₁ ε₂ εR γ₁ γ₂ ρ e₁ ∈ wit ε₁ ε₂ εR γ₁ γ₂ ρ t ε₁[![]; γ₁]⟦e₁⟧ ε₂[![]; γ₂]⟦e₁⟧

/-- The motive of the relational abstraction theorem. -/
def RMotive {n : Nat} (Γ : Ctx ζ 0 0 n) (e₁ e₂ t : Expr ζ 0 n) : Prop :=
  ∀ γ₁ γ₂ ρ : Fin n → ZFSet.{u}, ε₁[![]] ⊨ γ₁ : Γ → ε₂[![]] ⊨ γ₂ : Γ →
    RelCtx ε₁ ε₂ εR Γ γ₁ γ₂ ρ → RSem ε₁ ε₂ εR γ₁ γ₂ ρ e₁ e₂ t

/-- **Relational rules of an inductive block** (the relational counterpart of Metalean's
`Inductive.SemRules`). -/
structure RelInductiveRules
    {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level 0) : Prop where
  ind : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {s ps₁ ps₂ is₁ is₂},
    (∀ p, RSem ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ p) (ps₂ p)
      (I.paramType ls ps₁ p)) →
    (∀ i, RSem ε₁ ε₂ εR γ₁ γ₂ ρ (is₁ i) (is₂ i)
      (I.indexType ls s ps₁ is₁ i)) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂)
      (.sort I.level{ls})
  ctor : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}}
      {s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂},
    (∀ p, RSem ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ p) (ps₂ p)
      (I.paramType ls ps₁ p)) →
    (∀ f, RSem ε₁ ε₂ εR γ₁ γ₂ ρ (fds₁ f) (fds₂ f)
      (((I.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) →
    (∀ f, RSem ε₁ ε₂ εR γ₁ γ₂ ρ (recFds₁ f) (recFds₂ f)
      (((I.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁))) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (fun i => (I.ctors s c).targetIndex ls ps₁ fds₁ i))
  recr : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}}
      {s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂},
    I.RecAllowed l →
    (∀ p, RSem ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ p) (ps₂ p)
      (I.paramType ls ps₁ p)) →
    (∀ s, RSem ε₁ ε₂ εR γ₁ γ₂ ρ (ms₁ s) (ms₂ s)
      (I.motiveType η ls ps₁ l s)) →
    (∀ s c, RSem ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ s c) (mins₂ s c)
      (I.caseFnType η ls ps₁ ms₁ s c)) →
    (∀ i, RSem ε₁ ε₂ εR γ₁ γ₂ ρ (is₁ i) (is₂ i)
      (I.indexType ls s ps₁ is₁ i)) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (maj₁) (maj₂)
      (.ind η s ls ps₁ is₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁)
  iota : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l ps ms mins s c fds recFds},
    I.LargeElim →
    (∀ p, RSem ε₁ ε₂ εR γ₁ γ₂ ρ (ps p) (ps p)
      (I.paramType ls ps p)) →
    (∀ s, RSem ε₁ ε₂ εR γ₁ γ₂ ρ (ms s) (ms s)
      (I.motiveType η ls ps l s)) →
    (∀ s c, RSem ε₁ ε₂ εR γ₁ γ₂ ρ (mins s c) (mins s c)
      (I.caseFnType η ls ps ms s c)) →
    (∀ f, RSem ε₁ ε₂ εR γ₁ γ₂ ρ (fds f) (fds f)
      (((I.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) →
    (∀ f, RSem ε₁ ε₂ εR γ₁ γ₂ ρ (recFds f) (recFds f)
      (((I.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (I.iotaLhs η ls l ps ms mins s c fds recFds)
      (I.iotaRhs η ls l ps ms mins s c fds recFds)
      (I.iotaType η ls ps ms s c fds recFds)
  etaStruct : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}}
      {s c ps is maj} (h : I.IsStructure s c),
    (∀ p, RSem ε₁ ε₂ εR γ₁ γ₂ ρ (ps p) (ps p) (I.paramType ls ps p)) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (maj) (maj)
      (.ind η s ls ps is) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (h.rebuildTerm η ls ps maj) (maj)
      (.ind η s ls ps is)

/-- **Relational rules of the quotient** (the relational counterpart of `Quot.SemRules`). -/
structure RelQuotRules
    (η : Head ζ .quot) (eqHead : Head ζ (.inductive Eq.sig)) : Prop where
  quot : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l α₁ α₂ r₁ r₂},
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (α₁) (α₂)
      (.sort l) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (r₁) (r₂)
      (Quot.relType α₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.quot η l α₁ r₁) (.quot η l α₂ r₂)
      (.sort (.max .one l))
  quotMk : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l α₁ α₂ r₁ r₂ a₁ a₂},
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (α₁) (α₂)
      (.sort l) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (r₁) (r₂)
      (Quot.relType α₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (a₁) (a₂)
      (α₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.quotMk η l α₁ r₁ a₁) (.quotMk η l α₂ r₂ a₂)
      (.quot η l α₁ r₁)
  quotLift : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂},
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (α₁) (α₂)
      (.sort l₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (r₁) (r₂)
      (Quot.relType α₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (β₁) (β₂)
      (.sort l₂) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (f₁) (f₂)
      (.forallE α₁ β₁.wk) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (h₁) (h₂)
      (Quot.compatType eqHead l₂ α₁ r₁ β₁ f₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (a₁) (a₂)
      (.quot η l₁ α₁ r₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁) (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂)
      (β₁)
  quotInd : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂},
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (α₁) (α₂)
      (.sort l) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (r₁) (r₂)
      (Quot.relType α₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (β₁) (β₂)
      (Quot.motiveType η l α₁ r₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (f₁) (f₂)
      (Quot.minorType η l α₁ r₁ β₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (a₁) (a₂)
      (.quot η l α₁ r₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.quotInd η l α₁ r₁ β₁ f₁ a₁) (.quotInd η l α₂ r₂ β₂ f₂ a₂)
      (.app β₁ a₁)
  quotIota : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l₁ l₂ α r β f h a},
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (α) (α)
      (.sort l₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (r) (r)
      (Quot.relType α) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (β) (β)
      (.sort l₂) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (f) (f)
      (.forallE α β.wk) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (h) (h)
      (Quot.compatType eqHead l₂ α r β f) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (a) (a)
      (α) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a))
      (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) β →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.app f a) (.app f a) β →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) (.app f a)
      (β)

/-- **The atom rules** of the relational interpretation `εR`, the relational counterpart of
Metalean's `SemDecls` and `SemDeclRules`: constants are witnesses at their types (`decl`),
definitions unfold (`delta`), and the rules of inductive blocks and quotients hold for the
relational semantic judgement `RSem`. -/
structure RelAtomRules (E : Env ζ) : Prop where
  /-- The relational interpretation of each constant is a witness at its type (the relational
  counterpart of `SemDecls`). -/
  decl : ∀ {kind : ConstKind} {nlevels : Nat} (η : Head ζ (.const kind nlevels))
    (ls : Fin nlevels → Level 0),
    εR (.const η ls) ∈ wit ε₁ ε₂ εR ![] ![] ![] (E.get η).constType{ls} (ε₁ (.const η ls))
      (ε₂ (.const η ls))
  /-- Definitions unfold relationally (the relational counterpart of `SemDeclRules.delta`). -/
  delta : ∀ {nlevels : Nat} (η : Head ζ (.const .def nlevels)) (ls : Fin nlevels → Level 0),
    εR (.const η ls) = tmR ε₁ ε₂ εR ![] ![] ![] (E.get η).defValue{ls}
  /-- The relational rules of each inductive block. -/
  inductiveRules : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0),
    RelInductiveRules ε₁ ε₂ εR (E.get η).block η ls
  /-- The relational rules of each quotient. -/
  quotientRules : ∀ η : Head ζ .quot, RelQuotRules ε₁ ε₂ εR η (E.get η).eqHead

/-! ## The cases -/

section Cases

variable {E : Env ζ} (hdecl₁ : SemDecls E ε₁ ![]) (hrule₁ : SemDeclRules E ε₁ ![])
  (hdecl₂ : SemDecls E ε₂ ![]) (hrule₂ : SemDeclRules E ε₂ ![]) (hE : EnvWF E)

/-- `var`. -/
theorem rcase_var {n : Nat} {Γ : Ctx ζ 0 0 n} (v : Fin n) :
    RMotive ε₁ ε₂ εR Γ (.var v) (.var v) (Γ.get v) :=
  fun _ _ _ _ _ hρ => ⟨rfl, hρ v⟩

include hdecl₁ hrule₁ hdecl₂ hrule₂ hE in
/-- `symm`. -/
theorem rcase_symm {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) (ih : RMotive ε₁ ε₂ εR Γ e₁ e₂ t) :
    RMotive ε₁ ε₂ εR Γ e₂ e₁ t := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  obtain ⟨he, hm⟩ := ih γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  unfold RSem
  rw [← (soundness hdecl₁ hrule₁ hE h γ₁ hγ₁).eq, ← (soundness hdecl₂ hrule₂ hE h γ₂ hγ₂).eq,
    ← he]
  exact ⟨rfl, hm⟩

/-- `trans`. -/
theorem rcase_trans {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ e₃ t : Expr ζ 0 n}
    (ih₁ : RMotive ε₁ ε₂ εR Γ e₁ e₂ t) (ih₂ : RMotive ε₁ ε₂ εR Γ e₂ e₃ t) :
    RMotive ε₁ ε₂ εR Γ e₁ e₃ t := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  obtain ⟨he₁, hm⟩ := ih₁ γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  exact ⟨he₁.trans (ih₂ γ₁ γ₂ ρ hγ₁ hγ₂ hρ).1, hm⟩

/-- `defeqDF`. -/
theorem rcase_defeq {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t₁ t₂ : Expr ζ 0 n} {l : Level 0}
    (iht : RMotive ε₁ ε₂ εR Γ t₁ t₂ (.sort l)) (ihe : RMotive ε₁ ε₂ εR Γ e₁ e₂ t₁) :
    RMotive ε₁ ε₂ εR Γ e₁ e₂ t₂ := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  obtain ⟨he, hm⟩ := ihe γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  refine ⟨he, ?_⟩
  unfold wit at hm ⊢
  rwa [← (iht γ₁ γ₂ ρ hγ₁ hγ₂ hρ).1]

/-- `sortDF`. -/
theorem rcase_sort {n : Nat} {Γ : Ctx ζ 0 0 n} (l : Level 0) :
    RMotive ε₁ ε₂ εR Γ (.sort l) (.sort l) (.sort (.succ l)) := by
  intro γ₁ γ₂ ρ _ _ _
  refine ⟨rfl, ?_⟩
  have hS : S_ (l.eval ![]) ∈ S_ (l.eval ![] + 1) := sort_mem_succ _
  show relU (l.eval ![]) ∈ Aczel.app (Aczel.app (relU ((Level.succ l).eval ![]))
    (S_ (l.eval ![]))) (S_ (l.eval ![]))
  rw [Level.eval_succ, app_relU hS hS]
  exact aczel_lam_mem_pi fun a₁ h₁ => aczel_lam_mem_pi fun a₂ h₂ =>
    relSet_mem_sort _ h₁ h₂

include hdecl₁ hrule₁ hdecl₂ hrule₂ hE in
/-- `proofIrrel`: witnesses at a proposition are equal. -/
theorem rcase_proofIrrel {n : Nat} {Γ : Ctx ζ 0 0 n} {p h₁ h₂ : Expr ζ 0 n}
    (hp : E[Γ] ⊢ p : .prop) (hh₁ : E[Γ] ⊢ h₁ : p) (hh₂ : E[Γ] ⊢ h₂ : p)
    (ihp : RMotive ε₁ ε₂ εR Γ p p .prop) (ih₁ : RMotive ε₁ ε₂ εR Γ h₁ h₁ p)
    (ih₂ : RMotive ε₁ ε₂ εR Γ h₂ h₂ p) : RMotive ε₁ ε₂ εR Γ h₁ h₂ p := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have sp₁ := (soundness hdecl₁ hrule₁ hE hp γ₁ hγ₁).mem
  have sp₂ := (soundness hdecl₂ hrule₂ hE hp γ₂ hγ₂).mem
  have s₁₁ := (soundness hdecl₁ hrule₁ hE hh₁ γ₁ hγ₁).mem
  have s₁₂ := (soundness hdecl₂ hrule₂ hE hh₁ γ₂ hγ₂).mem
  have s₂₁ := (soundness hdecl₁ hrule₁ hE hh₂ γ₁ hγ₁).mem
  have s₂₂ := (soundness hdecl₂ hrule₂ hE hh₂ γ₂ hγ₂).mem
  have e₁ : ε₁[![]; γ₁]⟦h₂⟧ = ε₁[![]; γ₁]⟦h₁⟧ := eq_of_mem_truth sp₁ s₂₁ s₁₁
  have e₂ : ε₂[![]; γ₂]⟦h₂⟧ = ε₂[![]; γ₂]⟦h₁⟧ := eq_of_mem_truth sp₂ s₂₂ s₁₂
  obtain ⟨_, hm₁⟩ := ih₁ γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  obtain ⟨_, hm₂⟩ := ih₂ γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  rw [e₁, e₂] at hm₂
  refine ⟨?_, hm₁⟩
  obtain ⟨_, hmp⟩ := ihp γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have hrel : tmR ε₁ ε₂ εR γ₁ γ₂ ρ p ∈ relSet 0 ε₁[![]; γ₁]⟦p⟧ ε₂[![]; γ₂]⟦p⟧ := by
    have h := hmp
    unfold wit at h
    change _ ∈ Aczel.app (Aczel.app (relU 0) _) _ at h
    rwa [app_relU (l := 0) sp₁ sp₂] at h
  exact eq_of_mem_truth (app_app_mem_relSet hrel s₁₁ s₁₂) hm₁ hm₂

/-- The witnesses at a universe are relations. -/
theorem wit_sort {n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (l : Level 0) {a₁ a₂ : ZFSet.{u}}
    (h₁ : a₁ ∈ S_ (l.eval ![])) (h₂ : a₂ ∈ S_ (l.eval ![])) :
    wit ε₁ ε₂ εR γ₁ γ₂ ρ (.sort l) a₁ a₂ = relSet (l.eval ![]) a₁ a₂ :=
  app_relU h₁ h₂

/-- The witnesses at a `Π`-type are functions of related arguments and their witnesses. -/
theorem wit_forallE {n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (A : Expr ζ 0 n)
    (B : Expr ζ 0 (n + 1)) {f₁ f₂ : ZFSet.{u}} (h₁ : f₁ ∈ ε₁[![]; γ₁]⟦.forallE A B⟧)
    (h₂ : f₂ ∈ ε₂[![]; γ₂]⟦.forallE A B⟧) :
    wit ε₁ ε₂ εR γ₁ γ₂ ρ (.forallE A B) f₁ f₂ =
      Aczel.pi ε₁[![]; γ₁]⟦A⟧ fun x₁ => Aczel.pi ε₂[![]; γ₂]⟦A⟧ fun x₂ =>
        Aczel.pi (wit ε₁ ε₂ εR γ₁ γ₂ ρ A x₁ x₂) fun r =>
          wit ε₁ ε₂ εR (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (Fin.snoc ρ r) B
            (Aczel.app f₁ x₁) (Aczel.app f₂ x₂) := by
  unfold wit
  rw [show tmR ε₁ ε₂ εR γ₁ γ₂ ρ (.forallE A B) = Aczel.lam ε₁[![]; γ₁]⟦.forallE A B⟧ fun f₁ =>
    Aczel.lam ε₂[![]; γ₂]⟦.forallE A B⟧ fun f₂ =>
      Aczel.pi ε₁[![]; γ₁]⟦A⟧ fun x₁ => Aczel.pi ε₂[![]; γ₂]⟦A⟧ fun x₂ =>
        Aczel.pi (Aczel.app (Aczel.app (tmR ε₁ ε₂ εR γ₁ γ₂ ρ A) x₁) x₂) fun r =>
          Aczel.app (Aczel.app (tmR ε₁ ε₂ εR (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (Fin.snoc ρ r) B)
            (Aczel.app f₁ x₁)) (Aczel.app f₂ x₂) from rfl, Aczel.app_lam h₁, Aczel.app_lam h₂]

include hdecl₁ hrule₁ hdecl₂ hrule₂ hE in
/-- `appDF`. -/
theorem rcase_app {n : Nat} {Γ : Ctx ζ 0 0 n} {f₁ f₂ a₁ a₂ t : Expr ζ 0 n}
    {t' : Expr ζ 0 (n + 1)} (hf : E[Γ] ⊢ f₁ ≡ f₂ : .forallE t t') (ha : E[Γ] ⊢ a₁ ≡ a₂ : t)
    (ihf : RMotive ε₁ ε₂ εR Γ f₁ f₂ (.forallE t t')) (iha : RMotive ε₁ ε₂ εR Γ a₁ a₂ t) :
    RMotive ε₁ ε₂ εR Γ (.app f₁ a₁) (.app f₂ a₂) (t'.inst a₁) := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  obtain ⟨hfe, hfm⟩ := ihf γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  obtain ⟨hae, ham⟩ := iha γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have sf₁ := soundness hdecl₁ hrule₁ hE hf γ₁ hγ₁
  have sf₂ := soundness hdecl₂ hrule₂ hE hf γ₂ hγ₂
  have sa₁ := soundness hdecl₁ hrule₁ hE ha γ₁ hγ₁
  have sa₂ := soundness hdecl₂ hrule₂ hE ha γ₂ hγ₂
  constructor
  · simp only [tmR]
    rw [hfe, hae, sa₁.eq, sa₂.eq]
  · rw [wit_forallE ε₁ ε₂ εR γ₁ γ₂ ρ t t' sf₁.mem sf₂.mem] at hfm
    have h1 := aczel_app_mem_pi hfm sa₁.mem
    beta_reduce at h1
    have h2 := aczel_app_mem_pi h1 sa₂.mem
    beta_reduce at h2
    have h3 := aczel_app_mem_pi h2 ham
    beta_reduce at h3
    unfold wit at h3 ⊢
    rw [tmR_inst]
    exact h3

include hdecl₁ hrule₁ hdecl₂ hrule₂ hE in
/-- `beta`. -/
theorem rcase_beta {n : Nat} {Γ : Ctx ζ 0 0 n} {e t : Expr ζ 0 n} {e' t' : Expr ζ 0 (n + 1)}
    (he : E[Γ] ⊢ e : t) (hd : E[Γ] ⊢ .app (.lam t e') e ≡ e'.inst e : t'.inst e)
    (ihe : RMotive ε₁ ε₂ εR Γ e e t) (ihr : RMotive ε₁ ε₂ εR Γ (e'.inst e) (e'.inst e) (t'.inst e)) :
    RMotive ε₁ ε₂ εR Γ (.app (.lam t e') e) (e'.inst e) (t'.inst e) := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have se₁ := (soundness hdecl₁ hrule₁ hE he γ₁ hγ₁).mem
  have se₂ := (soundness hdecl₂ hrule₂ hE he γ₂ hγ₂).mem
  have heq : tmR ε₁ ε₂ εR γ₁ γ₂ ρ (.app (.lam t e') e) = tmR ε₁ ε₂ εR γ₁ γ₂ ρ (e'.inst e) := by
    rw [tmR_inst]
    show Aczel.app (Aczel.app (Aczel.app (Aczel.lam _ _) _) _) _ = _
    simp only [Aczel.app_lam se₁, Aczel.app_lam se₂]
    have hm : tmR ε₁ ε₂ εR γ₁ γ₂ ρ e ∈
        Aczel.app (Aczel.app (tmR ε₁ ε₂ εR γ₁ γ₂ ρ t) ε₁[![]; γ₁]⟦e⟧) ε₂[![]; γ₂]⟦e⟧ :=
      (ihe γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
    rw [Aczel.app_lam hm]
  refine ⟨heq, ?_⟩
  rw [heq, (soundness hdecl₁ hrule₁ hE hd γ₁ hγ₁).eq, (soundness hdecl₂ hrule₂ hE hd γ₂ hγ₂).eq]
  exact (ihr γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2

include hdecl₁ hrule₁ hdecl₂ hrule₂ hE in
/-- `zeta`. -/
theorem rcase_zeta {n : Nat} {Γ : Ctx ζ 0 0 n} {t v r : Expr ζ 0 n} {e' : Expr ζ 0 (n + 1)}
    (hd : E[Γ] ⊢ .letE t v e' ≡ e'.inst v : r)
    (ihr : RMotive ε₁ ε₂ εR Γ (e'.inst v) (e'.inst v) r) :
    RMotive ε₁ ε₂ εR Γ (.letE t v e') (e'.inst v) r := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have heq : tmR ε₁ ε₂ εR γ₁ γ₂ ρ (.letE t v e') = tmR ε₁ ε₂ εR γ₁ γ₂ ρ (e'.inst v) := by
    rw [tmR_inst]; rfl
  refine ⟨heq, ?_⟩
  rw [heq, (soundness hdecl₁ hrule₁ hE hd γ₁ hγ₁).eq, (soundness hdecl₂ hrule₂ hE hd γ₂ hγ₂).eq]
  exact (ihr γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2

theorem den_lam {n : Nat} (ε : Atom ζ 0 → ZFSet.{u}) (γ : Fin n → ZFSet.{u}) (t : Expr ζ 0 n)
    (b : Expr ζ 0 (n + 1)) :
    ε[![]; γ]⟦.lam t b⟧ = Aczel.lam ε[![]; γ]⟦t⟧ fun x => ε[![]; Fin.snoc γ x]⟦b⟧ := rfl

include hdecl₁ hrule₁ hdecl₂ hrule₂ hE in
/-- `lamDF`. -/
theorem rcase_lam {n : Nat} {Γ : Ctx ζ 0 0 n} {l₁ : Level 0} {t₁ t₂ : Expr ζ 0 n}
    {e₁' e₂' t' : Expr ζ 0 (n + 1)} (ht : E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁)
    (hd : E[Γ] ⊢ .lam t₁ e₁' ≡ .lam t₂ e₂' : .forallE t₁ t')
    (iht : RMotive ε₁ ε₂ εR Γ t₁ t₂ (.sort l₁))
    (ihe₁ : RMotive ε₁ ε₂ εR (Γ.snoc t₁) e₁' e₂' t')
    (ihe₂ : RMotive ε₁ ε₂ εR (Γ.snoc t₂) e₁' e₂' t') :
    RMotive ε₁ ε₂ εR Γ (.lam t₁ e₁') (.lam t₂ e₂') (.forallE t₁ t') := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have st₁ := soundness hdecl₁ hrule₁ hE ht γ₁ hγ₁
  have st₂ := soundness hdecl₂ hrule₂ hE ht γ₂ hγ₂
  have sd₁ := soundness hdecl₁ hrule₁ hE hd γ₁ hγ₁
  have sd₂ := soundness hdecl₂ hrule₂ hE hd γ₂ hγ₂
  have htt := (iht γ₁ γ₂ ρ hγ₁ hγ₂ hρ).1
  constructor
  · simp only [tmR]
    rw [st₁.eq, st₂.eq, htt]
    refine Aczel.lam_congr fun x₁ hx₁ => Aczel.lam_congr fun x₂ hx₂ =>
      Aczel.lam_congr fun r hr => ?_
    exact (ihe₂ _ _ _ (SemCtx.snoc hγ₁ hx₁) (SemCtx.snoc hγ₂ hx₂)
      (RelCtx.snoc ε₁ ε₂ εR hρ hr)).1
  · rw [wit_forallE ε₁ ε₂ εR γ₁ γ₂ ρ t₁ t' sd₁.mem sd₂.mem]
    refine aczel_lam_mem_pi fun x₁ hx₁ => aczel_lam_mem_pi fun x₂ hx₂ =>
      aczel_lam_mem_pi fun r hr => ?_
    have h := (ihe₁ _ _ _ (SemCtx.snoc hγ₁ hx₁) (SemCtx.snoc hγ₂ hx₂)
      (RelCtx.snoc ε₁ ε₂ εR hρ hr)).2
    rw [den_lam, den_lam, Aczel.app_lam hx₁, Aczel.app_lam hx₂]
    exact h

include hdecl₁ hrule₁ hdecl₂ hrule₂ hE in
/-- `forallEDF`. -/
theorem rcase_forallE {n : Nat} {Γ : Ctx ζ 0 0 n} {l₁ l₂ : Level 0} {t₁ t₂ : Expr ζ 0 n}
    {t₁' t₂' : Expr ζ 0 (n + 1)} (h1 : E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁)
    (h2 : E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' : .sort l₂)
    (hd : E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' : .sort (.imax l₁ l₂))
    (ih1 : RMotive ε₁ ε₂ εR Γ t₁ t₂ (.sort l₁))
    (ih2 : RMotive ε₁ ε₂ εR (Γ.snoc t₁) t₁' t₂' (.sort l₂))
    (ih3 : RMotive ε₁ ε₂ εR (Γ.snoc t₂) t₁' t₂' (.sort l₂)) :
    RMotive ε₁ ε₂ εR Γ (.forallE t₁ t₁') (.forallE t₂ t₂') (.sort (.imax l₁ l₂)) := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have s1₁ := soundness hdecl₁ hrule₁ hE h1 γ₁ hγ₁
  have s1₂ := soundness hdecl₂ hrule₂ hE h1 γ₂ hγ₂
  have sd₁ := soundness hdecl₁ hrule₁ hE hd γ₁ hγ₁
  have sd₂ := soundness hdecl₂ hrule₂ hE hd γ₂ hγ₂
  obtain ⟨e1, m1⟩ := ih1 γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  rw [wit_sort ε₁ ε₂ εR γ₁ γ₂ ρ _ s1₁.mem s1₂.mem] at m1
  constructor
  · simp only [tmR]
    rw [sd₁.eq, sd₂.eq, s1₁.eq, s1₂.eq, e1]
    refine Aczel.lam_congr fun f₁ _ => Aczel.lam_congr fun f₂ _ =>
      Aczel.pi_congr fun x₁ hx₁ => Aczel.pi_congr fun x₂ hx₂ => Aczel.pi_congr fun r hr => ?_
    rw [(ih3 _ _ _ (SemCtx.snoc hγ₁ hx₁) (SemCtx.snoc hγ₂ hx₂)
      (RelCtx.snoc ε₁ ε₂ εR hρ hr)).1]
  · rw [wit_sort ε₁ ε₂ εR γ₁ γ₂ ρ _ sd₁.mem sd₂.mem]
    simp only [tmR, relSet]
    refine aczel_lam_mem_pi fun f₁ hf₁ => aczel_lam_mem_pi fun f₂ hf₂ => ?_
    rw [Level.eval_imax, ← imax_three (l₁.eval ![]) (l₂.eval ![])]
    refine aczel_pi_mem_sort s1₁.mem fun x₁ hx₁ => aczel_pi_mem_sort s1₂.mem fun x₂ hx₂ =>
      aczel_pi_mem_sort (app_app_mem_relSet m1 hx₁ hx₂) fun r hr => ?_
    have hext := ih2 _ _ _ (SemCtx.snoc hγ₁ hx₁) (SemCtx.snoc hγ₂ hx₂)
      (RelCtx.snoc ε₁ ε₂ εR hρ hr)
    have s2₁ := soundness hdecl₁ hrule₁ hE h2 _ (SemCtx.snoc hγ₁ hx₁)
    have s2₂ := soundness hdecl₂ hrule₂ hE h2 _ (SemCtx.snoc hγ₂ hx₂)
    have m2 := hext.2
    rw [wit_sort ε₁ ε₂ εR _ _ _ _ s2₁.mem s2₂.mem] at m2
    exact app_app_mem_relSet m2 (aczel_app_mem_pi hf₁ hx₁) (aczel_app_mem_pi hf₂ hx₂)

/-- `constDF`, from `RelAtomRules.decl`. -/
theorem rcase_const {n : Nat} {Γ : Ctx ζ 0 0 n} {kind : ConstKind} {nlevels : Nat}
    (η : Head ζ (.const kind nlevels)) (ls : Fin nlevels → Level 0)
    (hdeclR : εR (.const η ls) ∈ wit ε₁ ε₂ εR ![] ![] ![] (E.get η).constType{ls}
      (ε₁ (.const η ls)) (ε₂ (.const η ls))) :
    RMotive ε₁ ε₂ εR Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed := by
  intro γ₁ γ₂ ρ _ _ _
  refine ⟨rfl, ?_⟩
  unfold wit at hdeclR ⊢
  rw [tmR_wkClosed]
  exact hdeclR

include hdecl₁ hrule₁ hdecl₂ hrule₂ hE in
/-- `delta`, from `RelAtomRules.delta`. -/
theorem rcase_delta {n : Nat} {Γ : Ctx ζ 0 0 n} {nlevels : Nat}
    {η : Head ζ (.const .def nlevels)} {ls : Fin nlevels → Level 0}
    (hdeltaR : εR (.const η ls) = tmR ε₁ ε₂ εR ![] ![] ![] (E.get η).defValue{ls})
    (hd : E[Γ] ⊢ .const η ls ≡ (E.get η).defValue{ls}.wkClosed :
      (E.get η).constType{ls}.wkClosed)
    (ihv : RMotive ε₁ ε₂ εR Γ (E.get η).defValue{ls}.wkClosed
      (E.get η).defValue{ls}.wkClosed (E.get η).constType{ls}.wkClosed) :
    RMotive ε₁ ε₂ εR Γ (.const η ls) (E.get η).defValue{ls}.wkClosed
      (E.get η).constType{ls}.wkClosed := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have heq : tmR ε₁ ε₂ εR γ₁ γ₂ ρ (.const η ls) =
      tmR ε₁ ε₂ εR γ₁ γ₂ ρ (E.get η).defValue{ls}.wkClosed := by
    rw [tmR_wkClosed]
    exact hdeltaR
  refine ⟨heq, ?_⟩
  rw [heq, (soundness hdecl₁ hrule₁ hE hd γ₁ hγ₁).eq, (soundness hdecl₂ hrule₂ hE hd γ₂ hγ₂).eq]
  exact (ihv γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2

include hdecl₁ hrule₁ hdecl₂ hrule₂ hE in
/-- `eta`. -/
theorem rcase_eta {n : Nat} {Γ : Ctx ζ 0 0 n} {e t : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)}
    (he : E[Γ] ⊢ e : .forallE t t')
    (hd : E[Γ] ⊢ .lam t (.app e.wk (.var (Fin.last n))) ≡ e : .forallE t t')
    (ihe : RMotive ε₁ ε₂ εR Γ e e (.forallE t t')) :
    RMotive ε₁ ε₂ εR Γ (.lam t (.app e.wk (.var (Fin.last n)))) e (.forallE t t') := by
  intro γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  have se₁ := soundness hdecl₁ hrule₁ hE he γ₁ hγ₁
  have se₂ := soundness hdecl₂ hrule₂ hE he γ₂ hγ₂
  have hm₀ := (ihe γ₁ γ₂ ρ hγ₁ hγ₂ hρ).2
  have hm := hm₀
  rw [wit_forallE ε₁ ε₂ εR γ₁ γ₂ ρ t t' se₁.mem se₂.mem] at hm
  have heq : tmR ε₁ ε₂ εR γ₁ γ₂ ρ (.lam t (.app e.wk (.var (Fin.last n)))) =
      tmR ε₁ ε₂ εR γ₁ γ₂ ρ e := by
    have hbody : ∀ x₁ x₂ r, tmR ε₁ ε₂ εR (Fin.snoc γ₁ x₁) (Fin.snoc γ₂ x₂) (Fin.snoc ρ r)
        (.app e.wk (.var (Fin.last n))) =
        Aczel.app (Aczel.app (Aczel.app (tmR ε₁ ε₂ εR γ₁ γ₂ ρ e) x₁) x₂) r := by
      intro x₁ x₂ r
      simp only [tmR, tmR_wk, Fin.snoc_last]
      simp!
    simp only [tmR] at hbody ⊢
    simp only [hbody]
    conv_rhs => rw [← aczel_lam_app hm]
    refine Aczel.lam_congr fun x₁ hx₁ => ?_
    have h1 := aczel_app_mem_pi hm hx₁
    conv_rhs => rw [← aczel_lam_app h1]
    refine Aczel.lam_congr fun x₂ hx₂ => ?_
    have h2 := aczel_app_mem_pi h1 hx₂
    exact aczel_lam_app h2
  refine ⟨heq, ?_⟩
  rw [heq, (soundness hdecl₁ hrule₁ hE hd γ₁ hγ₁).eq, (soundness hdecl₂ hrule₂ hE hd γ₂ hγ₂).eq]
  exact hm₀

end Cases

end NaturalModel.SetModel

namespace NaturalModel.SetModel

open Metalean ZFSet

universe u

variable {ζ : Sigs} (ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u})

/-! ## The relational abstraction theorem -/

section Main

variable {E : Env ζ} (hdecl₁ : SemDecls E ε₁ ![]) (hrule₁ : SemDeclRules E ε₁ ![])
  (hdecl₂ : SemDecls E ε₂ ![]) (hrule₂ : SemDeclRules E ε₂ ![]) (hE : EnvWF E)
  {εR} (hA : RelAtomRules ε₁ ε₂ εR E)

include hdecl₁ hrule₁ hdecl₂ hrule₂ hE hA

/-- **The abstraction theorem for the relational denotation**, under the atom rules. -/
theorem relSoundness {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) : RMotive ε₁ ε₂ εR Γ e₁ e₂ t := by
  suffices H : E[Γ] ⊢ e₁ ≡ e₂ : t → RMotive ε₁ ε₂ εR Γ e₁ e₂ t from H h
  induction h with
  | var => exact fun _ => rcase_var ε₁ ε₂ εR _
  | symm h ih => exact fun _ => rcase_symm ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE h (ih h)
  | trans h₁ h₂ ih₁ ih₂ => exact fun _ => rcase_trans ε₁ ε₂ εR (ih₁ h₁) (ih₂ h₂)
  | sortDF => exact fun _ => rcase_sort ε₁ ε₂ εR _
  | @constDF _ _ _ _ η ls _ _ _ => exact fun _ => rcase_const ε₁ ε₂ εR η ls (hA.decl η ls)
  | indDF hps his ihps ihis =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.inductiveRules _ _).ind
      (fun p => ihps p (hps p) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) fun i => ihis i (his i) γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  | ctorDF hps hfds hrecs _ _ _ ihps ihfds ihrecs _ _ _ =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.inductiveRules _ _).ctor
      (fun p => ihps p (hps p) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (fun f => ihfds f (hfds f) γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      fun f => ihrecs f (hrecs f) γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  | recrDF hallowed hps hms hmins his hmaj _ ihps ihms ihmins ihis ihmaj _ =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.inductiveRules _ _).recr hallowed
      (fun p => ihps p (hps p) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (fun s => ihms s (hms s) γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (fun s c => ihmins s c (hmins s c) γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (fun i => ihis i (his i) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (ihmaj hmaj γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | appDF _ _ hf ha _ _ _ ihf iha _ =>
    exact fun _ => rcase_app ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE hf ha (ihf hf) (iha ha)
  | lamDF ht _ _ he₁ he₂ iht _ _ ihe₁ ihe₂ =>
    exact fun hd => rcase_lam ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE ht hd (iht ht)
      (ihe₁ he₁) (ihe₂ he₂)
  | forallEDF h1 h2 h3 ih1 ih2 ih3 =>
    exact fun hd => rcase_forallE ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE h1 h2 hd (ih1 h1)
      (ih2 h2) (ih3 h3)
  | defeqDF ht he iht ihe => exact fun _ => rcase_defeq ε₁ ε₂ εR (iht ht) (ihe he)
  | beta _ _ _ he _ hr _ _ _ ihe _ ihr =>
    exact fun hd => rcase_beta ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE he hd (ihe he) (ihr hr)
  | zeta _ _ _ hr _ _ _ ihr =>
    exact fun hd => rcase_zeta ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE hd (ihr hr)
  | eta _ _ _ _ he _ _ _ _ ihe =>
    exact fun hd => rcase_eta ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE he hd (ihe he)
  | etaStruct h hps hmaj _ ihps ihmaj _ =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.inductiveRules _ _).etaStruct h
      (fun p => ihps p (hps p) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (ihmaj hmaj γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | proofIrrel hp hh₁ hh₂ ihp ih₁ ih₂ =>
    exact fun _ => rcase_proofIrrel ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE hp hh₁ hh₂ (ihp hp)
      (ih₁ hh₁) (ih₂ hh₂)
  | iota hallowed hps hms hmins hfds hrecs _ _ _ ihps ihms ihmins ihfds ihrecs _ _ _ =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.inductiveRules _ _).iota hallowed
      (fun p => ihps p (hps p) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (fun s => ihms s (hms s) γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (fun s c => ihmins s c (hmins s c) γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (fun f => ihfds f (hfds f) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) fun f => ihrecs f (hrecs f) γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  | quotDF hα hr ihα ihr =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.quotientRules _).quot
      (ihα hα γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (ihr hr γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | quotMkDF hα hr ha ihα ihr iha =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.quotientRules _).quotMk
      (ihα hα γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (ihr hr γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (iha ha γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | quotLiftDF hα hr hβ hf hh ha ihα ihr ihβ ihf ihh iha =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.quotientRules _).quotLift
      (ihα hα γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (ihr hr γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (ihβ hβ γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (ihf hf γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (ihh hh γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (iha ha γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | quotIndDF hα hr hβ hf ha _ ihα ihr ihβ ihf iha _ =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.quotientRules _).quotInd
      (ihα hα γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (ihr hr γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (ihβ hβ γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (ihf hf γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (iha ha γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | quotIota hα hr hβ hf hh ha hl hrr ihα ihr ihβ ihf ihh iha ihl ihrr =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.quotientRules _).quotIota
      (ihα hα γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (ihr hr γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (ihβ hβ γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (ihf hf γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (ihh hh γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (iha ha γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (ihl hl γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (ihrr hrr γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | @delta _ _ _ η ls _ _ hv _ ihv =>
    exact fun hd => rcase_delta ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (hA.delta η ls) hd (ihv hv)

end Main

end NaturalModel.SetModel
