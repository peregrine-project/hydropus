import NaturalModel.RelSound

open Metalean.OldSet

/-!
# Relational rules of the atoms with set-level premises

`RelInductiveRules` and `RelQuotRules` take as premises only the relational judgement
`RSem` of the arguments: equal relational denotations and a witness. They do not say that the
arguments have equal *set* denotations. The relational denotation of a type former applied to
term arguments is a relation whose domain is the set denotation of the type (`wit … (.sort l)` is
`relSet l ⟦T⟧₁ ⟦T⟧₂`), so it depends on the set denotations of its term arguments; for `Eq` the
domain of the relation of `Eq B x y` is `⟦Eq B x y⟧₁`, which is inhabited iff `⟦x⟧₁ = ⟦y⟧₁`. Two
arguments with the same relational denotation but different set denotations (variables `x₁`,
`x₂` with `ρ x₁ = ρ x₂`, `γ₁ x₁ ≠ γ₁ x₂`) then force the relational atom of `Eq` to be at the same
time a non-empty function (domain `verum`) and the empty one (domain `falsum`): the field `ind` of
`RelInductiveRules` is not satisfiable for an `Eq` block whose set atoms satisfy Metalean's rules,
when some type has two elements. The same holds for `Quot` (the carrier of the quotient depends on
the set denotation of the relation `r`).

The premises needed are available in the proof of the abstraction theorem: `relSoundness` assumes
Metalean's hypotheses for `ε₁` and `ε₂`, and Metalean's `soundness` gives the set-level judgements
of every premise. This file states the rules with the strengthened premises `RSemS` (`RSem` and
the two set-level judgements): `RelInductiveRulesS`, `RelQuotRulesS`, `RelAtomRulesS`, and proves
the abstraction theorem from them (`relSoundnessS`), by the induction of `relSoundness` with the premises of
the atom cases supplied by `rsemS_of`. `RelAtomRules → RelAtomRulesS` is immediate (`RelAtomRules.toS`),
so `relSoundnessS` generalises `relSoundness`.
-/

namespace NaturalModel.SetModel

open Metalean ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} (ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u})

/-- The relational judgement and the two set-level judgements. -/
def RSemS {n : Nat} (γ₁ γ₂ ρ : Fin n → ZFSet.{u}) (e₁ e₂ t : Expr ζ 0 n) : Prop :=
  RSem ε₁ ε₂ εR γ₁ γ₂ ρ e₁ e₂ t ∧ SemDefeq ε₁ ![] γ₁ e₁ e₂ t ∧ SemDefeq ε₂ ![] γ₂ e₁ e₂ t

structure RelInductiveRulesS
    {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level 0) : Prop where
  ind : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {s ps₁ ps₂ is₁ is₂},
    (∀ p, RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ p) (ps₂ p)
      (I.paramType ls ps₁ p)) →
    (∀ i, RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (is₁ i) (is₂ i)
      (I.indexType ls s ps₁ is₁ i)) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂)
      (.sort I.level{ls})
  ctor : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}}
      {s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂},
    (∀ p, RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ p) (ps₂ p)
      (I.paramType ls ps₁ p)) →
    (∀ f, RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (fds₁ f) (fds₂ f)
      (((I.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) →
    (∀ f, RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (recFds₁ f) (recFds₂ f)
      (((I.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁))) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (fun i => (I.ctors s c).targetIndex ls ps₁ fds₁ i))
  recr : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}}
      {s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂},
    I.RecAllowed l →
    (∀ p, RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ p) (ps₂ p)
      (I.paramType ls ps₁ p)) →
    (∀ s, RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (ms₁ s) (ms₂ s)
      (I.motiveType η ls ps₁ l s)) →
    (∀ s c, RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (mins₁ s c) (mins₂ s c)
      (I.caseFnType η ls ps₁ ms₁ s c)) →
    (∀ i, RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (is₁ i) (is₂ i)
      (I.indexType ls s ps₁ is₁ i)) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (maj₁) (maj₂)
      (.ind η s ls ps₁ is₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁)
  iota : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l ps ms mins s c fds recFds},
    I.LargeElim →
    (∀ p, RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (ps p) (ps p)
      (I.paramType ls ps p)) →
    (∀ s, RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (ms s) (ms s)
      (I.motiveType η ls ps l s)) →
    (∀ s c, RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (mins s c) (mins s c)
      (I.caseFnType η ls ps ms s c)) →
    (∀ f, RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (fds f) (fds f)
      (((I.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) →
    (∀ f, RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (recFds f) (recFds f)
      (((I.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (I.iotaLhs η ls l ps ms mins s c fds recFds)
      (I.iotaRhs η ls l ps ms mins s c fds recFds)
      (I.iotaType η ls ps ms s c fds recFds)
  etaStruct : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}}
      {s c ps is maj} (h : I.IsStructure s c),
    (∀ p, RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (ps p) (ps p) (I.paramType ls ps p)) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (maj) (maj)
      (.ind η s ls ps is) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (h.rebuildTerm η ls ps maj) (maj)
      (.ind η s ls ps is)

structure RelQuotRulesS
    (η : Head ζ .quot) (eqHead : Head ζ (.inductive Eq.sig)) : Prop where
  quot : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l α₁ α₂ r₁ r₂},
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (α₁) (α₂)
      (.sort l) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (r₁) (r₂)
      (Quot.relType α₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.quot η l α₁ r₁) (.quot η l α₂ r₂)
      (.sort (.max .one l))
  quotMk : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l α₁ α₂ r₁ r₂ a₁ a₂},
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (α₁) (α₂)
      (.sort l) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (r₁) (r₂)
      (Quot.relType α₁) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (a₁) (a₂)
      (α₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.quotMk η l α₁ r₁ a₁) (.quotMk η l α₂ r₂ a₂)
      (.quot η l α₁ r₁)
  quotLift : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂},
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (α₁) (α₂)
      (.sort l₁) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (r₁) (r₂)
      (Quot.relType α₁) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (β₁) (β₂)
      (.sort l₂) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (f₁) (f₂)
      (.forallE α₁ β₁.wk) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (h₁) (h₂)
      (Quot.compatType eqHead l₂ α₁ r₁ β₁ f₁) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (a₁) (a₂)
      (.quot η l₁ α₁ r₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁) (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂)
      (β₁)
  quotInd : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂},
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (α₁) (α₂)
      (.sort l) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (r₁) (r₂)
      (Quot.relType α₁) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (β₁) (β₂)
      (Quot.motiveType η l α₁ r₁) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (f₁) (f₂)
      (Quot.minorType η l α₁ r₁ β₁) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (a₁) (a₂)
      (.quot η l α₁ r₁) →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.quotInd η l α₁ r₁ β₁ f₁ a₁) (.quotInd η l α₂ r₂ β₂ f₂ a₂)
      (.app β₁ a₁)
  quotIota : ∀ {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l₁ l₂ α r β f h a},
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (α) (α)
      (.sort l₁) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (r) (r)
      (Quot.relType α) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (β) (β)
      (.sort l₂) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (f) (f)
      (.forallE α β.wk) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (h) (h)
      (Quot.compatType eqHead l₂ α r β f) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (a) (a)
      (α) →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a))
      (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) β →
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ (.app f a) (.app f a) β →
    RSem ε₁ ε₂ εR γ₁ γ₂ ρ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) (.app f a)
      (β)

structure RelAtomRulesS (E : Env ζ) : Prop where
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
    RelInductiveRulesS ε₁ ε₂ εR (E.get η).block η ls
  /-- The relational rules of each quotient. -/
  quotientRules : ∀ η : Head ζ .quot, RelQuotRulesS ε₁ ε₂ εR η (E.get η).eqHead


variable {ε₁ ε₂ εR} in
theorem RelAtomRules.toS {E : Env ζ} (h : RelAtomRules ε₁ ε₂ εR E) : RelAtomRulesS ε₁ ε₂ εR E where
  decl := h.decl
  delta := h.delta
  inductiveRules η ls := by
    have H := h.inductiveRules η ls
    exact ⟨fun hps his => H.ind (fun p => (hps p).1) (fun i => (his i).1),
      fun hps hfds hrec => H.ctor (fun p => (hps p).1) (fun f => (hfds f).1) (fun f => (hrec f).1),
      fun ha hps hms hmins his hmaj => H.recr ha (fun p => (hps p).1) (fun s => (hms s).1)
        (fun s c => (hmins s c).1) (fun i => (his i).1) hmaj.1,
      fun ha hps hms hmins hfds hrec => H.iota ha (fun p => (hps p).1) (fun s => (hms s).1)
        (fun s c => (hmins s c).1) (fun f => (hfds f).1) (fun f => (hrec f).1),
      fun hs hps hmaj => H.etaStruct hs (fun p => (hps p).1) hmaj.1⟩
  quotientRules η := by
    have H := h.quotientRules η
    exact ⟨fun a b => H.quot a.1 b.1, fun a b c => H.quotMk a.1 b.1 c.1,
      fun a b c d e f => H.quotLift a.1 b.1 c.1 d.1 e.1 f.1,
      fun a b c d e => H.quotInd a.1 b.1 c.1 d.1 e.1,
      fun a b c d e f g k => H.quotIota a.1 b.1 c.1 d.1 e.1 f.1 g.1 k.1⟩

section Premises

variable {E : Env ζ} (hdecl₁ : SemDecls E ε₁ ![]) (hrule₁ : SemDeclRules E ε₁ ![])
  (hdecl₂ : SemDecls E ε₂ ![]) (hrule₂ : SemDeclRules E ε₂ ![]) (hE : EnvWF E)

include hdecl₁ hrule₁ hdecl₂ hrule₂ hE

theorem rsemS_of {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}
    (ih : RMotive ε₁ ε₂ εR Γ e₁ e₂ t) (h : E[Γ] ⊢ e₁ ≡ e₂ : t) (γ₁ γ₂ ρ : Fin n → ZFSet.{u})
    (hγ₁ : ε₁[![]] ⊨ γ₁ : Γ) (hγ₂ : ε₂[![]] ⊨ γ₂ : Γ) (hρ : RelCtx ε₁ ε₂ εR Γ γ₁ γ₂ ρ) :
    RSemS ε₁ ε₂ εR γ₁ γ₂ ρ e₁ e₂ t :=
  ⟨ih γ₁ γ₂ ρ hγ₁ hγ₂ hρ, soundness hdecl₁ hrule₁ hE h γ₁ hγ₁,
    soundness hdecl₂ hrule₂ hE h γ₂ hγ₂⟩

end Premises

section Main

variable {E : Env ζ} (hdecl₁ : SemDecls E ε₁ ![]) (hrule₁ : SemDeclRules E ε₁ ![])
  (hdecl₂ : SemDecls E ε₂ ![]) (hrule₂ : SemDeclRules E ε₂ ![]) (hE : EnvWF E)
  {εR} (hA : RelAtomRulesS ε₁ ε₂ εR E)

include hdecl₁ hrule₁ hdecl₂ hrule₂ hE hA

/-- **The abstraction theorem from the relational atom rules with set-level premises.** -/
theorem relSoundnessS {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}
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
      (fun p => rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihps p (hps p)) (hps p) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) fun i => rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihis i (his i)) (his i) γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  | ctorDF hps hfds hrecs _ _ _ ihps ihfds ihrecs _ _ _ =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.inductiveRules _ _).ctor
      (fun p => rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihps p (hps p)) (hps p) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (fun f => rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihfds f (hfds f)) (hfds f) γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      fun f => rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihrecs f (hrecs f)) (hrecs f) γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  | recrDF hallowed hps hms hmins his hmaj _ ihps ihms ihmins ihis ihmaj _ =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.inductiveRules _ _).recr hallowed
      (fun p => rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihps p (hps p)) (hps p) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (fun s => rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihms s (hms s)) (hms s) γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (fun s c => rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihmins s c (hmins s c)) (hmins s c) γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (fun i => rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihis i (his i)) (his i) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihmaj hmaj) hmaj γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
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
      (fun p => rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihps p (hps p)) (hps p) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihmaj hmaj) hmaj γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | proofIrrel hp hh₁ hh₂ ihp ih₁ ih₂ =>
    exact fun _ => rcase_proofIrrel ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE hp hh₁ hh₂ (ihp hp)
      (ih₁ hh₁) (ih₂ hh₂)
  | iota hallowed hps hms hmins hfds hrecs _ _ _ ihps ihms ihmins ihfds ihrecs _ _ _ =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.inductiveRules _ _).iota hallowed
      (fun p => rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihps p (hps p)) (hps p) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (fun s => rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihms s (hms s)) (hms s) γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (fun s c => rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihmins s c (hmins s c)) (hmins s c) γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (fun f => rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihfds f (hfds f)) (hfds f) γ₁ γ₂ ρ hγ₁ hγ₂ hρ) fun f => rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihrecs f (hrecs f)) (hrecs f) γ₁ γ₂ ρ hγ₁ hγ₂ hρ
  | quotDF hα hr ihα ihr =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.quotientRules _).quot
      (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihα hα) hα γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihr hr) hr γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | quotMkDF hα hr ha ihα ihr iha =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.quotientRules _).quotMk
      (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihα hα) hα γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihr hr) hr γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (iha ha) ha γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | quotLiftDF hα hr hβ hf hh ha ihα ihr ihβ ihf ihh iha =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.quotientRules _).quotLift
      (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihα hα) hα γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihr hr) hr γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihβ hβ) hβ γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihf hf) hf γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihh hh) hh γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (iha ha) ha γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | quotIndDF hα hr hβ hf ha _ ihα ihr ihβ ihf iha _ =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.quotientRules _).quotInd
      (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihα hα) hα γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihr hr) hr γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihβ hβ) hβ γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihf hf) hf γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (iha ha) ha γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | quotIota hα hr hβ hf hh ha hl hrr ihα ihr ihβ ihf ihh iha ihl ihrr =>
    exact fun _ γ₁ γ₂ ρ hγ₁ hγ₂ hρ => (hA.quotientRules _).quotIota
      (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihα hα) hα γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihr hr) hr γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihβ hβ) hβ γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihf hf) hf γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihh hh) hh γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (iha ha) ha γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
      (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihl hl) hl γ₁ γ₂ ρ hγ₁ hγ₂ hρ) (rsemS_of ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (ihrr hrr) hrr γ₁ γ₂ ρ hγ₁ hγ₂ hρ)
  | @delta _ _ _ η ls _ _ hv _ ihv =>
    exact fun hd => rcase_delta ε₁ ε₂ εR hdecl₁ hrule₁ hdecl₂ hrule₂ hE (hA.delta η ls) hd (ihv hv)

end Main

end NaturalModel.SetModel
