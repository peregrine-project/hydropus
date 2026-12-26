import NaturalModel.Norm.NFA

/-!
# Neutral and normal forms, renamings, the glued predicate's signature

Normal forms are a subset of Metalean's `Expr` at closed levels (`ℓ = 0`), typed by a context
`Γ` and a type, by two mutual predicates:

* `Ne E Γ e A`: `e` is a neutral of type `A`: a variable, an opaque constant, an application of a
  neutral to a normal argument, a recursor of a block whose level is not `0` and which has no
  structure constructor, on a neutral major, with normal parameters, motives, minors and indices;
  the projection of a neutral of a structure type (`proj`); a large elimination of a
  proposition without structure constructor on the marker of the proposition (`recrP`);
  `conv` closes `Ne` under conversion of the type.
* `Nf E Γ e A`: `e` is normal at `A`: η-long at Π (`lam`) and at structures (a term of a
  structure type is a constructor; the rule `ne` excludes structure types and propositions);
  a proof is the marker `marker E Γ p` of its proposition `p` (an inhabited one, so that normal
  forms in a well-formed context are typed at their types); types are sorts, Π-types,
  inductive types with normal parameters and indices, and neutral types; `conv` closes `Nf`
  under conversion of the type.

The marker is the typed proof-irrelevant marker of Abel–Coquand–Pagano (LMCS 2011): Metalean's
`Expr` has no marker constructor, so the marker of `p` is a chosen proof of `p`
(`Classical.epsilon`); `marker_typed` types it.

Renamings are typed by `TRen E Δ Γ ρ` (`Δ ⊢ ρ : Γ`); their action is substitution by variables
(`renS`), and typing is preserved through Metalean's `Defeq.substitution` (`TRen.defeq`).

`Glue E` is the signature of the Kripke glued predicate (Coquand, TCS 777, 2019): for each
context `Δ` a relation on `Δ ⊢ t : T`, saturated under `≡` of terms and types, stable under typed
renamings, with `reflect` (well-typed neutrals are in it) and `reify` (its members are `≡` to
normal forms).-/

namespace NaturalModel.Norm

open Metalean

variable {ζ : Sigs}

/-! ## Renamings -/

/-- The substitution of a renaming. -/
def renS {m n : Nat} (ρ : Ren m n) : Subst ζ 0 m n := fun v => .var (ρ v)

/-- The action of a renaming on an expression. -/
abbrev ren {m n : Nat} (ρ : Ren m n) (e : Expr ζ 0 m) : Expr ζ 0 n := e.subst (renS ρ)

/-- A typed renaming `Δ ⊢ ρ : Γ`. -/
structure TRen (E : Env ζ) {m n : Nat} (Δ : Ctx ζ 0 0 n) (Γ : Ctx ζ 0 0 m) (ρ : Ren m n) :
    Prop where
  wf : E[Δ] ⊢ ok
  get : ∀ v, Δ.get (ρ v) = ren ρ (Γ.get v)

theorem TRen.substWF {E : Env ζ} {m n : Nat} {Δ : Ctx ζ 0 0 n} {Γ : Ctx ζ 0 0 m} {ρ : Ren m n}
    (h : TRen E Δ Γ ρ) : E[Δ] ⊢ renS ρ ⊣ Γ := fun v => by
  show E[Δ] ⊢ .var (ρ v) : (Γ.get v).subst (renS ρ)
  rw [show (Γ.get v).subst (renS ρ) = ren ρ (Γ.get v) from rfl, ← h.get v]
  exact h.wf.var _

/-- Typed renamings preserve the judgement. -/
theorem TRen.defeq {E : Env ζ} {m n : Nat} {Δ : Ctx ζ 0 0 n} {Γ : Ctx ζ 0 0 m} {ρ : Ren m n}
    (h : TRen E Δ Γ ρ) {e₁ e₂ t : Expr ζ 0 m} (d : E[Γ] ⊢ e₁ ≡ e₂ : t) :
    E[Δ] ⊢ ren ρ e₁ ≡ ren ρ e₂ : ren ρ t :=
  d.substitution h.substWF

theorem renS_id {n : Nat} : (renS (Ren.id : Ren n n) : Subst ζ 0 n n) = Subst.id := rfl

/-- The identity renaming. -/
theorem TRen.id {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) :
    TRen E Γ Γ Ren.id where
  wf := hΓ
  get v := by simp [ren, renS_id, Ren.id]

/-! ## The marker -/

/-- The marker of the proposition `p`: a chosen proof. -/
noncomputable def marker (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (p : Expr ζ 0 n) : Expr ζ 0 n :=
  haveI : Nonempty (Expr ζ 0 n) := ⟨.prop⟩
  Classical.epsilon fun h => E[Γ] ⊢ h : p

theorem marker_typed {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} {p h : Expr ζ 0 n}
    (hh : E[Γ] ⊢ h : p) : E[Γ] ⊢ marker E Γ p : p :=
  haveI : Nonempty (Expr ζ 0 n) := ⟨.prop⟩
  Classical.epsilon_spec (p := fun h => E[Γ] ⊢ h : p) ⟨h, hh⟩

/-! ## Neutral and normal forms -/

mutual

/-- Neutral forms with their types. -/
inductive Ne (E : Env ζ) : {n : Nat} → Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop
  | var {n : Nat} {Γ : Ctx ζ 0 0 n} (v : Var n) : Ne E Γ (.var v) (Γ.get v)
  | opaque {n k : Nat} {Γ : Ctx ζ 0 0 n} (η : Head ζ (.const .opaque k)) (ls : Fin k → Level 0) :
      Ne E Γ (.const η ls) (E.get η).constType{ls}.wkClosed
  | app {n : Nat} {Γ : Ctx ζ 0 0 n} {f a A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)} :
      Ne E Γ f (.forallE A B) → Nf E Γ a A → Ne E Γ (.app f a) (B.inst a)
  | recr {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
      {ms : Fin ι.nsorts → Expr ζ 0 n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
      {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n} :
      (∀ c, ¬ (E.get η).block.IsStructure s c) →
      (E.get η).block.level{ls} ≠ .zero →
      (∀ p, Nf E Γ (ps p) ((E.get η).block.paramType ls ps p)) →
      (∀ s', Nf E Γ (ms s') ((E.get η).block.motiveType η ls ps l s')) →
      (∀ s' c, Nf E Γ (mins s' c) ((E.get η).block.caseFnType η ls ps ms s' c)) →
      (∀ i, Nf E Γ (is i) ((E.get η).block.indexType ls s ps is i)) →
      Ne E Γ maj (.ind η s ls ps is) →
      Ne E Γ (.recr η s ls l ps ms mins is maj) (Inductive.motiveResult (ms s) is maj)
  /-- The projection of a neutral of a structure type of a block whose level is not `0`
  (Metalean's projections are recursors of the structure). A normal form at a structure type is
  a constructor (`Nf.ctor`), and the normal form of a neutral there is the constructor applied
  to these projections (η for structures). -/
  | proj {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
      {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
      (h : (E.get η).block.IsStructure s c) (f : Fin (ι.ctors s c).nfields) :
      (E.get η).block.level{ls} ≠ .zero →
      (∀ p, Nf E Γ (ps p) ((E.get η).block.paramType ls ps p)) →
      Ne E Γ maj (.ind η s ls ps is) →
      Ne E Γ (h.projTerm η ls ps f maj) (h.projType η ls ps f maj)
  /-- A large elimination (motive of level other than `0`) of a proposition of a block that has
  no structure constructor (an empty proposition such as `False`) on a proof: the major is the
  marker of its proposition, an inhabited one. -/
  | recrP {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
      {ms : Fin ι.nsorts → Expr ζ 0 n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
      {is : Fin (ι.nindices s) → Expr ζ 0 n} {h : Expr ζ 0 n} :
      (∀ c, ¬ (E.get η).block.IsStructure s c) →
      (E.get η).block.level{ls} = .zero → l ≠ .zero →
      (∀ p, Nf E Γ (ps p) ((E.get η).block.paramType ls ps p)) →
      (∀ s', Nf E Γ (ms s') ((E.get η).block.motiveType η ls ps l s')) →
      (∀ s' c, Nf E Γ (mins s' c) ((E.get η).block.caseFnType η ls ps ms s' c)) →
      (∀ i, Nf E Γ (is i) ((E.get η).block.indexType ls s ps is i)) →
      E[Γ] ⊢ h : .ind η s ls ps is →
      Ne E Γ (.recr η s ls l ps ms mins is (marker E Γ (.ind η s ls ps is)))
        (Inductive.motiveResult (ms s) is (marker E Γ (.ind η s ls ps is)))
  /-- Conversion of the type. Without it a variable whose type is `≡` to a Π-type but not
  syntactically one (a β-redex or a definition) heads no neutral application. -/
  | conv {n : Nat} {Γ : Ctx ζ 0 0 n} {e A A' : Expr ζ 0 n} {l : Level 0} :
      Ne E Γ e A → E[Γ] ⊢ A ≡ A' : .sort l → Ne E Γ e A'

/-- Normal forms at their types. -/
inductive Nf (E : Env ζ) : {n : Nat} → Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop
  /-- A neutral at an inductive type of a block whose level is not `0` and which has no
  structure constructor. -/
  | neInd {n : Nat} {Γ : Ctx ζ 0 0 n} {e : Expr ζ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
      {is : Fin (ι.nindices s) → Expr ζ 0 n} :
      (∀ c, ¬ (E.get η).block.IsStructure s c) → (E.get η).block.level{ls} ≠ .zero →
      Ne E Γ e (.ind η s ls ps is) → Nf E Γ e (.ind η s ls ps is)
  /-- A neutral type. -/
  | neSort {n : Nat} {Γ : Ctx ζ 0 0 n} {e : Expr ζ 0 n} {l : Level 0} :
      Ne E Γ e (.sort l) → Nf E Γ e (.sort l)
  /-- A neutral at a neutral type that is not a proposition. -/
  | neNe {n : Nat} {Γ : Ctx ζ 0 0 n} {e A : Expr ζ 0 n} {l : Level 0} :
      l ≠ .zero → Ne E Γ A (.sort l) → Ne E Γ e A → Nf E Γ e A
  | sort {n : Nat} {Γ : Ctx ζ 0 0 n} (l : Level 0) : Nf E Γ (.sort l) (.sort (.succ l))
  | pi {n : Nat} {Γ : Ctx ζ 0 0 n} {A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0} :
      Nf E Γ A (.sort l₁) → Nf E (Γ.snoc A) B (.sort l₂) →
      Nf E Γ (.forallE A B) (.sort (.imax l₁ l₂))
  /-- η-long at Π: a λ whose body is normal; not a proof (the codomain is not a proposition). -/
  | lam {n : Nat} {Γ : Ctx ζ 0 0 n} {A : Expr ζ 0 n} {b B : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0} :
      Nf E Γ A (.sort l₁) → E[Γ.snoc A] ⊢ B : .sort l₂ → l₂ ≠ .zero →
      Nf E (Γ.snoc A) b B → Nf E Γ (.lam A b) (.forallE A B)
  | ind {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
      {is : Fin (ι.nindices s) → Expr ζ 0 n} :
      (∀ p, Nf E Γ (ps p) ((E.get η).block.paramType ls ps p)) →
      (∀ i, Nf E Γ (is i) ((E.get η).block.indexType ls s ps is i)) →
      Nf E Γ (.ind η s ls ps is) (.sort (E.get η).block.level{ls})
  /-- A constructor of a block whose level is not `0` (η-long at structures: the only normal
  forms of a structure type). -/
  | ctor {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
      {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
      {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n} :
      (E.get η).block.level{ls} ≠ .zero →
      (∀ p, Nf E Γ (ps p) ((E.get η).block.paramType ls ps p)) →
      (∀ f, Nf E Γ (fds f) ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) →
      (∀ f, Nf E Γ (recFds f) ((((E.get η).block.ctors s c).recursive f).instantiatedType
        η ls ps (Fin.append ps fds))) →
      Nf E Γ (.ctor η s c ls ps fds recFds)
        (.ind η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fds))
  /-- A proof is the marker of its (normal, inhabited) proposition. -/
  | marker {n : Nat} {Γ : Ctx ζ 0 0 n} {p h : Expr ζ 0 n} :
      Nf E Γ p .prop → E[Γ] ⊢ h : p → Nf E Γ (marker E Γ p) p
  /-- Conversion of the type. -/
  | conv {n : Nat} {Γ : Ctx ζ 0 0 n} {e A A' : Expr ζ 0 n} {l : Level 0} :
      Nf E Γ e A → E[Γ] ⊢ A ≡ A' : .sort l → Nf E Γ e A'

end

/-! ## The signature of the Kripke glued predicate -/

/-- The signature of the glued predicate of normalization: for each context `Δ` a relation `R Δ T
t` on `Δ ⊢ t : T`, saturated, stable under typed renamings, with `reflect` (in well-formed
contexts: typing does not imply that the context is well formed) and `reify`. No set
component. `Norm1` constructs an instance over `NFAEnv` environments (by induction on types, at
sorts by induction on closed levels). -/
structure Glue (E : Env ζ) where
  R : {n : Nat} → Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop
  typed {n : Nat} {Δ : Ctx ζ 0 0 n} {T t : Expr ζ 0 n} : R Δ T t → E[Δ] ⊢ t : T
  sat {n : Nat} {Δ : Ctx ζ 0 0 n} {T t t' : Expr ζ 0 n} : R Δ T t → E[Δ] ⊢ t ≡ t' : T → R Δ T t'
  satTy {n : Nat} {Δ : Ctx ζ 0 0 n} {T T' t : Expr ζ 0 n} {l : Level 0} :
    R Δ T t → E[Δ] ⊢ T ≡ T' : .sort l → R Δ T' t
  mono {m n : Nat} {Γ : Ctx ζ 0 0 m} {Δ : Ctx ζ 0 0 n} {ρ : Ren m n} {T t : Expr ζ 0 m} :
    R Γ T t → TRen E Δ Γ ρ → R Δ (ren ρ T) (ren ρ t)
  reflect {n : Nat} {Δ : Ctx ζ 0 0 n} {T e : Expr ζ 0 n} {l : Level 0} :
    E[Δ] ⊢ ok → E[Δ] ⊢ T : .sort l → Ne E Δ e T → E[Δ] ⊢ e : T → R Δ T e
  reify {n : Nat} {Δ : Ctx ζ 0 0 n} {T t : Expr ζ 0 n} :
    R Δ T t → ∃ v, Nf E Δ v T ∧ E[Δ] ⊢ t ≡ v : T

/-- The fundamental lemma of a glued predicate: every typed term is in it at the identity
substitution (the closing statement of `Norm1`, from which existence of normal forms follows by
`reify`). -/
def Glue.Fundamental {E : Env ζ} (G : Glue E) : Prop :=
  ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (t T : Expr ζ 0 n), E[Γ] ⊢ ok → E[Γ] ⊢ t : T → G.R Γ T t

/-- A glued predicate with the fundamental lemma gives normal forms. -/
theorem Glue.normalize {E : Env ζ} (G : Glue E) (hG : G.Fundamental) {n : Nat}
    {Γ : Ctx ζ 0 0 n} {t T : Expr ζ 0 n} (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ t : T) :
    ∃ v, Nf E Γ v T ∧ E[Γ] ⊢ t ≡ v : T :=
  G.reify (hG Γ t T hΓ ht)

end NaturalModel.Norm
