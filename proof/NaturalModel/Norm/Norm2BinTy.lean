import NaturalModel.Norm.Norm2WhnfX
import MetaleanExt.Compat.Syntax.Structure.Projection
import MetaleanExt.Compat.Typing.Inversion
import NaturalModel.Norm.Norm1BinTy
import NaturalModel.Norm.NonVacuity

/-!
# The binary relation at inductive types

the binary relation `TyBU` (`Norm1BinTy.lean`) with two cases for the inductive types of a
block, over weak-head reduction with recursors and structure η at the major of a recursor
(`WHRedX`, `Norm2WhnfX.lean`):

* `ind`: the type reduces to `.ind η s ls ps is`, a block of level other than `0` without a
  structure constructor. Related elements (`IndEl`) reduce to constructors of the block with the
  same sort and constructor, whose ordinary fields are related at the field types and whose
  recursive fields are related (an inductive predicate: the relation of the block is the least
  fixed point), or they reduce to neutrals with comparable spines (`NeRX`, recursor heads
  allowed).
* `struct`: the type reduces to a structure type of a block of level other than `0`; related
  elements are those whose projections are related at the field types (η for structures).

A field type `((ctors s c).ordinary f).type{ls}.subst (Fin.append ps prefix)` depends on the
earlier fields. Its element relation `PF Δ ρ s c fds f` is given at every typed renaming `ρ` and
for every vector `fds` whose earlier fields are related to themselves (`PreRel`), and it respects
related earlier fields (as the codomain of `pi` respects related arguments). A constructor case
of `IndEl` records that the fields of its left side are related to themselves, which gives the
field types' relations without a symmetry argument.

Proved here for `TyB2U` and `TyB2`, every case included: typing of related elements,
determinism of the element relation (`TyB2U.det`), symmetry and transitivity (`TyB2U.per`),
stability under typed renamings (`TyB2U.mono`), cumulativity, weak-head expansion of types and
elements (`TyB2U.headTy`, `TyB2U.head`; at a structure through the projections, which reduce
with the major), reflection of comparable neutrals (`TyB2U.reflect`; at a structure through
the projections of the neutrals, `NeRX.proj`). Witness: the relation at `Nat` (`tyB2_nat`).
-/

namespace NaturalModel.Norm

open Metalean Relation

variable {ζ : Sigs}

/-! ## Weak-head compatibility of types with recursor heads -/

/-- The weak-head normal forms of two types exist and, when one is neutral, have comparable
spines. -/
def NeCompat2 (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' : Expr ζ 0 n) : Prop :=
  ∃ w w', E ⊢ A ⤳ₓ* w ∧ WhnfX E w ∧ E ⊢ A' ⤳ₓ* w' ∧ WhnfX E w' ∧ (IsNeX E w ∨ IsNeX E w' → NeEqX E Γ w w')

section
variable {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n}

theorem NeCompat2.symm {A A' : Expr ζ 0 n} (h : NeCompat2 E Γ A A') : NeCompat2 E Γ A' A := by
  obtain ⟨w, w', h1, h2, h3, h4, h5⟩ := h
  exact ⟨w', w, h3, h4, h1, h2, fun h => (h5 h.symm).symm⟩

theorem NeCompat2.trans (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {A A' A'' : Expr ζ 0 n}
    (h : NeCompat2 E Γ A A') (h' : NeCompat2 E Γ A' A'') : NeCompat2 E Γ A A'' := by
  obtain ⟨w, w', h1, h2, h3, h4, h5⟩ := h
  obtain ⟨u, u', g1, g2, g3, g4, g5⟩ := h'
  have := WhNfX.det h4 g2 h3 g1
  subst this
  refine ⟨w, u', h1, h2, g3, g4, fun hn => ?_⟩
  rcases hn with hn | hn
  · have e1 := h5 (.inl hn)
    exact e1.trans hE hΓ (g5 (.inl e1.isNe.2))
  · have e2 := g5 (.inr hn)
    exact (h5 (.inr e2.isNe.1)).trans hE hΓ e2

end

/-! ## The element relation of a block -/

/-- Relations of the ordinary fields of the constructors of a block, given the vector of fields
(only the earlier fields matter). -/
abbrev FRel (ζ : Sigs) (ι : IndSig) (n : Nat) : Type :=
  (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (Fin (ι.ctors s c).nfields → Expr ζ 0 n) →
    Fin (ι.ctors s c).nfields → Expr ζ 0 n → Expr ζ 0 n → Prop

/-- Kripke families of field relations over the typed renamings out of a context of length
`n`. -/
abbrev KFRel (ζ : Sigs) (ι : IndSig) (n : Nat) : Type :=
  ∀ {m : Nat}, Ctx ζ 0 0 m → Ren n m → FRel ζ ι m

/-- The fields before `f` of `fds` and `fds'` are related. -/
def PreRel {ι : IndSig} {n : Nat} (PF : FRel ζ ι n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fds fds' : Fin (ι.ctors s c).nfields → Expr ζ 0 n) (f : Fin (ι.ctors s c).nfields) : Prop :=
  ∀ g : Fin (ι.ctors s c).nfields, g.val < f.val → PF s c fds g (fds g) (fds' g)

/-- The field type of the ordinary field `f` of the constructor `c`, at the parameters `ps` and
the fields `fds` (only the earlier fields occur). -/
abbrev fieldTy (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) {n : Nat} (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n) (f : Fin (ι.ctors s c).nfields) :
    Expr ζ 0 n :=
  (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
    (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))

/-- Related elements of the sort `s` of a block (without structure constructor): constructors of
the sort with the same constructor and related ordinary and recursive fields (the fields of the
left side related to themselves; recursive fields `≡` and related at their target sorts), or
comparable neutrals. -/
inductive IndEl (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (PF : FRel ζ ι n) :
    Fin ι.nsorts → Expr ζ 0 n → Expr ζ 0 n → Prop
  | ctor {s : Fin ι.nsorts} {t t' : Expr ζ 0 n} {c : Fin (ι.nctors s)}
      {ps₁ ps₂ : Fin ι.nparams → Expr ζ 0 n} {fds fds' : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
      {recFds recFds' : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n} :
      E ⊢ t ⤳ₓ* .ctor η s c ls ps₁ fds recFds → E ⊢ t' ⤳ₓ* .ctor η s c ls ps₂ fds' recFds' →
      (∀ f, PF s c fds f (fds f) (fds f)) → (∀ f, PF s c fds f (fds f) (fds' f)) →
      (∀ f, ∃ A, E[Γ] ⊢ recFds f ≡ recFds' f : A) →
      (∀ f, IndEl E Γ η ls PF ((ι.ctors s c).recursiveTarget f) (recFds f) (recFds' f)) →
      IndEl E Γ η ls PF s t t'
  | ne {s : Fin ι.nsorts} {t t' : Expr ζ 0 n} : NeRX E Γ t t' → IndEl E Γ η ls PF s t t'

/-- Related elements of a structure: related projections (the projections of the left side
related to themselves). -/
def StructEl (E : Env ζ) {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} (h : (E.get η).block.IsStructure s c) (ls : Fin ι.nlevels → Level 0)
    (ps : Fin ι.nparams → Expr ζ 0 n) (PF : FRel ζ ι n) (t t' : Expr ζ 0 n) : Prop :=
  (∀ f, PF s c (fun g => h.projTerm η ls ps g t) f (h.projTerm η ls ps f t)
    (h.projTerm η ls ps f t)) ∧
  ∀ f, PF s c (fun g => h.projTerm η ls ps g t) f (h.projTerm η ls ps f t)
    (h.projTerm η ls ps f t')

/-! ## The relation -/

/-- Binary reducible types below the universe bound `K`, with inductive types. -/
inductive TyB2U (E : Env ζ) (K : Nat) (U : URel ζ K) :
    ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → (Expr ζ 0 n → Expr ζ 0 n → Prop) → Prop
  /-- A proposition; its elements are its proofs, all related. -/
  | prop {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop} :
      E[Γ] ⊢ T : .prop → (∀ t t', P t t' ↔ E[Γ] ⊢ t ≡ t' : T) → TyB2U E K U Γ T P
  /-- A neutral type at a level other than `0`. -/
  | ne {n : Nat} {Γ : Ctx ζ 0 0 n} {T e : Expr ζ 0 n} {l : Level 0}
      {P : Expr ζ 0 n → Expr ζ 0 n → Prop} :
      l ≠ .zero → E[Γ] ⊢ T : .sort l → E ⊢ T ⤳ₓ* e → IsNeX E e →
      (∀ t t', P t t' ↔ E[Γ] ⊢ t ≡ t' : T ∧ NeRX E Γ t t') → TyB2U E K U Γ T P
  /-- A universe below the bound. -/
  | univ {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} (l : Level 0) (hl : lev l < K)
      {P : Expr ζ 0 n → Expr ζ 0 n → Prop} :
      E[Γ] ⊢ T : .sort (.succ l) → E ⊢ T ⤳ₓ* .sort l →
      (∀ A A', P A A' ↔ E[Γ] ⊢ A ≡ A' : T ∧ U l hl Γ A A' ∧ NeCompat2 E Γ A A') →
      TyB2U E K U Γ T P
  /-- A Π-type whose codomain is not a proposition. -/
  | pi {n : Nat} {Γ : Ctx ζ 0 0 n} {T A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0}
      {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (PA : KRel ζ n) (PB : KRel2 ζ n) :
      l₂ ≠ .zero → E[Γ] ⊢ T : .sort (.imax l₁ l₂) → E ⊢ T ⤳ₓ* .forallE A B →
      E[Γ] ⊢ A : .sort l₁ → E[Γ.snoc A] ⊢ B : .sort l₂ →
      (∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Δ Γ ρ →
        TyB2U E K U Δ (ren ρ A) (PA Δ ρ)) →
      (∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m) (a a' : Expr ζ 0 m), TRen E Δ Γ ρ →
        PA Δ ρ a a' → TyB2U E K U Δ (cod B ρ a) (PB Δ ρ a)) →
      (∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m) (a a' : Expr ζ 0 m), TRen E Δ Γ ρ →
        PA Δ ρ a a' → ∀ t t', PB Δ ρ a t t' ↔ PB Δ ρ a' t t') →
      (∀ f f', P f f' ↔ E[Γ] ⊢ f ≡ f' : T ∧ ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m)
        (a a' : Expr ζ 0 m), TRen E Δ Γ ρ → PA Δ ρ a a' →
          PB Δ ρ a (.app (ren ρ f) a) (.app (ren ρ f') a')) →
      TyB2U E K U Γ T P
  /-- An inductive type of a block of level other than `0` without structure constructor. -/
  | ind {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
      {is : Fin (ι.nindices s) → Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop}
      (PF : KFRel ζ ι n) :
      (∀ s' c, ¬ (E.get η).block.IsStructure s' c) → (E.get η).block.level{ls} ≠ .zero →
      E[Γ] ⊢ T : .sort (E.get η).block.level{ls} → E ⊢ T ⤳ₓ* .ind η s ls ps is →
      (∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Δ Γ ρ →
        ∀ s' c f (fds : Fin (ι.ctors s' c).nfields → Expr ζ 0 m), PreRel (PF Δ ρ) s' c fds fds f →
          TyB2U E K U Δ (fieldTy E η s' c ls (fun p => ren ρ (ps p)) fds f)
            (PF Δ ρ s' c fds f)) →
      (∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Δ Γ ρ →
        ∀ s' c f (fds fds' : Fin (ι.ctors s' c).nfields → Expr ζ 0 m),
          PreRel (PF Δ ρ) s' c fds fds' f →
          ∀ t t', PF Δ ρ s' c fds f t t' ↔ PF Δ ρ s' c fds' f t t') →
      (∀ t t', P t t' ↔ E[Γ] ⊢ t ≡ t' : T ∧ IndEl E Γ η ls (PF Γ Ren.id) s t t') →
      TyB2U E K U Γ T P
  /-- A structure type of a block of level other than `0`: η. -/
  | struct {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0}
      {ps : Fin ι.nparams → Expr ζ 0 n} {is : Fin (ι.nindices s) → Expr ζ 0 n}
      {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : (E.get η).block.IsStructure s c)
      (PF : KFRel ζ ι n) :
      (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
      (E.get η).block.level{ls} ≠ .zero →
      E[Γ] ⊢ T : .sort (E.get η).block.level{ls} → E ⊢ T ⤳ₓ* .ind η s ls ps is →
      (∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Δ Γ ρ →
        ∀ f (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 m), PreRel (PF Δ ρ) s c fds fds f →
          TyB2U E K U Δ (fieldTy E η s c ls (fun p => ren ρ (ps p)) fds f)
            (PF Δ ρ s c fds f)) →
      (∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Δ Γ ρ →
        ∀ f (fds fds' : Fin (ι.ctors s c).nfields → Expr ζ 0 m),
          PreRel (PF Δ ρ) s c fds fds' f →
          ∀ t t', PF Δ ρ s c fds f t t' ↔ PF Δ ρ s c fds' f t t') →
      (∀ t t', P t t' ↔ E[Γ] ⊢ t ≡ t' : T ∧ StructEl E η h ls ps (PF Γ Ren.id) t t') →
      TyB2U E K U Γ T P

/-- Binary reducible types with inductive types: `TyB2U` whose universes relate types reducible
at the bound `lev l` at every typed renaming, with one element relation. -/
def TyB2 (E : Env ζ) (K : Nat) : ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n →
    (Expr ζ 0 n → Expr ζ 0 n → Prop) → Prop :=
  TyB2U E K fun l _ {n} Γ A A' => ∀ ⦃m : Nat⦄ (Δ : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Δ Γ ρ →
    ∃ P, TyB2 E (lev l) Δ (ren ρ A) P ∧ TyB2 E (lev l) Δ (ren ρ A') P
termination_by K

/-- The relation of the universe `sort l`. -/
def UnivB2 (E : Env ζ) (l : Level 0) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' : Expr ζ 0 n) : Prop :=
  ∀ ⦃m : Nat⦄ (Δ : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Δ Γ ρ →
    ∃ P, TyB2 E (lev l) Δ (ren ρ A) P ∧ TyB2 E (lev l) Δ (ren ρ A') P

theorem TyB2_eq (E : Env ζ) (K : Nat) {n : Nat} (Γ : Ctx ζ 0 0 n) (T : Expr ζ 0 n)
    (P : Expr ζ 0 n → Expr ζ 0 n → Prop) :
    TyB2 E K Γ T P = TyB2U E K (fun l _ {_} Γ A A' => UnivB2 E l Γ A A') Γ T P := by
  rw [TyB2]; rfl

/-! ## Typing -/

section
variable {E : Env ζ} {K : Nat} {U : URel ζ K}

/-- Related elements are `≡` at the type. -/
theorem TyB2U.typed {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2U E K U Γ T P) {t t' : Expr ζ 0 n}
    (ht : P t t') : E[Γ] ⊢ t ≡ t' : T := by
  cases h with
  | prop _ hP => exact (hP t t').1 ht
  | ne _ _ _ _ hP => exact ((hP t t').1 ht).1
  | univ l hl _ _ hP => exact ((hP t t').1 ht).1
  | pi PA PB _ _ _ _ _ _ _ _ hP => exact ((hP t t').1 ht).1
  | ind PF _ _ _ _ _ _ hP => exact ((hP t t').1 ht).1
  | struct h PF _ _ _ _ _ _ hP => exact ((hP t t').1 ht).1

/-- A reducible type is a type. -/
theorem TyB2U.isType {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2U E K U Γ T P) : E[Γ] ⊢ T typ := by
  cases h with
  | prop hT _ => exact ⟨_, hT⟩
  | ne _ hT _ _ _ => exact ⟨_, hT⟩
  | univ l hl hT _ _ => exact ⟨_, hT⟩
  | pi PA PB _ hT _ _ _ _ _ _ _ => exact ⟨_, hT⟩
  | ind PF _ _ hT _ _ _ _ => exact ⟨_, hT⟩
  | struct h PF _ _ hT _ _ _ _ => exact ⟨_, hT⟩

end

/-! ## Cumulativity -/

theorem TyB2.cumul {E : Env ζ} {K K' : Nat} (hK : K ≤ K') {n : Nat} {Γ : Ctx ζ 0 0 n}
    {T : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ T P) :
    TyB2 E K' Γ T P := by
  rw [TyB2_eq] at h ⊢
  induction h with
  | prop hT hP => exact .prop hT hP
  | ne hl hT hTe he hP => exact .ne hl hT hTe he hP
  | univ l hl hT hTs hP => exact .univ l (by omega) hT hTs hP
  | pi PA PB hl hT hTp hA hB _ _ hresp hP ihA ihB =>
    exact .pi PA PB hl hT hTp hA hB ihA ihB hresp hP
  | ind PF hns hl hT hTi _ hresp hP ih => exact .ind PF hns hl hT hTi ih hresp hP
  | struct h PF hps hl hT hTi _ hresp hP ih => exact .struct h PF hps hl hT hTi ih hresp hP

/-! ## Field vectors -/

/-- Strong induction over the fields. -/
theorem fin_strong {N : Nat} {Q : Fin N → Prop}
    (h : ∀ f, (∀ g : Fin N, g.val < f.val → Q g) → Q f) : ∀ f, Q f := by
  suffices H : ∀ k (f : Fin N), f.val = k → Q f from fun f => H f.val f rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f hf
    subst hf
    exact h f fun g hg => ih g.val hg g rfl

section
variable {E : Env ζ}

/-- Two families of field relations that agree whenever the earlier fields are related to
themselves in both agree at every field of a vector whose fields are related to themselves in
the first. -/
theorem fields_agree {ι : IndSig} {n : Nat} {PF PF' : FRel ζ ι n} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    (hself : ∀ f, PF s c fds f (fds f) (fds f))
    (hagree : ∀ f, PreRel PF s c fds fds f → PreRel PF' s c fds fds f →
      ∀ t t', PF s c fds f t t' ↔ PF' s c fds f t t') :
    ∀ f t t', PF s c fds f t t' ↔ PF' s c fds f t t' :=
  fin_strong fun f ih => hagree f (fun g _ => hself g) fun g hg => (ih g hg _ _).1 (hself g)

theorem IndEl.agree {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {ls : Fin ι.nlevels → Level 0} {PF PF' : FRel ζ ι n}
    (hagree : ∀ s c fds f, PreRel PF s c fds fds f → PreRel PF' s c fds fds f →
      ∀ t t', PF s c fds f t t' ↔ PF' s c fds f t t') {t t' : Expr ζ 0 n}
    {s : Fin ι.nsorts} (h : IndEl E Γ η ls PF s t t') : IndEl E Γ η ls PF' s t t' := by
  induction h with
  | ctor h1 h2 hself hrel hcv _ ih =>
    have e := fields_agree hself (hagree _ _ _)
    exact .ctor h1 h2 (fun f => (e f _ _).1 (hself f)) (fun f => (e f _ _).1 (hrel f)) hcv ih
  | ne h => exact .ne h

theorem StructEl.agree {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {h : (E.get η).block.IsStructure s c} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} {PF PF' : FRel ζ ι n}
    (hagree : ∀ fds f, PreRel PF s c fds fds f → PreRel PF' s c fds fds f →
      ∀ t t', PF s c fds f t t' ↔ PF' s c fds f t t') {t t' : Expr ζ 0 n}
    (H : StructEl E η h ls ps PF t t') : StructEl E η h ls ps PF' t t' := by
  have e := fields_agree H.1 (hagree _)
  exact ⟨fun f => (e f _ _).1 (H.1 f), fun f => (e f _ _).1 (H.2 f)⟩

end

/-! ## Determinism -/

section
variable {E : Env ζ} (hE : EnvWF E)
include hE

/-- The element relation of a reducible type is determined by the type. -/
theorem TyB2U.det {K : Nat} {U : URel ζ K} {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2U E K U Γ T P) :
    ∀ {K' : Nat} {U' : URel ζ K'} {Q : Expr ζ 0 n → Expr ζ 0 n → Prop},
      (∀ (l : Level 0) (hl : lev l < K) (hl' : lev l < K') {n : Nat} (Γ : Ctx ζ 0 0 n)
        (A A' : Expr ζ 0 n), U l hl Γ A A' ↔ U' l hl' Γ A A') →
      TyB2U E K' U' Γ T Q → E[Γ] ⊢ ok → ∀ t t', P t t' ↔ Q t t' := by
  induction h with
  | @prop n Γ T P hT hP =>
    intro K' U' Q _ h' hΓ t t'
    cases h' with
    | prop _ hQ => rw [hP, hQ]
    | ne hl hT' _ _ _ => exact absurd (sort_uniq hE hΓ hT hT').symm hl
    | univ l hl hT' _ _ => exact absurd (sort_uniq hE hΓ hT' hT) (Level.succ_ne_zero l)
    | pi PA PB hl hT' _ _ _ _ _ _ _ =>
      exact absurd (level_imax_eq_zero (sort_uniq hE hΓ hT hT').symm) hl
    | ind PF _ hl hT' _ _ _ _ => exact absurd (sort_uniq hE hΓ hT hT').symm hl
    | struct _ PF _ hl hT' _ _ _ _ => exact absurd (sort_uniq hE hΓ hT hT').symm hl
  | @ne n Γ T e l P hl hT hTe he hP =>
    intro K' U' Q _ h' hΓ t t'
    cases h' with
    | prop hT' _ => exact absurd (sort_uniq hE hΓ hT' hT).symm hl
    | ne _ _ _ _ hQ => rw [hP, hQ]
    | univ l' hl' _ hT' _ =>
      have := WhNfX.det (.ne he) (.sort l') hTe hT'
      subst this; cases he
    | pi PA PB _ _ hT' _ _ _ _ _ _ =>
      have := WhNfX.det (.ne he) (.forallE _ _) hTe hT'
      subst this; cases he
    | ind PF _ _ _ hT' _ _ _ =>
      have := WhNfX.det (.ne he) (.ind _ _ _ _ _) hTe hT'
      subst this; cases he
    | struct _ PF _ _ _ hT' _ _ _ =>
      have := WhNfX.det (.ne he) (.ind _ _ _ _ _) hTe hT'
      subst this; cases he
  | @univ n Γ T l hl P hT hTs hP =>
    intro K' U' Q hU h' hΓ t t'
    cases h' with
    | prop hT' _ => exact absurd (sort_uniq hE hΓ hT hT') (Level.succ_ne_zero l)
    | ne _ _ hT' he _ =>
      have := WhNfX.det (.ne he) (.sort l) hT' hTs
      subst this; cases he
    | univ l' hl' _ hT' hQ =>
      have := WhNfX.det (.sort l) (.sort l') hTs hT'
      cases this
      rw [hP, hQ, hU l hl hl']
    | pi PA PB _ _ hT' _ _ _ _ _ _ =>
      have := WhNfX.det (.sort l) (.forallE _ _) hTs hT'
      cases this
    | ind PF _ _ _ hT' _ _ _ =>
      have := WhNfX.det (.sort l) (.ind _ _ _ _ _) hTs hT'
      cases this
    | struct _ PF _ _ _ hT' _ _ _ =>
      have := WhNfX.det (.sort l) (.ind _ _ _ _ _) hTs hT'
      cases this
  | @pi n Γ T A B l₁ l₂ P PA PB hl hT hTp hA hB _ _ hresp hP ihA ihB =>
    intro K' U' Q hU h' hΓ f f'
    cases h' with
    | prop hT' _ => exact absurd (level_imax_eq_zero (sort_uniq hE hΓ hT hT')) hl
    | ne _ _ hT' he _ =>
      have := WhNfX.det (.ne he) (.forallE _ _) hT' hTp
      subst this; cases he
    | univ l' hl' _ hT' _ =>
      have := WhNfX.det (.forallE _ _) (.sort l') hTp hT'
      cases this
    | ind PF _ _ _ hT' _ _ _ =>
      have := WhNfX.det (.forallE _ _) (.ind _ _ _ _ _) hTp hT'
      cases this
    | struct _ PF _ _ _ hT' _ _ _ =>
      have := WhNfX.det (.forallE _ _) (.ind _ _ _ _ _) hTp hT'
      cases this
    | pi PA' PB' _ _ hT' _ _ hA' hB' _ hQ =>
      have := WhNfX.det (.forallE _ _) (.forallE _ _) hTp hT'
      simp only [Expr.forallE.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      have eA : ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (ρ : Ren n m), TRen E Δ Γ ρ →
          ∀ a a', PA Δ ρ a a' ↔ PA' Δ ρ a a' :=
        fun Δ ρ hρ => ihA Δ ρ hρ hU (hA' Δ ρ hρ) hρ.wf
      rw [hP, hQ]
      refine and_congr Iff.rfl ⟨fun H _ Δ ρ a a' hρ ha => ?_, fun H _ Δ ρ a a' hρ ha => ?_⟩
      · have ha' := (eA Δ ρ hρ a a').2 ha
        exact (ihB Δ ρ a a' hρ ha' hU (hB' Δ ρ a a' hρ ha) hρ.wf _ _).1 (H Δ ρ a a' hρ ha')
      · exact (ihB Δ ρ a a' hρ ha hU (hB' Δ ρ a a' hρ ((eA Δ ρ hρ a a').1 ha)) hρ.wf _ _).2
          (H Δ ρ a a' hρ ((eA Δ ρ hρ a a').1 ha))
  | @ind n Γ T ι η s ls ps is P PF hns hl hT hTi _ _ hP ih =>
    intro K' U' Q hU h' hΓ t t'
    cases h' with
    | prop hT' _ => exact absurd (sort_uniq hE hΓ hT' hT).symm hl
    | ne _ _ hT' he _ =>
      have := WhNfX.det (.ne he) (.ind _ _ _ _ _) hT' hTi
      subst this; cases he
    | univ l' hl' _ hT' _ =>
      have := WhNfX.det (.ind _ _ _ _ _) (.sort l') hTi hT'
      cases this
    | pi PA PB _ _ hT' _ _ _ _ _ _ =>
      have := WhNfX.det (.ind _ _ _ _ _) (.forallE _ _) hTi hT'
      cases this
    | struct hs PF' _ _ _ hT' _ _ _ =>
      have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) hTi hT'
      cases this
      exact (hns _ _ hs).elim
    | ind PF' _ _ _ hT' hF' _ hQ =>
      have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) hTi hT'
      cases this
      have e : ∀ s c fds f, PreRel (PF Γ Ren.id) s c fds fds f →
          PreRel (PF' Γ Ren.id) s c fds fds f →
          ∀ t t', PF Γ Ren.id s c fds f t t' ↔ PF' Γ Ren.id s c fds f t t' :=
        fun s c fds f h1 h2 => ih Γ Ren.id (TRen.id hΓ) s c f fds h1 hU
          (hF' Γ Ren.id (TRen.id hΓ) s c f fds h2) hΓ
      rw [hP, hQ]
      exact and_congr Iff.rfl ⟨IndEl.agree e,
        IndEl.agree fun s c fds f h1 h2 t t' => (e s c fds f h2 h1 t t').symm⟩
  | @struct n Γ T ι η s c ls ps is P hs PF _ hl hT hTi _ _ hP ih =>
    intro K' U' Q hU h' hΓ t t'
    cases h' with
    | prop hT' _ => exact absurd (sort_uniq hE hΓ hT' hT).symm hl
    | ne _ _ hT' he _ =>
      have := WhNfX.det (.ne he) (.ind _ _ _ _ _) hT' hTi
      subst this; cases he
    | univ l' hl' _ hT' _ =>
      have := WhNfX.det (.ind _ _ _ _ _) (.sort l') hTi hT'
      cases this
    | pi PA PB _ _ hT' _ _ _ _ _ _ =>
      have := WhNfX.det (.ind _ _ _ _ _) (.forallE _ _) hTi hT'
      cases this
    | ind PF' hns _ _ hT' _ _ _ =>
      have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) hTi hT'
      cases this
      exact (hns _ _ hs).elim
    | @struct _ _ _ _ _ _ c' _ _ _ _ hs' PF' _ _ _ hT' hF' _ hQ =>
      have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) hTi hT'
      cases this
      have hc : c' = c := hs.ctor_unique c'
      subst hc
      have e : ∀ fds f, PreRel (PF Γ Ren.id) s c' fds fds f →
          PreRel (PF' Γ Ren.id) s c' fds fds f →
          ∀ t t', PF Γ Ren.id s c' fds f t t' ↔ PF' Γ Ren.id s c' fds f t t' :=
        fun fds f h1 h2 => ih Γ Ren.id (TRen.id hΓ) f fds h1 hU
          (hF' Γ Ren.id (TRen.id hΓ) f fds h2) hΓ
      rw [hP, hQ]
      exact and_congr Iff.rfl ⟨StructEl.agree e,
        StructEl.agree fun fds f h1 h2 t t' => (e fds f h2 h1 t t').symm⟩

/-- Determinism of `TyB2`. -/
theorem TyB2.det {K K' n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P Q : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ T P) (h' : TyB2 E K' Γ T Q)
    (hΓ : E[Γ] ⊢ ok) : ∀ t t', P t t' ↔ Q t t' := by
  rw [TyB2_eq] at h h'
  exact TyB2U.det hE h (fun _ _ _ _ _ _ _ => Iff.rfl) h' hΓ

theorem TyB2.det_eq {K K' n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P Q : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ T P) (h' : TyB2 E K' Γ T Q)
    (hΓ : E[Γ] ⊢ ok) : P = Q := by
  funext t t'
  exact propext (TyB2.det hE h h' hΓ t t')

end

/-! ## Symmetry and transitivity -/

section
variable {E : Env ζ}

/-- Partial equivalence of the field relations at vectors whose earlier fields are related to
themselves, and respect of related earlier fields. -/
def FieldPER {ι : IndSig} {n : Nat} (PF : FRel ζ ι n) : Prop :=
  (∀ s c fds f, PreRel PF s c fds fds f →
    (∀ t t', PF s c fds f t t' → PF s c fds f t' t) ∧
      ∀ t t' t'', PF s c fds f t t' → PF s c fds f t' t'' → PF s c fds f t t'') ∧
  ∀ s c f fds fds', PreRel PF s c fds fds' f → ∀ t t', PF s c fds f t t' ↔ PF s c fds' f t t'

/-- Symmetry of the fields of a constructor. -/
theorem FieldPER.fields_symm {ι : IndSig} {n : Nat} {PF : FRel ζ ι n} (H : FieldPER PF)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fds fds' : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    (hself : ∀ f, PF s c fds f (fds f) (fds f)) (hrel : ∀ f, PF s c fds f (fds f) (fds' f)) :
    (∀ f, PF s c fds' f (fds' f) (fds' f)) ∧ ∀ f, PF s c fds' f (fds' f) (fds f) := by
  refine ⟨fun f => ?_, fun f => ?_⟩
  · have hp := H.1 _ _ _ f (fun g _ => hself g)
    exact (H.2 _ _ f _ _ (fun g _ => hrel g) _ _).1 (hp.2 _ _ _ (hp.1 _ _ (hrel f)) (hrel f))
  · have hp := H.1 _ _ _ f (fun g _ => hself g)
    exact (H.2 _ _ f _ _ (fun g _ => hrel g) _ _).1 (hp.1 _ _ (hrel f))

theorem FieldPER.fields_trans {ι : IndSig} {n : Nat} {PF : FRel ζ ι n} (H : FieldPER PF)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {fds fds' fds'' : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    (hself : ∀ f, PF s c fds f (fds f) (fds f)) (hrel : ∀ f, PF s c fds f (fds f) (fds' f))
    (hrel' : ∀ f, PF s c fds' f (fds' f) (fds'' f)) : ∀ f, PF s c fds f (fds f) (fds'' f) := by
  intro f
  have hp := H.1 _ _ _ f (fun g _ => hself g)
  exact hp.2 _ _ _ (hrel f) ((H.2 _ _ f _ _ (fun g _ => hrel g) _ _).2 (hrel' f))

theorem IndEl.symm {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {ls : Fin ι.nlevels → Level 0} {PF : FRel ζ ι n} (H : FieldPER PF) {t t' : Expr ζ 0 n}
    {s : Fin ι.nsorts} (h : IndEl E Γ η ls PF s t t') : IndEl E Γ η ls PF s t' t := by
  induction h with
  | ctor h1 h2 hself hrel hcv _ ih =>
    have := H.fields_symm hself hrel
    exact .ctor h2 h1 this.1 this.2 (fun f => let ⟨A, h⟩ := hcv f; ⟨A, h.symm⟩) ih
  | ne h => exact .ne h.symm

theorem IndEl.trans (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0} {PF : FRel ζ ι n}
    (H : FieldPER PF) {s : Fin ι.nsorts} {t t' t'' : Expr ζ 0 n} (h : IndEl E Γ η ls PF s t t')
    (h' : IndEl E Γ η ls PF s t' t'') : IndEl E Γ η ls PF s t t'' := by
  induction h generalizing t'' with
  | ctor h1 h2 hself hrel hcv _ ih =>
    cases h' with
    | ctor g1 g2 gself grel gcv gr =>
      have := WhNfX.det (.ctor _ _ _ _ _ _ _) (.ctor _ _ _ _ _ _ _) h2 g1
      cases this
      exact .ctor h1 g2 hself (H.fields_trans hself hrel grel)
        (fun f => let ⟨A, h⟩ := hcv f; let ⟨_, h'⟩ := gcv f
          ⟨A, h.trans ((Defeq.uniqTy hE hΓ h'.left h.right).conv h')⟩) fun f => ih f (gr f)
    | ne g =>
      obtain ⟨e, e', g1, _, g3⟩ := g
      have := WhNfX.det (.ctor _ _ _ _ _ _ _) (.ne g3.isNe.1) h2 g1
      subst this
      cases g3.isNe.1
  | ne g =>
    cases h' with
    | ctor g1 _ _ _ _ _ =>
      obtain ⟨e, e', _, g2, g3⟩ := g
      have := WhNfX.det (.ctor _ _ _ _ _ _ _) (.ne g3.isNe.2) g1 g2
      subst this
      cases g3.isNe.2
    | ne g' => exact .ne (g.trans hE hΓ g')

theorem StructEl.symm {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {h : (E.get η).block.IsStructure s c} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} {PF : FRel ζ ι n} (H : FieldPER PF) {t t' : Expr ζ 0 n}
    (h' : StructEl E η h ls ps PF t t') : StructEl E η h ls ps PF t' t :=
  H.fields_symm h'.1 h'.2

theorem StructEl.trans {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {h : (E.get η).block.IsStructure s c} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} {PF : FRel ζ ι n} (H : FieldPER PF) {t t' t'' : Expr ζ 0 n}
    (h₁ : StructEl E η h ls ps PF t t') (h₂ : StructEl E η h ls ps PF t' t'') :
    StructEl E η h ls ps PF t t'' :=
  ⟨h₁.1, H.fields_trans h₁.1 h₁.2 h₂.2⟩

variable (hE : EnvWF E)
include hE

/-- The element relation of a reducible type is a partial equivalence. -/
theorem TyB2U.per {K : Nat} {U : URel ζ K}
    (hUs : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' : Expr ζ 0 n),
      U l hl Γ A A' → U l hl Γ A' A)
    (hUt : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' A'' : Expr ζ 0 n),
      E[Γ] ⊢ ok → U l hl Γ A A' → U l hl Γ A' A'' → U l hl Γ A A'')
    {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop}
    (h : TyB2U E K U Γ T P) : E[Γ] ⊢ ok →
      (∀ t t', P t t' → P t' t) ∧ (∀ t t' t'', P t t' → P t' t'' → P t t'') := by
  induction h with
  | prop _ hP =>
    intro _
    refine ⟨fun t t' h => ?_, fun t t' t'' h h' => ?_⟩
    · rw [hP] at h ⊢; exact h.symm
    · rw [hP] at h h' ⊢; exact h.trans h'
  | ne _ _ _ _ hP =>
    intro hΓ
    refine ⟨fun t t' h => ?_, fun t t' t'' h h' => ?_⟩
    · rw [hP] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩
    · rw [hP] at h h' ⊢; exact ⟨h.1.trans h'.1, h.2.trans hE hΓ h'.2⟩
  | univ l hl _ _ hP =>
    intro hΓ
    refine ⟨fun t t' h => ?_, fun t t' t'' h h' => ?_⟩
    · rw [hP] at h ⊢; exact ⟨h.1.symm, hUs l hl _ _ _ h.2.1, h.2.2.symm⟩
    · rw [hP] at h h' ⊢
      exact ⟨h.1.trans h'.1, hUt l hl _ _ _ _ hΓ h.2.1 h'.2.1, h.2.2.trans hE hΓ h'.2.2⟩
  | @pi n Γ T A B l₁ l₂ P PA PB hl hT hTp hA hB hdom hcod hresp hP ihA ihB =>
    intro hΓ
    refine ⟨fun f f' h => ?_, fun f f' f'' h h' => ?_⟩
    · rw [hP] at h ⊢
      refine ⟨h.1.symm, fun Δ ρ a a' hρ ha => ?_⟩
      have ha' := (ihA Δ ρ hρ hρ.wf).1 a a' ha
      have h1 := h.2 Δ ρ a' a hρ ha'
      have h2 := (ihB Δ ρ a' a hρ ha' hρ.wf).1 _ _ h1
      exact (hresp Δ ρ a' a hρ ha' _ _).1 h2
    · rw [hP] at h h' ⊢
      refine ⟨h.1.trans h'.1, fun Δ ρ a a' hρ ha => ?_⟩
      have hA := ihA Δ ρ hρ hρ.wf
      have ha'a' : PA Δ ρ a' a' := hA.2 _ _ _ (hA.1 _ _ ha) ha
      have h1 := h.2 Δ ρ a a' hρ ha
      have h2 := (hresp Δ ρ a a' hρ ha _ _).2 (h'.2 Δ ρ a' a' hρ ha'a')
      exact (ihB Δ ρ a a' hρ ha hρ.wf).2 _ _ _ h1 h2
  | ind PF _ _ _ _ _ hresp hP ih =>
    intro hΓ
    have H : FieldPER (PF _ Ren.id) :=
      ⟨fun s c fds f pre => ih _ Ren.id (TRen.id hΓ) s c f fds pre hΓ,
        hresp _ Ren.id (TRen.id hΓ)⟩
    refine ⟨fun t t' h => ?_, fun t t' t'' h h' => ?_⟩
    · rw [hP] at h ⊢
      exact ⟨h.1.symm, h.2.symm H⟩
    · rw [hP] at h h' ⊢
      exact ⟨h.1.trans h'.1, h.2.trans hE hΓ H h'.2⟩
  | struct hs PF _ _ _ _ _ hresp hP ih =>
    intro hΓ
    have H : FieldPER (PF _ Ren.id) :=
      ⟨fun s' c' fds f pre => by
        have hs' : s' = _ := hs.sort_unique s'
        subst hs'
        have hc' : c' = _ := hs.ctor_unique c'
        subst hc'
        exact ih _ Ren.id (TRen.id hΓ) f fds pre hΓ,
        fun s' c' f fds fds' pre => by
        have hs' : s' = _ := hs.sort_unique s'
        subst hs'
        have hc' : c' = _ := hs.ctor_unique c'
        subst hc'
        exact hresp _ Ren.id (TRen.id hΓ) f fds fds' pre⟩
    refine ⟨fun t t' h => ?_, fun t t' t'' h h' => ?_⟩
    · rw [hP] at h ⊢
      exact ⟨h.1.symm, h.2.symm H⟩
    · rw [hP] at h h' ⊢
      exact ⟨h.1.trans h'.1, h.2.trans H h'.2⟩

omit hE in
theorem UnivB2.symm {l : Level 0} {n : Nat} {Γ : Ctx ζ 0 0 n} {A A' : Expr ζ 0 n}
    (h : UnivB2 E l Γ A A') : UnivB2 E l Γ A' A := by
  intro m Δ ρ hρ
  obtain ⟨P, h1, h2⟩ := h Δ ρ hρ
  exact ⟨P, h2, h1⟩

theorem UnivB2.trans {l : Level 0} {n : Nat} {Γ : Ctx ζ 0 0 n} {A A' A'' : Expr ζ 0 n}
    (h : UnivB2 E l Γ A A') (h' : UnivB2 E l Γ A' A'') : UnivB2 E l Γ A A'' := by
  intro m Δ ρ hρ
  obtain ⟨P, h1, h2⟩ := h Δ ρ hρ
  obtain ⟨Q, g1, g2⟩ := h' Δ ρ hρ
  have := TyB2.det_eq hE g1 h2 hρ.wf
  subst this
  exact ⟨Q, h1, g2⟩

theorem TyB2.per {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ T P) (hΓ : E[Γ] ⊢ ok) :
    (∀ t t', P t t' → P t' t) ∧ (∀ t t' t'', P t t' → P t' t'' → P t t'') := by
  rw [TyB2_eq] at h
  exact TyB2U.per hE (fun _ _ _ _ _ _ h => h.symm) (fun _ _ _ _ _ _ _ _ h h' =>
    h.trans hE h') h hΓ

end

/-! ## Renaming -/

theorem IsNeX.of_ren {m n : Nat} (ρ : Ren m n) : ∀ (e : Expr ζ 0 m), IsNeX E (ren ρ e) → IsNeX E e
  | .var v, _ => .var v
  | .const η ls, h => by
    simp only [ren, Expr.subst] at h
    cases h
    exact .opaque _ _
  | .app f a, h => by
    simp only [ren, Expr.subst] at h
    cases h with
    | app _ hf => exact .app _ (IsNeX.of_ren ρ _ hf)
  | .recr .., h => by
    simp only [ren, Expr.subst] at h
    cases h with
    | recr _ _ _ _ _ _ _ hst hm =>
      exact .recr _ _ _ _ _ _ _ (StuckMin.of_ren ρ hst) (IsNeX.of_ren ρ _ hm)
    | recrE _ _ _ _ _ _ _ _ _ h0 => exact .recrE _ _ _ _ _ _ _ _ _ h0
  | .quotLift .., h => by
    simp only [ren, Expr.subst] at h
    cases h with
    | quotLift _ _ _ _ _ _ _ _ ha => exact .quotLift _ _ _ _ _ _ _ _ (IsNeX.of_ren ρ _ ha)
  | .quotInd .., h => by
    simp only [ren, Expr.subst] at h
    cases h with
    | quotInd _ _ _ _ _ _ ha => exact .quotInd _ _ _ _ _ _ (IsNeX.of_ren ρ _ ha)
  | .sort _, h => by simp only [ren, Expr.subst] at h; cases h
  | .ind .., h => by simp only [ren, Expr.subst] at h; cases h
  | .ctor .., h => by simp only [ren, Expr.subst] at h; cases h
  | .quot .., h => by simp only [ren, Expr.subst] at h; cases h
  | .quotMk .., h => by simp only [ren, Expr.subst] at h; cases h
  | .lam .., h => by simp only [ren, Expr.subst] at h; cases h
  | .forallE .., h => by simp only [ren, Expr.subst] at h; cases h
  | .letE .., h => by simp only [ren, Expr.subst] at h; cases h

theorem WhnfX.rename {m n : Nat} (ρ : Ren m n) {e : Expr ζ 0 m} (h : WhnfX E e) :
    WhnfX E (ren ρ e) := by
  cases h with
  | sort l => exact .sort l
  | forallE A B => exact .forallE _ _
  | lam A b => exact .lam _ _
  | ind η s ls ps is => exact .ind _ _ _ _ _
  | ctor η s c ls ps fds recFds => exact .ctor _ _ _ _ _ _ _
  | quot η l α r => exact .quot _ _ _ _
  | quotMk η l α r a => exact .quotMk _ _ _ _ _
  | ne h => exact .ne (h.rename ρ)

section
variable {E : Env ζ}

theorem NeCompat2.ren {n m : Nat} {Γ : Ctx ζ 0 0 n} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m}
    (hρ : TRen E Δ Γ ρ) {A A' : Expr ζ 0 n} (h : NeCompat2 E Γ A A') :
    NeCompat2 E Δ (ren ρ A) (ren ρ A') := by
  obtain ⟨w, w', h1, h2, h3, h4, h5⟩ := h
  refine ⟨_, _, WHRedXS.ren ρ h1, h2.rename ρ, WHRedXS.ren ρ h3, h4.rename ρ, fun hn => ?_⟩
  rcases hn with hn | hn
  · exact (h5 (.inl (IsNeX.of_ren ρ _ hn))).ren hρ
  · exact (h5 (.inr (IsNeX.of_ren ρ _ hn))).ren hρ

theorem ren_fieldTy {n m : Nat} (ρ : Ren n m) {ι : IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level 0)
    (ps : Fin ι.nparams → Expr ζ 0 n) (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n)
    (f : Fin (ι.ctors s c).nfields) :
    ren ρ (fieldTy E η s c ls ps fds f) =
      fieldTy E η s c ls (fun p => ren ρ (ps p)) (fun g => ren ρ (fds g)) f := by
  simp only [fieldTy, ren, Expr.subst_subst]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Subst.comp, Fin.append_left]
  · simp [Subst.comp, Fin.append_right]

/-- Fields related along a transfer of field relations through a renaming. -/
theorem fields_ren {n m : Nat} {ρ : Ren n m} {ι : IndSig} {PF : FRel ζ ι n} {PF' : FRel ζ ι m}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (htr : ∀ (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n) f, PreRel PF s c fds fds f →
      PreRel PF' s c (fun g => Norm.ren ρ (fds g)) (fun g => Norm.ren ρ (fds g)) f →
      ∀ t t', PF s c fds f t t' →
        PF' s c (fun g => Norm.ren ρ (fds g)) f (Norm.ren ρ t) (Norm.ren ρ t'))
    {fds fds' : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    (hself : ∀ f, PF s c fds f (fds f) (fds f)) (hrel : ∀ f, PF s c fds f (fds f) (fds' f)) :
    (∀ f, PF' s c (fun g => Norm.ren ρ (fds g)) f (Norm.ren ρ (fds f)) (Norm.ren ρ (fds f))) ∧
      ∀ f, PF' s c (fun g => Norm.ren ρ (fds g)) f (Norm.ren ρ (fds f)) (Norm.ren ρ (fds' f)) := by
  have pre' : ∀ f, PF' s c (fun g => Norm.ren ρ (fds g)) f (Norm.ren ρ (fds f))
      (Norm.ren ρ (fds f)) :=
    fin_strong fun f ihf => htr fds f (fun g _ => hself g) (fun g hg => ihf g hg) _ _ (hself f)
  exact ⟨pre', fun f => htr fds f (fun g _ => hself g) (fun g _ => pre' g) _ _ (hrel f)⟩

theorem IndEl.ren {n m : Nat} {Γ : Ctx ζ 0 0 n} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m}
    (hρ : TRen E Δ Γ ρ) {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    {PF : FRel ζ ι n} {PF' : FRel ζ ι m}
    (htr : ∀ s c (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n) f, PreRel PF s c fds fds f →
      PreRel PF' s c (fun g => Norm.ren ρ (fds g)) (fun g => Norm.ren ρ (fds g)) f →
      ∀ t t', PF s c fds f t t' →
        PF' s c (fun g => Norm.ren ρ (fds g)) f (Norm.ren ρ t) (Norm.ren ρ t'))
    {s : Fin ι.nsorts} {t t' : Expr ζ 0 n} (h : IndEl E Γ η ls PF s t t') :
    IndEl E Δ η ls PF' s (Norm.ren ρ t) (Norm.ren ρ t') := by
  induction h with
  | ctor h1 h2 hself hrel hcv _ ih =>
    have H := fields_ren (htr _ _) hself hrel
    exact .ctor (WHRedXS.ren ρ h1) (WHRedXS.ren ρ h2) H.1 H.2
      (fun f => let ⟨_, h⟩ := hcv f; ⟨_, hρ.defeq h⟩) ih
  | ne h => exact .ne (h.ren hρ)

variable (hE : EnvWF E)
include hE

/-- A field relation transported along a typed renaming. -/
theorem fieldRel_ren {K : Nat} {U : URel ζ K} {n m : Nat} {Γ : Ctx ζ 0 0 n} {Δ : Ctx ζ 0 0 m}
    {ρ : Ren n m} (hρ : TRen E Δ Γ ρ) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} {f : Fin (ι.ctors s c).nfields}
    {Q : Expr ζ 0 n → Expr ζ 0 n → Prop} {Q' : Expr ζ 0 m → Expr ζ 0 m → Prop}
    (fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n)
    (hmono : ∃ P', TyB2U E K U Δ (Norm.ren ρ (fieldTy E η s c ls ps fds f)) P' ∧
      ∀ t t', Q t t' → P' (Norm.ren ρ t) (Norm.ren ρ t'))
    (hQ' : TyB2U E K U Δ (fieldTy E η s c ls (fun p => Norm.ren ρ (ps p))
      (fun g => Norm.ren ρ (fds g)) f) Q')
    {t t' : Expr ζ 0 n} (ht : Q t t') : Q' (Norm.ren ρ t) (Norm.ren ρ t') := by
  obtain ⟨P', h1, h2⟩ := hmono
  rw [ren_fieldTy] at h1
  exact (TyB2U.det hE h1 (fun _ _ _ _ _ _ _ => Iff.rfl) hQ' hρ.wf _ _).1 (h2 _ _ ht)

theorem TyB2U.mono {K : Nat} {U : URel ζ K}
    (hUm : ∀ (l : Level 0) (hl : lev l < K) {n m : Nat} (Γ : Ctx ζ 0 0 n) (Δ : Ctx ζ 0 0 m)
      (ρ : Ren n m) (A A' : Expr ζ 0 n), TRen E Δ Γ ρ → U l hl Γ A A' →
        U l hl Δ (Norm.ren ρ A) (Norm.ren ρ A'))
    {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop}
    (h : TyB2U E K U Γ T P) : E[Γ] ⊢ ok → ∀ {m : Nat} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m},
      TRen E Δ Γ ρ → ∃ P' : Expr ζ 0 m → Expr ζ 0 m → Prop, TyB2U E K U Δ (Norm.ren ρ T) P' ∧
        ∀ t t', P t t' → P' (Norm.ren ρ t) (Norm.ren ρ t') := by
  induction h with
  | prop hT hP =>
    intro _ m Δ ρ hρ
    refine ⟨_, .prop (hρ.defeq hT) fun _ _ => Iff.rfl, fun t t' h => ?_⟩
    exact hρ.defeq ((hP t t').1 h)
  | ne hl hT hTe he hP =>
    intro _ m Δ ρ hρ
    refine ⟨_, .ne hl (hρ.defeq hT) (WHRedXS.ren ρ hTe) (he.rename ρ) fun _ _ => Iff.rfl,
      fun t t' h => ?_⟩
    rw [hP] at h
    exact ⟨hρ.defeq h.1, h.2.ren hρ⟩
  | univ l hl hT hTs hP =>
    intro _ m Δ ρ hρ
    refine ⟨_, .univ l hl (hρ.defeq hT) (WHRedXS.ren ρ hTs) fun _ _ => Iff.rfl,
      fun t t' h => ?_⟩
    rw [hP] at h
    exact ⟨hρ.defeq h.1, hUm l hl _ _ ρ _ _ hρ h.2.1, h.2.2.ren hρ⟩
  | @pi n Γ T A B l₁ l₂ P PA PB hl hT hTp hA hB hdom hcod hresp hP _ _ =>
    intro _ m Δ ρ hρ
    have hB' : E[Δ.snoc (Norm.ren ρ A)] ⊢ B.subst (renS ρ).lift : .sort l₂ :=
      hB.substitution (SubstWF.lift ⟨_, hA⟩ hρ.substWF)
    refine ⟨fun f f' => E[Δ] ⊢ f ≡ f' : Norm.ren ρ T ∧ ∀ {k : Nat} (Θ : Ctx ζ 0 0 k)
        (ρ' : Ren m k) (a a' : Expr ζ 0 k), TRen E Θ Δ ρ' → PA Θ (Ren.comp ρ' ρ) a a' →
          PB Θ (Ren.comp ρ' ρ) a (.app (Norm.ren ρ' f) a) (.app (Norm.ren ρ' f') a'),
      .pi (fun Θ ρ' => PA Θ (Ren.comp ρ' ρ)) (fun Θ ρ' => PB Θ (Ren.comp ρ' ρ)) hl
        (hρ.defeq hT) (WHRedXS.ren ρ hTp) (hρ.defeq hA) hB' (fun Θ ρ' hρ' => ?_)
        (fun Θ ρ' a a' hρ' ha => ?_) (fun Θ ρ' a a' hρ' ha => hresp Θ _ a a' (hρ'.comp hρ) ha)
        fun _ _ => Iff.rfl, fun f f' h => ?_⟩
    · rw [ren_ren]; exact hdom Θ _ (hρ'.comp hρ)
    · rw [cod_ren]; exact hcod Θ _ a a' (hρ'.comp hρ) ha
    · rw [hP] at h
      refine ⟨hρ.defeq h.1, fun Θ ρ' a a' hρ' ha => ?_⟩
      rw [ren_ren, ren_ren]
      exact h.2 Θ _ a a' (hρ'.comp hρ) ha
  | @ind n Γ T ι η s ls ps is P PF hns hl hT hTi hF hresp hP ih =>
    intro hΓ m Δ ρ hρ
    refine ⟨fun t t' => E[Δ] ⊢ t ≡ t' : Norm.ren ρ T ∧ IndEl E Δ η ls (PF Δ ρ) s t t',
      .ind (ps := fun p => Norm.ren ρ (ps p)) (is := fun i => Norm.ren ρ (is i))
        (fun Θ ρ' => PF Θ (Ren.comp ρ' ρ)) hns hl (hρ.defeq hT) (WHRedXS.ren ρ hTi)
        (fun Θ ρ' hρ' s' c f fds pre => ?_)
        (fun Θ ρ' hρ' s' c f fds fds' pre => hresp Θ _ (hρ'.comp hρ) s' c f fds fds' pre)
        fun _ _ => Iff.rfl, fun t t' h => ?_⟩
    · have := hF Θ (Ren.comp ρ' ρ) (hρ'.comp hρ) s' c f fds pre
      simp only [ren_ren]
      exact this
    · rw [hP] at h
      refine ⟨hρ.defeq h.1, h.2.ren hρ fun s' c fds f pre pre' a a' ha => ?_⟩
      have hm := ih Γ Ren.id (TRen.id hΓ) s' c f fds pre hΓ hρ
      have hQ' := hF Δ ρ hρ s' c f (fun g => Norm.ren ρ (fds g)) pre'
      simp only [ren_id_eq] at hm
      exact fieldRel_ren hE hρ fds hm hQ' ha
  | @struct n Γ T ι η s c ls ps is P hs PF hps hl hT hTi hF hresp hP ih =>
    intro hΓ m Δ ρ hρ
    refine ⟨fun t t' => E[Δ] ⊢ t ≡ t' : Norm.ren ρ T ∧
        StructEl E η hs ls (fun p => Norm.ren ρ (ps p)) (PF Δ ρ) t t',
      .struct (ps := fun p => Norm.ren ρ (ps p)) (is := fun i => Norm.ren ρ (is i)) hs
        (fun Θ ρ' => PF Θ (Ren.comp ρ' ρ))
        (fun p => by
          have := hρ.defeq (hps p)
          simpa only [Norm.ren, Inductive.paramType_subst] using this)
        hl (hρ.defeq hT) (WHRedXS.ren ρ hTi)
        (fun Θ ρ' hρ' f fds pre => ?_)
        (fun Θ ρ' hρ' f fds fds' pre => hresp Θ _ (hρ'.comp hρ) f fds fds' pre)
        fun _ _ => Iff.rfl, fun t t' h => ?_⟩
    · have := hF Θ (Ren.comp ρ' ρ) (hρ'.comp hρ) f fds pre
      simp only [ren_ren]
      exact this
    · rw [hP] at h
      refine ⟨hρ.defeq h.1, ?_⟩
      have e : ∀ g u, hs.projTerm η ls (fun p => Norm.ren ρ (ps p)) g (Norm.ren ρ u) =
          Norm.ren ρ (hs.projTerm η ls ps g u) :=
        fun g u => (Inductive.IsStructure.projTerm_subst _ _ _ _ _ _ _).symm
      have H := fields_ren (ρ := ρ) (PF' := PF Δ ρ) (fun fds f pre pre' a a' ha => by
        have hm := ih Γ Ren.id (TRen.id hΓ) f fds pre hΓ hρ
        have hQ' := hF Δ ρ hρ f (fun g => Norm.ren ρ (fds g)) pre'
        simp only [ren_id_eq] at hm
        exact fieldRel_ren hE hρ fds hm hQ' ha) h.2.1 h.2.2
      simp only [StructEl, e]
      exact H

omit hE in
theorem UnivB2.mono {l : Level 0} {n m : Nat} {Γ : Ctx ζ 0 0 n} {Δ : Ctx ζ 0 0 m}
    {ρ : Ren n m} (hρ : TRen E Δ Γ ρ) {A A' : Expr ζ 0 n} (h : UnivB2 E l Γ A A') :
    UnivB2 E l Δ (Norm.ren ρ A) (Norm.ren ρ A') := by
  intro k Θ ρ' hρ'
  rw [ren_ren, ren_ren]
  exact h Θ _ (hρ'.comp hρ)

theorem TyB2.mono {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ T P) (hΓ : E[Γ] ⊢ ok) {m : Nat}
    {Δ : Ctx ζ 0 0 m} {ρ : Ren n m} (hρ : TRen E Δ Γ ρ) :
    ∃ P' : Expr ζ 0 m → Expr ζ 0 m → Prop, TyB2 E K Δ (Norm.ren ρ T) P' ∧
      ∀ t t', P t t' → P' (Norm.ren ρ t) (Norm.ren ρ t') := by
  rw [TyB2_eq] at h
  obtain ⟨P', h1, h2⟩ := TyB2U.mono hE (U := fun l _ {_} Γ A A' => UnivB2 E l Γ A A')
    (fun _ _ _ _ _ _ _ _ _ hρ h => UnivB2.mono hρ h) h hΓ hρ
  exact ⟨P', by rw [TyB2_eq]; exact h1, h2⟩

end

/-! ## Weak-head expansion and reflection -/

section
variable {E : Env ζ}

theorem NeCompat2.head {n : Nat} {Γ : Ctx ζ 0 0 n} {A B A' : Expr ζ 0 n} (hAB : E ⊢ A ⤳ₓ* B)
    (h : NeCompat2 E Γ B A') : NeCompat2 E Γ A A' := by
  obtain ⟨w, w', h1, h2, h3, h4, h5⟩ := h
  exact ⟨w, w', hAB.trans h1, h2, h3, h4, h5⟩

theorem IndEl.head {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {ls : Fin ι.nlevels → Level 0} {PF : FRel ζ ι n} {s₀ : Fin ι.nsorts} {t s t' : Expr ζ 0 n}
    (hts : E ⊢ t ⤳ₓ* s) (h : IndEl E Γ η ls PF s₀ s t') : IndEl E Γ η ls PF s₀ t t' := by
  cases h with
  | ctor h1 h2 hself hrel hcv hr => exact .ctor (hts.trans h1) h2 hself hrel hcv hr
  | ne h => exact .ne (h.head hts)

variable (hE : EnvWF E)
include hE

/-- The projections of a typed structure value: their reductions and their typing at the field
types. -/
theorem proj_facts {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (hs : (E.get η).block.IsStructure s c) {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    {t : Expr ζ 0 n} (ht : E[Γ] ⊢ t : .ind η s ls ps hs.indices) (f : Fin (ι.ctors s c).nfields) :
    E[Γ] ⊢ hs.projTerm η ls ps f t : fieldTy E η s c ls ps (fun g => hs.projTerm η ls ps g t) f := by
  have := hs.projTerm_hasType (hE.entryWF η).block f hΓ hps ht
  rwa [Inductive.IsStructure.projType_eq_projTypeWith] at this

omit hE in
theorem proj_red {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} (hs : (E.get η).block.IsStructure s c) {ls : Fin ι.nlevels → Level 0}
    (hl : (E.get η).block.level{ls} ≠ .zero)
    {ps : Fin ι.nparams → Expr ζ 0 n} {t u : Expr ζ 0 n} (hred : E ⊢ t ⤳ₓ* u)
    (f : Fin (ι.ctors s c).nfields) :
    E ⊢ hs.projTerm η ls ps f t ⤳ₓ* hs.projTerm η ls ps f u := by
  rw [Inductive.IsStructure.projTerm_eq_recr, Inductive.IsStructure.projTerm_eq_recr]
  exact WHRedXS.recr ⟨StuckMin.projection hs ls ps f hl, c.pos⟩ hred

/-- The projections of comparable neutrals are comparable neutrals. -/
theorem NeRX.proj {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (hs : (E.get η).block.IsStructure s c) {ls : Fin ι.nlevels → Level 0}
    (hl : (E.get η).block.level{ls} ≠ .zero)
    {ps : Fin ι.nparams → Expr ζ 0 n} (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    {t t' : Expr ζ 0 n} (d : E[Γ] ⊢ t ≡ t' : .ind η s ls ps hs.indices) (hn : NeRX E Γ t t')
    (f : Fin (ι.ctors s c).nfields) :
    NeRX E Γ (hs.projTerm η ls ps f t) (hs.projTerm η ls ps f t') := by
  have htyped := hs.projTerm_hasType (hE.entryWF η).block f hΓ hps d.left
  rw [Inductive.IsStructure.projTerm_eq_recr] at htyped ⊢
  rw [Inductive.IsStructure.projTerm_eq_recr]
  obtain ⟨_, _, _, _, _, _, _, hms, hmins, _, _, _, _⟩ := Defeq.recr_inv htyped
  exact NeRX.recr hE hΓ (StuckMin.projection hs ls ps f hl) (StuckMin.projection hs ls ps f hl)
    (fun p => ⟨_, hps p⟩) (fun s => ⟨_, (hms s).right⟩)
    (fun s c => ⟨_, (hmins s c).right⟩) (fun i => hs.no_indices.elim i) d hn

/-- Reducible types are closed under weak-head expansion. -/
theorem TyB2U.headTy {K : Nat} {U : URel ζ K} {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {T T' : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop} {u : Level 0}
    (h : TyB2U E K U Γ T P) (hT' : E[Γ] ⊢ T' : .sort u) (hred : E ⊢ T' ⤳ₓ* T) :
    TyB2U E K U Γ T' P := by
  have D := whredXS_sort hE hΓ hT' hred
  have hTT : E[Γ] ⊢ T ≡ T' typ := .ofDefEq D.symm
  cases h with
  | prop hT hP =>
    have := sort_uniq hE hΓ D.right hT
    subst this
    exact .prop hT' fun t t' => (hP t t').trans ⟨hTT.conv, hTT.symm.conv⟩
  | ne hl hT hTe he hP =>
    have := sort_uniq hE hΓ D.right hT
    subst this
    exact .ne hl hT' (hred.trans hTe) he fun t t' =>
      (hP t t').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)
  | univ l hl hT hTs hP =>
    have := sort_uniq hE hΓ D.right hT
    subst this
    exact .univ l hl hT' (hred.trans hTs) fun A A' =>
      (hP A A').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)
  | pi PA PB hl hT hTp hA hB hdom hcod hresp hP =>
    have := sort_uniq hE hΓ D.right hT
    subst this
    exact .pi PA PB hl hT' (hred.trans hTp) hA hB hdom hcod hresp fun f f' =>
      (hP f f').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)
  | ind PF hns hl hT hTi hF hresp hP =>
    have := sort_uniq hE hΓ D.right hT
    subst this
    exact .ind PF hns hl hT' (hred.trans hTi) hF hresp fun t t' =>
      (hP t t').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)
  | struct hs PF hps hl hT hTi hF hresp hP =>
    have := sort_uniq hE hΓ D.right hT
    subst this
    exact .struct hs PF hps hl hT' (hred.trans hTi) hF hresp fun t t' =>
      (hP t t').trans (and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl)

/-- The element relation is closed under weak-head expansion on the left. -/
theorem TyB2U.head {K : Nat} {U : URel ζ K}
    (hUh : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (t s A' : Expr ζ 0 n),
      U l hl Γ s A' → E ⊢ t ⤳ₓ* s → E[Γ] ⊢ t : .sort l → U l hl Γ t A')
    (hUs : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' : Expr ζ 0 n),
      U l hl Γ A A' → U l hl Γ A' A)
    (hUt : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' A'' : Expr ζ 0 n),
      E[Γ] ⊢ ok → U l hl Γ A A' → U l hl Γ A' A'' → U l hl Γ A A'')
    {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop}
    (h : TyB2U E K U Γ T P) : E[Γ] ⊢ ok → ∀ {t s s' : Expr ζ 0 n}, E ⊢ t ⤳ₓ* s →
      E[Γ] ⊢ t : T → P s s' → P t s' := by
  induction h with
  | prop hT hP =>
    intro hΓ t s s' hred ht hs
    rw [hP] at hs ⊢
    exact (WHRedXS.defeq hE hΓ hred ht).trans hs
  | ne hl hT hTe he hP =>
    intro hΓ t s s' hred ht hs
    rw [hP] at hs ⊢
    exact ⟨(WHRedXS.defeq hE hΓ hred ht).trans hs.1, hs.2.head hred⟩
  | @univ n Γ T l hl P hT hTs hP =>
    intro hΓ t s s' hred ht hs
    rw [hP] at hs ⊢
    have ht' : E[Γ] ⊢ t : .sort l := (TypeEq.ofDefEq (whredXS_sort hE hΓ hT hTs)).conv ht
    exact ⟨(WHRedXS.defeq hE hΓ hred ht).trans hs.1, hUh l hl _ t s s' hs.2.1 hred ht',
      hs.2.2.head hred⟩
  | @pi n Γ T A B l₁ l₂ P PA PB hl hT hTp hA hB hdom hcod hresp hP _ ihB =>
    intro hΓ t s s' hred ht hs
    rw [hP] at hs ⊢
    refine ⟨(WHRedXS.defeq hE hΓ hred ht).trans hs.1, fun Δ ρ a a' hρ ha => ?_⟩
    have hTpi := TypeEq.ofDefEq (whredXS_sort hE hΓ hT hTp)
    have htpi : E[Δ] ⊢ Norm.ren ρ t : .forallE (Norm.ren ρ A) (B.subst (renS ρ).lift) :=
      hρ.defeq (hTpi.conv ht)
    have haA : E[Δ] ⊢ a : Norm.ren ρ A := ((hdom Δ ρ hρ).typed ha).left
    exact ihB Δ ρ a a' hρ ha hρ.wf (WHRedXS.app (WHRedXS.ren ρ hred))
      (app_congr htpi haA) (hs.2 Δ ρ a a' hρ ha)
  | ind PF hns hl hT hTi hF hresp hP ih =>
    intro hΓ t s s' hred ht hs
    rw [hP] at hs ⊢
    exact ⟨(WHRedXS.defeq hE hΓ hred ht).trans hs.1, hs.2.head hred⟩
  | @struct n Γ T ι η s c ls ps is P hs PF hps hl hT hTi hF hresp hP ih =>
    intro hΓ t u u' hred ht hu
    rw [hP] at hu ⊢
    refine ⟨(WHRedXS.defeq hE hΓ hred ht).trans hu.1, ?_⟩
    have htI : E[Γ] ⊢ t : .ind η s ls ps hs.indices := by
      have := (TypeEq.ofDefEq (whredXS_sort hE hΓ hT hTi)).conv ht
      rwa [hs.indices_eq is] at this
    have hF0 : ∀ f fds, PreRel (PF Γ Ren.id) s c fds fds f →
        TyB2U E K U Γ (fieldTy E η s c ls ps fds f) (PF Γ Ren.id s c fds f) := fun f fds pre => by
      have := hF Γ Ren.id (TRen.id hΓ) f fds pre
      simpa only [ren_id_eq] using this
    have ih0 : ∀ f fds, PreRel (PF Γ Ren.id) s c fds fds f → ∀ {a b b' : Expr ζ 0 n},
        E ⊢ a ⤳ₓ* b → E[Γ] ⊢ a : fieldTy E η s c ls ps fds f → PF Γ Ren.id s c fds f b b' →
          PF Γ Ren.id s c fds f a b' := fun f fds pre a b b' hr ha hb => by
      have h := ih Γ Ren.id (TRen.id hΓ) f fds pre hΓ (t := a) (s := b) (s' := b')
      simp only [ren_id_eq] at h
      exact h hr ha hb
    have e := hresp Γ Ren.id (TRen.id hΓ)
    -- x := projections of t, y := projections of u
    have key : ∀ f, PF Γ Ren.id s c (fun g => hs.projTerm η ls ps g t) f
          (hs.projTerm η ls ps f t) (hs.projTerm η ls ps f u) ∧
        PF Γ Ren.id s c (fun g => hs.projTerm η ls ps g t) f
          (hs.projTerm η ls ps f t) (hs.projTerm η ls ps f t) := by
      refine fin_strong fun f ihf => ?_
      have pxx : PreRel (PF Γ Ren.id) s c _ _ f := fun g hg => (ihf g hg).2
      have pxy : PreRel (PF Γ Ren.id) s c (fun g => hs.projTerm η ls ps g t)
          (fun g => hs.projTerm η ls ps g u) f := fun g hg => (ihf g hg).1
      have hyy := (e f _ _ pxy _ _).2 (hu.2.1 f)
      have h1 := ih0 f _ pxx (proj_red hs hl hred f) (proj_facts hE hΓ hs hps htI f) hyy
      have hper := TyB2U.per hE hUs hUt (hF0 f _ pxx) hΓ
      exact ⟨h1, hper.2 _ _ _ h1 (hper.1 _ _ h1)⟩
    refine ⟨fun f => (key f).2, fun f => ?_⟩
    have pxy : PreRel (PF Γ Ren.id) s c (fun g => hs.projTerm η ls ps g t)
        (fun g => hs.projTerm η ls ps g u) f := fun g _ => (key g).1
    have pxx : PreRel (PF Γ Ren.id) s c _ _ f := fun g _ => (key g).2
    exact ih0 f _ pxx (proj_red hs hl hred f) (proj_facts hE hΓ hs hps htI f)
      ((e f _ _ pxy _ _).2 (hu.2.2 f))

/-- `≡` terms that reduce to comparable neutrals are related. -/
theorem TyB2U.reflect {K : Nat} {U : URel ζ K}
    (hUr : ∀ (l : Level 0) (hl : lev l < K) {n : Nat} (Γ : Ctx ζ 0 0 n) (t t' : Expr ζ 0 n),
      E[Γ] ⊢ ok → E[Γ] ⊢ t ≡ t' : .sort l → NeRX E Γ t t' → U l hl Γ t t')
    {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop}
    (h : TyB2U E K U Γ T P) : E[Γ] ⊢ ok → ∀ {t t' : Expr ζ 0 n}, E[Γ] ⊢ t ≡ t' : T →
      NeRX E Γ t t' → P t t' := by
  induction h with
  | prop hT hP => intro _ t t' d _; exact (hP t t').2 d
  | ne hl hT hTe he hP => intro _ t t' d hn; exact (hP t t').2 ⟨d, hn⟩
  | univ l hl hT hTs hP =>
    intro hΓ t t' d hn
    have d' := (TypeEq.ofDefEq (whredXS_sort hE hΓ hT hTs)).conv d
    obtain ⟨e, e', h1, h2, h3⟩ := hn
    exact (hP t t').2 ⟨d, hUr l hl _ t t' hΓ d' ⟨e, e', h1, h2, h3⟩,
      ⟨e, e', h1, .ne h3.isNe.1, h2, .ne h3.isNe.2, fun _ => h3⟩⟩
  | @pi n Γ T A B l₁ l₂ P PA PB hl hT hTp hA hB hdom hcod hresp hP _ ihB =>
    intro hΓ t t' d hn
    refine (hP t t').2 ⟨d, fun Δ ρ a a' hρ ha => ?_⟩
    have hTpi := TypeEq.ofDefEq (whredXS_sort hE hΓ hT hTp)
    have dpi : E[Δ] ⊢ Norm.ren ρ t ≡ Norm.ren ρ t' :
        .forallE (Norm.ren ρ A) (B.subst (renS ρ).lift) :=
      hρ.defeq (hTpi.conv d)
    have haa := (hdom Δ ρ hρ).typed ha
    obtain ⟨e, e', h1, h2, h3⟩ := hn.ren hρ
    exact ihB Δ ρ a a' hρ ha hρ.wf (app_congr dpi haa)
      ⟨_, _, WHRedXS.app h1, WHRedXS.app h2, .app h3 haa⟩
  | ind PF hns hl hT hTi hF hresp hP ih =>
    intro hΓ t t' d hn
    exact (hP t t').2 ⟨d, .ne hn⟩
  | @struct n Γ T ι η s c ls ps is P hs PF hps hl hT hTi hF hresp hP ih =>
    intro hΓ t t' d hn
    refine (hP t t').2 ⟨d, ?_⟩
    have dI : E[Γ] ⊢ t ≡ t' : .ind η s ls ps hs.indices := by
      have := (TypeEq.ofDefEq (whredXS_sort hE hΓ hT hTi)).conv d
      rwa [hs.indices_eq is] at this
    have ih0 : ∀ f fds, PreRel (PF Γ Ren.id) s c fds fds f → ∀ {t t' : Expr ζ 0 n},
        E[Γ] ⊢ t ≡ t' : fieldTy E η s c ls ps fds f → NeRX E Γ t t' →
          PF Γ Ren.id s c fds f t t' := fun f fds pre t t' d hn => by
      have h := ih Γ Ren.id (TRen.id hΓ) f fds pre hΓ (t := t) (t' := t')
      simp only [ren_id_eq] at h
      exact h d hn
    have hnn : NeRX E Γ t t := hn.trans hE hΓ hn.symm
    have pxx : ∀ f, PF Γ Ren.id s c (fun g => hs.projTerm η ls ps g t) f
        (hs.projTerm η ls ps f t) (hs.projTerm η ls ps f t) :=
      fin_strong fun f ihf => ih0 f _ (fun g hg => ihf g hg)
        (proj_facts hE hΓ hs hps dI.left f) (NeRX.proj hE hΓ hs hl hps dI.left hnn f)
    refine ⟨pxx, fun f => ?_⟩
    have hcongr := hs.projTerm_congr (hE.entryWF η).block f (fun p => hps p) dI
    rw [Inductive.IsStructure.projType_eq_projTypeWith] at hcongr
    exact ih0 f _ (fun g _ => pxx g) hcongr (NeRX.proj hE hΓ hs hl hps dI hn f)

end

section
variable {E : Env ζ} (hE : EnvWF E)
include hE

theorem TyB2.headTy {K n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {T T' : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} {u : Level 0} (h : TyB2 E K Γ T P)
    (hT' : E[Γ] ⊢ T' : .sort u) (hred : E ⊢ T' ⤳ₓ* T) : TyB2 E K Γ T' P := by
  rw [TyB2_eq] at h ⊢
  exact TyB2U.headTy hE hΓ h hT' hred

theorem UnivB2.head {l : Level 0} {n : Nat} {Γ : Ctx ζ 0 0 n} {t s A' : Expr ζ 0 n}
    (h : UnivB2 E l Γ s A') (hred : E ⊢ t ⤳ₓ* s) (ht : E[Γ] ⊢ t : .sort l) :
    UnivB2 E l Γ t A' := by
  intro m Δ ρ hρ
  obtain ⟨P, h1, h2⟩ := h Δ ρ hρ
  exact ⟨P, TyB2.headTy hE hρ.wf h1 (hρ.defeq ht) (WHRedXS.ren ρ hred), h2⟩

theorem TyB2.head {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ T P) (hΓ : E[Γ] ⊢ ok)
    {t s s' : Expr ζ 0 n} (hred : E ⊢ t ⤳ₓ* s) (ht : E[Γ] ⊢ t : T) (hs : P s s') : P t s' := by
  rw [TyB2_eq] at h
  exact TyB2U.head hE (U := fun l _ {_} Γ A A' => UnivB2 E l Γ A A')
    (fun _ _ _ _ _ _ _ h hred ht => UnivB2.head hE h hred ht)
    (fun _ _ _ _ _ _ h => h.symm) (fun _ _ _ _ _ _ _ _ h h' => h.trans hE h') h hΓ hred ht hs

omit hE in
theorem UnivB2.reflect {l : Level 0} {n : Nat} {Γ : Ctx ζ 0 0 n} {t t' : Expr ζ 0 n}
    (d : E[Γ] ⊢ t ≡ t' : .sort l) (hn : NeRX E Γ t t') : UnivB2 E l Γ t t' := by
  intro m Δ ρ hρ
  have dρ : E[Δ] ⊢ Norm.ren ρ t ≡ Norm.ren ρ t' : .sort l := hρ.defeq d
  obtain ⟨e, e', h1, h2, h3⟩ := hn.ren hρ
  have hTT : E[Δ] ⊢ Norm.ren ρ t ≡ Norm.ren ρ t' typ := .ofDefEq dρ
  by_cases hl0 : l = .zero
  · subst hl0
    refine ⟨fun s s' => E[Δ] ⊢ s ≡ s' : Norm.ren ρ t, ?_, ?_⟩
    · rw [TyB2_eq]; exact .prop dρ.left fun _ _ => Iff.rfl
    · rw [TyB2_eq]
      exact .prop dρ.right fun _ _ => ⟨hTT.conv, hTT.symm.conv⟩
  · refine ⟨fun s s' => E[Δ] ⊢ s ≡ s' : Norm.ren ρ t ∧ NeRX E Δ s s', ?_, ?_⟩
    · rw [TyB2_eq]; exact .ne hl0 dρ.left h1 h3.isNe.1 fun _ _ => Iff.rfl
    · rw [TyB2_eq]
      exact .ne hl0 dρ.right h2 h3.isNe.2 fun _ _ =>
        and_congr ⟨hTT.conv, hTT.symm.conv⟩ Iff.rfl

/-- **Reflection**: `≡` terms that reduce to comparable neutrals are related, at every
reducible type. -/
theorem TyB2.reflect {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ T P) (hΓ : E[Γ] ⊢ ok)
    {t t' : Expr ζ 0 n} (d : E[Γ] ⊢ t ≡ t' : T) (hn : NeRX E Γ t t') : P t t' := by
  rw [TyB2_eq] at h
  exact TyB2U.reflect hE (fun _ _ _ _ _ _ _ d hn => UnivB2.reflect d hn) h hΓ d hn

end

/-! ## Witness: `Nat` -/

section Witness
open CaseTrees.Indexed.NatBlock

variable {E : Env ζ} {ηN : Head ζ (.inductive natSig)}

/-- The element relation at `Nat`: constructors with related recursive fields, or comparable
neutrals (`Nat` has no ordinary fields). -/
def NatRel (E : Env ζ) (ηN : Head ζ (.inductive natSig)) {n : Nat} (Γ : Ctx ζ 0 0 n)
    (t t' : Expr ζ 0 n) : Prop :=
  E[Γ] ⊢ t ≡ t' : natT ηN ∧ IndEl E Γ ηN Fin.elim0 (fun _ _ _ _ _ _ => False) 0 t t'

theorem nat_nfields (s : Fin 1) (c : Fin 2) : (natSig.ctors s c).nfields = 0 := by
  rcases c with ⟨_ | _ | _, hc⟩
  · rfl
  · rfl
  · omega

/-- **`Nat` is reducible** at every universe bound, with the relation `NatRel`. -/
theorem tyB2_nat (hb : (E.get ηN).block = natBlock) {n : Nat} (Γ : Ctx ζ 0 0 n) (K : Nat) :
    TyB2 E K Γ (natT ηN) (NatRel E ηN Γ) := by
  rw [TyB2_eq]
  refine .ind (s := 0) (ls := Fin.elim0) (ps := Fin.elim0) (is := Fin.elim0)
    (fun _ _ _ _ _ _ _ _ => False) (fun s c => ?_) (natBlock_level_ne hb _) ?_
    (show E ⊢ natT ηN ⤳ₓ* .ind ηN 0 Fin.elim0 Fin.elim0 Fin.elim0 from .refl)
    (fun _ _ _ s c f _ _ => (Fin.cast (nat_nfields s c) f).elim0)
    (fun _ _ _ s c f _ _ _ => (Fin.cast (nat_nfields s c) f).elim0) fun _ _ => Iff.rfl
  · have hs : s = 0 := Subsingleton.elim _ _
    subst hs
    exact natBlock_not_structure hb c
  · have h := natT_typed (E := E) (Γ := Γ) hb
    convert h using 2
    rw [hb]
    rfl

theorem natRel_zero (hb : (E.get ηN).block = natBlock) {n : Nat} (Γ : Ctx ζ 0 0 n) :
    NatRel E ηN Γ (zeroT ηN) (zeroT ηN) :=
  ⟨zeroT_typed hb, .ctor (s := 0) (c := 0) .refl .refl (fun f => absurd f.isLt (by simp))
    (fun f => absurd f.isLt (by simp)) (fun f => absurd f.isLt (by simp))
    fun f => absurd f.isLt (by simp)⟩

theorem natRel_one (hb : (E.get ηN).block = natBlock) {n : Nat} (Γ : Ctx ζ 0 0 n) :
    NatRel E ηN Γ (succT ηN (zeroT ηN)) (succT ηN (zeroT ηN)) :=
  ⟨succT_typed hb (zeroT_typed hb), .ctor (s := 0) (c := 1) (recFds := ![zeroT ηN])
    (recFds' := ![zeroT ηN]) .refl .refl (fun f => absurd f.isLt (by simp))
    (fun f => absurd f.isLt (by simp)) (fun f => by
      obtain ⟨_ | _, hf⟩ := f
      · exact ⟨_, zeroT_typed hb⟩
      · exact absurd hf (by simp)) fun f => by
      obtain ⟨_ | _, hf⟩ := f
      · exact (natRel_zero hb Γ).2
      · exact absurd hf (by simp)⟩

theorem natRel_var {n : Nat} (Γ : Ctx ζ 0 0 n) (hΓ : E[Γ.snoc (natT ηN)] ⊢ ok) :
    NatRel E ηN (Γ.snoc (natT ηN)) (.var (Fin.last n)) (.var (Fin.last n)) :=
  ⟨by
    have h := hΓ.var (Fin.last n)
    convert h using 1
    simp [Ctx.get]
    show Expr.ind ηN 0 Fin.elim0 Fin.elim0 Fin.elim0 =
      Expr.wk (Expr.ind ηN 0 Fin.elim0 Fin.elim0 Fin.elim0)
    simp only [Expr.wk, Expr.wkFrom]
    simp only [Expr.rename]; congr 1 <;> funext i <;> exact i.elim0,
    .ne ⟨_, _, .refl, .refl, .var _⟩⟩

end Witness

end NaturalModel.Norm
