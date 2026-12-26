import NaturalModel.Norm.Norm2BinTy

/-!
# The recursor in the binary relation

The recursor case of the fundamental lemma for `TyB2`, for open terms, as far as it is a statement about one step of the major:

* on comparable neutral majors (`Ne.recr`), two recursors with `≡` parameters, motives, minors
  and indices are related at every reducible type of the result, by reflection, when the η-rule
  of `WHRedX` does not fire (`StuckMin`; `recr_ne_rel`, through `NeRX.recr`);
* on constructor majors (ι), a recursor reduces to the minor premise applied to the fields and
  the induction hypotheses (`recr_ctor_red`), so two recursors are related as soon as their
  ι-reducts are (`recr_ctor_rel`, by weak-head expansion on both sides);
* `recr_rel`: two recursors on majors related at an inductive type (`IndEl`) are related as
  soon as the ι-reducts are related for every pair of related constructor reducts of the
  majors: the constructor case of `IndEl` goes to ι, its neutral case to reflection.

What remains of the recursor case is the relation of the ι-reducts: the minor premise is a
function of the fields and of the induction hypotheses (the recursors on the recursive fields,
related by induction on `IndEl`), at the type `caseFnType`; with indices, the motive applied to
the constructor's target indices (a condition on the fibre).
-/

namespace NaturalModel.Norm

open Metalean Relation

variable {ζ : Sigs} {E : Env ζ}

/-- ι after reducing the major to a constructor. -/
theorem recr_ctor_red {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {ms : Fin ι.nsorts → Expr ζ 0 n} {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n} {c : Fin (ι.nctors s)}
    {ls₂ : Fin ι.nlevels → Level 0} {ps₂ : Fin ι.nparams → Expr ζ 0 n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n} (hst : StuckMin E η s ls mins)
    (h : E ⊢ maj ⤳ₓ* .ctor η s c ls₂ ps₂ fds recFds) :
    E ⊢ .recr η s ls l ps ms mins is maj ⤳ₓ*
      (E.get η).block.iotaRhs η ls l ps ms mins s c fds recFds :=
  (WHRedXS.recr ⟨hst, c.pos⟩ h).tail .iota

variable (hE : EnvWF E)
include hE

/-- Weak-head expansion on both sides. -/
theorem TyB2.head2 {K n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (h : TyB2 E K Γ T P) (hΓ : E[Γ] ⊢ ok)
    {t s t' s' : Expr ζ 0 n} (hred : E ⊢ t ⤳ₓ* s) (ht : E[Γ] ⊢ t : T) (hred' : E ⊢ t' ⤳ₓ* s')
    (ht' : E[Γ] ⊢ t' : T) (hs : P s s') : P t t' := by
  have hper := TyB2.per hE h hΓ
  exact TyB2.head hE h hΓ hred ht (hper.1 _ _ (TyB2.head hE h hΓ hred' ht' (hper.1 _ _ hs)))

/-- **The recursor on comparable neutral majors**, when the η-rule does not fire (`StuckMin`:
the sort is not a structure, or the minor is a selector). -/
theorem recr_ne_rel {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {l : Level 0}
    {ps ps' : Fin ι.nparams → Expr ζ 0 n} {ms ms' : Fin ι.nsorts → Expr ζ 0 n}
    {mins mins' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {is is' : Fin (ι.nindices s) → Expr ζ 0 n} {maj maj' X : Expr ζ 0 n}
    (hst : StuckMin E η s ls mins) (hst' : StuckMin E η s ls mins')
    (hp : ∀ p, ∃ A, E[Γ] ⊢ ps p ≡ ps' p : A) (hm : ∀ s, ∃ A, E[Γ] ⊢ ms s ≡ ms' s : A)
    (hmin : ∀ s c, ∃ A, E[Γ] ⊢ mins s c ≡ mins' s c : A)
    (hi : ∀ i, ∃ A, E[Γ] ⊢ is i ≡ is' i : A) (hmaj : E[Γ] ⊢ maj ≡ maj' : X)
    (hn : NeRX E Γ maj maj') {K : Nat} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop}
    (hT : TyB2 E K Γ T P)
    (d : E[Γ] ⊢ .recr η s ls l ps ms mins is maj ≡ .recr η s ls l ps' ms' mins' is' maj' : T) :
    P (.recr η s ls l ps ms mins is maj) (.recr η s ls l ps' ms' mins' is' maj') :=
  TyB2.reflect hE hT hΓ d (NeRX.recr hE hΓ hst hst' hp hm hmin hi hmaj hn)

/-- **The recursor on constructor majors**, when the η-rule does not fire: related as soon as the
ι-reducts are. -/
theorem recr_ctor_rel {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {l : Level 0}
    {ps ps' : Fin ι.nparams → Expr ζ 0 n} {ms ms' : Fin ι.nsorts → Expr ζ 0 n}
    {mins mins' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {is is' : Fin (ι.nindices s) → Expr ζ 0 n} {maj maj' : Expr ζ 0 n} {c : Fin (ι.nctors s)}
    {ls₂ ls₂' : Fin ι.nlevels → Level 0} {ps₂ ps₂' : Fin ι.nparams → Expr ζ 0 n}
    {fds fds' : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds recFds' : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n}
    (hst : StuckMin E η s ls mins) (hst' : StuckMin E η s ls mins')
    (h : E ⊢ maj ⤳ₓ* .ctor η s c ls₂ ps₂ fds recFds)
    (h' : E ⊢ maj' ⤳ₓ* .ctor η s c ls₂' ps₂' fds' recFds') {K : Nat} {T : Expr ζ 0 n}
    {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (hT : TyB2 E K Γ T P)
    (ht : E[Γ] ⊢ .recr η s ls l ps ms mins is maj : T)
    (ht' : E[Γ] ⊢ .recr η s ls l ps' ms' mins' is' maj' : T)
    (hrhs : P ((E.get η).block.iotaRhs η ls l ps ms mins s c fds recFds)
      ((E.get η).block.iotaRhs η ls l ps' ms' mins' s c fds' recFds')) :
    P (.recr η s ls l ps ms mins is maj) (.recr η s ls l ps' ms' mins' is' maj') :=
  TyB2.head2 hE hT hΓ (recr_ctor_red hst h) ht (recr_ctor_red hst' h') ht' hrhs

/-- **The recursor on related majors** of a block without structure constructor (the blocks
whose relation is `IndEl`): the constructor case of `IndEl` goes to ι, the neutral case to
reflection. -/
theorem recr_rel {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {l : Level 0}
    {ps ps' : Fin ι.nparams → Expr ζ 0 n} {ms ms' : Fin ι.nsorts → Expr ζ 0 n}
    {mins mins' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {is is' : Fin (ι.nindices s) → Expr ζ 0 n} {maj maj' X : Expr ζ 0 n} {PF : FRel ζ ι n}
    (hns : ∀ c, ¬ (E.get η).block.IsStructure s c) (hI : IndEl E Γ η ls PF s maj maj')
    (hp : ∀ p, ∃ A, E[Γ] ⊢ ps p ≡ ps' p : A) (hm : ∀ s, ∃ A, E[Γ] ⊢ ms s ≡ ms' s : A)
    (hmin : ∀ s c, ∃ A, E[Γ] ⊢ mins s c ≡ mins' s c : A)
    (hi : ∀ i, ∃ A, E[Γ] ⊢ is i ≡ is' i : A) (hmaj : E[Γ] ⊢ maj ≡ maj' : X)
    {K : Nat} {T : Expr ζ 0 n} {P : Expr ζ 0 n → Expr ζ 0 n → Prop} (hT : TyB2 E K Γ T P)
    (d : E[Γ] ⊢ .recr η s ls l ps ms mins is maj ≡ .recr η s ls l ps' ms' mins' is' maj' : T)
    (hiota : ∀ (c : Fin (ι.nctors s)) (ps₂ ps₂' : Fin ι.nparams → Expr ζ 0 n)
      (fds fds' : Fin (ι.ctors s c).nfields → Expr ζ 0 n)
      (recFds recFds' : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n),
      E ⊢ maj ⤳ₓ* .ctor η s c ls ps₂ fds recFds → E ⊢ maj' ⤳ₓ* .ctor η s c ls ps₂' fds' recFds' →
      (∀ f, PF s c fds f (fds f) (fds f)) → (∀ f, PF s c fds f (fds f) (fds' f)) →
      (∀ f, IndEl E Γ η ls PF ((ι.ctors s c).recursiveTarget f) (recFds f) (recFds' f)) →
      P ((E.get η).block.iotaRhs η ls l ps ms mins s c fds recFds)
        ((E.get η).block.iotaRhs η ls l ps' ms' mins' s c fds' recFds')) :
    P (.recr η s ls l ps ms mins is maj) (.recr η s ls l ps' ms' mins' is' maj') := by
  cases hI with
  | ctor h1 h2 hself hrel _ hr =>
    exact recr_ctor_rel hE hΓ (fun c h => (hns c h).elim) (fun c h => (hns c h).elim) h1 h2 hT
      d.left d.right (hiota _ _ _ _ _ _ _ h1 h2 hself hrel hr)
  | ne hn =>
    exact recr_ne_rel hE hΓ (fun c h => (hns c h).elim) (fun c h => (hns c h).elim) hp hm hmin hi
      hmaj hn hT d

end NaturalModel.Norm
