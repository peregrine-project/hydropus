import EraseProof.Core.Route6.Card5Q
import EraseProof.Core.Route6.Card3V
import EraseProof.Bridge.InstL

/-!
# `Route6Inh` from the constructors' telescopes in Lean's order

`CtorTeleSorts E η t c ls` collects, for a constructor of a block at universe levels `ls`, what
the Lean declaration is to supply: the field order with its maps, the telescope `fields'` of
`Frontend.ctorTerm` (Metalean's field telescope permuted to Lean's order), a telescope `Θ`
binderwise convertible to the parameters followed by `fields'` (`Card3L`: the translated binders
of the constructor's Lean type), a Lean position for every ordinary field, and at each such
position a binder of `Θ` in `FieldInhR` (in `EntryInh`: a sort at a level of `SortInhI`, an
inductive type whose sort has a value, a `Π`-type into such a binder, a definition of one; or
the variable of a parameter of `R`, by default none).

`route6Inh_of_ctorTeles`: for a block without indices whose recursive fields have arity zero and
with a constructor without recursive fields per sort, `CtorTeleSorts` at every constructor with
an ordinary field and every level instantiation gives `Route6Inh`. The values of the sorts are
the constructors without recursive fields at the inhabitants of their ordinary fields
(`ctorTele_inhabited`,
`ordinary_of_leanSubst`, `ctor_noRec_typed`); with them the telescopes of the other constructors
are inhabited, the recursive fields by the values.

With `route6V_of_noRec` and `visitApp_recV6` this reduces the hook `BindsRoute6InhV` to
`CtorTeleSorts` at the bindings of the block. Deriving it from the program's declarations needs
the instantiation of the constructor's universe parameters in `ctor_type_teleTypeEq_of_lookup`,
the entries of `Θ` at sort-typed Lean binders, and the Lean positions from the order's
permutation property; this file does not do that derivation.

`indInh_of_ctorTele`: a sort of a block without indices with a constructor without recursive
fields whose telescope is `CtorTeleSorts` has a value at all typed parameters (`IndInh`).

Counterpart: none in MetaRocq (no separate recursor node; PCUIC's `tCase` branches are typed in
their own contexts).
-/

open Metalean

namespace Middle.Feat.BrecOn

variable {ζ : Sigs} {E : Env ζ}

/-- **The telescope of a constructor in Lean's order with sorts at the ordinary fields**, at the
universe levels `ls` (see the module docstring): the binder of `Θ` at every ordinary field is in
`FieldInhR`, or is the sort that is also `Θ`'s binder at a parameter, or is the weakening of a
closed type with a closed inhabitant (`ctorTele_inhabitedT`). -/
def CtorTeleSorts (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) (t : Fin ι.nsorts)
    (c : Fin (ι.nctors t)) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (R : Fin ι.nparams → Prop := fun _ => False) : Prop :=
  ∃ (order : List Nat)
    (π πinv : Fin ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) →
      Option (Fin ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields)))
    (fields' : Ctx ζ ℓ ι.nparams
      (ι.nparams + ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields)))
    (Θ : Ctx ζ ℓ 0 (ι.nparams + ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields))),
    Frontend.orderMaps? order ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) =
      some (π, πinv) ∧
    Ctx.permute? (k := (ι.ctors t c).nfields + (ι.ctors t c).nrecFields)
      (Nat.add_assoc _ _ _) π πinv
      (((E.get η).block.ctors t c).fieldTele η ls fun p => .var p) = some fields' ∧
    TeleTypeEq E .nil ((E.get η).block.params{ls} ++ fields') Θ ∧
    (∀ f : Fin (ι.ctors t c).nfields, ∃ (j : Nat)
      (hj : j < (ι.ctors t c).nfields + (ι.ctors t c).nrecFields),
      π ⟨j, hj⟩ = some (Fin.castAdd _ f)) ∧
    ∀ (j : Nat) (hj : j < (ι.ctors t c).nfields + (ι.ctors t c).nrecFields)
      (o : Fin ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields)), π ⟨j, hj⟩ = some o →
      o.val < (ι.ctors t c).nfields →
      FieldInhR E R (Θ.entry (p := ι.nparams + j) (Nat.zero_le _) (by omega)) ∨
        (∃ (l : Level ℓ) (q : Fin ι.nparams),
          Θ.entry (p := ι.nparams + j) (Nat.zero_le _) (by omega) = .sort l ∧
          Θ.entry (p := q.val) (Nat.zero_le _) (by omega) = .sort l) ∨
        ∃ (A₀ x₀ : Expr ζ ℓ 0), E[.nil] ⊢ x₀ : A₀ ∧
          Θ.entry (p := ι.nparams + j) (Nat.zero_le _) (by omega) = A₀.wkClosed

/-- **`Route6Inh` from the constructors' telescopes in Lean's order**: a block without indices,
recursive fields of arity zero, a constructor without recursive fields per sort, and
`CtorTeleSorts` at every constructor with an ordinary field and every level instantiation. -/
theorem route6Inh_of_ctorTeles (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hni : ∀ s₁, ι.nindices s₁ = 0) (harity : ∀ t c f, (ι.ctors t c).recursiveArity f = 0)
    (c₁ : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁))
    (hr₁ : ∀ s₁, (ι.ctors s₁ (c₁ s₁)).nrecFields = 0)
    (hD : ∀ {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (t : Fin ι.nsorts) (c : Fin (ι.nctors t)),
      0 < (ι.ctors t c).nfields → CtorTeleSorts E η t c ls) : Route6Inh E η := by
  intro ℓ n Γ s ls l ps ms mins is maj T hΓ hR t c
  obtain ⟨-, hps, -, -, -, -⟩ := Metalean.Defeq.recr_typed hE hR
  have hval : ∀ s₁, ∃ x, E[Γ] ⊢ x :
      .ind η s₁ ls ps (fun i => absurd i.isLt (by have := hni s₁; omega)) := by
    intro s₁
    by_cases hnf : (ι.ctors s₁ (c₁ s₁)).nfields = 0
    · exact ⟨_, ctor_noRec_typed hE η s₁ (c₁ s₁) ls ps hps (hr₁ s₁) (hni s₁)
        (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega))⟩
    obtain ⟨order, π, πinv, fields', Θ, hπ, hperm, hΘ, hsurj, hsort⟩ :=
      hD ls s₁ (c₁ s₁) (Nat.pos_of_ne_zero hnf)
    obtain ⟨τ, hτ, hτp⟩ := ctorTele_inhabitedT hE hperm hΘ hΓ hps hni (harity s₁ (c₁ s₁))
      (fun _ => .sort .zero) (fun h => absurd h (by rw [hr₁ s₁]; exact Nat.lt_irrefl 0)) hsort
      (fun _ h => h.elim)
    obtain ⟨xs, hxs⟩ := ordinary_of_leanSubst hπ hperm hsurj hτ hτp
    exact ⟨_, ctor_noRec_typed hE η s₁ (c₁ s₁) ls ps hps (hr₁ s₁) (hni s₁) xs hxs⟩
  choose v hv using hval
  by_cases hnf : (ι.ctors t c).nfields = 0
  · exact ⟨fun f => absurd f.isLt (by omega), fun f => absurd f.isLt (by omega)⟩
  obtain ⟨order, π, πinv, fields', Θ, hπ, hperm, hΘ, hsurj, hsort⟩ :=
    hD ls t c (Nat.pos_of_ne_zero hnf)
  obtain ⟨τ, hτ, hτp⟩ := ctorTele_inhabitedT hE hperm hΘ hΓ hps hni (harity t c) v (fun _ => hv)
    hsort (fun _ h => h.elim)
  exact ordinary_of_leanSubst hπ hperm hsurj hτ hτp

/-- **A sort with a constructor without recursive fields whose telescope is `CtorTeleSorts` has
a value at all typed parameters** (the first half of `route6Inh_of_ctorTeles` at one
constructor): for a block without indices. -/
theorem indInh_of_ctorTele (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hni : ∀ s₁, ι.nindices s₁ = 0) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hr : (ι.ctors s c).nrecFields = 0) {R : Fin ι.nparams → Prop}
    (hD : ∀ {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ), 0 < (ι.ctors s c).nfields →
      CtorTeleSorts E η s c ls R) : IndInh E η s R := by
  intro ℓ n Γ ls ps is hΓ hps hRinh
  have his : is = fun i => absurd i.isLt (by have := hni s; omega) :=
    funext fun i => absurd i.isLt (by have := hni s; omega)
  rw [his]
  by_cases hnf : (ι.ctors s c).nfields = 0
  · exact ⟨_, ctor_noRec_typed hE η s c ls ps hps hr (hni s)
      (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega))⟩
  obtain ⟨order, π, πinv, fields', Θ, hπ, hperm, hΘ, hsurj, hsort⟩ :=
    hD ls (Nat.pos_of_ne_zero hnf)
  obtain ⟨τ, hτ, hτp⟩ := ctorTele_inhabitedT hE hperm hΘ hΓ hps hni
    (fun f => absurd f.isLt (by omega))
    (fun _ => .sort .zero) (fun h => absurd h (by rw [hr]; exact Nat.lt_irrefl 0)) hsort hRinh
  obtain ⟨xs, hxs⟩ := ordinary_of_leanSubst hπ hperm hsurj hτ hτp
  exact ⟨_, ctor_noRec_typed hE η s c ls ps hps hr (hni s) xs hxs⟩

/-- **`Route6V` from the constructors' telescopes** (`route6V_of_noRec` with
`route6Inh_of_ctorTeles`). -/
theorem route6V_of_ctorTeles (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hni : ∀ s₁, ι.nindices s₁ = 0) (harity : ∀ t c f, (ι.ctors t c).recursiveArity f = 0)
    (c₁ : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁))
    (hr₁ : ∀ s₁, (ι.ctors s₁ (c₁ s₁)).nrecFields = 0)
    (hD : ∀ {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (t : Fin ι.nsorts) (c : Fin (ι.nctors t)),
      0 < (ι.ctors t c).nfields → CtorTeleSorts E η t c ls) : Route6V E η :=
  route6V_of_noRec hE hni harity c₁ hr₁ (route6Inh_of_ctorTeles hE hni harity c₁ hr₁ hD)

/-- **`CtorTeleSorts` is stable under the instantiation of universe parameters**: the
constructor's telescope at its own universe parameters gives the telescope at any levels
(`EraseProof.permute?_instL`, `Ctor.fieldTele_instL`, `TeleTypeEq.instLevel`,
`Ctx.entry_instL`). -/
theorem CtorTeleSorts.instLevel {ι : IndSig} {η : Head ζ (.inductive ι)} {t : Fin ι.nsorts}
    {c : Fin (ι.nctors t)} {ℓ ℓ' : Nat} {ls : Fin ι.nlevels → Level ℓ}
    {R : Fin ι.nparams → Prop}
    (ls' : Param ℓ → Level ℓ') (h : CtorTeleSorts E η t c ls R) :
    CtorTeleSorts E η t c (fun p => (ls p){ls'}) R := by
  obtain ⟨order, π, πinv, fields', Θ, hπ, hperm, hΘ, hsurj, hsort⟩ := h
  refine ⟨order, π, πinv, fields'{ls'}, Θ{ls'}, hπ, ?_, ?_, hsurj, fun j hj o ho hor => ?_⟩
  · have h1 := EraseProof.permute?_instL ls' (Nat.add_assoc _ _ _) π πinv
      (((E.get η).block.ctors t c).fieldTele η ls fun p => .var p)
    rw [hperm] at h1
    rw [Ctor.fieldTele_instL] at h1
    exact h1
  · have h1 := TeleTypeEq.instLevel ls' hΘ
    rwa [Ctx.instL_append, Ctx.instL_instL] at h1
  · rcases hsort j hj o ho hor with h | ⟨l, q, h1, h2⟩ | ⟨A₀, x₀, hx, he⟩
    · rw [← Ctx.entry_instL]
      exact .inl (h.instL ls')
    · refine .inr (.inl ⟨l{ls'}, q, ?_, ?_⟩)
      · rw [← Ctx.entry_instL, h1]; rfl
      · rw [← Ctx.entry_instL, h2]; rfl
    · refine .inr (.inr ⟨A₀{ls'}, x₀{ls'}, Defeq.instLevel ls' hx, ?_⟩)
      rw [← Ctx.entry_instL, he, Expr.instL_wkClosed]

end Middle.Feat.BrecOn
