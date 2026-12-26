import Metalean.Typing.Substitution

/-!
# Strengthening of Metalean's conversion past an inhabited binder

Strengthening past one binder says: two terms convertible after weakening past a binder of type
`A` in `Γ` are convertible in `Γ`. This file proves it at a binder whose type is inhabited in `Γ`,
by Metalean's substitution lemma (`Defeq.inst_congr`) at the inhabitant, and gives inhabitants of
some classes of binder types:

* `defeqStrengthen1_of_inhabited`: past a binder whose type has an inhabitant in `Γ`.
* `SortInh u`: the level `u` is `0` or a successor; `sort_inhabited` gives an inhabitant of
  `Sort u` (`∀ p : Prop, p` at `0`, `Sort v` at `v + 1`).
* `SortInhI u`: `SortInh` closed under `imax`; `sortI_inhabited` (a `Π`-type from an inhabitant
  of `Sort a` into one of `Sort b` inhabits `Sort (imax a b)`).
* `sort_inhabited_of_ind`, `defeqStrengthen1_sort_of_ind`: an inductive type of the environment
  without parameters or indices inhabits its sort (`PUnit.{u}` inhabits `Sort u` at a universe
  parameter `u`).
* `PiSorts A`: `A` is `Sort u` with `SortInhI u` or inhabited in `Γ`, or a `Π`-type over a type of
  `Γ` whose codomain is one (`Π`-types of sorts); `piSorts_inhabited` gives an inhabitant (λs over
  the inhabitant of the sort).
* `defeqStrengthen1_piSorts`: strengthening past a binder whose type is in `PiSorts`.
* `TelePiSorts`, `defeqStrengthen_telePiSorts`, `strengthen_telePiSorts`: the same past a telescope
  of such binders.

A sort `Sort u` with `u` outside `SortInhI` (a universe parameter, a `max` of them) has no closed
inhabitant built from sorts and `Π`-types (a `Π`-type lives in `Sort (imax a b)`, whose codomain
level `b` would need an inhabitant of `Sort u` again); it has one when the environment has an
inductive type at that level without parameters or indices (`PUnit.{u}`), and otherwise this route
does not reach it. Counterpart: the strengthening lemma of PCUIC (`MR P/PCUICStrengthening.v`), proved
there for untyped conversion through confluence; here it is the special case of a substitution.
-/

open Metalean

namespace NaturalModel.AdeqUni.Strengthen1

variable {ζ : Sigs} {E : Env ζ}

/-- **Strengthening of conversion past an inhabited binder**: two terms convertible after weakening
past a binder whose type `A` has an inhabitant `s` in `Γ` are convertible in `Γ` (at the type
instantiated at `s`). -/
theorem defeqStrengthen1_of_inhabited {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {A a b : Expr ζ ℓ n}
    {T : Expr ζ ℓ (n + 1)} (h : E[Γ.snoc A] ⊢ a.wk ≡ b.wk : T) {s : Expr ζ ℓ n}
    (hs : E[Γ] ⊢ s : A) : E[Γ] ⊢ a ≡ b : T.inst s := by
  have := Defeq.inst_congr h hs
  simpa using this

/-- The levels whose sort is inhabited by a term built from sorts and `Π`-types: `0` and the
successors. -/
def SortInh {ℓ : Nat} (u : Level ℓ) : Prop := u = .zero ∨ ∃ v, u = .succ v

/-- **An inhabitant of `Sort u`** for `SortInh u`: `∀ p : Prop, p` at `0`, `Sort v` at `v + 1`. -/
theorem sort_inhabited {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ}
    (hu : SortInh u) : ∃ s, E[Γ] ⊢ s : .sort u := by
  rcases hu with rfl | ⟨v, rfl⟩
  · refine ⟨.forallE (.sort .zero) (.var (Fin.last n)), ?_⟩
    have hs0 : E[Γ.snoc (.sort .zero)] ⊢ (Γ.snoc (.sort .zero)).get (Fin.last n) :
        .sort (.succ .zero) := by
      rw [Ctx.get_last]; exact Defeq.sortDF
    have h1 : E[Γ.snoc (.sort .zero)] ⊢ .var (Fin.last n) : .sort .zero := by
      have := Defeq.var hs0
      rw [Ctx.get_last] at this
      exact this
    have h2 := Defeq.forallEDF (l₁ := .succ .zero) (l₂ := .zero) (Defeq.sortDF (Γ := Γ)) h1 h1
    simpa [Level.imax_zero] using h2
  · exact ⟨.sort v, .sortDF⟩

/-- The levels whose sort has an inhabitant built from sorts and `Π`-types: `0`, the successors,
and `imax a b` of two such (a `Π`-type from an inhabitant of `Sort a` into one of `Sort b`). -/
inductive SortInhI {ℓ : Nat} : Level ℓ → Prop
  | zero : SortInhI .zero
  | succ (v : Level ℓ) : SortInhI (.succ v)
  | imax {a b : Level ℓ} : SortInhI a → SortInhI b → SortInhI (.imax a b)

/-- **An inhabitant of `Sort u`** for `SortInhI u`, in every context. -/
theorem sortI_inhabited {ℓ : Nat} {u : Level ℓ} (hu : SortInhI u) :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, ∃ s, E[Γ] ⊢ s : .sort u := by
  induction hu with
  | zero => exact fun {_ _} => sort_inhabited (.inl rfl)
  | succ v => exact fun {_ _} => sort_inhabited (.inr ⟨v, rfl⟩)
  | @imax a b _ _ iha ihb =>
    intro n Γ
    obtain ⟨X, hX⟩ := iha (Γ := Γ)
    obtain ⟨Y, hY⟩ := ihb (Γ := Γ)
    have hY' : E[Γ.snoc X] ⊢ Y.wk : .sort b := Defeq.wk X hY
    exact ⟨.forallE X Y.wk, .forallEDF hX hY' hY'⟩

/-- **An inductive type of the environment without parameters or indices inhabits its sort**
(`PUnit.{u}` inhabits `Sort u` at a universe parameter `u`, where sorts and `Π`-types give no
inhabitant). -/
theorem sort_inhabited_of_ind {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (hnp : ι.nparams = 0) (hni : ι.nindices s = 0)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} :
    ∃ x, E[Γ] ⊢ x : .sort ((E.get η).block.level{ls}) :=
  ⟨.ind η s ls (fun p => absurd p.isLt (by omega)) (fun i => absurd i.isLt (by omega)),
    .indDF (fun p => absurd p.isLt (by omega)) (fun i => absurd i.isLt (by omega))⟩

/-- **`Π`-types of sorts**: `Sort u` with `SortInhI u`, or a sort inhabited in `Γ` (for instance by
`sort_inhabited_of_ind`), or `Π x : A₁, A₂` with `A₁` a type of `Γ` and `A₂` a `Π`-type of sorts
under `x`. -/
inductive PiSorts {ℓ : Nat} : {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Prop
  | sort {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ} : SortInhI u → PiSorts Γ (.sort u)
  | inh {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ} :
      (∃ x, E[Γ] ⊢ x : .sort u) → PiSorts Γ (.sort u)
  | pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {A₁ : Expr ζ ℓ n} {A₂ : Expr ζ ℓ (n + 1)} {l : Level ℓ} :
      E[Γ] ⊢ A₁ : .sort l → PiSorts (Γ.snoc A₁) A₂ → PiSorts Γ (.forallE A₁ A₂)

/-- **An inhabitant of a `Π`-type of sorts.** -/
theorem piSorts_inhabited {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {A : Expr ζ ℓ n}
    (hA : PiSorts (E := E) Γ A) : ∃ s, E[Γ] ⊢ s : A := by
  induction hA with
  | sort hu => exact sortI_inhabited hu
  | inh hx => exact hx
  | pi hA₁ hA₂ ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨l₂, hl₂⟩ := hs.regular
    exact ⟨.lam _ s, .lamDF hA₁ hl₂ hl₂ hs hs⟩

/-- **Strengthening past a binder whose type is in `PiSorts`** (sorts and `Π`-types with an
inhabitant). -/
theorem defeqStrengthen1_piSorts {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {A a b : Expr ζ ℓ n}
    {T : Expr ζ ℓ (n + 1)} (hA : PiSorts (E := E) Γ A)
    (h : E[Γ.snoc A] ⊢ a.wk ≡ b.wk : T) : ∃ T' : Expr ζ ℓ n, E[Γ] ⊢ a ≡ b : T' := by
  obtain ⟨s, hs⟩ := piSorts_inhabited hA
  exact ⟨_, defeqStrengthen1_of_inhabited h hs⟩

/-- **Strengthening past a binder `Sort u` at the level of an inductive type of the environment
without parameters or indices** (a universe parameter `u` with `PUnit.{u}` in the environment). -/
theorem defeqStrengthen1_sort_of_ind {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ) (hnp : ι.nparams = 0) (hni : ι.nindices s = 0)
    {Γ : Ctx ζ ℓ 0 n} {a b : Expr ζ ℓ n} {T : Expr ζ ℓ (n + 1)}
    (h : E[Γ.snoc (.sort ((E.get η).block.level{ls}))] ⊢ a.wk ≡ b.wk : T) :
    ∃ T' : Expr ζ ℓ n, E[Γ] ⊢ a ≡ b : T' := by
  obtain ⟨x, hx⟩ := sort_inhabited_of_ind (E := E) (Γ := Γ) η s ls hnp hni
  exact ⟨_, defeqStrengthen1_of_inhabited h hx⟩

/-- **A telescope of `Π`-types of sorts** over `Γ`: each binder's type is in `PiSorts` in the context
of `Γ` and the binders before it. -/
inductive TelePiSorts {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) : {m : Nat} → Ctx ζ ℓ n m → Prop
  | nil : TelePiSorts Γ .nil
  | snoc {m : Nat} {Δ : Ctx ζ ℓ n m} {A : Expr ζ ℓ m} :
      TelePiSorts Γ Δ → PiSorts (E := E) (Γ ++ Δ) A → TelePiSorts Γ (Δ.snoc A)

/-- The end index of a telescope is not below its start. -/
theorem tele_le' {T : Nat → Type} : ∀ {a b : Nat}, Tele T a b → a ≤ b
  | _, _, .nil => Nat.le_refl _
  | _, _, .snoc Δ' _ => Nat.le_succ_of_le (tele_le' Δ')

/-- **Strengthening of conversion past a telescope of `Π`-types of sorts** (the telescope form of
`defeqStrengthen1_piSorts`, one binder at a time). -/
theorem defeqStrengthen_telePiSorts {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} :
    ∀ {k : Nat} {Δ : Ctx ζ ℓ n (n + k)} {a b : Expr ζ ℓ n} {T : Expr ζ ℓ (n + k)},
      TelePiSorts (E := E) Γ Δ → E[Γ ++ Δ] ⊢ a.wkN k ≡ b.wkN k : T →
        ∃ T' : Expr ζ ℓ n, E[Γ] ⊢ a ≡ b : T'
  | 0, Δ, a, b, T, _, h => by
    cases Δ with
    | nil => exact ⟨T, h⟩
    | snoc Δ' A =>
      have := tele_le' Δ'
      simp only [Nat.add_eq, Nat.add_zero] at this
      omega
  | k + 1, Δ, a, b, T, hΔ, h => by
    cases Δ with
    | snoc Δ' A =>
      cases hΔ with
      | snoc hΔ' hA =>
        obtain ⟨T', hT'⟩ := defeqStrengthen1_piSorts (Γ := Γ ++ Δ') (a := a.wkN k) (b := b.wkN k)
          hA h
        exact defeqStrengthen_telePiSorts hΔ' hT'

/-- **Strengthening of typing past a telescope of `Π`-types of sorts**: a term typed in `Γ ++ Δ` after
weakening past `Δ` is typed in `Γ` (Metalean's typing is the reflexive conversion judgment). -/
theorem strengthen_telePiSorts {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n (n + k)}
    {e : Expr ζ ℓ n} {T : Expr ζ ℓ (n + k)} (hΔ : TelePiSorts (E := E) Γ Δ)
    (h : E[Γ ++ Δ] ⊢ e.wkN k : T) : ∃ T' : Expr ζ ℓ n, E[Γ] ⊢ e : T' :=
  defeqStrengthen_telePiSorts hΔ h

end NaturalModel.AdeqUni.Strengthen1
