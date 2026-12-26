import EraseProof.Core.Route6.Card5L
import EraseProof.Core.Route6.Card4F

/-!
# A field whose type is the sort of a parameter, from the telescope's conversion

A22's second route, on the Metalean side, in the form the Lean side supplies: the translated
constructor telescope `Θ` converts binderwise to Metalean's parameters and fields
(`TeleTypeEq`), and an ordinary field's binder is the same sort `.sort l` as a parameter's binder.

* `TeleTypeEq.entry_subst`: the entries of binderwise convertible telescopes convert under a
  typed substitution of the left one; `TeleTypeEq.split`: the conversion of an appended
  telescope splits.
* `param_sort_typed`: the value `ps q` of a parameter whose binder in `Θ` is `.sort l` has type
  `.sort l`.
* `ctorTele_inhabitedT`: `ctorTele_inhabited` with such fields, inhabited by the parameter's
  value. `CtorTeleSorts` (`Card4G.lean`) admits them, and `ctorTeleSorts_of_lookupQ`
  (`Card4H.lean`) derives them from the Lean declarations.
Counterpart: none (route 6 has none, R5.4).
-/

namespace Middle.Feat.BrecOn

open Metalean (EnvWF Defeq TypeEq Head)

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ}

/-- **The entries of binderwise convertible telescopes convert under a typed substitution of the
left telescope**, restricted to the binders before the entry. -/
theorem TeleTypeEq.entry_subst {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} :
    ∀ {m : Nat} {Δ Δ' : Metalean.Ctx ζ ℓ n m}, TeleTypeEq E Γ Δ Δ' →
      ∀ {k : Nat} {Γ₂ : Metalean.Ctx ζ ℓ 0 k} {σ : Metalean.Subst ζ ℓ m k},
        E[Γ₂] ⊢ σ ⊣ Γ ++ Δ → ∀ {p : Nat} (hn : n ≤ p) (hp : p < m),
          ∃ σp : Metalean.Subst ζ ℓ p k, (∀ v : Fin p, σp v = σ (v.castLE hp.le)) ∧
            E[Γ₂] ⊢ (Δ.entry hn hp).subst σp ≡ (Δ'.entry hn hp).subst σp typ := by
  intro m Δ Δ' h
  induction h with
  | nil => intro _ _ _ _ p hn hp; omega
  | @snoc m₀ Δ₀ Δ₀' t t' hΔ ht ih =>
    intro k Γ₂ σ hσ p hn hp
    have hσ' : E[Γ₂] ⊢ σ ⊣ (Γ ++ Δ₀).snoc t := hσ
    have hw : E[Γ₂] ⊢ Metalean.Subst.wk.comp σ ⊣ Γ ++ Δ₀ := Metalean.SubstEq.wk_comp hσ'
    by_cases hpm : p = m₀
    · subst hpm
      refine ⟨Metalean.Subst.wk.comp σ, fun v => ?_, ?_⟩
      · simp only [Metalean.Subst.comp, Metalean.Subst.wk, Metalean.Expr.subst]
        rfl
      · simpa only [Metalean.Ctx.entry_snoc_self] using TypeEq.substitution hw ht
    · obtain ⟨σp, hσp, h⟩ := ih hw hn (by omega : p < m₀)
      refine ⟨σp, fun v => ?_, ?_⟩
      · rw [hσp v]
        simp only [Metalean.Subst.comp, Metalean.Subst.wk, Metalean.Expr.subst]
        rfl
      · rw [Metalean.Ctx.entry_snoc_of_lt _ _ _ _ (by omega),
          Metalean.Ctx.entry_snoc_of_lt _ _ _ _ (by omega)]
        exact h

/-- **A binderwise conversion of an appended telescope splits**: the right telescope is an
append whose first part converts with the first part on the left. -/
theorem TeleTypeEq.split {ℓ n p : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {Δp : Metalean.Ctx ζ ℓ n p} :
    ∀ {m : Nat} (Δq : Metalean.Ctx ζ ℓ p m) {Θ : Metalean.Ctx ζ ℓ n m},
      TeleTypeEq E Γ (Δp ++ Δq) Θ →
        ∃ (Θp : Metalean.Ctx ζ ℓ n p) (Θq : Metalean.Ctx ζ ℓ p m), Θ = Θp ++ Θq ∧
          TeleTypeEq E Γ Δp Θp
  | _, .nil, Θ, h => ⟨Θ, .nil, rfl, h⟩
  | _, .snoc Δq t, Θ, h => by
    cases h with
    | snoc hΔ ht =>
      rename_i Θ₀ t'
      obtain ⟨Θp, Θq, rfl, hp⟩ := TeleTypeEq.split Δq hΔ
      exact ⟨Θp, Θq.snoc t', rfl, hp⟩

/-- **A parameter whose translated binder is a sort has that sort as its type**: when the
parameters' and fields' telescope converts binderwise to `Θ` and `Θ`'s entry at the parameter `q`
is `.sort l`, the value `ps q` of the parameter has type `.sort l` (`TeleTypeEq.split`,
`paramsTele_inhabited` for the parameters alone, `TeleTypeEq.entry_subst`, `TypeEq.conv`). The
Metalean-side step of A22's second route from the conversion that `IndBlock` provides. -/
theorem param_sort_typed {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {ℓ k : Nat}
    {ls : Fin ι.nlevels → Metalean.Level ℓ} {F : Metalean.Ctx ζ ℓ ι.nparams (ι.nparams + k)}
    {Θ : Metalean.Ctx ζ ℓ 0 (ι.nparams + k)}
    (hΘ : TeleTypeEq E .nil ((E.get η).block.params{ls} ++ F) Θ)
    {n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (q : Fin ι.nparams) {l : Metalean.Level ℓ}
    (hq : Θ.entry (p := q.val) (Nat.zero_le _) (by omega) = .sort l) :
    E[Γ] ⊢ ps q : .sort l := by
  obtain ⟨Θp, Θq, rfl, hp⟩ := TeleTypeEq.split F hΘ
  obtain ⟨τ, hτ, hτp⟩ := paramsTele_inhabited (E.get η).block (k := 0) (F := .nil) (Θ := Θp) hp hps
    (fun j hj => absurd hj (Nat.not_lt_zero _))
  obtain ⟨σp, hσp, hc⟩ := TeleTypeEq.entry_subst hp hτ (p := q.val) (Nat.zero_le _) q.isLt
  have hΘq : Θp.entry (Nat.zero_le _) q.isLt = .sort l := by
    rw [← hq, Metalean.Ctx.entry_append_left]
  rw [hΘq] at hc
  simp only [Metalean.Expr.subst] at hc
  have h := hps q
  unfold Metalean.Inductive.paramType at h
  refine TypeEq.conv ?_ h
  convert hc using 2
  · funext v
    rw [hσp v, hτp _ (by omega)]
  · rw [Metalean.Ctx.entry_instL]

open Metalean in
/-- **`ctorTele_inhabited` with fields whose type is the sort of a parameter, on `Θ` alone**: the
binder of `Θ` at the Lean position of an ordinary field is in `FieldInhR`, or is a sort `.sort l`
that is also `Θ`'s binder at a parameter `q` (inhabited by `ps q`, `param_sort_typed`), or the
weakening `A₀.wkClosed` of a closed type with a closed inhabitant `x₀` (inhabited by
`x₀.wkClosed`; `Θ` is any telescope of equal types, so a closed type equal to the field's may be
put there). The form in
which the Lean-side condition (the field and the parameter both of Lean type `Sort u`, translated
alike) supplies the case. -/
theorem ctorTele_inhabitedT (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {R : Fin ι.nparams → Prop}
    {c : Fin (ι.nctors s)} {ℓ n : Nat} {ls : Fin ι.nlevels → Level ℓ}
    {π πinv : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) →
      Option (Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))}
    {fields' : Ctx ζ ℓ ι.nparams
      (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))}
    (hperm : Ctx.permute? (k := (ι.ctors s c).nfields + (ι.ctors s c).nrecFields)
      (Nat.add_assoc _ _ _) π πinv (((E.get η).block.ctors s c).fieldTele η ls fun p => .var p) =
        some fields')
    {Θ : Ctx ζ ℓ 0 (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))}
    (hΘ : TeleTypeEq E .nil ((E.get η).block.params{ls} ++ fields') Θ)
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hni : ∀ s₁, ι.nindices s₁ = 0) (harity : ∀ f, (ι.ctors s c).recursiveArity f = 0)
    (v : Fin ι.nsorts → Expr ζ ℓ n)
    (hv : 0 < (ι.ctors s c).nrecFields → ∀ s₁, E[Γ] ⊢ v s₁ :
      .ind η s₁ ls ps (fun i => absurd i.isLt (by have := hni s₁; omega)))
    (hsort : ∀ (j : Nat) (hj : j < (ι.ctors s c).nfields + (ι.ctors s c).nrecFields)
      (o : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)), π ⟨j, hj⟩ = some o →
      o.val < (ι.ctors s c).nfields →
      FieldInhR E R (Θ.entry (p := ι.nparams + j) (Nat.zero_le _) (by omega)) ∨
        (∃ (l : Level ℓ) (q : Fin ι.nparams),
          Θ.entry (p := ι.nparams + j) (Nat.zero_le _) (by omega) = .sort l ∧
          Θ.entry (p := q.val) (Nat.zero_le _) (by omega) = .sort l) ∨
        ∃ (A₀ x₀ : Expr ζ ℓ 0), E[.nil] ⊢ x₀ : A₀ ∧
          Θ.entry (p := ι.nparams + j) (Nat.zero_le _) (by omega) = A₀.wkClosed)
    (hR : ∀ w, R w → (∃ u, E[Γ] ⊢ ps w : .sort u) → ∃ x, E[Γ] ⊢ x : ps w) :
    ∃ τ : Subst ζ ℓ (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) n,
      E[Γ] ⊢ τ ⊣ (.nil : Ctx ζ ℓ 0 0) ++ ((E.get η).block.params{ls} ++ fields') ∧
        ∀ (w : Fin (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)))
          (hw : w.val < ι.nparams), τ w = ps ⟨w.val, hw⟩ := by
  refine paramsTele_inhabited _ hΘ hps fun j hj σ hσ hty => ?_
  obtain ⟨o, ho, hsub⟩ := permEntry_subst _ hperm j hj σ
  by_cases hor : o.val < (ι.ctors s c).nfields
  · rcases hsort j hj o ho hor with (hA | ⟨v, hv, hent, hRv⟩) | ⟨l, q, hent, hq⟩ |
      ⟨A₀, x₀, hx₀, hent⟩
    · obtain ⟨x, hx⟩ := entryInh_inhabited (Γ := Γ) hE hA σ hΓ hty
      exact ⟨x, .inl hx⟩
    · rw [hent] at hty ⊢
      simp only [Expr.subst] at hty ⊢
      rw [hσ v hv] at hty ⊢
      obtain ⟨x, hx⟩ := hR _ hRv hty
      exact ⟨x, .inl hx⟩
    · refine ⟨ps q, .inl ?_⟩
      rw [hent]
      simp only [Expr.subst]
      exact param_sort_typed hΘ hps q hq
    · refine ⟨x₀.wkClosed, .inl ?_⟩
      rw [hent, Expr.wkClosed_subst]
      exact Defeq.wkClosed hx₀
  · have hr : o.val - (ι.ctors s c).nfields < (ι.ctors s c).nrecFields := by
      have := o.isLt; omega
    refine ⟨v ((ι.ctors s c).recursiveTarget ⟨o.val - (ι.ctors s c).nfields, hr⟩), .inr ?_⟩
    rw [hsub (fun w => match Ctx.permuteMap? ι.nparams j πinv o w with
      | some w' => σ w'
      | none => .sort .zero) (fun w w' h => by simp only [h])]
    refine recFieldEntry_typed ⟨o.val - (ι.ctors s c).nfields, hr⟩ (harity _) (hni _)
      (hv (by omega) _)
      (ι.nparams + o.val) (by simp only []; omega) _ _ _ fun i => ?_
    have hi : Ctx.permuteMap? ι.nparams j πinv o ⟨i.val, by omega⟩ = some ⟨i.val, by omega⟩ := by
      simp [Ctx.permuteMap?]
    simp only [hi]
    exact hσ _ _

end Middle.Feat.BrecOn
