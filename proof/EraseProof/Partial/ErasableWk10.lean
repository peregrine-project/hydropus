import EraseProof.Partial.OrderOK10
import EraseProof.Core.Route6.Card5C
import EraseProof.Partial.AltConst9

/-!
# Closed erasable terms in every context

The first sub-lemma of `AltAppInstRS10` at a rule head: a closed erasable term (an `ErasableS` in
the empty context, the fields of a `casesOn` alternative) is erasable in every well-formed context
(`erasableS_wkNil10`), so it erases to `□` there (`erases_box_wkNil10`), and an alternative whose
head is no special spine, applied to such fields, erases to its erasure applied to `□`s
(`erases_apps_box10`), the derivation the head rule's case `HeadSimC7` takes. The translation is
weakened by `trM_wkNilR` (its premise on the table's constructor orders from
`ctorOrder_metaOK10`), the erasability by `RelInst.IsErasable.subst` along the empty
substitution.

Counterpart: MetaRocq's `isErasable` under weakening (`weakening_isErasable`).
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

/-- **A closed erasable term is erasable in every well-formed context.** -/
theorem erasableS_wkNil10 {P : List ConstantInfo} {ζ : Metalean.Sigs} {E : Metalean.Env ζ}
    {B : Binds ζ} {lps : List Name} (henv : ProgEnv P ζ E B) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    {f : Lean.Expr} (her : ErasableS E B lps .nil [] f) : ErasableS E B lps Γ Δ f := by
  obtain ⟨t, htr, hEr⟩ := her
  have hς : E[Γ] ⊢ (fun v => v.elim0 : Subst ζ lps.length 0 n) ⊣ (.nil : Ctx ζ lps.length 0 0) :=
    fun v => v.elim0
  have hEr' := RelInst.IsErasable.subst hς hEr
  rw [Metalean.Expr.subst_closed] at hEr'
  obtain ⟨T, hT, hA⟩ := hEr'
  exact ⟨_, Middle.Feat.BrecOn.trM_wkNilR
    (fun c _ η s k o hb => ctorOrder_metaOK10 henv c η s k o hb) hΓ htr hT, T, hT, hA⟩

/-- **A closed erasable term erases to `□` in every well-formed context.** -/
theorem erases_box_wkNil10 {P : List ConstantInfo} {ζ : Metalean.Sigs} {E : Metalean.Env ζ}
    {B : Binds ζ} {lps : List Name} {σ : EvalEnv} (henv : ProgEnv P ζ E B) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    {f : Lean.Expr} (her : ErasableS E B lps .nil [] f) : Erases E B lps σ Γ Δ f .box :=
  .box (erasableS_wkNil10 henv hΓ her)

/-- **An alternative whose head is no special spine, applied to closed erasable fields, erases to
its erasure applied to `□`s**, in every well-formed context. -/
theorem erases_apps_box10 {P : List ConstantInfo} {ζ : Metalean.Sigs} {E : Metalean.Env ζ}
    {B : Binds ζ} {lps : List Name} {σ : EvalEnv} (henv : ProgEnv P ζ E B) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    {alt : Lean.Expr} {alt' : LBTerm} (her : Erases E B lps σ Γ Δ alt alt')
    (hns : ¬ SpecialSpine σ alt) :
    ∀ fs : List Lean.Expr, (∀ f ∈ fs, ErasableS E B lps .nil [] f) →
      Erases E B lps σ Γ Δ (mkAppN alt fs.toArray)
        (mkApps alt' (List.replicate fs.length .box)) := by
  intro fs
  induction fs using List.reverseRecOn with
  | nil =>
    intro _
    have h1 : mkAppN alt ([] : List Lean.Expr).toArray = alt := by rw [mkAppN_eq_foldl]; rfl
    rw [h1]
    exact her
  | append_singleton fs₀ f ih =>
    intro hfs
    have h₀ := ih fun g hg => hfs g (List.mem_append_left _ hg)
    have hf : ErasableS E B lps .nil [] f := hfs f (by simp)
    rw [mkAppN_snoc8, List.length_append, List.length_singleton, List.replicate_succ',
      RecEval.mkApps_snoc]
    have hns' : ¬ SpecialSpine σ (mkAppN alt fs₀.toArray) := by
      intro ⟨c, us, hc, hr⟩
      rw [mkAppN_eq_foldl, foldl_app_getAppFn] at hc
      exact hns ⟨c, us, hc, hr⟩
    exact .app hns' h₀ (erases_box_wkNil10 henv hΓ hf)

end EraseProof.Partial
