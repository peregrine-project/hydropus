import EraseProof.Partial.CasesX8
import EraseProof.Partial.QuotLiftX7

/-!
# Alternatives of `casesOn` with a λ head

An alternative of `casesOn` at a constructor with fields is usually a λ over the fields. At a term
whose head is a λ the application runs only by β or `appCong` (the head rule's instances have a
constant head, `hhc`; the spine rules a constant spine), no static instance is a special head, and
the typed image of the application is the application of the images (`TrM.wf_app`). So the
application of such an alternative with its motive to closed erasable fields is simulated by its
erasure applied to `□`s (`fundC7_lamApps8`), by `fundC7_appG` at each field with the field's own
motive `□` (`fundC7_boxClosed8`). `altAppC8_of_lam8`: the condition `AltAppC8` on all alternatives follows
from its instances at the alternatives without a λ head (`AltAppNLC8`).

Counterpart: the β case of MetaRocq's `erases_correct` with erased arguments (`MR
E/ErasureCorrectness.v`); CertiRocq's `preord_exp_app_compat`.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

/-- A λ head stays a λ head under instantiation. -/
theorem lamHead_instantiate1'8 : ∀ (e s : Lean.Expr) (d : Nat),
    (∃ x A b bi, e.getAppFn = .lam x A b bi) →
    ∃ x A b bi, (e.instantiate1' s d).getAppFn = .lam x A b bi
  | .app f a, s, d, h => by
    obtain ⟨x, A, b, bi, hf⟩ := h
    have := lamHead_instantiate1'8 f s d ⟨x, A, b, bi, by simpa [Lean.Expr.getAppFn] using hf⟩
    simpa [Lean.Expr.instantiate1', Lean.Expr.getAppFn] using this
  | .lam x A b bi, s, d, _ =>
    ⟨x, A.instantiate1' s d, b.instantiate1' s (d + 1), bi, by
      simp [Lean.Expr.instantiate1', Lean.Expr.getAppFn]⟩
  | .bvar _, _, _, h | .fvar _, _, _, h | .mvar _, _, _, h | .sort _, _, _, h
  | .const _ _, _, _, h | .forallE _ _ _ _, _, _, h | .letE _ _ _ _ _, _, _, h
  | .lit _, _, _, h | .mdata _ _, _, _, h | .proj _ _ _, _, _, h => by
    obtain ⟨_, _, _, _, h⟩ := h
    simp [Lean.Expr.getAppFn] at h

/-- A λ head stays a λ head under iterated instantiation. -/
theorem lamHead_instL8 : ∀ (γ : List Lean.Expr) (e : Lean.Expr),
    (∃ x A b bi, e.getAppFn = .lam x A b bi) → ∃ x A b bi, (instL γ e).getAppFn = .lam x A b bi
  | [], _, h => h
  | a :: γ, e, h => lamHead_instL8 γ (e.instantiate1' a) (lamHead_instantiate1'8 e a 0 h)

/-- An application at a λ head is no special head. -/
theorem not_specialHead_lam8 {ζ : Metalean.Sigs} {B : Binds ζ} {e : Lean.Expr}
    (h : ∃ x A b bi, e.getAppFn = .lam x A b bi) : ¬ SpecialHead B e := by
  rintro ⟨c, us, b, hfn, -, -⟩
  obtain ⟨_, _, _, _, h⟩ := h
  rw [hfn] at h
  cases h

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- A closed erasable term erases to `□` with its motive, in every context. -/
theorem fundC7_boxClosed8 (hE : EnvWF E) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {f : Lean.Expr} (her : ErasableS E B lps .nil [] f) :
    FundC7 E B lps Rule σ C L K Γ Δ f .box := by
  intro k _ γs γ γb _ _ t₀ T₀ ht hty v c _ _
  have hcl : ClosedE6 f := by
    obtain ⟨t, htr, -⟩ := her
    have := trM_lbnd htr
    simp only [List.countP_nil] at this
    exact lbnd_closed this
  rw [instL_closed hcl] at ht
  refine ⟨.box, ?_, valRelC7_box (erasedTy_of_erasableS hE her ht hty)⟩
  rw [substl_closed0 (t := .box) rfl γb]
  exact .atom rfl

/-- The application of a term to one more argument, as a spine. -/
theorem mkAppN_snoc8 (g : Lean.Expr) (fs : List Lean.Expr) (f : Lean.Expr) :
    mkAppN g (fs ++ [f]).toArray = .app (mkAppN g fs.toArray) f := by
  rw [mkAppN_eq_foldl, mkAppN_eq_foldl, List.foldl_append]; rfl

/-- **An alternative with a λ head applied to closed erasable fields** is simulated by its
erasure applied to `□`s. -/
theorem fundC7_lamApps8 (hE : EnvWF E) (hL : LenvClosed L)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {alt : Lean.Expr} {alt' : LBTerm}
    (hlam : ∃ x A b bi, alt.getAppFn = .lam x A b bi)
    (hF : FundC7 E B lps Rule σ C L K Γ Δ alt alt') :
    ∀ fs : List Lean.Expr, (∀ f ∈ fs, ErasableS E B lps .nil [] f) →
      FundC7 E B lps Rule σ C L K Γ Δ (mkAppN alt fs.toArray)
        (mkApps alt' (List.replicate fs.length .box)) := by
  intro fs
  induction fs using List.reverseRecOn with
  | nil =>
    intro _
    have h1 : mkAppN alt ([] : List Lean.Expr).toArray = alt := by rw [mkAppN_eq_foldl]; rfl
    have h2 : mkApps alt' (List.replicate ([] : List Lean.Expr).length .box) = alt' := rfl
    rw [h1, h2]; exact hF
  | append_singleton fs₀ f ih =>
    intro her
    have hF₀ := ih fun g hg => her g (List.mem_append_left _ hg)
    have hf : ErasableS E B lps .nil [] f := her f (by simp)
    rw [mkAppN_snoc8, List.length_append, List.length_singleton, List.replicate_succ',
      RecEval.mkApps_snoc]
    have hG : ∃ x A b bi, (mkAppN alt fs₀.toArray).getAppFn = .lam x A b bi := by
      rw [mkAppN_eq_foldl, foldl_app_getAppFn]; exact hlam
    refine fundC7_appG hE hL hrule hunf hpre heta hF₀ (fundC7_boxClosed8 hE hf) ?_ rfl ?_
    · intro k _ γs γ γb hT _ t₀ T₀ ht hty hnd
      exfalso
      apply hnd
      obtain ⟨f₁, a₁, h1, h2, rfl, -, -⟩ := TrM.wf_app hE SrcDefeq.nil_ok
        (not_specialHead_lam8 (lamHead_instL8 γs _ hG)) ht hty
      exact ⟨f₁, a₁, rfl, h1, h2⟩
    · intro k _ γs γ γb _ _ t₀ T₀ _ _ v c _ hv hnβ hncg
      exfalso
      have hG' := lamHead_instL8 γ _ hG
      rcases srcEvalDC_app_inv7 hv with hb | hcg | ⟨prems, cs1, hr, -, -⟩ | ⟨c', us', as, hx, -⟩
      · exact hnβ hb
      · exact hncg hcg
      · obtain ⟨c'', us'', h⟩ := hhc _ _ _ hr
        obtain ⟨_, _, _, _, h'⟩ := hG'
        simp only [Lean.Expr.getAppFn] at h
        rw [h'] at h
        cases h
      · have h := congrArg Lean.Expr.getAppFn hx
        rw [SrcDefeq.getAppFn_mkAppN_const] at h
        obtain ⟨_, _, _, _, h'⟩ := hG'
        simp only [Lean.Expr.getAppFn] at h
        rw [h'] at h
        cases h


/-- Iterated instantiation of a spine with closed arguments instantiates its head. -/
theorem instL_mkAppN_closed8 : ∀ (γ : List Lean.Expr) (g : Lean.Expr) (fs : List Lean.Expr),
    (∀ f ∈ fs, ClosedE6 f) → instL γ (mkAppN g fs.toArray) = mkAppN (instL γ g) fs.toArray
  | [], _, _, _ => rfl
  | a :: γ, g, fs, hfs => by
    have h1 : (mkAppN g fs.toArray).instantiate1' a = mkAppN (g.instantiate1' a) fs.toArray := by
      rw [mkAppN_eq_foldl, instantiate1'_foldl, ← mkAppN_eq_foldl]
      congr 2
      conv_rhs => rw [← List.map_id fs]
      exact List.map_congr_left fun f hf => (hfs f hf).1 a 0
    show instL γ ((mkAppN g fs.toArray).instantiate1' a) = _
    rw [h1, instL_mkAppN_closed8 γ _ fs hfs]
    rfl

/-- `AltAppC8` at the alternatives without a λ head (the part of `AltAppC8` that
`altAppC8_of_lam8` leaves). -/
def AltAppNLC8 (L : GlobalDeclarations) (K : Nat) : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {alt : Lean.Expr} {alt' : LBTerm} (nf : Nat),
    (¬ ∃ x A b bi, alt.getAppFn = .lam x A b bi) → Erases E B lps σ Γ Δ alt alt' →
    FundC7 E B lps Rule σ (SrcConv E B lps) L K Γ Δ alt alt' →
    ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
    EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ (SrcConv E B lps) L k γs γ γb →
    ∀ (fs : List Lean.Expr), fs.length = nf → (∀ f ∈ fs, ErasableS E B lps .nil [] f) →
    ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
    TrM E B lps .nil [] (mkAppN (instL γs alt) fs.toArray) t₀ → E[.nil] ⊢ t₀ : T₀ →
    ∀ (v : Lean.Expr) (c : Nat), c ≤ k →
    SrcEvalDC Rule σ (SrcConv E B lps) c (mkAppN (instL γ alt) fs.toArray) v →
    ∃ vb, LBEval defaultFlags L (substl γb (mkApps alt' (List.replicate nf .box))) vb ∧
      ValRelC7 E B lps Rule σ (SrcConv E B lps) L (k - c) T₀ v vb

/-- **`AltAppC8` from its instances at alternatives without a λ head**: at an alternative whose
head is a λ it holds (`fundC7_lamApps8`). -/
theorem altAppC8_of_lam8 (hE : EnvWF E) (hL : LenvClosed L)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    (hNL : AltAppNLC8 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K) :
    AltAppC8 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K := by
  intro n Γ Δ alt alt' nf her hF
  by_cases hl : ∃ x A b bi, alt.getAppFn = .lam x A b bi
  · intro k hk γs γ γb hT hR fs hfs hfe t₀ T₀ ht hty v c hc hv
    subst hfs
    have hcl : ∀ f ∈ fs, ClosedE6 f := fun f hf => by
      obtain ⟨t, htr, -⟩ := hfe f hf
      have := trM_lbnd htr
      simp only [List.countP_nil] at this
      exact lbnd_closed this
    have H := fundC7_lamApps8 hE hL hhc hrule hunf hpre heta hl hF fs hfe
    exact H k hk γs γ γb hT hR t₀ T₀ (by rw [instL_mkAppN_closed8 γs alt fs hcl]; exact ht) hty
      v c hc (by rw [instL_mkAppN_closed8 γ alt fs hcl]; exact hv)
  · exact hNL nf hl her hF

end

end EraseProof.Partial
