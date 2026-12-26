import EraseProof.Partial.LamApp8
import EraseProof.Partial.AppBVar9

/-!
# `AltAppC8` at alternatives with a constant head

An alternative whose head is a constant `c` that is no special binding of the table `B`, has no
saturating arity, has a compiled pre-definition only as an atom (`ConstAltHead9`), and at which
the head rule has no instance, applied to closed erasable fields, runs only by β or `appCong`
(`deltaRec` needs a non-atom), and its typed image is the
application of the images (`TrM.wf_app`, the head being no special binding). So the application is
simulated by the alternative's erasure applied to `□`s (`fundC7_constApps9`, as
`fundC7_lamApps8`). `AltAppNLC8` then reduces to `AltAppNLNC9`, its instance at alternatives with
neither a λ head nor such a constant head (`altAppNLC8_of9`; a bound variable, a constant with a
saturating arity or a δ-recursive constant, or a constant at which the head rule fires).

Counterpart: the application case of MetaRocq's `erases_correct` with erased arguments.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- The conditions on a constant head of an alternative (decidable per constant for a decidable
rule). -/
def ConstAltHead9 (B : Binds ζ) (σ : EvalEnv)
    (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) (c : Name) : Prop :=
  (∀ b, B c = some b → b.isSpecial = false) ∧ specialArity σ c = none ∧
  (∀ ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → σ.isAtom c = true) ∧
  ∀ e v prems, Rule e v prems → ∀ us, e.getAppFn ≠ .const c us

/-- **An alternative with a constant head applied to closed erasable fields** is simulated by its
erasure applied to `□`s, under `ConstAltHead9`. -/
theorem fundC7_constApps9 (hE : EnvWF E) (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {alt : Lean.Expr} {alt' : LBTerm} {c : Name} {us : List Level}
    (hc : alt.getAppFn = .const c us) (hcond : ConstAltHead9 B σ Rule c)
    (hF : FundC7 E B lps Rule σ C L K Γ Δ alt alt') :
    ∀ fs : List Lean.Expr, (∀ f ∈ fs, ErasableS E B lps .nil [] f) →
      FundC7 E B lps Rule σ C L K Γ Δ (mkAppN alt fs.toArray)
        (mkApps alt' (List.replicate fs.length .box)) := by
  obtain ⟨hnsB, hsa, hatom, hnr⟩ := hcond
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
    have hG : (mkAppN alt fs₀.toArray).getAppFn = .const c us := by
      rw [mkAppN_eq_foldl, foldl_app_getAppFn]; exact hc
    refine fundC7_appG hE hL hrule hunf hpre heta hF₀ (fundC7_boxClosed8 hE hf) ?_ rfl ?_
    · intro k _ γs γ γb hT _ t₀ T₀ ht hty hnd
      exfalso
      apply hnd
      have hns : ¬ SpecialHead B (instL γs (mkAppN alt fs₀.toArray)) := by
        rintro ⟨c', us', b, hfn, hb, hsp⟩
        rw [instL_getAppFn_of_const9 γs hG] at hfn
        cases hfn
        rw [hnsB b hb] at hsp
        cases hsp
      obtain ⟨f₁, a₁, h1, h2, rfl, -, -⟩ := TrM.wf_app hE SrcDefeq.nil_ok hns ht hty
      exact ⟨f₁, a₁, rfl, h1, h2⟩
    · intro k _ γs γ γb _ _ t₀ T₀ _ _ v c' _ hv hnβ hncg
      exfalso
      rcases srcEvalDC_app_nonspecial_inv9 (instL_getAppFn_of_const9 γ hG) hsa hv with
        hb | hcg | ⟨prems, cs1, hr, -, -⟩ | ⟨as, ci, pre, -, hci, hrp, -, hat⟩
      · exact hnβ hb
      · exact hncg hcg
      · apply hnr _ _ _ hr us
        simp only [Lean.Expr.getAppFn]
        exact instL_getAppFn_of_const9 γ hG
      · rw [hatom ci pre hci hrp] at hat
        cases hat


/-- **`AltAppNLC8` at alternatives with neither a λ head nor a constant head with
`ConstAltHead9`.** An open step (named hypothesis). -/
def AltAppNLNC9 (L : GlobalDeclarations) (K : Nat) : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {alt : Lean.Expr} {alt' : LBTerm} (nf : Nat),
    (¬ ∃ x A b bi, alt.getAppFn = .lam x A b bi) →
    (¬ ∃ c us, alt.getAppFn = .const c us ∧ ConstAltHead9 B σ Rule c) →
    Erases E B lps σ Γ Δ alt alt' →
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

/-- **`AltAppNLC8` from `AltAppNLNC9`**: at a constant head with `ConstAltHead9` it holds
(`fundC7_constApps9`). -/
theorem altAppNLC8_of9 (hE : EnvWF E) (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    (hN : AltAppNLNC9 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K) :
    AltAppNLC8 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K := by
  intro n Γ Δ alt alt' nf hnl her hF
  by_cases hcst : ∃ c us, alt.getAppFn = .const c us ∧ ConstAltHead9 B σ Rule c
  · obtain ⟨c0, us0, hc0, hcond⟩ := hcst
    intro k hk γs γ γb hT hR fs hfs hfe t₀ T₀ ht hty v c hc hv
    subst hfs
    have hcl : ∀ f ∈ fs, ClosedE6 f := fun f hf => by
      obtain ⟨t, htr, -⟩ := hfe f hf
      have := trM_lbnd htr
      simp only [List.countP_nil] at this
      exact lbnd_closed this
    have H := fundC7_constApps9 hE hL hrule hunf hpre heta hc0 hcond hF fs hfe
    exact H k hk γs γ γb hT hR t₀ T₀ (by rw [instL_mkAppN_closed8 γs alt fs hcl]; exact ht) hty
      v c hc (by rw [instL_mkAppN_closed8 γ alt fs hcl]; exact hv)
  · exact hN nf hnl hcst her hF

/-- **Witness**: `ConstAltHead9` holds at every constant for the empty table, evaluation
environment and rule set. -/
theorem constAltHead9_of_empty {c : Name} :
    ConstAltHead9 (fun _ => none : Binds ζ) emptyEvalEnv7 (fun _ _ _ => False) c :=
  ⟨fun _ h => (by cases h), emptyEvalEnv7_specialArity c,
    fun _ _ h _ => (by simp [findDecl, emptyEvalEnv7] at h), fun _ _ _ h => h.elim⟩

end

end EraseProof.Partial
