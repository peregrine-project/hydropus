import EraseProof.Partial.AltInstR10

/-!
# Alternatives without fields

An alternative applied to no field is the alternative itself, so its case of `AltAppNLNC9` is its
own fundamental lemma (`fundC7_noFields10`). `AltAppInstR10` is needed only with at least one field:
`AltAppInstRS10`, `altAppNLNC9_of_instRS10`, `altAppInstRS10_of_R10`.

Counterpart: the application case of MetaRocq's `erases_correct` with no argument (none needed).
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}

/-- **An alternative applied to no field** is simulated by its erasure. -/
theorem fundC7_noFields10 {L : GlobalDeclarations} {K : Nat} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {alt : Lean.Expr} {alt' : LBTerm}
    (hF : FundC7 E B lps Rule σ (SrcConv E B lps) L K Γ Δ alt alt') :
    ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
    EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ (SrcConv E B lps) L k γs γ γb →
    ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
    TrM E B lps .nil [] (mkAppN (instL γs alt) ([] : List Lean.Expr).toArray) t₀ →
    E[.nil] ⊢ t₀ : T₀ → ∀ (v : Lean.Expr) (c : Nat), c ≤ k →
    SrcEvalDC Rule σ (SrcConv E B lps) c (mkAppN (instL γ alt) ([] : List Lean.Expr).toArray) v →
    ∃ vb, LBEval defaultFlags L (substl γb (mkApps alt' (List.replicate 0 .box))) vb ∧
      ValRelC7 E B lps Rule σ (SrcConv E B lps) L (k - c) T₀ v vb := by
  intro k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv
  have h1 : ∀ x : Lean.Expr, mkAppN x ([] : List Lean.Expr).toArray = x := fun x => by
    rw [mkAppN_eq_foldl]; rfl
  rw [h1] at ht hv
  exact hF k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv

/-- **`AltAppInstR10` with at least one field.** An open step (named hypothesis). -/
def AltAppInstRS10 (L : GlobalDeclarations) (K : Nat) : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {alt : Lean.Expr} {alt' : LBTerm} (nf : Nat), 0 < nf →
    (¬ ∃ x A b bi, alt.getAppFn = .lam x A b bi) →
    (¬ ∃ c us, alt.getAppFn = .const c us ∧ ConstAltHead9 B σ Rule c) →
    Erases E B lps σ Γ Δ alt alt' →
    FundC7 E B lps Rule σ (SrcConv E B lps) L K Γ Δ alt alt' →
    ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
    ¬ RunInert10 σ Rule (instL γ alt) →
    EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ (SrcConv E B lps) L k γs γ γb →
    ∀ (fs : List Lean.Expr), fs.length = nf → (∀ f ∈ fs, ErasableS E B lps .nil [] f) →
    ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
    TrM E B lps .nil [] (mkAppN (instL γs alt) fs.toArray) t₀ → E[.nil] ⊢ t₀ : T₀ →
    ∀ (v : Lean.Expr) (c : Nat), c ≤ k →
    SrcEvalDC Rule σ (SrcConv E B lps) c (mkAppN (instL γ alt) fs.toArray) v →
    ∃ vb, LBEval defaultFlags L (substl γb (mkApps alt' (List.replicate nf .box))) vb ∧
      ValRelC7 E B lps Rule σ (SrcConv E B lps) L (k - c) T₀ v vb

/-- **`AltAppInstR10` from `AltAppInstRS10`**: without fields it holds (`fundC7_noFields10`). -/
theorem altAppInstR10_of_RS10 {L : GlobalDeclarations} {K : Nat}
    (hS : AltAppInstRS10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K) :
    AltAppInstR10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K := by
  intro n Γ Δ alt alt' nf hnl hnc her hF k hk γs γ γb hh hT hR fs hfs hfe t₀ T₀ ht hty v c hc hv
  rcases Nat.eq_zero_or_pos nf with rfl | hpos
  · have hfs0 : fs = [] := List.eq_nil_of_length_eq_zero hfs
    subst hfs0
    exact fundC7_noFields10 hF k hk γs γ γb hT hR t₀ T₀ ht hty v c hc hv
  · exact hS nf hpos hnl hnc her hF k hk γs γ γb hh hT hR fs hfs hfe t₀ T₀ ht hty v c hc hv

/-- **`AltAppNLNC9` from `AltAppInstRS10` and `EtaSatConv10`.** -/
theorem altAppNLNC9_of_instRS10 (hE : EnvWF E) (hη : EtaSatConv10 E B lps) {L : GlobalDeclarations}
    (hL : LenvClosed L)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {K : Nat}
    (hS : AltAppInstRS10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K) :
    AltAppNLNC9 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K :=
  altAppNLNC9_of_instR10 hE hη hL hhc hrule hunf hpre heta (altAppInstR10_of_RS10 hS)

/-- **`AltAppInstR10` implies `AltAppInstRS10`.** -/
theorem altAppInstRS10_of_R10 {L : GlobalDeclarations} {K : Nat}
    (hR10 : AltAppInstR10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K) :
    AltAppInstRS10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K :=
  fun nf _ => hR10 nf

/-- **Witness**: `AltAppInstRS10` holds at bound `0`. -/
theorem altAppInstRS10_zero {L : GlobalDeclarations} :
    AltAppInstRS10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L 0 :=
  altAppInstRS10_of_R10 altAppInstR10_zero

end

end EraseProof.Partial
