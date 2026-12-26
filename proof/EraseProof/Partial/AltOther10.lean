import EraseProof.Partial.DeltaFix10
import EraseProof.Partial.AltConst9

/-!
# Alternatives whose head is no bound variable and no constant

`AltAppNLC8` (a `casesOn` alternative applied to closed erasable fields, simulated by its erasure
applied to `□`s) at an alternative whose head is neither a bound variable nor a constant (a free
variable, a `let`, a projection, a λ, …): the static and the run instances keep a head that is no
constant (`instL_getAppFn_const9`), so the runs of the applications are β or `appCong` and the
application compatibility of the two-sided closed simulation applies (`simS10_mkApps`), with the
alternative's motive at the head and `□` at each field, whose static term, being erasable,
has an erased type: `fundC7_otherApps10`. `AltAppNLNC9` then reduces to `AltAppBCC10`, its
instance at alternatives with a bound-variable or constant head (`altAppNLNC9_of10`).

Counterpart: CertiRocq's `preord_exp_app_compat`; the application case of MetaRocq's
`erases_correct` with erased arguments.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}

/-- **`AltAppNLNC9` at a bound-variable or constant head.** An open step (named hypothesis). -/
def AltAppBCC10 (L : GlobalDeclarations) (K : Nat) : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {alt : Lean.Expr} {alt' : LBTerm} (nf : Nat),
    (¬ ∃ x A b bi, alt.getAppFn = .lam x A b bi) →
    (¬ ∃ c us, alt.getAppFn = .const c us ∧ ConstAltHead9 B σ Rule c) →
    ((∃ i, alt.getAppFn = .bvar i) ∨ ∃ c us, alt.getAppFn = .const c us) →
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

/-- **An alternative whose head is no bound variable and no constant, applied to closed erasable
fields**, is simulated by its erasure applied to `□`s. -/
theorem fundC7_otherApps10 (hE : EnvWF E) (hL : LenvClosed L)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {K : Nat} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {alt : Lean.Expr} {alt' : LBTerm}
    (hbv : ∀ i, alt.getAppFn ≠ .bvar i) (hcs : ∀ c us, alt.getAppFn ≠ .const c us)
    (hF : FundC7 E B lps Rule σ (SrcConv E B lps) L K Γ Δ alt alt') :
    ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
    EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ (SrcConv E B lps) L k γs γ γb →
    ∀ (fs : List Lean.Expr), (∀ f ∈ fs, ErasableS E B lps .nil [] f) →
    ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
    TrM E B lps .nil [] (mkAppN (instL γs alt) fs.toArray) t₀ → E[.nil] ⊢ t₀ : T₀ →
    ∀ (v : Lean.Expr) (c : Nat), c ≤ k →
    SrcEvalDC Rule σ (SrcConv E B lps) c (mkAppN (instL γ alt) fs.toArray) v →
    ∃ vb, LBEval defaultFlags L (substl γb (mkApps alt' (List.replicate fs.length .box))) vb ∧
      ValRelC7 E B lps Rule σ (SrcConv E B lps) L (k - c) T₀ v vb := by
  intro k hk γs γ γb hT hR fs hfe t₀ T₀ ht hty v c hc hv
  have hnc : ∀ (θ : List Lean.Expr) c us, (instL θ alt).getAppFn ≠ .const c us := by
    intro θ c us h
    rcases instL_getAppFn_const9 θ h with h' | ⟨i, h'⟩
    · exact hcs c us h'
    · exact hbv i h'
  have hS : SimS10 E B lps Rule σ (SrcConv E B lps) L k (instL γs alt) (instL γ alt)
      (substl γb alt') := fun t T htt hTT w cw hcw hw =>
    hF k hk γs γ γb hT hR t T htt hTT w cw hcw hw
  have hArgs : ArgsS10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ)
      (C := SrcConv E B lps) (L := L) k fs fs (List.replicate fs.length .box) := by
    refine argsS10_of10 fs fs _ rfl (by simp) ?_
    intro i a₀ a ab ha₀ ha hab
    rw [ha₀] at ha
    cases ha
    have hab' : ab = .box := by
      rw [List.getElem?_replicate] at hab
      split at hab
      · cases hab; rfl
      · cases hab
    subst hab'
    have hf : ErasableS E B lps .nil [] a₀ := hfe a₀ (List.mem_of_getElem? ha₀)
    have hfL : LBnd 0 a₀ := by
      obtain ⟨t, htr, -⟩ := hf
      have := trM_lbnd htr
      simpa using this
    refine ⟨fun t T htt hTT w cw _ _ =>
      ⟨.box, .atom rfl, valRelC7_box (erasedTy_of_erasableS hE hf htt hTT)⟩, ?_, ?_, ?_⟩
    · intro a' ha'
      exact StaticOfC8.mk (γs := []) (γ := []) (e := a₀) ha' rfl (fun _ _ _ h _ => by cases h)
        (fun _ _ _ h _ => by cases h)
    · intro w hw
      exact lbnd_closed (srcEvalD_lbnd hrule hunf hpre heta hw hfL)
    · intro vb hev
      exact LBEval.closed0 hL hev rfl
  rw [substl_mkApps7, List.map_replicate, substl_closed0 (t := .box) rfl γb]
  exact simS10_mkApps hE hhc fs fs (List.replicate fs.length .box) (hnc γ) (hnc γs) hS hArgs t₀
    T₀ ht hty v c hc hv


/-- **`AltAppNLNC9` from its instance at bound-variable and constant heads** (`AltAppBCC10`): at
the other heads it holds (`fundC7_otherApps10`). -/
theorem altAppNLNC9_of10 (hE : EnvWF E) (hL : LenvClosed L)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {K : Nat}
    (hBC : AltAppBCC10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K) :
    AltAppNLNC9 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K := by
  intro n Γ Δ alt alt' nf hnl hnc her hF k hk γs γ γb hT hR fs hfs hfe t₀ T₀ ht hty v c hc hv
  by_cases hh : (∃ i, alt.getAppFn = .bvar i) ∨ ∃ c us, alt.getAppFn = .const c us
  · exact hBC nf hnl hnc hh her hF k hk γs γ γb hT hR fs hfs hfe t₀ T₀ ht hty v c hc hv
  · subst hfs
    exact fundC7_otherApps10 hE hL hhc hrule hunf hpre heta
      (fun i h => hh (.inl ⟨i, h⟩)) (fun c us h => hh (.inr ⟨c, us, h⟩)) hF k hk γs γ γb hT hR
      fs hfe t₀ T₀ ht hty v c hc hv



/-- **Witness**: `AltAppBCC10` holds at bound `0` (every run costs at least one step). -/
theorem altAppBCC10_zero :
    AltAppBCC10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L 0 := by
  intro _ _ _ _ _ _ _ _ _ _ _ k hk _ _ _ _ _ _ _ _ _ _ _ _ _ c hc hv
  have := hv.pos
  omega

end

end EraseProof.Partial
