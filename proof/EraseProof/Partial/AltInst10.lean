import EraseProof.Partial.AltOther10

/-!
# Alternatives whose instances have no constant head

`AltAppNLC8` at an alternative whose static and run instances (`instL γs alt`, `instL γ alt`) have
a head that is no constant: a bound-variable head substituted by a λ, a free variable, a
projection, … The runs of the applications to the fields are β or `appCong`, and the application
compatibility of the two-sided closed simulation applies (`simS10_mkApps`), as in
`fundC7_otherApps10` but per instance: `fundC7_instApps10`. `AltAppNLNC9` then reduces to
`AltAppInstC10`, its instance at substitutions under which the alternative's head becomes a
constant (`altAppNLNC9_of_inst10`); `AltAppBCC10` implies it (`altAppInstC10_of_BCC10`).

Counterpart: CertiRocq's `preord_exp_app_compat`; the application case of MetaRocq's
`erases_correct` with erased arguments.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}

/-- **`AltAppNLNC9` at the substitutions under which the head of the alternative becomes a
constant** (a constant head, or a bound variable bound to a constant-headed value). An open step
(named hypothesis). -/
def AltAppInstC10 (L : GlobalDeclarations) (K : Nat) : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {alt : Lean.Expr} {alt' : LBTerm} (nf : Nat),
    (¬ ∃ x A b bi, alt.getAppFn = .lam x A b bi) →
    (¬ ∃ c us, alt.getAppFn = .const c us ∧ ConstAltHead9 B σ Rule c) →
    Erases E B lps σ Γ Δ alt alt' →
    FundC7 E B lps Rule σ (SrcConv E B lps) L K Γ Δ alt alt' →
    ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
    ((∃ c us, (instL γ alt).getAppFn = .const c us) ∨
      ∃ c us, (instL γs alt).getAppFn = .const c us) →
    EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ (SrcConv E B lps) L k γs γ γb →
    ∀ (fs : List Lean.Expr), fs.length = nf → (∀ f ∈ fs, ErasableS E B lps .nil [] f) →
    ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
    TrM E B lps .nil [] (mkAppN (instL γs alt) fs.toArray) t₀ → E[.nil] ⊢ t₀ : T₀ →
    ∀ (v : Lean.Expr) (c : Nat), c ≤ k →
    SrcEvalDC Rule σ (SrcConv E B lps) c (mkAppN (instL γ alt) fs.toArray) v →
    ∃ vb, LBEval defaultFlags L (substl γb (mkApps alt' (List.replicate nf .box))) vb ∧
      ValRelC7 E B lps Rule σ (SrcConv E B lps) L (k - c) T₀ v vb

/-- **An alternative applied to closed erasable fields, at instances whose heads are no
constants**, is simulated by its erasure applied to `□`s. -/
theorem fundC7_instApps10 (hE : EnvWF E) (hL : LenvClosed L)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {K : Nat} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {alt : Lean.Expr} {alt' : LBTerm}
    (hF : FundC7 E B lps Rule σ (SrcConv E B lps) L K Γ Δ alt alt') :
    ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
    (∀ c us, (instL γ alt).getAppFn ≠ .const c us) →
    (∀ c us, (instL γs alt).getAppFn ≠ .const c us) →
    EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ (SrcConv E B lps) L k γs γ γb →
    ∀ (fs : List Lean.Expr), (∀ f ∈ fs, ErasableS E B lps .nil [] f) →
    ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
    TrM E B lps .nil [] (mkAppN (instL γs alt) fs.toArray) t₀ → E[.nil] ⊢ t₀ : T₀ →
    ∀ (v : Lean.Expr) (c : Nat), c ≤ k →
    SrcEvalDC Rule σ (SrcConv E B lps) c (mkAppN (instL γ alt) fs.toArray) v →
    ∃ vb, LBEval defaultFlags L (substl γb (mkApps alt' (List.replicate fs.length .box))) vb ∧
      ValRelC7 E B lps Rule σ (SrcConv E B lps) L (k - c) T₀ v vb := by
  intro k hk γs γ γb hnγ hnγs hT hR fs hfe t₀ T₀ ht hty v c hc hv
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
  exact simS10_mkApps hE hhc fs fs (List.replicate fs.length .box) hnγ hnγs hS hArgs t₀
    T₀ ht hty v c hc hv

/-- **`AltAppNLNC9` from `AltAppInstC10`**: at instances whose heads are no constants it holds
(`fundC7_instApps10`). -/
theorem altAppNLNC9_of_inst10 (hE : EnvWF E) (hL : LenvClosed L)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {K : Nat}
    (hI : AltAppInstC10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K) :
    AltAppNLNC9 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K := by
  intro n Γ Δ alt alt' nf hnl hnc her hF k hk γs γ γb hT hR fs hfs hfe t₀ T₀ ht hty v c hc hv
  by_cases hh : (∃ c us, (instL γ alt).getAppFn = .const c us) ∨
      ∃ c us, (instL γs alt).getAppFn = .const c us
  · exact hI nf hnl hnc her hF k hk γs γ γb hh hT hR fs hfs hfe t₀ T₀ ht hty v c hc hv
  · subst hfs
    exact fundC7_instApps10 hE hL hhc hrule hunf hpre heta hF k hk γs γ γb
      (fun c us h => hh (.inl ⟨c, us, h⟩)) (fun c us h => hh (.inr ⟨c, us, h⟩)) hT hR
      fs hfe t₀ T₀ ht hty v c hc hv

/-- **`AltAppBCC10` implies `AltAppInstC10`**: a constant-headed instance comes from a bound-variable
or constant head (`instL_getAppFn_const9`). -/
theorem altAppInstC10_of_BCC10 {L : GlobalDeclarations} {K : Nat}
    (hBC : AltAppBCC10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K) :
    AltAppInstC10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K := by
  intro n Γ Δ alt alt' nf hnl hnc her hF k hk γs γ γb hh hT hR fs hfs hfe t₀ T₀ ht hty v c hc hv
  have hbc : (∃ i, alt.getAppFn = .bvar i) ∨ ∃ c us, alt.getAppFn = .const c us := by
    rcases hh with ⟨c', us', h⟩ | ⟨c', us', h⟩ <;>
    · rcases instL_getAppFn_const9 _ h with h' | ⟨i, h'⟩
      · exact .inr ⟨c', us', h'⟩
      · exact .inl ⟨i, h'⟩
  exact hBC nf hnl hnc hbc her hF k hk γs γ γb hT hR fs hfs hfe t₀ T₀ ht hty v c hc hv

/-- **Witness**: `AltAppInstC10` holds at bound `0` (every run costs at least one step). -/
theorem altAppInstC10_zero :
    AltAppInstC10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L 0 :=
  altAppInstC10_of_BCC10 altAppBCC10_zero

end

end EraseProof.Partial
