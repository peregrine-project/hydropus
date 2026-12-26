import EraseProof.Partial.AltInstK10
import EraseProof.Partial.AppSpecial10

/-!
# Alternatives whose run instance has an inert head

With `EtaSatConv10` the static head of an application needs no condition: a typed image of
`F₀ A₀` whose head saturates is typed as the application of the images of `F₀` and `A₀`. So the
application compatibility of the two-sided closed simulation holds when the run head alone is
inert (`RunInert10`: no constant, or a constant with no special arity, its pre-definitions atoms,
no rule at it; `simS10_appR10`, `simS10_mkAppsR10`), and `AltAppNLNC9` reduces to `AltAppInstR10`,
its instance at substitutions under which the run head becomes a constant that is not run-inert
(`altAppNLNC9_of_instR10`); `altAppInstR10_of_K10` shows it weaker than `AltAppInstK10`. A bound
variable bound to a constructor application (a saturating static head, a constructor at the run)
is covered when the constructor has no special arity and no rule.

Counterpart: CertiRocq's `preord_exp_app_compat`; the application case of MetaRocq's
`erases_correct` with erased arguments.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations}

/-- **A run-inert head**: no constant, or a constant with no special arity, whose
pre-definitions are atoms, and at which no rule applies (`ConstAltHead9` without its condition on
the static binding). -/
def RunInert10 (σ : EvalEnv)
    (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) (F : Lean.Expr) : Prop :=
  ∀ c us, F.getAppFn = .const c us →
    specialArity σ c = none ∧
    (∀ ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → σ.isAtom c = true) ∧
    ∀ e v prems, Rule e v prems → ∀ us, e.getAppFn ≠ .const c us

theorem runInert10_app {F A : Lean.Expr} (h : RunInert10 σ Rule F) :
    RunInert10 σ Rule (.app F A) := fun c us hc =>
  h c us (by simpa [Lean.Expr.getAppFn] using hc)

theorem runInert10_of_headInert {F : Lean.Expr} (h : HeadInert10 B σ Rule F) :
    RunInert10 σ Rule F := fun c us hc =>
  let ⟨_, h2, h3, h4⟩ := h c us hc
  ⟨h2, h3, h4⟩

/-- **Application compatibility** of `SimS10` at a run-inert run head, any static head.
Counterpart: CertiRocq's `preord_exp_app_compat`. -/
theorem simS10_appR10 (hE : EnvWF E) (hη : EtaSatConv10 E B lps)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {k : Nat} {F₀ F A₀ A : Lean.Expr} {Fb Ab : LBTerm}
    (hFi : RunInert10 σ Rule F)
    (hf : SimS10 E B lps Rule σ C L k F₀ F Fb) (ha : SimS10 E B lps Rule σ C L k A₀ A Ab)
    (hlinkA : ∀ a', SrcEvalD Rule σ C A a' → StaticOfC8 Rule σ C A₀ a')
    (hclv : ∀ v, SrcEvalD Rule σ C A v → ClosedE6 v)
    (hlbc : ∀ vb, LBEval defaultFlags L Ab vb → closedn 0 vb = true) :
    SimS10 E B lps Rule σ C L k (.app F₀ A₀) (.app F A) (.app Fb Ab) := by
  intro t₀ T₀ ht hty v c hc hv
  have himg : ∃ (h' a₀' : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] F₀ h' ∧
      TrM E B lps .nil [] A₀ a₀' ∧ E[.nil] ⊢ Metalean.Expr.app h' a₀' : T₀ := by
    by_cases hsp : ∃ (h' a₀' : Metalean.Expr ζ lps.length 0), t₀ = Metalean.Expr.app h' a₀' ∧
        TrM E B lps .nil [] F₀ h' ∧ TrM E B lps .nil [] A₀ a₀'
    · obtain ⟨h', a₀', rfl, hh, ha'⟩ := hsp
      exact ⟨h', a₀', hh, ha', hty⟩
    · exact hη F₀ A₀ t₀ T₀ ht hty hsp
  obtain ⟨h', a₀', hh, ha', hty'⟩ := himg
  by_cases hFc : ∃ c us, F.getAppFn = .const c us
  · obtain ⟨c0, us0, hc0⟩ := hFc
    obtain ⟨hsa, hatom, hnr⟩ := hFi c0 us0 hc0
    rcases srcEvalDC_app_nonspecial_inv9 hc0 hsa hv with
      ⟨c1, c2, c3, x, A', b, a', bi, rfl, h1, h2, h3⟩ | ⟨c1, c2, f', a', rfl, rfl, h1, hnb, h2⟩ |
        ⟨prems, cs1, hr, -, -⟩ | ⟨as, ci, pre, -, hci, hrp, -, hat⟩
    · exact fundC7_betaS10 hE hf ha hlinkA hclv hlbc hh ha' hty' h1 h2 h3 hc
    · exact fundC7_appCongS10 hE hf ha hh ha' hty' h1 hnb h2 hc
    · exfalso
      apply hnr _ _ _ hr us0
      simpa [Lean.Expr.getAppFn] using hc0
    · rw [hatom ci pre hci hrp] at hat
      cases hat
  · rcases srcEvalDC_app_inv7 hv with
      ⟨c1, c2, c3, x, A', b, a', bi, rfl, h1, h2, h3⟩ | ⟨c1, c2, f', a', rfl, rfl, h1, hnb, h2⟩ |
        ⟨prems, cs1, hr, -, -⟩ | ⟨c', us, as, heq, -⟩
    · exact fundC7_betaS10 hE hf ha hlinkA hclv hlbc hh ha' hty' h1 h2 h3 hc
    · exact fundC7_appCongS10 hE hf ha hh ha' hty' h1 hnb h2 hc
    · obtain ⟨c', us, hfn⟩ := hhc _ _ _ hr
      exact absurd ⟨c', us, by simpa [Lean.Expr.getAppFn] using hfn⟩ hFc
    · have h1 := congrArg Lean.Expr.getAppFn heq
      rw [SrcDefeq.getAppFn_mkAppN_const] at h1
      exact absurd ⟨c', us, by simpa [Lean.Expr.getAppFn] using h1⟩ hFc

/-- **Application compatibility along a spine** at a run-inert run head. -/
theorem simS10_mkAppsR10 (hE : EnvWF E) (hη : EtaSatConv10 E B lps)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us) {k : Nat} :
    ∀ (args₀ args : List Lean.Expr) (argsb : List LBTerm) {F₀ F : Lean.Expr} {Fb : LBTerm},
      RunInert10 σ Rule F →
      SimS10 E B lps Rule σ C L k F₀ F Fb → ArgsS10 (E := E) (B := B) (lps := lps) (Rule := Rule)
        (σ := σ) (C := C) (L := L) k args₀ args argsb →
      SimS10 E B lps Rule σ C L k (mkAppN F₀ args₀.toArray) (mkAppN F args.toArray)
        (mkApps Fb argsb)
  | [], [], [], _, _, _, _, hf, _ => hf
  | a₀ :: as₀, a :: as, ab :: abs, F₀, F, Fb, hFi, hf, ⟨⟨ha, hlink, hclv, hlbc⟩, hrest⟩ => by
    rw [mkAppN_cons10, mkAppN_cons10]
    exact simS10_mkAppsR10 hE hη hhc as₀ as abs (runInert10_app hFi)
      (simS10_appR10 hE hη hhc hFi hf ha hlink hclv hlbc) hrest
  | [], _ :: _, _, _, _, _, _, _, h => h.elim
  | [], [], _ :: _, _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, _, _, h => h.elim
  | _ :: _, _ :: _, [], _, _, _, _, _, h => h.elim

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}

/-- **`AltAppNLNC9` at the substitutions under which the run head of the alternative becomes a
constant that is not run-inert** (a special arity, a recursive pre-definition, a rule). An open
step (named hypothesis). -/
def AltAppInstR10 (L : GlobalDeclarations) (K : Nat) : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {alt : Lean.Expr} {alt' : LBTerm} (nf : Nat),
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

/-- **An alternative applied to closed erasable fields, at instances with a run-inert run head**,
is simulated by its erasure applied to `□`s. -/
theorem fundC7_instAppsR10 (hE : EnvWF E) (hη : EtaSatConv10 E B lps) (hL : LenvClosed L)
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
    RunInert10 σ Rule (instL γ alt) →
    EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ (SrcConv E B lps) L k γs γ γb →
    ∀ (fs : List Lean.Expr), (∀ f ∈ fs, ErasableS E B lps .nil [] f) →
    ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
    TrM E B lps .nil [] (mkAppN (instL γs alt) fs.toArray) t₀ → E[.nil] ⊢ t₀ : T₀ →
    ∀ (v : Lean.Expr) (c : Nat), c ≤ k →
    SrcEvalDC Rule σ (SrcConv E B lps) c (mkAppN (instL γ alt) fs.toArray) v →
    ∃ vb, LBEval defaultFlags L (substl γb (mkApps alt' (List.replicate fs.length .box))) vb ∧
      ValRelC7 E B lps Rule σ (SrcConv E B lps) L (k - c) T₀ v vb := by
  intro k hk γs γ γb hnγ hT hR fs hfe t₀ T₀ ht hty v c hc hv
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
  exact simS10_mkAppsR10 hE hη hhc fs fs (List.replicate fs.length .box) hnγ hS hArgs t₀
    T₀ ht hty v c hc hv

/-- **`AltAppNLNC9` from `AltAppInstR10` and `EtaSatConv10`**: at instances with a run-inert run
head it holds (`fundC7_instAppsR10`). -/
theorem altAppNLNC9_of_instR10 (hE : EnvWF E) (hη : EtaSatConv10 E B lps) (hL : LenvClosed L)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {K : Nat}
    (hI : AltAppInstR10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K) :
    AltAppNLNC9 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K := by
  intro n Γ Δ alt alt' nf hnl hnc her hF k hk γs γ γb hT hR fs hfs hfe t₀ T₀ ht hty v c hc hv
  by_cases hh : RunInert10 σ Rule (instL γ alt)
  · subst hfs
    exact fundC7_instAppsR10 hE hη hL hhc hrule hunf hpre heta hF k hk γs γ γb hh hT hR
      fs hfe t₀ T₀ ht hty v c hc hv
  · exact hI nf hnl hnc her hF k hk γs γ γb hh hT hR fs hfs hfe t₀ T₀ ht hty v c hc hv

/-- **`AltAppInstK10` implies `AltAppInstR10`**: a head that is not run-inert is not inert. -/
theorem altAppInstR10_of_K10 {L : GlobalDeclarations} {K : Nat}
    (hK : AltAppInstK10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K) :
    AltAppInstR10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K := by
  intro n Γ Δ alt alt' nf hnl hnc her hF k hk γs γ γb hh hT hR fs hfs hfe t₀ T₀ ht hty v c hc hv
  exact hK nf hnl hnc her hF k hk γs γ γb (.inl fun h => hh (runInert10_of_headInert h)) hT hR
    fs hfs hfe t₀ T₀ ht hty v c hc hv

/-- **Witness**: `AltAppInstR10` holds at bound `0` (every run costs at least one step). -/
theorem altAppInstR10_zero {L : GlobalDeclarations} :
    AltAppInstR10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L 0 :=
  altAppInstR10_of_K10 altAppInstK10_zero

end

end EraseProof.Partial
