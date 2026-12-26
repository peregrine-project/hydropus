import EraseProof.Partial.AltInst10

/-!
# Alternatives whose instances have an inert head

A head is inert (`HeadInert10`) when it is no constant or a constant with `ConstAltHead9` (no
saturating binding, no special arity, its pre-definitions atoms, no rule at it). The application
compatibility of the two-sided closed simulation holds at inert run and static heads
(`simS10_appK10`, `simS10_mkAppsK10`): the run of the application is β or `appCong`
(by inversion of `SrcEvalDC` at an application with a constant head that is not special). So `AltAppNLC8`'s instance at an alternative
applied to erasable fields holds wherever both instances' heads are inert (`fundC7_instAppsK10`),
and `AltAppNLNC9` reduces to `AltAppInstK10`, its instance at substitutions under which a head
becomes a constant without `ConstAltHead9` (`altAppNLNC9_of_instK10`; `altAppInstK10_of_C10` shows
it weaker than `AltAppInstC10`).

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

/-- **An inert head**: no constant, or a constant with `ConstAltHead9`. -/
def HeadInert10 (B : Binds ζ) (σ : EvalEnv)
    (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) (F : Lean.Expr) : Prop :=
  ∀ c us, F.getAppFn = .const c us → ConstAltHead9 B σ Rule c

theorem headInert10_app {F A : Lean.Expr} (h : HeadInert10 B σ Rule F) :
    HeadInert10 B σ Rule (.app F A) := fun c us hc =>
  h c us (by simpa [Lean.Expr.getAppFn] using hc)

theorem headInert10_of_not_const {F : Lean.Expr} (h : ∀ c us, F.getAppFn ≠ .const c us) :
    HeadInert10 B σ Rule F := fun c us hc => absurd hc (h c us)

/-- **Application compatibility** of `SimS10` at inert run and static heads. Counterpart:
CertiRocq's `preord_exp_app_compat`. -/
theorem simS10_appK10 (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {k : Nat} {F₀ F A₀ A : Lean.Expr} {Fb Ab : LBTerm}
    (hFi : HeadInert10 B σ Rule F) (hF₀i : HeadInert10 B σ Rule F₀)
    (hf : SimS10 E B lps Rule σ C L k F₀ F Fb) (ha : SimS10 E B lps Rule σ C L k A₀ A Ab)
    (hlinkA : ∀ a', SrcEvalD Rule σ C A a' → StaticOfC8 Rule σ C A₀ a')
    (hclv : ∀ v, SrcEvalD Rule σ C A v → ClosedE6 v)
    (hlbc : ∀ vb, LBEval defaultFlags L Ab vb → closedn 0 vb = true) :
    SimS10 E B lps Rule σ C L k (.app F₀ A₀) (.app F A) (.app Fb Ab) := by
  have hF₀ : ¬ SpecialHead B F₀ := by
    rintro ⟨c, us, b, hfn, hb, hsp⟩
    rw [(hF₀i c us hfn).1 b hb] at hsp
    cases hsp
  by_cases hFc : ∃ c us, F.getAppFn = .const c us
  · obtain ⟨c0, us0, hc0⟩ := hFc
    obtain ⟨-, hsa, hatom, hnr⟩ := hFi c0 us0 hc0
    intro t₀ T₀ ht hty v c hc hv
    obtain ⟨h', a₀', hh, ha', rfl, -, -⟩ := TrM.wf_app hE SrcDefeq.nil_ok hF₀ ht hty
    rcases srcEvalDC_app_nonspecial_inv9 hc0 hsa hv with
      ⟨c1, c2, c3, x, A', b, a', bi, rfl, h1, h2, h3⟩ | ⟨c1, c2, f', a', rfl, rfl, h1, hnb, h2⟩ |
        ⟨prems, cs1, hr, -, -⟩ | ⟨as, ci, pre, -, hci, hrp, -, hat⟩
    · exact fundC7_betaS10 hE hf ha hlinkA hclv hlbc hh ha' hty h1 h2 h3 hc
    · exact fundC7_appCongS10 hE hf ha hh ha' hty h1 hnb h2 hc
    · exfalso
      apply hnr _ _ _ hr us0
      simpa [Lean.Expr.getAppFn] using hc0
    · rw [hatom ci pre hci hrp] at hat
      cases hat
  · exact simS10_app hE hhc (fun c us h => hFc ⟨c, us, h⟩) hF₀ hf ha hlinkA hclv hlbc

/-- **Application compatibility along a spine** at inert run and static heads. -/
theorem simS10_mkAppsK10 (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us) {k : Nat} :
    ∀ (args₀ args : List Lean.Expr) (argsb : List LBTerm) {F₀ F : Lean.Expr} {Fb : LBTerm},
      HeadInert10 B σ Rule F → HeadInert10 B σ Rule F₀ →
      SimS10 E B lps Rule σ C L k F₀ F Fb → ArgsS10 (E := E) (B := B) (lps := lps) (Rule := Rule)
        (σ := σ) (C := C) (L := L) k args₀ args argsb →
      SimS10 E B lps Rule σ C L k (mkAppN F₀ args₀.toArray) (mkAppN F args.toArray)
        (mkApps Fb argsb)
  | [], [], [], _, _, _, _, _, hf, _ => hf
  | a₀ :: as₀, a :: as, ab :: abs, F₀, F, Fb, hFi, hF₀i, hf, ⟨⟨ha, hlink, hclv, hlbc⟩, hrest⟩ => by
    rw [mkAppN_cons10, mkAppN_cons10]
    exact simS10_mkAppsK10 hE hhc as₀ as abs (headInert10_app hFi) (headInert10_app hF₀i)
      (simS10_appK10 hE hhc hFi hF₀i hf ha hlink hclv hlbc) hrest
  | [], _ :: _, _, _, _, _, _, _, _, h => h.elim
  | [], [], _ :: _, _, _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, _, _, _, h => h.elim
  | _ :: _, _ :: _, [], _, _, _, _, _, _, h => h.elim

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}

/-- **`AltAppNLNC9` at the substitutions under which a head of the alternative's instances becomes
a constant without `ConstAltHead9`.** An open step (named hypothesis). -/
def AltAppInstK10 (L : GlobalDeclarations) (K : Nat) : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {alt : Lean.Expr} {alt' : LBTerm} (nf : Nat),
    (¬ ∃ x A b bi, alt.getAppFn = .lam x A b bi) →
    (¬ ∃ c us, alt.getAppFn = .const c us ∧ ConstAltHead9 B σ Rule c) →
    Erases E B lps σ Γ Δ alt alt' →
    FundC7 E B lps Rule σ (SrcConv E B lps) L K Γ Δ alt alt' →
    ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
    (¬ HeadInert10 B σ Rule (instL γ alt) ∨ ¬ HeadInert10 B σ Rule (instL γs alt)) →
    EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ (SrcConv E B lps) L k γs γ γb →
    ∀ (fs : List Lean.Expr), fs.length = nf → (∀ f ∈ fs, ErasableS E B lps .nil [] f) →
    ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
    TrM E B lps .nil [] (mkAppN (instL γs alt) fs.toArray) t₀ → E[.nil] ⊢ t₀ : T₀ →
    ∀ (v : Lean.Expr) (c : Nat), c ≤ k →
    SrcEvalDC Rule σ (SrcConv E B lps) c (mkAppN (instL γ alt) fs.toArray) v →
    ∃ vb, LBEval defaultFlags L (substl γb (mkApps alt' (List.replicate nf .box))) vb ∧
      ValRelC7 E B lps Rule σ (SrcConv E B lps) L (k - c) T₀ v vb

/-- **An alternative applied to closed erasable fields, at instances with inert heads**, is
simulated by its erasure applied to `□`s. -/
theorem fundC7_instAppsK10 (hE : EnvWF E) (hL : LenvClosed L)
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
    HeadInert10 B σ Rule (instL γ alt) → HeadInert10 B σ Rule (instL γs alt) →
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
  exact simS10_mkAppsK10 hE hhc fs fs (List.replicate fs.length .box) hnγ hnγs hS hArgs t₀
    T₀ ht hty v c hc hv

/-- **`AltAppNLNC9` from `AltAppInstK10`**: at instances with inert heads it holds
(`fundC7_instAppsK10`). -/
theorem altAppNLNC9_of_instK10 (hE : EnvWF E) (hL : LenvClosed L)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {K : Nat}
    (hI : AltAppInstK10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K) :
    AltAppNLNC9 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K := by
  intro n Γ Δ alt alt' nf hnl hnc her hF k hk γs γ γb hT hR fs hfs hfe t₀ T₀ ht hty v c hc hv
  by_cases hh : ¬ HeadInert10 B σ Rule (instL γ alt) ∨ ¬ HeadInert10 B σ Rule (instL γs alt)
  · exact hI nf hnl hnc her hF k hk γs γ γb hh hT hR fs hfs hfe t₀ T₀ ht hty v c hc hv
  · subst hfs
    simp only [not_or, not_not] at hh
    exact fundC7_instAppsK10 hE hL hhc hrule hunf hpre heta hF k hk γs γ γb hh.1 hh.2 hT hR
      fs hfe t₀ T₀ ht hty v c hc hv

/-- **`AltAppInstC10` implies `AltAppInstK10`**: a head that is not inert is a constant. -/
theorem altAppInstK10_of_C10 {L : GlobalDeclarations} {K : Nat}
    (hC : AltAppInstC10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K) :
    AltAppInstK10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L K := by
  intro n Γ Δ alt alt' nf hnl hnc her hF k hk γs γ γb hh hT hR fs hfs hfe t₀ T₀ ht hty v c hc hv
  have hc' : (∃ c us, (instL γ alt).getAppFn = .const c us) ∨
      ∃ c us, (instL γs alt).getAppFn = .const c us := by
    rcases hh with h | h
    · exact .inl (Classical.byContradiction fun hn =>
        h (headInert10_of_not_const fun c us he => hn ⟨c, us, he⟩))
    · exact .inr (Classical.byContradiction fun hn =>
        h (headInert10_of_not_const fun c us he => hn ⟨c, us, he⟩))
  exact hC nf hnl hnc her hF k hk γs γ γb hc' hT hR fs hfs hfe t₀ T₀ ht hty v c hc hv

/-- **Witness**: `AltAppInstK10` holds at bound `0` (every run costs at least one step). -/
theorem altAppInstK10_zero {L : GlobalDeclarations} :
    AltAppInstK10 (E := E) (B := B) (lps := lps) (Rule := Rule) (σ := σ) L 0 :=
  altAppInstK10_of_C10 altAppInstC10_zero

end

end EraseProof.Partial
