import EraseProof.Partial.AppSpecial10

/-!
# Application compatibility of the simulation of closed terms

`SimS10 k e₀ e tb`: every run of the closed term `e` of cost at most `k` is simulated by the λ□
term `tb` at the type of every typed translation of the static term `e₀` (the simulation relation on closed
terms is the case `e₀ = e`). The `deltaRec` case runs the pre-definition applied to the arguments' values while the
static side is the pre-definition applied to the static arguments; `simS10_app` and
`simS10_mkApps` give the simulation of the application from those of the function and the
arguments when the function's head is no constant (so the runs are β or `appCong`; the head rule's
conclusions are constant spines, `hhc`) and the static function's head is no saturating binding
(so the typed image is the application of the images, `TrM.wf_app`). The β and `appCong` cases are
`fundC7_betaE10`, `fundC7_appCongE10` with the two sides given separately (`fundC7_betaS10`,
`fundC7_appCongS10`).

Counterpart: CertiRocq's `preord_exp_app_compat` (`theories/L6/logical_relations.v`); MetaRocq's
`eval_beta` and `eval_app_cong` cases of `erases_correct`.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
variable (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) (σ : EvalEnv)
  (C : Lean.Expr → Lean.Expr → Prop) (L : GlobalDeclarations)

/-- **The simulation of a closed term against a static term** (the simulation relation with the static
term `e₀` and the run term `e` apart). Counterpart: CertiRocq's `preord_exp` at closed terms. -/
def SimS10 (k : Nat) (e₀ e : Lean.Expr) (tb : LBTerm) : Prop :=
  ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] e₀ t₀ → E[.nil] ⊢ t₀ : T₀ →
    ∀ v c, c ≤ k → SrcEvalDC Rule σ C c e v →
      ∃ vb, LBEval defaultFlags L tb vb ∧ ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations}

/-- The simulation relation on closed terms is `SimS10` with equal static and run terms. -/
theorem simS10_of_simRel {k : Nat} {e : Lean.Expr} {tb : LBTerm}
    (h : SimRelC7 E B lps Rule σ C L k e tb) : SimS10 E B lps Rule σ C L k e e tb := h

/-- **The β run, two-sided** (`fundC7_betaE10` with the static and run terms apart). -/
theorem fundC7_betaS10 (hE : EnvWF E)
    {k : Nat} {F₀ F A₀ A : Lean.Expr} {Fb Ab : LBTerm}
    (hf : SimS10 E B lps Rule σ C L k F₀ F Fb) (ha : SimS10 E B lps Rule σ C L k A₀ A Ab)
    (hlinkA : ∀ a', SrcEvalD Rule σ C A a' → StaticOfC8 Rule σ C A₀ a')
    (hclv : ∀ v, SrcEvalD Rule σ C A v → ClosedE6 v)
    (hlbc : ∀ vb, LBEval defaultFlags L Ab vb → closedn 0 vb = true)
    {h' a₀' T₀ : Metalean.Expr ζ lps.length 0}
    (hh : TrM E B lps .nil [] F₀ h') (ha' : TrM E B lps .nil [] A₀ a₀')
    (hty' : E[.nil] ⊢ Metalean.Expr.app h' a₀' : T₀)
    {c1 c2 c3 : Nat} {x : Name} {A' b a' v : Lean.Expr} {bi : BinderInfo}
    (h1 : SrcEvalDC Rule σ C c1 F (.lam x A' b bi))
    (h2 : SrcEvalDC Rule σ C c2 A a')
    (h3 : SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) (hk : c1 + c2 + c3 + 1 ≤ k) :
    ∃ vb, LBEval defaultFlags L (.app Fb Ab) vb ∧
      ValRelC7 E B lps Rule σ C L (k - (c1 + c2 + c3 + 1)) T₀ v vb := by
  have hcl : ClosedE6 A₀ := trM_closed ha'
  obtain ⟨A, Bd, hfty, haty, hT⟩ := Metalean.Defeq.app_inv hty'
  obtain ⟨fvb, hfe, hfr⟩ := hf h' (.forallE A Bd) hh hfty _ c1 (by omega) h1
  obtain ⟨avb, hae, har⟩ := ha a₀' A ha' haty a' c2 (by omega) h2
  obtain ⟨k', hk'⟩ : ∃ k', k - c1 = k' + 1 := ⟨k - c1 - 1, by omega⟩
  rw [hk', ValRelC7] at hfr
  rcases hfr with ⟨hfe0, rfl⟩ | ⟨hpic, -⟩
  · exact ⟨.box, .box hfe hae, valRelC7_box (erasedTy_app7 hE hfty hfe0 hty')⟩
  have hcb := hlbc avb hae
  have hlb := RecEval.LBEval.self hae
  obtain ⟨wb, hwe, hwr⟩ := (hpic A Bd (.inl rfl)).2 (k - c1 - c2 - 1) (by omega) A₀ a₀' a'
    avb ha' haty (hlinkA a' h2.toD) hcl (hclv a' h2.toD) hcb hlb
    (valRelC7_mono (by omega) har) x A' b bi rfl v c3 (by omega) h3 _ _ hfe hae
  refine ⟨wb, hwe, ?_⟩
  have hidx : k - c1 - c2 - 1 - c3 = k - (c1 + c2 + c3 + 1) := by omega
  rw [hidx] at hwr
  exact valRelC7_conv hE hT.symm hwr

/-- **The `appCong` run, two-sided** (`fundC7_appCongE10` with the static and run terms apart). -/
theorem fundC7_appCongS10 (hE : EnvWF E)
    {k : Nat} {F₀ F A₀ A : Lean.Expr} {Fb Ab : LBTerm}
    (hf : SimS10 E B lps Rule σ C L k F₀ F Fb) (ha : SimS10 E B lps Rule σ C L k A₀ A Ab)
    {h' a₀' T₀ : Metalean.Expr ζ lps.length 0}
    (hh : TrM E B lps .nil [] F₀ h') (ha' : TrM E B lps .nil [] A₀ a₀')
    (hty' : E[.nil] ⊢ Metalean.Expr.app h' a₀' : T₀)
    {c1 c2 : Nat} {f' a' : Lean.Expr}
    (h1 : SrcEvalDC Rule σ C c1 F f') (hnb : ¬ BlocksCong σ f')
    (h2 : SrcEvalDC Rule σ C c2 A a') (hk : c1 + c2 + 1 ≤ k) :
    ∃ vb, LBEval defaultFlags L (.app Fb Ab) vb ∧
      ValRelC7 E B lps Rule σ C L (k - (c1 + c2 + 1)) T₀ (.app f' a') vb := by
  obtain ⟨A, Bd, hfty, haty, -⟩ := Metalean.Defeq.app_inv hty'
  obtain ⟨fvb, hfe, hfr⟩ := hf h' (.forallE A Bd) hh hfty _ c1 (by omega) h1
  obtain ⟨avb, hae, -⟩ := ha a₀' A ha' haty a' c2 (by omega) h2
  obtain ⟨k', hk'⟩ : ∃ k', k - c1 = k' + 1 := ⟨k - c1 - 1, by omega⟩
  rw [hk', ValRelC7] at hfr
  rcases hfr with ⟨hfe0, rfl⟩ | ⟨hpic, -⟩
  · exact ⟨.box, .box hfe hae, valRelC7_box (erasedTy_app7 hE hfty hfe0 hty')⟩
  obtain ⟨hshape, -⟩ := hpic A Bd (.inl rfl)
  have hneu : NeutralBox7 σ f' fvb := by
    rcases hshape with h | ⟨x, A', b, bi, rfl⟩
    · exact h
    · exact absurd trivial hnb
  obtain ⟨hsp, rfl⟩ := hneu
  exact ⟨.box, .box hfe hae, valRelC7_neutral (hsp.imp .app .app)⟩

/-- **Application compatibility** of `SimS10` at a run head without a constant head and a static
head without a saturating binding. Counterpart: CertiRocq's `preord_exp_app_compat`. -/
theorem simS10_app (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {k : Nat} {F₀ F A₀ A : Lean.Expr} {Fb Ab : LBTerm}
    (hFc : ∀ c us, F.getAppFn ≠ .const c us) (hF₀ : ¬ SpecialHead B F₀)
    (hf : SimS10 E B lps Rule σ C L k F₀ F Fb) (ha : SimS10 E B lps Rule σ C L k A₀ A Ab)
    (hlinkA : ∀ a', SrcEvalD Rule σ C A a' → StaticOfC8 Rule σ C A₀ a')
    (hclv : ∀ v, SrcEvalD Rule σ C A v → ClosedE6 v)
    (hlbc : ∀ vb, LBEval defaultFlags L Ab vb → closedn 0 vb = true) :
    SimS10 E B lps Rule σ C L k (.app F₀ A₀) (.app F A) (.app Fb Ab) := by
  intro t₀ T₀ ht hty v c hc hv
  obtain ⟨h', a₀', hh, ha', rfl, -, -⟩ := TrM.wf_app hE SrcDefeq.nil_ok hF₀ ht hty
  rcases srcEvalDC_app_inv7 hv with
    ⟨c1, c2, c3, x, A', b, a', bi, rfl, h1, h2, h3⟩ | ⟨c1, c2, f', a', rfl, rfl, h1, hnb, h2⟩ |
      ⟨prems, cs1, hr, -, -⟩ | ⟨c', us, as, heq, -⟩
  · exact fundC7_betaS10 hE hf ha hlinkA hclv hlbc hh ha' hty h1 h2 h3 hc
  · exact fundC7_appCongS10 hE hf ha hh ha' hty h1 hnb h2 hc
  · obtain ⟨c', us, hfn⟩ := hhc _ _ _ hr
    exact absurd (by simpa [Lean.Expr.getAppFn] using hfn) (hFc c' us)
  · have h1 := congrArg Lean.Expr.getAppFn heq
    rw [SrcDefeq.getAppFn_mkAppN_const] at h1
    exact absurd (by simpa [Lean.Expr.getAppFn] using h1) (hFc c' us)


/-- `mkAppN` over a cons. -/
theorem mkAppN_cons10 (F a : Lean.Expr) (as : List Lean.Expr) :
    mkAppN F (a :: as).toArray = mkAppN (.app F a) as.toArray := by
  rw [mkAppN_eq_foldl, mkAppN_eq_foldl]; rfl

/-- The arguments of a spine with their simulations, links to the static arguments and
closedness (the premises of `simS10_app` per argument). -/
def ArgsS10 (k : Nat) : List Lean.Expr → List Lean.Expr → List LBTerm → Prop
  | [], [], [] => True
  | a₀ :: as₀, a :: as, ab :: abs =>
    (SimS10 E B lps Rule σ C L k a₀ a ab ∧ (∀ a', SrcEvalD Rule σ C a a' → StaticOfC8 Rule σ C a₀ a') ∧
      (∀ v, SrcEvalD Rule σ C a v → ClosedE6 v) ∧
      (∀ vb, LBEval defaultFlags L ab vb → closedn 0 vb = true)) ∧ ArgsS10 k as₀ as abs
  | _, _, _ => False

/-- **Application compatibility along a spine** (`simS10_app` argument by argument), at run and
static heads without a constant head. -/
theorem simS10_mkApps (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us) {k : Nat} :
    ∀ (args₀ args : List Lean.Expr) (argsb : List LBTerm) {F₀ F : Lean.Expr} {Fb : LBTerm},
      (∀ c us, F.getAppFn ≠ .const c us) → (∀ c us, F₀.getAppFn ≠ .const c us) →
      SimS10 E B lps Rule σ C L k F₀ F Fb → ArgsS10 (E := E) (B := B) (lps := lps) (Rule := Rule)
        (σ := σ) (C := C) (L := L) k args₀ args argsb →
      SimS10 E B lps Rule σ C L k (mkAppN F₀ args₀.toArray) (mkAppN F args.toArray)
        (mkApps Fb argsb)
  | [], [], [], _, _, _, _, _, hf, _ => hf
  | a₀ :: as₀, a :: as, ab :: abs, F₀, F, Fb, hFc, hF₀c, hf, ⟨⟨ha, hlink, hclv, hlbc⟩, hrest⟩ => by
    rw [mkAppN_cons10, mkAppN_cons10]
    have hF₀ : ¬ SpecialHead B F₀ := fun ⟨c, us, _, hfn, _⟩ => hF₀c c us hfn
    exact simS10_mkApps hE hhc as₀ as abs (by simpa [Lean.Expr.getAppFn] using hFc)
      (by simpa [Lean.Expr.getAppFn] using hF₀c)
      (simS10_app hE hhc hFc hF₀ hf ha hlink hclv hlbc) hrest
  | [], _ :: _, _, _, _, _, _, _, _, h => h.elim
  | [], [], _ :: _, _, _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, _, _, _, h => h.elim
  | _ :: _, _ :: _, [], _, _, _, _, _, _, h => h.elim

end

end EraseProof.Partial
