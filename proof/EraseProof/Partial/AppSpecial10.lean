import EraseProof.Partial.AppBVar9

/-!
# The field `appSpecial` from a conversion of the translation

The field `appSpecial` of `FundC8Open` is the application `f a` at a static substitution under
which the function's head became a saturating head below its arity, so that the typed image of
the application is a saturated node, not the application of the images. The β and `appCong`
runs use the typed image only through its decomposition into
the images of `f` and `a` and its typing; `fundC7_betaE10`, `fundC7_appCongE10` take that
decomposition with the typing of the application of the images at the type `T₀` directly. So
`appSpecial` follows (`appSpecial_of10`) from the field `appOther` (the other runs) and
`EtaSatConv10`: at such an instance the images of `f` and `a` exist and their application is
typed at the type of the saturated node. That is a fact about the translation alone (`SatTr`: the
η-terms `indTerm`, `ctorTerm`, `recrTerm`, `quotTerm` of Metalean's frontend applied to the
arguments up to the arity are convertible to the saturated nodes, by β), with no evaluation in
it; it holds without saturating bindings (`etaSatConv10_none`).

Counterpart: none; MetaRocq's and CertiRocq's applications have no saturated nodes (MetaRocq
η-expands constructors in λ□, `MR E/EEtaExpanded.v`).
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)

/-- **The typed image of an application whose head saturates under the static substitution** is
typed as the application of the images: when the typed image `t₀` of `F A` is not the application
of images of `F` and `A`, such images exist and their application has the type `T₀`. An open
step (named hypothesis; for the η-terms of `SatTr`, by β). -/
def EtaSatConv10 : Prop :=
  ∀ (F A : Lean.Expr) (t₀ T₀ : Metalean.Expr ζ lps.length 0),
    TrM E B lps .nil [] (.app F A) t₀ → E[.nil] ⊢ t₀ : T₀ →
    (¬ ∃ (h' a₀' : Metalean.Expr ζ lps.length 0), t₀ = Metalean.Expr.app h' a₀' ∧
      TrM E B lps .nil [] F h' ∧ TrM E B lps .nil [] A a₀') →
    ∃ (h' a₀' : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] F h' ∧
      TrM E B lps .nil [] A a₀' ∧ E[.nil] ⊢ Metalean.Expr.app h' a₀' : T₀

end

/-- **Witness**: without saturating bindings every typed image of an application is the
application of the images, so `EtaSatConv10` holds. -/
theorem etaSatConv10_none {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (lps : List Name) :
    EtaSatConv10 E (fun _ => none) lps := by
  intro F A t₀ T₀ ht _ hn
  exfalso
  apply hn
  generalize hx : Lean.Expr.app F A = x at ht
  cases ht with
  | app _ hf ha => cases hx; exact ⟨_, _, rfl, hf, ha⟩
  | special hb => cases hb
  | _ => cases hx

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- **The β run with the images of the function and the argument given** (the β case with
the application of the images typed at `T₀` in place of the typed image). Counterpart:
CertiRocq's `preord_exp_app_compat`. -/
theorem fundC7_betaE10 (hE : EnvWF E)
    {k : Nat} {γs γ : List Lean.Expr} {γb : List LBTerm} {f a : Lean.Expr} {fb ab : LBTerm}
    (hf : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs f) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ f) v →
        ∃ vb, LBEval defaultFlags L (substl γb fb) vb ∧
          ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb)
    (ha : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs a) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ a) v →
        ∃ vb, LBEval defaultFlags L (substl γb ab) vb ∧
          ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb)
    (hlen : γs.length = γ.length)
    (hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
      StaticOfC8 Rule σ C x₀ x ∧ ClosedE6 x₀ ∧ ClosedE6 x)
    (hclv : ∀ v, SrcEvalD Rule σ C (instL γ a) v → ClosedE6 v)
    (hlbc : ∀ vb, LBEval defaultFlags L (substl γb ab) vb → closedn 0 vb = true)
    {h' a₀' T₀ : Metalean.Expr ζ lps.length 0}
    (hh : TrM E B lps .nil [] (instL γs f) h') (ha' : TrM E B lps .nil [] (instL γs a) a₀')
    (hty' : E[.nil] ⊢ Metalean.Expr.app h' a₀' : T₀)
    {c1 c2 c3 : Nat} {x : Name} {A' b a' v : Lean.Expr} {bi : BinderInfo}
    (h1 : SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi))
    (h2 : SrcEvalDC Rule σ C c2 (instL γ a) a')
    (h3 : SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) (hk : c1 + c2 + c3 + 1 ≤ k) :
    ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
      ValRelC7 E B lps Rule σ C L (k - (c1 + c2 + c3 + 1)) T₀ v vb := by
  have hcl : ClosedE6 (instL γs a) := trM_closed ha'
  obtain ⟨A, Bd, hfty, haty, hT⟩ := Metalean.Defeq.app_inv hty'
  obtain ⟨fvb, hfe, hfr⟩ := hf h' (.forallE A Bd) hh hfty _ c1 (by omega) h1
  obtain ⟨avb, hae, har⟩ := ha a₀' A ha' haty a' c2 (by omega) h2
  obtain ⟨k', hk'⟩ : ∃ k', k - c1 = k' + 1 := ⟨k - c1 - 1, by omega⟩
  rw [hk', ValRelC7] at hfr
  rcases hfr with ⟨hfe0, rfl⟩ | ⟨hpic, -⟩
  · exact ⟨.box, .box hfe hae, valRelC7_box (erasedTy_app7 hE hfty hfe0 hty')⟩
  have hcb := hlbc avb hae
  have hlb := RecEval.LBEval.self hae
  obtain ⟨wb, hwe, hwr⟩ := (hpic A Bd (.inl rfl)).2 (k - c1 - c2 - 1) (by omega) (instL γs a) a₀' a'
    avb ha' haty (StaticOfC8.mk' (e := a) h2.toD hlen hlink) hcl (hclv a' h2.toD) hcb hlb
    (valRelC7_mono (by omega) har) x A' b bi rfl v c3 (by omega) h3 _ _ hfe hae
  refine ⟨wb, hwe, ?_⟩
  have hidx : k - c1 - c2 - 1 - c3 = k - (c1 + c2 + c3 + 1) := by omega
  rw [hidx] at hwr
  exact valRelC7_conv hE hT.symm hwr

/-- **The `appCong` run with the images given** (the `appCong` case with the application of the
images typed at `T₀`). Counterpart: MetaRocq's `eval_app_cong` case of `erases_correct`. -/
theorem fundC7_appCongE10 (hE : EnvWF E)
    {k : Nat} {γs γ : List Lean.Expr} {γb : List LBTerm} {f a : Lean.Expr} {fb ab : LBTerm}
    (hf : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs f) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ f) v →
        ∃ vb, LBEval defaultFlags L (substl γb fb) vb ∧
          ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb)
    (ha : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs a) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ a) v →
        ∃ vb, LBEval defaultFlags L (substl γb ab) vb ∧
          ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb)
    {h' a₀' T₀ : Metalean.Expr ζ lps.length 0}
    (hh : TrM E B lps .nil [] (instL γs f) h') (ha' : TrM E B lps .nil [] (instL γs a) a₀')
    (hty' : E[.nil] ⊢ Metalean.Expr.app h' a₀' : T₀)
    {c1 c2 : Nat} {f' a' : Lean.Expr}
    (h1 : SrcEvalDC Rule σ C c1 (instL γ f) f') (hnb : ¬ BlocksCong σ f')
    (h2 : SrcEvalDC Rule σ C c2 (instL γ a) a') (hk : c1 + c2 + 1 ≤ k) :
    ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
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

/-- **The field `appSpecial` of `FundC8Open`** from `EtaSatConv10` and the field `appOther`: the
β and `appCong` runs by `fundC7_betaE10`, `fundC7_appCongE10` at the images that `EtaSatConv10`
gives, the other runs by `appOther`. -/
theorem appSpecial_of10 (hE : EnvWF E) (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    (hη : EtaSatConv10 E B lps) (hother : AppOtherC9 E B lps Rule σ C L K) :
    ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm}, ¬ SpecialSpine σ f → Erases E B lps σ Γ Δ f fb →
    Erases E B lps σ Γ Δ a ab → FundC7 E B lps Rule σ C L K Γ Δ f fb →
    FundC7 E B lps Rule σ C L K Γ Δ a ab → closedn Δ.length (.app fb ab) = true → E[Γ] ⊢ ok →
    ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀ → E[.nil] ⊢ t₀ : T₀ →
      (¬ ∃ (h' a₀' : Metalean.Expr ζ lps.length 0), t₀ = Metalean.Expr.app h' a₀' ∧
        TrM E B lps .nil [] (instL γs f) h' ∧ TrM E B lps .nil [] (instL γs a) a₀') →
      ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (.app (instL γ f) (instL γ a)) v →
      ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
        ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb := by
  intro n Γ Δ f a fb ab hsp hf ha hFf hFa hclfa hΓ k hkK γs γ γb hT hR t₀ T₀ ht hty hnot v c hc hv
  obtain ⟨h', a₀', hh, ha', hty'⟩ := hη _ _ t₀ T₀ ht hty hnot
  have hab : closedn Δ.length ab = true := by
    simp only [closedn, Bool.and_eq_true] at hclfa
    exact hclfa.2
  by_cases hβ : ∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
      c = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi) ∧
      SrcEvalDC Rule σ C c2 (instL γ a) a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v
  · obtain ⟨c1, c2, c3, x, A', b, a', bi, rfl, h1, h2, h3⟩ := hβ
    obtain ⟨hl1, hl2, hRe⟩ := hR
    have mem_of {α : Type} {l : List α} {Q : α → Prop} (h : ∀ j y, l[j]? = some y → Q y) :
        ∀ y ∈ l, Q y := fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact h j _ (List.getElem?_eq_getElem hj)
    have hγc : ∀ y ∈ γ, ClosedE6 y := mem_of fun j y hy => by
      have hj := (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hRe j y₀ y yb hy₀ hy hyb).2.2.1
    have hγb : ∀ y ∈ γb, closedn 0 y = true := mem_of fun j y hy => by
      have hj := (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hRe j y₀ y₁ y hy₀ hy₁ hy).2.2.2.1
    have hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
        StaticOfC8 Rule σ C x₀ x ∧ ClosedE6 x₀ ∧ ClosedE6 x :=
        fun i x₀ x hx₀ hx => by
      have hi := (List.getElem?_eq_some_iff.mp hx).1
      obtain ⟨xb, hxb⟩ : ∃ xb, γb[i]? = some xb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact ⟨(hRe i x₀ x xb hx₀ hx hxb).1, (hRe i x₀ x xb hx₀ hx hxb).2.1,
        (hRe i x₀ x xb hx₀ hx hxb).2.2.1⟩
    have hab' : closedn γb.length ab = true := by
      have : γb.length = Δ.length := by have := hT.1; omega
      rw [this]; exact hab
    have hγa : LBnd 0 (instL γ a) := by
      have h0 : LBnd 0 (instL γs a) := by
        have := trM_lbnd ht
        simp only [List.countP_nil, LBnd] at this
        exact this.2
      have h1' := lbnd_of_instL γs a h0
      rw [hl1] at h1'
      exact lbnd_instL γ a (fun y hy => closed_lbnd (hγc y hy)) h1'
    exact fundC7_betaE10 hE
      (fun t₀ T₀ ht' hty' v' c' hc' hv' =>
        hFf k hkK γs γ γb hT ⟨hl1, hl2, hRe⟩ t₀ T₀ ht' hty' v' c' hc' hv')
      (fun t₀ T₀ ht' hty' v' c' hc' hv' =>
        hFa k hkK γs γ γb hT ⟨hl1, hl2, hRe⟩ t₀ T₀ ht' hty' v' c' hc' hv')
      hl1 hlink (fun _ hv => lbnd_closed (srcEvalD_lbnd hrule hunf hpre heta hv hγa))
      (fun _ hev => LBEval.closed0 hL hev (closedn_substl γb ab hγb hab')) hh ha' hty' h1 h2 h3 hc
  · by_cases hcg : ∃ (c1 c2 : Nat) (f' a' : Lean.Expr), c = c1 + c2 + 1 ∧ v = .app f' a' ∧
        SrcEvalDC Rule σ C c1 (instL γ f) f' ∧ ¬ BlocksCong σ f' ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a'
    · obtain ⟨c1, c2, f', a', rfl, rfl, h1, hnb, h2⟩ := hcg
      exact fundC7_appCongE10 hE
        (fun t₀ T₀ ht' hty' v' c' hc' hv' => hFf k hkK γs γ γb hT hR t₀ T₀ ht' hty' v' c' hc' hv')
        (fun t₀ T₀ ht' hty' v' c' hc' hv' => hFa k hkK γs γ γb hT hR t₀ T₀ ht' hty' v' c' hc' hv')
        hh ha' hty' h1 hnb h2 hc
    · exact hother hsp hf ha hFf hFa hclfa hΓ k hkK γs γ γb hT hR t₀ T₀ ht hty v c hc hv hβ hcg

end

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
  (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) (σ : EvalEnv)
  (C : Lean.Expr → Lean.Expr → Prop) (L : GlobalDeclarations) (K : Nat)

/-- **The field `appSpecial` of `FundC8Open`**, as a proposition (the value a route passes to the
structure). -/
def AppSpecialC10 : Prop :=
  ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
  {f a : Lean.Expr} {fb ab : LBTerm}, ¬ SpecialSpine σ f → Erases E B lps σ Γ Δ f fb →
  Erases E B lps σ Γ Δ a ab → FundC7 E B lps Rule σ C L K Γ Δ f fb →
  FundC7 E B lps Rule σ C L K Γ Δ a ab → closedn Δ.length (.app fb ab) = true → E[Γ] ⊢ ok →
  ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
    EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
    ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
    TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀ → E[.nil] ⊢ t₀ : T₀ →
    (¬ ∃ (h' a₀' : Metalean.Expr ζ lps.length 0), t₀ = Metalean.Expr.app h' a₀' ∧
      TrM E B lps .nil [] (instL γs f) h' ∧ TrM E B lps .nil [] (instL γs a) a₀') →
    ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (.app (instL γ f) (instL γ a)) v →
    ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
      ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- `AppSpecialC10` from `EtaSatConv10` and the field `appOther` (`appSpecial_of10`). -/
theorem appSpecialC10_of10 (hE : EnvWF E) (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    (hη : EtaSatConv10 E B lps) (hother : AppOtherC9 E B lps Rule σ C L K) :
    AppSpecialC10 E B lps Rule σ C L K :=
  appSpecial_of10 hE hL hrule hunf hpre heta hη hother

end

end EraseProof.Partial
