import EraseProof.Partial.QuotMk7
import MetaleanExt.Compat.Typing.Inversion

/-!
# The `quotLift` case at the arity, over `SrcEvalDC`

`fundC7_quotLift0`: an erasure by the `quotLift` rule of a `Quot.lift` spine with its six arguments
satisfies `FundC7`. The typed image of the static instance is the node `Expr.quotLift`
(`SatTr.quotLift`), whose function is typed at `α → β` and whose quotient argument at the quotient
type (`Defeq.quotLift_prem`). The runs of the value instance are the `quotLift` rule and the head
rule (`srcEvalDC_quot_inv7`). In a `quotLift` run the function runs to a λ and the quotient
argument to a `Quot.mk` value; by the quotient clause of the value relation (the motive of the quotient
argument) the element is related to the argument's λ□ value at the carrier, and the function
clause (the motive of the function) matches the run of the λ's body at the element by a run of
the λ□ application. At an erased function type with λ□ value `□` the λ□ application runs to `□`
and the result type is erased.

Relative to `hprop`: the motive's conclusion at the static instances whose quotient argument has
an erased type (a quotient of a proposition). At an erased quotient type the value relation relates the
argument's value to `□` without a static term of its element, which the function clause asks
for.

Counterpart: none in MetaRocq or CertiRocq (Rocq has no primitive quotients); the shape is the
`eval_beta` case of `erases_correct` (`MR E/ErasureCorrectness.v`), CertiRocq's
`preord_exp_app_compat`. The typed proof's case is `erases_correct_quotLift`
(`Simulation/Quot.lean`).
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {σ : EvalEnv}

/-- The head of an atom spine is an atom constant (no counterpart). -/
theorem atomSpine_head7 {e : Lean.Expr} (h : AtomSpine σ e) :
    ∃ c us, e.getAppFn = .const c us ∧ σ.isAtom c = true := by
  induction h with
  | const ha => exact ⟨_, _, rfl, ha⟩
  | app _ ih => exact ih

/-- The head of a `PropProj` spine is a projection (no counterpart). -/
theorem propProj_head7 {e : Lean.Expr} (h : PropProj σ e) :
    ∃ S i x, e.getAppFn = .proj S i x := by
  induction h with
  | proj => exact ⟨_, _, _, rfl⟩
  | projProj => exact ⟨_, _, _, rfl⟩
  | app _ ih => exact ih

/-- **A `Quot.mk` value is not neutral**: its head is a constant with its own rules. Counterpart:
none (Rocq has no primitive quotients). -/
theorem quotMk_not_neutral7 {c : Name} {us : List Level} {qv : QuotVal} {α r a : Lean.Expr}
    (hc : findDecl σ.decls c = some (.quotInfo qv)) (hk : qv.kind = .ctor) :
    ¬ (AtomSpine σ (mkAppN (.const c us) [α, r, a].toArray) ∨
      PropProj σ (mkAppN (.const c us) [α, r, a].toArray)) := by
  rintro (h | h)
  · obtain ⟨c', us', hfn, ha⟩ := atomSpine_head7 h
    rw [SrcDefeq.getAppFn_mkAppN_const] at hfn
    cases hfn
    unfold EvalEnv.isAtom at ha
    rw [hc] at ha
    simp [OwnRules, hk] at ha
  · obtain ⟨S, i, x, hfn⟩ := propProj_head7 h
    rw [SrcDefeq.getAppFn_mkAppN_const] at hfn
    cases hfn

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- **The `quotLift` case at the arity**, relative to the head rule's own case at this erasure
(`hhead`) and to the case of a quotient argument whose static type is erased (`hprop`). -/
theorem fundC7_quotLift0 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {qv : QuotVal} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {us : List Level}
    {α r β f h q : Lean.Expr} {f' q' : LBTerm}
    (hc : findDecl σ.decls c = some (.quotInfo qv)) (hk : qv.kind = .lift)
    (hprop : ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (instL γs (mkAppN (.const c us) [α, r, β, f, h, q].toArray)) t₀ →
      E[.nil] ⊢ t₀ : T₀ →
      (∃ (q₀ : Metalean.Expr ζ lps.length 0) (θ : Metalean.Head ζ .quot)
        (u : Metalean.Level lps.length) (α₁ r₁ : Metalean.Expr ζ lps.length 0),
        TrM E B lps .nil [] (instL γs q) q₀ ∧ E[.nil] ⊢ q₀ : .quot θ u α₁ r₁ ∧
          ErasedTy E lps (.quot θ u α₁ r₁)) →
      ∀ v m, m ≤ k →
      SrcEvalDC Rule σ C m (instL γ (mkAppN (.const c us) [α, r, β, f, h, q].toArray)) v →
      ∃ vb, LBEval defaultFlags L (substl γb (mkApps f' [q'])) vb ∧
        ValRelC7 E B lps Rule σ C L (k - m) T₀ v vb)
    (hhead : ∀ (k : Nat) (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (instL γs (mkAppN (.const c us) [α, r, β, f, h, q].toArray)) t₀ →
      E[.nil] ⊢ t₀ : T₀ →
      ∀ (v : Lean.Expr) (prems : List (Lean.Expr × Lean.Expr))
        (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (instL γ (mkAppN (.const c us) [α, r, β, f, h, q].toArray)) v prems →
      (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) → (prems.map cs1).sum + 1 ≤ k →
      ∃ vb, LBEval defaultFlags L (substl γb (mkApps f' [q'])) vb ∧
        ValRelC7 E B lps Rule σ C L (k - ((prems.map cs1).sum + 1)) T₀ v vb)
    (ihf : FundC7 E B lps Rule σ C L K Γ Δ f f') (ihq : FundC7 E B lps Rule σ C L K Γ Δ q q') :
    FundC7 E B lps Rule σ C L K Γ Δ (mkAppN (.const c us) [α, r, β, f, h, q].toArray)
      (mkApps f' [q']) := by
  intro k hkK γs γ γb hT hR t₀ T₀ ht hty v m hm hv
  have ht0 := ht
  have hv0 := hv
  rw [instL_mkAppN7] at ht hv
  obtain ⟨η, hB⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hc)
  rw [hk] at hB
  simp only [quotKindOf] at hB
  obtain ⟨bs', hlb, hargs, hsat⟩ := TrM.special_inv hB rfl ht
  cases hsat with
  | quotEta _ hlt => simp [quotArity] at hlb hlt; omega
  | @quotLift _ α₀ r₀ β₀ f₀ h₀ q₀ rest _ u w hu =>
    obtain rfl : rest = [] := by
      apply List.eq_nil_of_length_eq_zero
      simpa using hlb.symm
    simp only [Metalean.Expr.appList, List.foldl_nil] at hty
    obtain ⟨α₁, r₁, β₁, f₁, h₁, q₁, hα, -, hβ, hfT, -, hqT, hres⟩ := hty.quotLift_prem
    have hf₀ : TrM E B lps .nil [] (instL γs f) f₀ := hargs 3 _ _ (by simp) rfl
    have hq₀ : TrM E B lps .nil [] (instL γs q) q₀ := hargs 5 _ _ (by simp) rfl
    by_cases hnpq : ErasedTy E lps (.quot η u α₁ r₁)
    · exact hprop k hkK γs γ γb hT hR _ T₀ ht0 hty ⟨q₀, η, u, α₁, r₁, hq₀, hqT.right, hnpq⟩ v m hm
        hv0
    rcases srcEvalDC_quot_inv7 hc (by rw [hk]; rfl) hv with
      ⟨hk2, -⟩ | ⟨-, α2, r2, β2, f2, hh2, q2, c1, c2, c3, x, A, b, bi, c', us', α', r', ael, qv',
        has, rfl, hrf, hrq, hc', hk', hrb⟩ | ⟨prems, cs1, hr, hp, rfl⟩
    · rw [hk] at hk2; cases hk2
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at has
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := has
      rw [show mkApps f' [q'] = .app f' q' from rfl, substl_app]
      obtain ⟨fvb, hfe, hfr⟩ := ihf k hkK γs γ γb hT hR f₀ _ hf₀ hfT.right _ c1 (by omega) hrf
      obtain ⟨qvb, hqe, hqr⟩ := ihq k hkK γs γ γb hT hR q₀ _ hq₀ hqT.right _ c2 (by omega) hrq
      obtain ⟨kq, hkq⟩ : ∃ kq, k - c2 = kq + 1 := ⟨k - c2 - 1, by omega⟩
      rw [hkq, ValRelC7] at hqr
      rcases hqr with ⟨her, -⟩ | ⟨-, -, hquot, -⟩
      · exact absurd her hnpq
      rcases hquot η u α₁ r₁ c .lift hB (Metalean.Defeq.uniqTy hE .nil hqT.right hqT.right)
        with hn | ⟨c'', us'', qv'', α'', r'', a₀s, a_, a₀', -, -, hveq, hst, hcl₀, hcl, hclb, hLB,
          htra, htya, hrel⟩
      · exact absurd hn.1 (quotMk_not_neutral7 hc' hk')
      obtain ⟨-, -, hl⟩ := SimIota.mkAppN_inj hveq
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨-, -, rfl⟩ := hl
      obtain ⟨kf, hkf⟩ : ∃ kf, k - c1 = kf + 1 := ⟨k - c1 - 1, by omega⟩
      rw [hkf, ValRelC7] at hfr
      rcases hfr with ⟨hfe0, rfl⟩ | ⟨hpic, -⟩
      · refine ⟨.box, .box hfe hqe, valRelC7_box ?_⟩
        have hβw : E[Metalean.Ctx.nil.snoc α₁] ⊢ β₁.wk : .sort w := hβ.left.wk α₁
        have hinst : E[.nil] ⊢ (β₁.wk).inst a₀' ≡ (β₁.wk).inst a₀' : .sort w := by
          rw [Metalean.Expr.inst_wk]; exact hβ.left
        have happ : E[.nil] ⊢ Metalean.Expr.app f₀ a₀' : (β₁.wk).inst a₀' :=
          .appDF hα.left hβw hfT.right htya hinst
        have hTT : E[.nil] ⊢ (β₁.wk).inst a₀' ≡ T₀ typ := by
          rw [Metalean.Expr.inst_wk]; exact hres.symm
        exact erasedTy_conv hE hTT (erasedTy_app7 hE hfT.right hfe0 happ)
      obtain ⟨wb, hwe, hwr⟩ := (hpic α₁ β₁.wk (.inl rfl)).2 (k - c1 - c2 - 1) (by omega) a₀s a₀'
        ael qvb htra htya hst hcl₀ hcl hclb hLB (valRelC7_mono (by omega) hrel) x A b bi rfl v c3
        (by omega) hrb _ _ hfe hqe
      refine ⟨wb, hwe, ?_⟩
      have hTT : E[.nil] ⊢ (β₁.wk).inst a₀' ≡ T₀ typ := by
        rw [Metalean.Expr.inst_wk]; exact hres.symm
      exact valRelC7_conv hE hTT (valRelC7_mono (by omega) hwr)
    · exact hhead k γs γ γb hT hR _ T₀ ht0 hty v prems cs1
        (by rw [instL_mkAppN7]; exact hr) hp hm

end

end EraseProof.Partial
