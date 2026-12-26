import EraseProof.Partial.FundC8

/-!
# The field `constFix` of `FundC8Open`

The `constFix` rule of the erasure relation erases a constant `c` with a compiled pre-definition (`σ.recPre? ci = some pre`)
to the λ□ fixpoint of the erasure of `pre`. The constant alone has no run but the head rule's:
`EvalEnv.unfold?` is `none` at a constant with a pre-definition, so the `delta` rule does not
apply; `deltaRec` needs at least one argument (`0 < lamArity pre`, exactly `lamArity pre`
arguments); `constAtom` needs an atom; `eta` and the special rules need a saturating arity, which
a definition that is no recognized `casesOn` has not (`specialArity`). So the field `constFix`
follows from the head rule's own case `HeadSimC7` (the field `hheadS`): `constFix_of10`. The
simulation of a run of the constant applied to its arguments (`deltaRec`) belongs to the field
`appOther`, not to this field.

Counterpart: MetaRocq's `erases_correct`, case `eval_fix` at an unapplied fixpoint (a value on
both sides; `erases_tFix`); CertiRocq's `preord_exp` at a function definition (`Efun`).
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
  (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) (σ : EvalEnv)
  (C : Lean.Expr → Lean.Expr → Prop) (L : GlobalDeclarations) (K : Nat)

/-- **The field `constFix` of `FundC8Open`**, as a proposition (the value a route passes to the
structure). -/
def ConstFixC10 : Prop :=
  ∀ {c : Name} {ci : ConstantInfo} {pre : Lean.Expr} {us : List Level} {x : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x} {x_1 : FVarId}
    {b : LBTerm} {t : Metalean.Expr ζ lps.length 0} (_ : findDecl σ.decls c = some ci)
    (_ : ci.isDefinition = true) (_ : σ.casesOn? c = none) (_ : σ.isAtom c = false)
    (_ : σ.axiomatized ci = false) (_ : σ.recPre? ci = some pre)
    (_ : ConstAt c (ci.levelParams.map Level.param) pre)
    (_ : ∃ p, TrM E B ci.levelParams .nil [] pre p)
    (_ : TrM E B lps .nil [] (.const c us) t)
    (_ : Erases E B lps σ .nil [(some x_1, .vfix t)] (Pure.instLevels ci.levelParams us pre) b)
    (_ : closedn 1 (toBvar x_1 0 b) = true) (_ : ∀ y, hasFVar y (toBvar x_1 0 b) = false),
    FundC8S E B lps Rule σ C L K .nil [(some x_1, .vfix t)]
        (Pure.instLevels ci.levelParams us pre) b →
      FundC8S E B lps Rule σ C L K Γ Δ (.const c us)
        (.fix [⟨fixDefName c, toBvar x_1 0 b, 0⟩] 0)

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- A constant with a compiled pre-definition is not unfolded by `δ`. -/
theorem unfold_none_of_recPre10 {c : Name} {ci : ConstantInfo} {pre : Lean.Expr}
    (hc : findDecl σ.decls c = some ci) (hpre : σ.recPre? ci = some pre) :
    σ.unfold? c = none := by
  unfold EvalEnv.unfold?
  rw [hc]
  split
  · rename_i v heq
    cases heq
    simp [hpre]
  · rfl

/-- A definition that is no recognized `casesOn` has no saturating arity. -/
theorem specialArity_none_of_def10 {c : Name} {ci : ConstantInfo}
    (hc : findDecl σ.decls c = some ci) (hdef : ci.isDefinition = true)
    (hcases : σ.casesOn? c = none) : specialArity σ c = none := by
  unfold specialArity
  rw [hc]
  cases ci <;> simp_all [ConstantInfo.isDefinition]

/-- **The runs of a constant with a compiled pre-definition** are instances of the head rule. -/
theorem srcEvalDC_constFix_inv10 {c : Name} {ci : ConstantInfo} {pre : Lean.Expr}
    {us : List Level} {m : Nat} {v : Lean.Expr}
    (hc : findDecl σ.decls c = some ci) (hdef : ci.isDefinition = true)
    (hcases : σ.casesOn? c = none) (ha : σ.isAtom c = false) (hpre : σ.recPre? ci = some pre)
    (h : SrcEvalDC Rule σ C m (.const c us) v) :
    ∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (.const c us) v prems ∧ (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧
      m = (prems.map cs1).sum + 1 := by
  rcases srcEvalDC_const_inv7 ha (specialArity_none_of_def10 hc hdef hcases) h with
    ⟨ci', body, m', hu, _, _⟩ | h
  · rw [unfold_none_of_recPre10 hc hpre] at hu; cases hu
  · exact h

/-- **The field `constFix` of `FundC8Open`** from the head rule's own case (`HeadSimC7`, the
field `hheadS`). Counterpart: MetaRocq's `erases_correct` at an unapplied `tFix` (a value). -/
theorem constFix_of10 (hH : HeadSimC7 E B lps Rule σ C L) :
    ∀ {c : Name} {ci : ConstantInfo} {pre : Lean.Expr} {us : List Level} {x : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 x} {Δ : MLCtx ζ lps.length x} {x_1 : FVarId}
    {b : LBTerm} {t : Metalean.Expr ζ lps.length 0} (_ : findDecl σ.decls c = some ci)
    (_ : ci.isDefinition = true) (_ : σ.casesOn? c = none) (_ : σ.isAtom c = false)
    (_ : σ.axiomatized ci = false) (_ : σ.recPre? ci = some pre)
    (_ : ConstAt c (ci.levelParams.map Level.param) pre)
    (_ : ∃ p, TrM E B ci.levelParams .nil [] pre p)
    (_ : TrM E B lps .nil [] (.const c us) t)
    (_ : Erases E B lps σ .nil [(some x_1, .vfix t)] (Pure.instLevels ci.levelParams us pre) b)
    (_ : closedn 1 (toBvar x_1 0 b) = true) (_ : ∀ y, hasFVar y (toBvar x_1 0 b) = false),
    FundC8S E B lps Rule σ C L K .nil [(some x_1, .vfix t)]
        (Pure.instLevels ci.levelParams us pre) b →
      FundC8S E B lps Rule σ C L K Γ Δ (.const c us)
        (.fix [⟨fixDefName c, toBvar x_1 0 b, 0⟩] 0) := by
  intro c ci pre us x Γ Δ x_1 b t hc hdef hcases ha hax hpre hat hp ht he hcl hfv _ _ _ _ k _ γs γ
    γb hT hR t₀ T₀ ht₀ hty v m hm hv
  have herase : Erases E B lps σ Γ Δ (.const c us) (.fix [⟨fixDefName c, toBvar x_1 0 b, 0⟩] 0) :=
    .constFix hc hdef hcases ha hax hpre hat hp ht he hcl hfv
  rw [instL_const7] at hv
  obtain ⟨prems, cs1, hr, hpr, rfl⟩ := srcEvalDC_constFix_inv10 hc hdef hcases ha hpre hv
  exact hH herase k γs γ γb hT hR t₀ T₀ ht₀ hty v prems cs1 (by rw [instL_const7]; exact hr) hpr hm

/-- `ConstFixC10` from the head rule's own case. -/
theorem constFixC10_of10 (hH : HeadSimC7 E B lps Rule σ C L) :
    ConstFixC10 E B lps Rule σ C L K :=
  constFix_of10 hH

end

end EraseProof.Partial
