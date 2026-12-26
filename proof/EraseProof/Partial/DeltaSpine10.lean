import EraseProof.Partial.ConstFix10

/-!
# The erasure of a spine with a δ-recursive head

The `deltaRec` simulation runs the spine `c.{us} as` of a constant
with a compiled pre-definition at exactly the pre-definition's arity. Its λ□ side is the erasure of
the spine, which these lemmas take apart:

* `erases_spine_inv10`: at a head without a saturating arity (`specialArity σ c = none`) the
  erasure of `c.{us} as` is `□` from an erasable prefix of the spine applied to erasures of the
  remaining arguments, or the erasure of the head applied to erasures of the arguments (in any
  context);
* `erases_constRecPre_inv10`: the erasure of a constant with a compiled pre-definition is `□`
  (erasable), the λ□ constant, the fix variable of an enclosing `vfix` entry, or the λ□ fixpoint
  of an erasure of its pre-definition (the rules `box`, `const`, `fixVar`, `constFix`).

Counterpart: MetaRocq's `erases_mkApps_inv` (`MR E/ErasureProperties.v:105`) and the inversion of
`erases` at `tConst`/`tFix`.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}

/-- A spine whose head has no saturating arity is not short. -/
theorem not_shortSpine_of_none10 {c : Name} {us : List Level} {as : List Lean.Expr}
    {a : Lean.Expr} (hsa : specialArity σ c = none) :
    ¬ ShortSpine σ (.app (mkAppN (.const c us) as.toArray) a) := by
  rintro ⟨c', us', ar, hc, har, -⟩
  have hfn : (Lean.Expr.app (mkAppN (.const c us) as.toArray) a).getAppFn = .const c us := by
    simp only [Lean.Expr.getAppFn]
    exact SrcDefeq.getAppFn_mkAppN_const c us as
  rw [hfn] at hc
  cases hc
  rw [hsa] at har
  cases har

/-- A head without a saturating arity is no constructor. -/
theorem not_ctor_of_none10 {c : Name} (hsa : specialArity σ c = none) (cv : ConstructorVal) :
    findDecl σ.decls c ≠ some (.ctorInfo cv) := by
  intro h
  unfold specialArity at hsa
  rw [h] at hsa
  cases hsa

/-- **The erasure of a spine whose head has no saturating arity**: `□` from an erasable prefix
applied to the erasures of the remaining arguments, or the head's erasure applied to the
arguments' erasures. Counterpart: `erases_mkApps_inv`. -/
theorem erases_spine_inv10 {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {c : Name} {us : List Level} (hsa : specialArity σ c = none) :
    ∀ (as : List Lean.Expr) {tb : LBTerm},
      Erases E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) tb →
      (∃ bs cs tbs, as = bs ++ cs ∧ ErasableS E B lps Γ Δ (mkAppN (.const c us) bs.toArray) ∧
        tb = mkApps .box tbs ∧ List.Forall₂ (Erases E B lps σ Γ Δ) cs tbs) ∨
      ∃ hb tbs, tb = mkApps hb tbs ∧ Erases E B lps σ Γ Δ (.const c us) hb ∧
        List.Forall₂ (Erases E B lps σ Γ Δ) as tbs := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro tb h; exact .inr ⟨tb, [], rfl, h, .nil⟩
  | append_singleton as a ih =>
    intro tb h
    rw [SrcDefeq.mkAppN_snoc] at h
    rcases SimCases.app_inv (not_shortSpine_of_none10 hsa)
        (fun c' us' cv hc => by
          rw [SrcDefeq.getAppFn_mkAppN_const] at hc
          cases hc
          exact not_ctor_of_none10 hsa cv) h with
      ⟨rfl, hb⟩ | ⟨tf, ta, rfl, hf, ha⟩
    · refine .inl ⟨as ++ [a], [], [], by simp, ?_, rfl, .nil⟩
      rw [SrcDefeq.mkAppN_snoc]
      exact hb
    · rcases ih hf with ⟨bs, cs, tbs, rfl, hb, rfl, hall⟩ | ⟨hb, tbs, rfl, hhd, hall⟩
      · exact .inl ⟨bs, cs ++ [a], tbs ++ [ta], by simp, hb, (SimCases.mkApps_snoc _ _ _).symm,
          List.rel_append hall (.cons ha .nil)⟩
      · refine .inr ⟨hb, tbs ++ [ta], (SimCases.mkApps_snoc _ _ _).symm, hhd, ?_⟩
        exact List.rel_append hall (.cons ha .nil)

/-- **The erasure of a constant with a compiled pre-definition**: `□`, the λ□ constant, a fix
variable of the context, or the λ□ fixpoint of an erasure of the pre-definition. -/
theorem erases_constRecPre_inv10 {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {c : Name} {us : List Level} {ci : ConstantInfo}
    {pre : Lean.Expr} (hc : findDecl σ.decls c = some ci) (hdef : ci.isDefinition = true)
    (hcases : σ.casesOn? c = none) (hpre : σ.recPre? ci = some pre) {hb : LBTerm}
    (h : Erases E B lps σ Γ Δ (.const c us) hb) :
    (hb = .box ∧ ErasableS E B lps Γ Δ (.const c us)) ∨ hb = .const (toKername c) ∨
      (∃ x t, hb = .fvar x ∧ Δ.findFix x = some t) ∨
      ∃ (x : FVarId) (b : LBTerm) (t : Metalean.Expr ζ lps.length 0),
        hb = .fix [⟨fixDefName c, toBvar x 0 b, 0⟩] 0 ∧
        ConstAt c (ci.levelParams.map .param) pre ∧
        (∃ p : Metalean.Expr ζ ci.levelParams.length 0, TrM E B ci.levelParams .nil [] pre p) ∧
        TrM E B lps .nil [] (.const c us) t ∧
        Erases E B lps σ .nil [(some x, .vfix t)] (Pure.instLevels ci.levelParams us pre) b ∧
        closedn 1 (toBvar x 0 b) = true ∧ ∀ y, hasFVar y (toBvar x 0 b) = false := by
  have hsa := specialArity_none_of_def10 hc hdef hcases
  have hhd : ∀ {c' : Name} {us' : List Level} {args : List Lean.Expr},
      Lean.Expr.const c us = mkAppN (.const c' us') args.toArray → c' = c := by
    intro c' us' args he
    have h1 := congrArg Lean.Expr.getAppFn he
    rw [SrcDefeq.getAppFn_mkAppN_const] at h1
    cases h1
    rfl
  generalize hx : Lean.Expr.const c us = x at h
  cases h with
  | box hbx => subst hx; exact .inl ⟨rfl, hbx⟩
  | const => cases hx; exact .inr (.inl rfl)
  | fixVar _ _ hF => cases hx; exact .inr (.inr (.inl ⟨_, _, rfl, hF⟩))
  | constFix hci _ _ _ _ hpre' hca hp ht heb hcl hfv =>
    cases hx
    rw [hc] at hci
    cases hci
    rw [hpre] at hpre'
    cases hpre'
    exact .inr (.inr (.inr ⟨_, _, _, rfl, hca, hp, ht, heb, hcl, hfv⟩))
  | ctor hc' =>
    cases hhd hx
    exact absurd hc' (not_ctor_of_none10 hsa _)
  | cases hco | casesReduced hco =>
    cases hhd hx
    rw [hcases] at hco
    cases hco
  | recLet hq | recFix hq =>
    cases hhd hx
    rw [hc] at hq
    cases hq
    simp [ConstantInfo.isDefinition] at hdef
  | quotMk hq hk | quotLift hq hk =>
    cases hhd hx
    rw [hc] at hq
    cases hq
    simp [ConstantInfo.isDefinition] at hdef
  | eta heta =>
    cases hhd hx
    revert heta
    unfold EvalEnv.etaSpine?
    rw [hsa]
    split <;> simp_all
  | _ => cases hx

end

end EraseProof.Partial
