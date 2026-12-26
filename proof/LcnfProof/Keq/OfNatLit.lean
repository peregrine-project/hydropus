import LcnfProof.Keq.NoVal
import LcnfProof.Keq.SimConv
import LcnfProof.Keq.SimVar

/-!
# `Nat` literals

A numeral `n : Nat` in a Lean program is the kernel term `@OfNat.ofNat.{0} Nat n (instOfNatNat n)`
(`ofNatTerm n`), which LCNF compiles to the literal `n`. Under `SrcEval` the term evaluates to the
raw literal `n` alone (`srcEval_ofNat`): δ of `OfNat.ofNat` (`fun α x self => self.1`) and β on
its arguments, the instance by δ and β to the constructor value `OfNat.mk Nat n n`, the
projection its field. The facts about the environment are decided (`ofNatEnvB`): the unfoldings
of `OfNat.ofNat` and `instOfNatNat` have these shapes, `OfNat.mk` is the constructor of the
structure `OfNat` (two parameters, one field), and `Nat` is a constant without rules.
-/

open Lean Erasure EraseProof EraseProof.Nest

namespace LcnfProof.Keq

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- `@OfNat.ofNat.{0} Nat n (instOfNatNat n)`. -/
def ofNatTerm (n : Nat) : Expr :=
  mkAppN (.const ``OfNat.ofNat [.zero])
    #[.const ``Nat [], .lit (.natVal n), .app (.const ``instOfNatNat []) (.lit (.natVal n))]

/-- The unfolding of `OfNat.ofNat`: three λs over the projection of the last. -/
def ofNatBodyB : Expr → Bool
  | .lam _ _ (.lam _ _ (.lam _ _ p _) _) _ => exprEqB p (.proj ``OfNat 0 (.bvar 0))
  | _ => false

/-- The unfolding of `instOfNatNat`: `fun n => OfNat.mk.{0} Nat n n`. -/
def instBodyB : Expr → Bool
  | .lam _ _ p _ =>
    exprEqB p (mkAppN (.const ``OfNat.mk [.zero]) #[.const ``Nat [], .bvar 0, .bvar 0])
  | _ => false

/-- The facts about the environment. -/
def ofNatEnvB (σ : EvalEnv) : Bool :=
  (match σ.unfold? ``OfNat.ofNat with
    | some (ci, b) => ofNatBodyB (Pure.instLevels ci.levelParams [.zero] b)
    | none => false) &&
  (match σ.unfold? ``instOfNatNat with
    | some (ci, b) => instBodyB (Pure.instLevels ci.levelParams [] b)
    | none => false) &&
  (match findDecl σ.decls ``OfNat.mk with
    | some (.ctorInfo cv) => cv.induct == ``OfNat && cv.cidx == 0 && cv.numParams == 2 &&
        cv.numFields == 1
    | _ => false) &&
  (σ.casesOn? ``OfNat.mk).isNone && !σ.propInd ``OfNat &&
  (σ.unfold? ``Nat).isNone &&
  (findDecl σ.decls ``Nat).all (fun ci => !ci.isDefinition && !ci.isCtor) &&
  (σ.etaSpine? ``Nat [] []).isNone && (σ.casesOn? ``Nat).isNone

theorem ofNatBody_spec {b : Expr} (h : ofNatBodyB b = true) :
    ∃ n0 A0 bi0 n1 A1 bi1 n2 A2 bi2,
      b = .lam n0 A0 (.lam n1 A1 (.lam n2 A2 (.proj ``OfNat 0 (.bvar 0)) bi2) bi1) bi0 := by
  unfold ofNatBodyB at h
  split at h
  · rename_i n0 A0 n1 A1 n2 A2 p bi2 bi1 bi0
    rw [exprEqB_eq h]
    exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · cases h

theorem instBody_spec {b : Expr} (h : instBodyB b = true) :
    ∃ n A bi, b = .lam n A (mkAppN (.const ``OfNat.mk [.zero])
      #[.const ``Nat [], .bvar 0, .bvar 0]) bi := by
  unfold instBodyB at h
  split at h
  · rename_i n A p bi
    rw [exprEqB_eq h]
    exact ⟨_, _, _, rfl⟩
  · cases h

/-- The facts of `ofNatEnvB`. -/
structure OfNatEnv (σ : EvalEnv) : Prop where
  ofNat : ∃ ci b, σ.unfold? ``OfNat.ofNat = some (ci, b) ∧
    ofNatBodyB (Pure.instLevels ci.levelParams [.zero] b) = true
  inst : ∃ ci b, σ.unfold? ``instOfNatNat = some (ci, b) ∧
    instBodyB (Pure.instLevels ci.levelParams [] b) = true
  mkC : ∃ cv, findDecl σ.decls ``OfNat.mk = some (.ctorInfo cv) ∧ cv.induct = ``OfNat ∧
    cv.cidx = 0 ∧ cv.numParams = 2 ∧ cv.numFields = 1
  mkCases : σ.casesOn? ``OfNat.mk = none
  prop : σ.propInd ``OfNat = false
  natU : σ.unfold? ``Nat = none
  natD : (findDecl σ.decls ``Nat).all (fun ci => !ci.isDefinition && !ci.isCtor) = true
  natE : σ.etaSpine? ``Nat [] [] = none
  natC : σ.casesOn? ``Nat = none

theorem ofNatEnv_of_B (h : ofNatEnvB σ = true) : OfNatEnv σ := by
  unfold ofNatEnvB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨?_, ?_, ?_, h4, h5, h6, h7, h8, h9⟩
  · split at h1
    · rename_i ci b hu; exact ⟨ci, b, hu, h1⟩
    · cases h1
  · split at h2
    · rename_i ci b hu; exact ⟨ci, b, hu, h2⟩
    · cases h2
  · split at h3
    · rename_i cv hc
      simp only [Bool.and_eq_true, beq_iff_eq] at h3
      exact ⟨cv, hc, h3.1.1.1, h3.1.1.2, h3.1.2, h3.2⟩
    · cases h3

theorem lam_not_blocks {n : Name} {A b : Expr} {bi : BinderInfo} :
    ¬ ¬ BlocksCong σ (.lam n A b bi) := fun h => h trivial

/-- **A numeral evaluates to its literal.** -/
theorem srcEval_ofNat (hσ : OfNatEnv σ) {k : Nat} {v : Expr}
    (h : SrcEval σ C (ofNatTerm k) v) : v = .lit (.natVal k) := by
  obtain ⟨ci, b, hu, hb⟩ := hσ.ofNat
  obtain ⟨n0, A0, bi0, n1, A1, bi1, n2, A2, bi2, hbe⟩ := ofNatBody_spec hb
  obtain ⟨ci', b', hu', hb'⟩ := hσ.inst
  obtain ⟨n, A, bi, hbe'⟩ := instBody_spec hb'
  obtain ⟨cv, hcv, hind, -, hnp, hnf⟩ := hσ.mkC
  have ha := specialArity_of_unfold hu
  have ha' := specialArity_of_unfold hu'
  have hNat : ∀ w, SrcEval σ C (.const ``Nat []) w → w = .const ``Nat [] := fun w hw =>
    srcEval_const_inv hw hσ.natU hσ.natD hσ.natE hσ.natC
  -- `OfNat.ofNat.{0}` evaluates to its unfolding
  have h0 : ∀ x, SrcEval σ C (.const ``OfNat.ofNat [.zero]) x →
      x = .lam n0 A0 (.lam n1 A1 (.lam n2 A2 (.proj ``OfNat 0 (.bvar 0)) bi2) bi1) bi0 := by
    intro x hx
    have := EraseProof.Nest.srcEval_delta_inv hu ha hx
    rw [hbe] at this
    exact EraseProof.Nest.srcEval_lam_inv rfl this
  -- applied to `Nat`
  have h1 : ∀ x, SrcEval σ C (.app (.const ``OfNat.ofNat [.zero]) (.const ``Nat [])) x →
      x = (Expr.lam n1 A1 (.lam n2 A2 (.proj ``OfNat 0 (.bvar 0)) bi2) bi1).instantiate1'
        (.const ``Nat []) := by
    intro x hx
    rcases srcEval_app_def_inv rfl hu ha hx with
      ⟨n', A', b', bi', a', hf, ha1, hb1⟩ | ⟨f', a', -, hf, hnb, -⟩
    · have hf' := h0 _ hf
      cases hf'
      rw [hNat _ ha1] at hb1
      exact EraseProof.Nest.srcEval_lam_inv rfl hb1
    · rw [h0 _ hf] at hnb; exact (hnb trivial).elim
  -- applied to the literal
  have h2 : ∀ x, SrcEval σ C (.app (.app (.const ``OfNat.ofNat [.zero]) (.const ``Nat []))
      (.lit (.natVal k))) x →
      x = .lam n2 ((A2.instantiate1' (.const ``Nat []) 1).instantiate1' (.lit (.natVal k)) 0)
        (.proj ``OfNat 0 (.bvar 0)) bi2 := by
    intro x hx
    rcases srcEval_app_def_inv rfl hu ha hx with
      ⟨n', A', b', bi', a', hf, ha1, hb1⟩ | ⟨f', a', -, hf, hnb, -⟩
    · have hf' := h1 _ hf
      simp only [Expr.instantiate1'] at hf'
      cases hf'
      rw [srcEval_lit_inv ha1] at hb1
      have := EraseProof.Nest.srcEval_lam_inv rfl hb1
      rw [this]
      simp [Expr.instantiate1', Expr.liftLooseBVars']
    · rw [h1 _ hf] at hnb; simp only [Expr.instantiate1'] at hnb; exact (hnb trivial).elim
  -- the instance
  have hI : ∀ x, SrcEval σ C (.app (.const ``instOfNatNat []) (.lit (.natVal k))) x →
      x = mkAppN (.const ``OfNat.mk [.zero]) #[.const ``Nat [], .lit (.natVal k), .lit (.natVal k)] := by
    intro x hx
    rcases srcEval_app_def_inv rfl hu' ha' hx with
      ⟨n', A', b2, bi', a', hf, ha1, hb1⟩ | ⟨f', a', -, hf, hnb, -⟩
    · have hf0 := EraseProof.Nest.srcEval_delta_inv hu' ha' hf
      rw [hbe'] at hf0
      have hf' := EraseProof.Nest.srcEval_lam_inv rfl hf0
      cases hf'
      rw [srcEval_lit_inv ha1] at hb1
      have hm : (mkAppN (.const ``OfNat.mk [.zero]) #[.const ``Nat [], .bvar 0, .bvar 0]).instantiate1'
          (.lit (.natVal k)) = mkAppN (.const ``OfNat.mk [.zero])
            [.const ``Nat [], .lit (.natVal k), .lit (.natVal k)].toArray := rfl
      rw [hm] at hb1
      obtain ⟨vs, rfl, hl, hvs⟩ := EraseProof.Nest.srcEval_ctor_inv hb1 hcv
        (by simp [hnp, hnf]) (by simp) hσ.mkCases
      match vs, hl with
      | [w0, w1, w2], _ =>
        have e0 := hNat _ (hvs 0 _ _ rfl rfl)
        have e1 := srcEval_lit_inv (hvs 1 _ _ rfl rfl)
        have e2 := srcEval_lit_inv (hvs 2 _ _ rfl rfl)
        subst e0 e1 e2
        rfl
    · have hf0 := EraseProof.Nest.srcEval_delta_inv hu' ha' hf
      rw [hbe'] at hf0
      rw [EraseProof.Nest.srcEval_lam_inv rfl hf0] at hnb
      exact (hnb trivial).elim
  -- the whole term
  unfold ofNatTerm at h
  rcases srcEval_app_def_inv rfl hu ha h with
    ⟨n', A', b', bi', a', hf, ha1, hb1⟩ | ⟨f', a', -, hf, hnb, -⟩
  · have hf' := h2 _ hf
    cases hf'
    rw [hI _ ha1] at hb1
    simp only [Expr.instantiate1', Nat.lt_irrefl, ite_false, ite_true] at hb1
    rw [liftLooseBVars'_zero] at hb1
    obtain ⟨m, fs, hm, hcvm, hfi⟩ := srcEval_proj_inv hσ.prop hb1
    have hm' := EraseProof.Nest.srcEval_ctor_inv hm hcv (by simp [hnp, hnf]) (by simp) hσ.mkCases
    obtain ⟨vs, rfl, hl, hvs⟩ := hm'
    obtain ⟨C', us', cv', ps, hC', hind', -, hpl, hfl, hmeq⟩ := hcvm
    have := mkAppN_const_inj' hmeq
    obtain ⟨rfl, -, hvsps⟩ := this
    rw [hC'] at hcv; cases hcv
    rcases vs with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, vs⟩⟩⟩⟩ <;> simp at hl
    have e2 := srcEval_lit_inv (hvs 2 _ _ rfl rfl)
    subst e2
    rw [hnp] at hpl
    rw [hnf] at hfl
    rcases ps with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, ps⟩⟩⟩ <;> simp at hpl
    rcases fs with _ | ⟨f0, _ | ⟨f1, fs⟩⟩ <;> simp at hfl
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hvsps
    obtain ⟨-, -, rfl, -⟩ := hvsps
    simp at hfi
    exact hfi.symm
  · rw [h2 _ hf] at hnb; exact (hnb trivial).elim

/-- **A numeral denotes its literal** (as a conversion of `VConv`). -/
theorem ofNat_conv (hσ : OfNatEnv σ) (k : Nat) :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 (ofNatTerm k)) v →
      SrcEval σ C (substF θ 0 (.lit (.natVal k))) v := by
  intro θ _ v hv
  have hc : substF θ 0 (ofNatTerm k) = ofNatTerm k := rfl
  rw [hc] at hv
  rw [srcEval_ofNat hσ hv]
  exact .lit

end LcnfProof.Keq
