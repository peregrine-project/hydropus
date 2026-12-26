import LcnfProof.Keq.SimVar

/-!
# δ and β on fixed arguments as conversions

`toLCNF` inlines matchers and β-reduces; the kernel term keeps the matcher application
`M.match_1 motive x alt₁ … altₙ` (a δ-redex) and the applications of the alternatives (β-redexes).
The conversion rules of `VConv` and `VCode` relate a kernel term to another one with the same values under
every substitution of results (`ResSubst`). This file proves their premise for

* `conv_delta`: the application of a definition (`EvalEnv.unfold?`) without free variables to
  arguments that are fixed under every substitution of results (variables, λs, atom constants,
  `FixedArg`), and its β-reduct (`betaN` of the unfolding);
* `conv_beta`: a λ-telescope applied to fixed arguments, and its β-reduct.

The substitution lemmas: `substF` commutes with lifting (`substF_lift`), with instantiation
(`substF_inst`) and with `betaN` (`substF_betaN_gen`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Keq

variable {σ : EvalEnv} {C : Expr → Expr → Prop}


/-! ## Fixed arguments -/

/-- An argument that is fixed under every substitution of results: a variable, a λ, an atom
constant. -/
def FixedArg (σ : EvalEnv) (C : Expr → Expr → Prop) (a : Expr) : Prop :=
  ∀ θ, ResSubst σ C θ → SimIota.Fixed σ C (substF θ 0 a)

theorem fixedArg_fvar (p : FVarId) : FixedArg σ C (.fvar p) := by
  intro θ hθ w h
  cases hs : sfind θ p with
  | none => rw [substF_fvar_none hs] at h ⊢; exact (srcEval_fvar_inv h).elim
  | some a =>
    rw [substF_fvar_some hs] at h ⊢
    cases hθ p a hs with
    | mk _ hfix _ => exact hfix w h

theorem fixedArg_lam (n : Name) (A b : Expr) (bi : BinderInfo) :
    FixedArg σ C (.lam n A b bi) := by
  intro θ _ w h
  exact srcEval_lam_inv h

theorem fixedArg_atom {c : Name} {us : List Level} (ha : σ.isAtom c = true) :
    FixedArg σ C (.const c us) := by
  intro θ _ w h
  rw [substF_const] at h ⊢
  exact SimIota.fixed_const ha w h

/-- Fixed arguments evaluate to themselves pointwise. -/
theorem fixed_args_eq' {as vs : List Expr} (hfix : ∀ a ∈ as, SimIota.Fixed σ C a)
    (hl : as.length = vs.length)
    (hargs : ∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEval σ C a v) : vs = as := by
  apply List.ext_getElem?
  intro i
  cases ha : as[i]? with
  | none =>
    have : as.length ≤ i := List.getElem?_eq_none_iff.mp ha
    exact List.getElem?_eq_none_iff.mpr (by omega)
  | some a =>
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp ha
    have hv : vs[i]? = some vs[i] := List.getElem?_eq_getElem (by omega)
    rw [hv, hfix a (List.mem_of_getElem? ha) _ (hargs i a _ ha hv)]

/-- A saturated constructor spine of fixed arguments is fixed (the matcher passes rebuilt
constructor values, `head :: tail`, to its alternatives). -/
theorem fixedArg_ctor {c : Name} {cv : ConstructorVal} {us : List Level} {es : List Expr}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hcs : σ.casesOn? c = none)
    (hlen : es.length = cv.numParams + cv.numFields) (hfix : ∀ a ∈ es, FixedArg σ C a) :
    FixedArg σ C (mkAppN (.const c us) es.toArray) := by
  intro θ hθ w h
  rw [substF_mkAppN, substF_const] at h ⊢
  obtain ⟨vs, hvl, hargs, rfl⟩ := srcEval_ctor_inv hc hcs (by rw [List.length_map]; exact hlen) h
  have hfx : ∀ a ∈ es.map (substF θ 0), SimIota.Fixed σ C a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hfix b hb θ hθ
  rw [fixed_args_eq' hfx hvl hargs]

/-- Fixed arguments evaluate to themselves pointwise. -/
theorem fixed_args_eq {as vs : List Expr} (hfix : ∀ a ∈ as, SimIota.Fixed σ C a)
    (hl : as.length = vs.length)
    (hargs : ∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEval σ C a v) : vs = as := by
  apply List.ext_getElem?
  intro i
  cases ha : as[i]? with
  | none =>
    have : as.length ≤ i := List.getElem?_eq_none_iff.mp ha
    exact List.getElem?_eq_none_iff.mpr (by omega)
  | some a =>
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp ha
    have hv : vs[i]? = some vs[i] := List.getElem?_eq_getElem (by omega)
    rw [hv, hfix a (List.mem_of_getElem? ha) _ (hargs i a _ ha hv)]

/-! ## The conversions -/

/-- **δ on fixed arguments.** The application of a definition without free variables to fixed
arguments, no more than its unfolding's leading λs, has the values of its β-reduced unfolding,
under every substitution of results. -/
theorem conv_delta {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr} {es : List Expr}
    (hu : σ.unfold? g = some (ci, eg)) (hl : es.length ≤ lamArity (Pure.instLevels ci.levelParams us eg))
    (hcl : ∀ q, fvOcc q (Pure.instLevels ci.levelParams us eg) = false)
    (hfix : ∀ a ∈ es, FixedArg σ C a) :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 (mkAppN (.const g us) es.toArray)) v →
      SrcEval σ C (substF θ 0 (betaN (Pure.instLevels ci.levelParams us eg) es)) v := by
  intro θ hθ v h
  rw [substF_mkAppN, substF_const] at h
  obtain ⟨vs, hvl, hargs, hv⟩ := srcEval_app_delta hu (es.map (substF θ 0))
    (by simpa using hl) v h
  have hfx : ∀ a ∈ es.map (substF θ 0), SimIota.Fixed σ C a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hfix b hb θ hθ
  rw [fixed_args_eq hfx hvl hargs] at hv
  rw [substF_betaN_gen θ _ es hl, substF_closed hcl]
  exact hv

/-- **β on fixed arguments.** A term with at least as many leading λs as fixed arguments, applied
to them, has the values of its β-reduct, under every substitution of results. -/
theorem conv_beta {M : Expr} {es : List Expr} (hl : es.length ≤ lamArity M)
    (hfix : ∀ a ∈ es, FixedArg σ C a) :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 (mkAppN M es.toArray)) v →
      SrcEval σ C (substF θ 0 (betaN M es)) v := by
  intro θ hθ v h
  rw [substF_mkAppN] at h
  have hfx : ∀ a ∈ es.map (substF θ 0), SimIota.Fixed σ C a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hfix b hb θ hθ
  have hl' : (es.map (substF θ 0)).length ≤ lamArity (substF θ 0 M) := by
    rw [List.length_map]
    exact Nat.le_trans hl (lamArity_substF θ M 0)
  rw [substF_betaN_gen θ _ es hl]
  exact srcEval_betaN _ hl' hfx v h

/-! ## β on an unused variable -/

/-- The term has no occurrence of the loose bound variable `d`. -/
def noBV : Nat → Expr → Bool
  | d, .bvar i => i != d
  | d, .app f a => noBV d f && noBV d a
  | d, .lam _ t b _ | d, .forallE _ t b _ => noBV d t && noBV (d + 1) b
  | d, .letE _ t v b _ => noBV d t && noBV d v && noBV (d + 1) b
  | d, .mdata _ e | d, .proj _ _ e => noBV d e
  | _, _ => true

/-- Instantiating a variable that does not occur does not depend on the argument. -/
theorem inst_noBV : ∀ (x : Expr) (d : Nat), noBV d x = true → ∀ z z' : Expr,
    x.instantiate1' z d = x.instantiate1' z' d
  | .bvar i, d, h, z, z' => by
    simp only [noBV, bne_iff_ne, ne_eq] at h
    simp [Expr.instantiate1', h]
  | .app f a, d, h, z, z' => by
    simp only [noBV, Bool.and_eq_true] at h
    simp only [Expr.instantiate1', inst_noBV f d h.1 z z', inst_noBV a d h.2 z z']
  | .lam n t b bi, d, h, z, z' => by
    simp only [noBV, Bool.and_eq_true] at h
    simp only [Expr.instantiate1', inst_noBV t d h.1 z z', inst_noBV b (d + 1) h.2 z z']
  | .forallE n t b bi, d, h, z, z' => by
    simp only [noBV, Bool.and_eq_true] at h
    simp only [Expr.instantiate1', inst_noBV t d h.1 z z', inst_noBV b (d + 1) h.2 z z']
  | .letE n t v b nd, d, h, z, z' => by
    simp only [noBV, Bool.and_eq_true] at h
    simp only [Expr.instantiate1', inst_noBV t d h.1.1 z z', inst_noBV v d h.1.2 z z',
      inst_noBV b (d + 1) h.2 z z']
  | .mdata m e, d, h, z, z' => by
    simp only [noBV] at h; simp only [Expr.instantiate1', inst_noBV e d h z z']
  | .proj S i e, d, h, z, z' => by
    simp only [noBV] at h; simp only [Expr.instantiate1', inst_noBV e d h z z']
  | .const .., _, _, _, _ | .sort _, _, _, _, _ | .fvar _, _, _, _, _ | .mvar _, _, _, _, _
  | .lit _, _, _, _, _ => rfl

/-- A term lifted by `k` above `s` has no variable `s + d` for `d < k`. -/
theorem noBV_lift : ∀ (a : Expr) (s k d : Nat), d < k → noBV (s + d) (a.liftLooseBVars' s k) = true
  | .bvar i, s, k, d, h => by
    simp only [Expr.liftLooseBVars', noBV, bne_iff_ne, ne_eq]
    split <;> omega
  | .app f x, s, k, d, h => by
    simp only [Expr.liftLooseBVars', noBV, noBV_lift f s k d h, noBV_lift x s k d h, Bool.and_self]
  | .lam n t b bi, s, k, d, h => by
    simp only [Expr.liftLooseBVars', noBV, noBV_lift t s k d h, Bool.true_and]
    rw [show s + d + 1 = (s + 1) + d by omega]; exact noBV_lift b (s + 1) k d h
  | .forallE n t b bi, s, k, d, h => by
    simp only [Expr.liftLooseBVars', noBV, noBV_lift t s k d h, Bool.true_and]
    rw [show s + d + 1 = (s + 1) + d by omega]; exact noBV_lift b (s + 1) k d h
  | .letE n t v b nd, s, k, d, h => by
    simp only [Expr.liftLooseBVars', noBV, noBV_lift t s k d h, noBV_lift v s k d h,
      Bool.true_and]
    rw [show s + d + 1 = (s + 1) + d by omega]; exact noBV_lift b (s + 1) k d h
  | .mdata m e, s, k, d, h => by simp only [Expr.liftLooseBVars', noBV, noBV_lift e s k d h]
  | .proj S i e, s, k, d, h => by simp only [Expr.liftLooseBVars', noBV, noBV_lift e s k d h]
  | .const .., _, _, _, _ | .sort _, _, _, _, _ | .fvar _, _, _, _, _ | .mvar _, _, _, _, _
  | .lit _, _, _, _, _ => rfl

/-- Substitution under `k` binders keeps a variable `d < k` absent. -/
theorem noBV_substF (θ : List (FVarId × Expr)) : ∀ (b : Expr) (d k : Nat), d < k →
    noBV d b = true → noBV d (substF θ k b) = true
  | .fvar q, d, k, h, _ => by
    simp only [substF]
    cases hq : sfind θ q with
    | none => rfl
    | some aq => simpa using noBV_lift aq 0 k d h
  | .bvar i, d, k, _, hb => by simpa [substF] using hb
  | .app f a, d, k, h, hb => by
    simp only [noBV, Bool.and_eq_true] at hb
    simp only [substF, noBV, noBV_substF θ f d k h hb.1, noBV_substF θ a d k h hb.2,
      Bool.and_self]
  | .lam n t b bi, d, k, h, hb => by
    simp only [noBV, Bool.and_eq_true] at hb
    simp only [substF, noBV, noBV_substF θ t d k h hb.1,
      noBV_substF θ b (d + 1) (k + 1) (by omega) hb.2, Bool.and_self]
  | .forallE n t b bi, d, k, h, hb => by
    simp only [noBV, Bool.and_eq_true] at hb
    simp only [substF, noBV, noBV_substF θ t d k h hb.1,
      noBV_substF θ b (d + 1) (k + 1) (by omega) hb.2, Bool.and_self]
  | .letE n t v b nd, d, k, h, hb => by
    simp only [noBV, Bool.and_eq_true] at hb
    simp only [substF, noBV, noBV_substF θ t d k h hb.1.1, noBV_substF θ v d k h hb.1.2,
      noBV_substF θ b (d + 1) (k + 1) (by omega) hb.2, Bool.and_self]
  | .mdata m e, d, k, h, hb => by
    simp only [noBV] at hb; simp only [substF, noBV, noBV_substF θ e d k h hb]
  | .proj S i e, d, k, h, hb => by
    simp only [noBV] at hb; simp only [substF, noBV, noBV_substF θ e d k h hb]
  | .const .., _, _, _, _ | .sort _, _, _, _, _ | .mvar _, _, _, _, _ | .lit _, _, _, _, _ => rfl

/-- **β on an unused variable.** A λ whose body does not use its variable, applied to any
argument, has the values of its body (instantiated with the argument), under every substitution
of results: the argument is evaluated, and its value is discarded. -/
theorem conv_beta_unused {n : Name} {A b a : Expr} {bi : BinderInfo} (hb : noBV 0 b = true) :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 (.app (.lam n A b bi) a)) v →
      SrcEval σ C (substF θ 0 (b.instantiate1' a)) v := by
  intro θ _ v h
  simp only [substF] at h
  obtain ⟨s', -, hv⟩ := srcEval_app_lam_inv h
  rw [substF_inst θ a b 0]
  rw [inst_noBV _ 0 (noBV_substF θ b 0 1 (by omega) hb) (substF θ 0 a) s']
  exact hv

end LcnfProof.Keq
