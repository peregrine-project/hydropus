import LcnfProof.Keq.SimData

/-!
# Substitution of source values for the variables of kernel terms

`Impl` relates code to kernel terms whose free variables are LCNF variables (`.fvar p`); at run
time a variable stands for a source value. `substF θ k e` replaces each variable of `e` bound in
`θ` by its value (lifted over the `k` binders crossed), by structural recursion.
`substF_inst_fvar`: instantiating a bound variable with `.fvar p` and then substituting is
substituting and then instantiating with the value of `p`.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Keq

/-- Lookup in a substitution. -/
def sfind (θ : List (FVarId × Expr)) (p : FVarId) : Option Expr :=
  (θ.find? (·.1 == p)).map (·.2)

/-- Substitution of values for variables, under `k` binders. -/
def substF (θ : List (FVarId × Expr)) (k : Nat) : Expr → Expr
  | .fvar p => match sfind θ p with
    | some a => a.liftLooseBVars' 0 k
    | none => .fvar p
  | .app f a => .app (substF θ k f) (substF θ k a)
  | .lam n t b bi => .lam n (substF θ k t) (substF θ (k + 1) b) bi
  | .forallE n t b bi => .forallE n (substF θ k t) (substF θ (k + 1) b) bi
  | .letE n t v b nd => .letE n (substF θ k t) (substF θ k v) (substF θ (k + 1) b) nd
  | .mdata m e => .mdata m (substF θ k e)
  | .proj S i e => .proj S i (substF θ k e)
  | .bvar i => .bvar i
  | .const c us => .const c us
  | .sort u => .sort u
  | .lit l => .lit l
  | .mvar m => .mvar m

theorem inst_lift_succ (a : Expr) (d : Nat) : ∀ (e : Expr) (s : Nat),
    (e.liftLooseBVars' s (d + 1)).instantiate1' a (s + d) = e.liftLooseBVars' s d
  | .bvar i, s => by
    simp only [Expr.liftLooseBVars', Expr.instantiate1']
    by_cases h : i < s
    · simp [h, show i < s + d by omega]
    · simp [h, show ¬ i + (d + 1) < s + d by omega, show i + (d + 1) ≠ s + d by omega]
  | .app f x, s => by
    simp only [Expr.liftLooseBVars', Expr.instantiate1', inst_lift_succ a d f s,
      inst_lift_succ a d x s]
  | .lam n t b bi, s => by
    simp only [Expr.liftLooseBVars', Expr.instantiate1', inst_lift_succ a d t s]
    rw [show s + d + 1 = (s + 1) + d by omega, inst_lift_succ a d b (s + 1)]
  | .forallE n t b bi, s => by
    simp only [Expr.liftLooseBVars', Expr.instantiate1', inst_lift_succ a d t s]
    rw [show s + d + 1 = (s + 1) + d by omega, inst_lift_succ a d b (s + 1)]
  | .letE n t v b nd, s => by
    simp only [Expr.liftLooseBVars', Expr.instantiate1', inst_lift_succ a d t s,
      inst_lift_succ a d v s]
    rw [show s + d + 1 = (s + 1) + d by omega, inst_lift_succ a d b (s + 1)]
  | .mdata m e, s => by
    simp only [Expr.liftLooseBVars', Expr.instantiate1', inst_lift_succ a d e s]
  | .proj S i e, s => by
    simp only [Expr.liftLooseBVars', Expr.instantiate1', inst_lift_succ a d e s]
  | .const .., _ | .sort _, _ | .fvar _, _ | .mvar _, _ | .lit _, _ => rfl

/-- Substitution commutes with the instantiation of a bound variable by a variable of `θ`. -/
theorem substF_inst_fvar {θ : List (FVarId × Expr)} {p : FVarId} {a : Expr}
    (hp : sfind θ p = some a) : ∀ (b : Expr) (d : Nat),
    substF θ d (b.instantiate1' (.fvar p) d) = (substF θ (d + 1) b).instantiate1' a d
  | .bvar i, d => by
    simp only [Expr.instantiate1', substF]
    by_cases h : i < d
    · simp [h, substF]
    · by_cases h' : i = d
      · subst h'; simp [Expr.liftLooseBVars', substF, hp]
      · simp [h, h', substF]
  | .fvar q, d => by
    simp only [Expr.instantiate1', substF]
    cases hq : sfind θ q with
    | none => rfl
    | some aq =>
      simp only
      have := inst_lift_succ a d aq 0
      simp only [Nat.zero_add] at this
      exact this.symm
  | .app f x, d => by
    simp only [Expr.instantiate1', substF, substF_inst_fvar hp f d, substF_inst_fvar hp x d]
  | .lam n t b bi, d => by
    simp only [Expr.instantiate1', substF, substF_inst_fvar hp t d, substF_inst_fvar hp b (d + 1)]
  | .forallE n t b bi, d => by
    simp only [Expr.instantiate1', substF, substF_inst_fvar hp t d, substF_inst_fvar hp b (d + 1)]
  | .letE n t v b nd, d => by
    simp only [Expr.instantiate1', substF, substF_inst_fvar hp t d, substF_inst_fvar hp v d,
      substF_inst_fvar hp b (d + 1)]
  | .mdata m e, d => by
    simp only [Expr.instantiate1', substF, substF_inst_fvar hp e d]
  | .proj S i e, d => by
    simp only [Expr.instantiate1', substF, substF_inst_fvar hp e d]
  | .const .., _ | .sort _, _ | .mvar _, _ | .lit _, _ => rfl

theorem liftLooseBVars'_zero : ∀ (e : Expr) (s : Nat), e.liftLooseBVars' s 0 = e
  | .bvar i, s => by simp [Expr.liftLooseBVars']
  | .app f x, s => by simp only [Expr.liftLooseBVars', liftLooseBVars'_zero f, liftLooseBVars'_zero x]
  | .lam n t b bi, s => by
    simp only [Expr.liftLooseBVars', liftLooseBVars'_zero t, liftLooseBVars'_zero b]
  | .forallE n t b bi, s => by
    simp only [Expr.liftLooseBVars', liftLooseBVars'_zero t, liftLooseBVars'_zero b]
  | .letE n t v b nd, s => by
    simp only [Expr.liftLooseBVars', liftLooseBVars'_zero t, liftLooseBVars'_zero v,
      liftLooseBVars'_zero b]
  | .mdata m e, s => by simp only [Expr.liftLooseBVars', liftLooseBVars'_zero e]
  | .proj S i e, s => by simp only [Expr.liftLooseBVars', liftLooseBVars'_zero e]
  | .const .., _ | .sort _, _ | .fvar _, _ | .mvar _, _ | .lit _, _ => rfl

theorem substF_fvar_some {θ : List (FVarId × Expr)} {p : FVarId} {a : Expr}
    (h : sfind θ p = some a) : substF θ 0 (.fvar p) = a := by
  simp [substF, h, liftLooseBVars'_zero]

theorem substF_fvar_none {θ : List (FVarId × Expr)} {p : FVarId} (h : sfind θ p = none) (k : Nat) :
    substF θ k (.fvar p) = .fvar p := by
  simp [substF, h]

theorem substF_foldl (θ : List (FVarId × Expr)) (k : Nat) (as : List Expr) :
    ∀ f : Expr, substF θ k (as.foldl .app f) = (as.map (substF θ k)).foldl .app (substF θ k f) := by
  induction as with
  | nil => intro f; rfl
  | cons a as ih => intro f; simp only [List.foldl_cons, List.map_cons, ih]; rfl

theorem substF_mkAppN (θ : List (FVarId × Expr)) (k : Nat) (f : Expr) (as : List Expr) :
    substF θ k (mkAppN f as.toArray) = mkAppN (substF θ k f) (as.map (substF θ k)).toArray := by
  rw [mkAppN_eq_foldl, mkAppN_eq_foldl, substF_foldl]

/-- The variables occurring in a term. -/
def fvOcc (p : FVarId) : Expr → Bool
  | .fvar q => q == p
  | .app f a => fvOcc p f || fvOcc p a
  | .lam _ t b _ | .forallE _ t b _ => fvOcc p t || fvOcc p b
  | .letE _ t v b _ => fvOcc p t || fvOcc p v || fvOcc p b
  | .mdata _ e | .proj _ _ e => fvOcc p e
  | _ => false

/-- Substitutions that agree on the variables of a term substitute alike. -/
theorem substF_ext {θ θ' : List (FVarId × Expr)} :
    ∀ (e : Expr) (k : Nat), (∀ q, fvOcc q e = true → sfind θ q = sfind θ' q) →
      substF θ k e = substF θ' k e
  | .fvar q, k, h => by simp only [substF, h q (by simp [fvOcc])]
  | .app f a, k, h => by
    simp only [substF, substF_ext f k (fun q hq => h q (by simp [fvOcc, hq])),
      substF_ext a k (fun q hq => h q (by simp [fvOcc, hq]))]
  | .lam n t b bi, k, h => by
    simp only [substF, substF_ext t k (fun q hq => h q (by simp [fvOcc, hq])),
      substF_ext b (k + 1) (fun q hq => h q (by simp [fvOcc, hq]))]
  | .forallE n t b bi, k, h => by
    simp only [substF, substF_ext t k (fun q hq => h q (by simp [fvOcc, hq])),
      substF_ext b (k + 1) (fun q hq => h q (by simp [fvOcc, hq]))]
  | .letE n t v b nd, k, h => by
    simp only [substF, substF_ext t k (fun q hq => h q (by simp [fvOcc, hq])),
      substF_ext v k (fun q hq => h q (by simp [fvOcc, hq])),
      substF_ext b (k + 1) (fun q hq => h q (by simp [fvOcc, hq]))]
  | .mdata m e, k, h => by
    simp only [substF, substF_ext e k (fun q hq => h q (by simp [fvOcc, hq]))]
  | .proj S i e, k, h => by
    simp only [substF, substF_ext e k (fun q hq => h q (by simp [fvOcc, hq]))]
  | .bvar _, _, _ | .const .., _, _ | .sort _, _, _ | .mvar _, _, _ | .lit _, _, _ => rfl

/-- `NatConv` terms have no variables. -/
theorem natConv_substF {P : Prog} (θ : List (FVarId × Expr)) (k : Nat) :
    ∀ {d : Den} {e : Expr}, NatConv P d e → substF θ k e = e
  | _, _, .lit _ => rfl
  | _, _, .zero => rfl
  | _, _, .succ _ h => by simp only [substF, natConv_substF θ k h]
  | _, _, .mdata h => by simp only [substF, natConv_substF θ k h]

/-! ## Binding lists -/

/-- Lookup in an association list keyed by variables (`Env.find?`, `sfind`). -/
theorem lk_cons_ne {α : Type} {l : List (FVarId × α)} {x y : FVarId} {a : α} (h : y ≠ x) :
    (((x, a) :: l).find? (·.1 == y)).map (·.2) = (l.find? (·.1 == y)).map (·.2) := by
  have : (x == y) = false := by
    cases hb : x == y
    · rfl
    · exact absurd (eq_of_beq hb).symm h
  simp only [List.find?_cons, this]

theorem lk_cons_eq {α : Type} {l : List (FVarId × α)} {x : FVarId} {a : α} :
    (((x, a) :: l).find? (·.1 == x)).map (·.2) = some a := by
  simp

theorem bind_cons {α : Type} (l : List (FVarId × α)) (p : FVarId) (ps : List FVarId) (a : α)
    (as : List α) : (((p :: ps).zip (a :: as)).reverse ++ l) = ((ps.zip as).reverse ++ ((p, a) :: l)) := by
  simp

theorem lk_bind_notin {α : Type} {q : FVarId} : ∀ (ps : List FVarId) (as : List α)
    (l : List (FVarId × α)), q ∉ ps →
    ((((ps.zip as).reverse ++ l).find? (·.1 == q)).map (·.2)) = (l.find? (·.1 == q)).map (·.2)
  | [], _, l, _ => by simp
  | _ :: _, [], l, _ => by simp
  | p :: ps, a :: as, l, hq => by
    have hqp : q ≠ p := fun h => hq (h ▸ List.mem_cons_self)
    rw [bind_cons, lk_bind_notin ps as _ (fun h => hq (List.mem_cons_of_mem _ h)), lk_cons_ne hqp]

theorem lk_bind_mem {α : Type} : ∀ (ps : List FVarId) (as : List α) (l : List (FVarId × α)),
    ps.Nodup → ∀ (i : Nat) (q : FVarId) (a : α), ps[i]? = some q → as[i]? = some a →
    ((((ps.zip as).reverse ++ l).find? (·.1 == q)).map (·.2)) = some a
  | [], _, _, _, i, q, a, hq, _ => by simp at hq
  | _ :: _, [], _, _, i, q, a, _, ha => by simp at ha
  | p :: ps, b :: as, l, hnd, 0, q, a, hq, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hq ha
    subst hq ha
    rw [bind_cons, lk_bind_notin ps as _ (List.nodup_cons.mp hnd).1, lk_cons_eq]
  | p :: ps, b :: as, l, hnd, i + 1, q, a, hq, ha => by
    rw [bind_cons]
    exact lk_bind_mem ps as _ (List.nodup_cons.mp hnd).2 i q a (by simpa using hq) (by simpa using ha)

/-! ## β on a telescope of λs -/

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

theorem betaN_nil (e : Expr) : betaN e [] = e := by
  cases e <;> rfl

theorem lamArity_inst (a : Expr) : ∀ (b : Expr) (d : Nat), lamArity b ≤ lamArity (b.instantiate1' a d)
  | .lam n t b bi, d => by
    simp only [lamArity, Expr.instantiate1']
    exact Nat.succ_le_succ (lamArity_inst a b (d + 1))
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .const .., _ | .app .., _ | .forallE .., _
  | .letE .., _ | .lit _, _ | .mdata .., _ | .proj .., _ => by simp [lamArity]

theorem betaN_snoc : ∀ (fs : List Expr) (M f : Expr), fs.length < lamArity M →
    ∃ n A b bi, betaN M fs = .lam n A b bi ∧ betaN M (fs ++ [f]) = b.instantiate1' f
  | [], M, f, h => by
    cases M with
    | lam n A b bi => exact ⟨n, A, b, bi, rfl, betaN_nil _⟩
    | _ => simp [lamArity] at h
  | g :: fs, M, f, h => by
    cases M with
    | lam n A b bi =>
      simp only [lamArity, List.length_cons] at h
      exact betaN_snoc fs (b.instantiate1' g) f
        (Nat.lt_of_lt_of_le (by omega) (lamArity_inst g b 0))
    | _ => simp [lamArity] at h

theorem getAppFn_foldl_app (as : List Expr) : ∀ M : Expr,
    (as.foldl .app M).getAppFn = M.getAppFn := by
  induction as with
  | nil => intro M; rfl
  | cons a as ih => intro M; rw [List.foldl_cons, ih]; rfl

theorem srcEval_fvar_inv {p : FVarId} {v : Expr} (h : SrcEval σ C (.fvar p) v) : False := by
  generalize hE : Expr.fvar p = E at h
  cases h with
  | atom ha => subst hE; exact ha.elim
  | _ =>
    first
    | (cases hE; done)
    | exact absurd hE (mkAppN_const_ne (fun _ _ h => by cases h))

theorem srcEval_lam_inv {n : Name} {A b : Expr} {bi : BinderInfo} {v : Expr}
    (h : SrcEval σ C (.lam n A b bi) v) : v = .lam n A b bi := by
  generalize hE : Expr.lam n A b bi = E at h
  cases h with
  | atom => exact hE.symm ▸ rfl
  | _ =>
    first
    | (cases hE; done)
    | exact absurd hE (mkAppN_const_ne (fun _ _ h => by cases h))

/-- **β on a telescope.** Applied to values (`Fixed`) no more than its leading λs, a term
evaluates as its β-reduct does. -/
theorem srcEval_betaN {M : Expr} :
    ∀ (fs : List Expr), fs.length ≤ lamArity M → (∀ f ∈ fs, SimIota.Fixed σ C f) →
      ∀ v, SrcEval σ C (mkAppN M fs.toArray) v → SrcEval σ C (betaN M fs) v := by
  intro fs
  induction fs using List.reverseRecOn with
  | nil => intro _ _ v h; rw [betaN_nil]; exact h
  | append_singleton fs f ih =>
    intro hlen hfix v h
    simp only [List.length_append, List.length_singleton] at hlen
    obtain ⟨n, A, b, bi, hb, hb'⟩ := betaN_snoc fs M f (by omega)
    rw [hb']
    have hfix' : ∀ g ∈ fs, SimIota.Fixed σ C g := fun g hg => hfix g (by simp [hg])
    have hff : SimIota.Fixed σ C f := hfix f (by simp)
    have hlam : M.getAppFn = M := by cases M <;> simp_all [lamArity, Expr.getAppFn]
    have hhead : ∀ c us, (Expr.app (mkAppN M fs.toArray) f).getAppFn ≠ .const c us := by
      intro c us hc
      rw [show (Expr.app (mkAppN M fs.toArray) f).getAppFn = (mkAppN M fs.toArray).getAppFn
        from rfl, mkAppN_eq_foldl, getAppFn_foldl_app, hlam] at hc
      cases M <;> simp_all [lamArity]
    rw [mkAppN_eq_foldl, List.foldl_append, List.foldl_cons, List.foldl_nil, ← mkAppN_eq_foldl]
      at h
    generalize hE : Expr.app (mkAppN M fs.toArray) f = E at h
    cases h with
    | beta _ hG ha hbody =>
      cases hE
      have := srcEval_lam_inv (hb ▸ ih (by omega) hfix' _ hG)
      cases this
      rw [hff _ ha] at hbody
      exact hbody
    | appCong _ hG hblk =>
      cases hE
      have := srcEval_lam_inv (hb ▸ ih (by omega) hfix' _ hG)
      subst this
      exact absurd (by simp [BlocksCong]) hblk
    | atom ha => subst hE; exact ha.elim
    | _ =>
      first
      | (cases hE; done)
      | exact absurd hE (mkAppN_const_ne hhead)

/-- Substituting the values of the variables into the β-reduct by the variables is the β-reduct
of the substituted term by the values. -/
theorem substF_betaN {θ : List (FVarId × Expr)} : ∀ (M : Expr) (ps : List FVarId) (fs : List Expr),
    ps.length = fs.length → ps.length ≤ lamArity M →
    (∀ (i : Nat) p f, ps[i]? = some p → fs[i]? = some f → sfind θ p = some f) →
    substF θ 0 (betaN M (ps.map .fvar)) = betaN (substF θ 0 M) fs
  | M, [], [], _, _, _ => by simp only [List.map_nil, betaN_nil]
  | _, [], _ :: _, h, _, _ => by cases h
  | _, _ :: _, [], h, _, _ => by cases h
  | M, p :: ps, f :: fs, hl, ha, hθ => by
    cases M with
    | lam n A b bi =>
      simp only [List.length_cons, lamArity] at ha hl
      simp only [List.map_cons, betaN, substF]
      rw [substF_betaN _ ps fs (by omega)
        (Nat.le_trans (by omega) (lamArity_inst (.fvar p) b 0))
        (fun i q g hq hg => hθ (i + 1) q g (by simpa using hq) (by simpa using hg)),
        substF_inst_fvar (hθ 0 p f rfl rfl) b 0]
    | _ => simp [lamArity] at ha

/-- **Application of a constant with δ.** Applied to no more arguments than its unfolding has
leading λs, a constant evaluates its arguments, and the β-reduct of the unfolding by their values
gives the result. -/
theorem srcEval_app_delta {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr}
    (hu : σ.unfold? g = some (ci, eg)) :
    ∀ (as : List Expr), as.length ≤ lamArity (Pure.instLevels ci.levelParams us eg) →
      ∀ v, SrcEval σ C (mkAppN (.const g us) as.toArray) v →
      ∃ vs : List Expr, as.length = vs.length ∧
        (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEval σ C a v) ∧
        SrcEval σ C (betaN (Pure.instLevels ci.levelParams us eg) vs) v := by
  obtain ⟨dv, hf, rfl, rfl, hcs, hrp⟩ := unfold?_spec hu
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro _ v h
    exact ⟨[], rfl, fun _ _ _ h => by simp at h, by rw [betaN_nil]; exact srcEval_delta_inv hu h⟩
  | append_singleton as a ih =>
    intro hlen v h
    simp only [List.length_append, List.length_singleton] at hlen
    have hE0 : mkAppN (.const g us) (as ++ [a]).toArray = .app (mkAppN (.const g us) as.toArray) a := by
      rw [mkAppN_eq_foldl, mkAppN_eq_foldl, List.foldl_append]; rfl
    rw [hE0] at h
    generalize hE : Expr.app (mkAppN (.const g us) as.toArray) a = E at h
    have hE' : mkAppN (.const g us) (as ++ [a]).toArray = E := hE0.trans hE
    cases h with
    | beta _ hG ha hb =>
      cases hE
      obtain ⟨vs, hl, hargs, hvs⟩ := ih (by omega) _ hG
      obtain ⟨n, A, b, bi, hb1, hb2⟩ := betaN_snoc vs (Pure.instLevels (ConstantInfo.defnInfo dv).levelParams us dv.value) _ (by omega)
      rw [hb1] at hvs
      cases srcEval_lam_inv hvs
      refine ⟨vs ++ [_], by simp [hl], ?_, by rw [hb2]; exact hb⟩
      intro i x y hx hy
      by_cases hi : i < as.length
      · rw [List.getElem?_append_left hi] at hx
        rw [List.getElem?_append_left (by omega)] at hy
        exact hargs i x y hx hy
      · have hi' : i = as.length := by
          have := (List.getElem?_eq_some_iff.mp hx).1; simp at this; omega
        subst hi'
        rw [List.getElem?_append_right (by omega)] at hx
        rw [List.getElem?_append_right (by omega), hl] at hy
        simp at hx hy; subst hx hy; exact ha
    | appCong _ hG hblk =>
      cases hE
      obtain ⟨vs, hl, _, hvs⟩ := ih (by omega) _ hG
      obtain ⟨n, A, b, bi, hb1, -⟩ := betaN_snoc vs (Pure.instLevels (ConstantInfo.defnInfo dv).levelParams us dv.value) a (by omega)
      rw [hb1] at hvs
      cases srcEval_lam_inv hvs
      exact absurd (by simp [BlocksCong]) hblk
    | atom ha => subst hE; exact ha.elim
    | deltaRec hf' _ _ _ _ hpre =>
      obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
      rw [hf] at hf'; cases hf'; rw [hrp] at hpre; cases hpre
    | eta he =>
      obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
      simp [EvalEnv.etaSpine?, hf, specialArity, hcs] at he
    | ctor hf' =>
      obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
      rw [hf] at hf'; cases hf'
    | casesIota hcs' =>
      obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
      rw [hcs] at hcs'; cases hcs'
    | casesLitZero hcs' =>
      obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
      rw [hcs] at hcs'; cases hcs'
    | casesLitSucc hcs' =>
      obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
      rw [hcs] at hcs'; cases hcs'
    | casesProof hcs' =>
      obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
      rw [hcs] at hcs'; cases hcs'
    | quotMk hf' =>
      obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
      rw [hf] at hf'; cases hf'
    | quotLift hf' =>
      obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
      rw [hf] at hf'; cases hf'
    | recIota hf' =>
      obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
      rw [hf] at hf'; cases hf'
    | recIotaMut hf' =>
      obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
      rw [hf] at hf'; cases hf'
    | recIotaNested hf' =>
      obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
      rw [hf] at hf'; cases hf'
    | _ => cases hE

/-- **Every argument of a spine of a constant with δ is evaluated**, whatever the number of
arguments (over-applied projection functions, `HAdd.hAdd α β γ inst a b`). Only
`beta` and `appCong` conclude on such an application, and both evaluate the function and the
argument. -/
theorem srcEval_app_unfold_args {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr}
    (hu : σ.unfold? g = some (ci, eg)) :
    ∀ (as : List Expr) (v : Expr), SrcEval σ C (mkAppN (.const g us) as.toArray) v →
      ∀ a ∈ as, ∃ v', SrcEval σ C a v' := by
  obtain ⟨dv, hf, rfl, rfl, hcs, hrp⟩ := unfold?_spec hu
  intro as
  induction as using List.reverseRecOn with
  | nil => intro _ _ a ha; cases ha
  | append_singleton as a ih =>
    intro v h x hx
    have hE0 : mkAppN (.const g us) (as ++ [a]).toArray = .app (mkAppN (.const g us) as.toArray) a := by
      rw [mkAppN_eq_foldl, mkAppN_eq_foldl, List.foldl_append]; rfl
    rw [hE0] at h
    generalize hE : Expr.app (mkAppN (.const g us) as.toArray) a = E at h
    have hE' : mkAppN (.const g us) (as ++ [a]).toArray = E := hE0.trans hE
    have key : (∃ f', SrcEval σ C (mkAppN (.const g us) as.toArray) f') ∧ ∃ a', SrcEval σ C a a' := by
      cases h with
      | beta _ hG ha _ => cases hE; exact ⟨⟨_, hG⟩, ⟨_, ha⟩⟩
      | appCong _ hG _ ha => cases hE; exact ⟨⟨_, hG⟩, ⟨_, ha⟩⟩
      | atom ha => subst hE; exact ha.elim
      | deltaRec hf' _ _ _ _ hpre =>
        obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
        rw [hf] at hf'; cases hf'; rw [hrp] at hpre; cases hpre
      | eta he =>
        obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
        simp [EvalEnv.etaSpine?, hf, specialArity, hcs] at he
      | ctor hf' =>
        obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
        rw [hf] at hf'; cases hf'
      | casesIota hcs' =>
        obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
        rw [hcs] at hcs'; cases hcs'
      | casesLitZero hcs' =>
        obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
        rw [hcs] at hcs'; cases hcs'
      | casesLitSucc hcs' =>
        obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
        rw [hcs] at hcs'; cases hcs'
      | casesProof hcs' =>
        obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE'
        rw [hcs] at hcs'; cases hcs'
      | quotMk hf' =>
        obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
        rw [hf] at hf'; cases hf'
      | quotLift hf' =>
        obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
        rw [hf] at hf'; cases hf'
      | recIota hf' =>
        obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
        rw [hf] at hf'; cases hf'
      | recIotaMut hf' =>
        obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
        rw [hf] at hf'; cases hf'
      | recIotaNested hf' =>
        obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE'
        rw [hf] at hf'; cases hf'
      | _ => cases hE
    obtain ⟨⟨f', hG⟩, ha⟩ := key
    rcases List.mem_append.mp hx with hx | hx
    · exact ih f' hG x hx
    · simp at hx; subst hx; exact ha

end LcnfProof.Keq
