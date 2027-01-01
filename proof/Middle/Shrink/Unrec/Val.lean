import Middle.Shrink.Unrec.Rel
import Middle.LBoxNat.PSPasses

/-!
# A recursor without its induction hypotheses is a `case`: values

`uf_eval`: if a closed term `t` evaluates to `v` and `UF t t'`, then `t'` evaluates to a value related to `v`.

The new cases are applications. For `unfix` the target already has the λ, so it takes one β step where the source unfolds first. For `sat` the
function of the source is a fixpoint that waits for its principal argument, and that of the target is a λ (`lams_apply`); the last β step makes
the two bodies equal up to `UF` (`sat_step`). For `natrec`
the source `rec m z (λ p ih. b) n` unfolds the fixpoint and runs its body, with `rec m z (λ p ih. b) p` as the second argument of the minor
premise. The value of this argument is not used, since `b` does not mention `ih`; the target has `□` in its place. The two bodies are related by
`dead`. The body of the source is the evaluation of an application `(λ n. body) n`, so the induction hypothesis is needed for the premise
of its β step: this is the second part of the motive `Sim`.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS encLit?)
open AsmNat (isRAxApp)
open NaturalModel.EraseSim2 (cl_mkApps cl_cunfoldFix cl_getB cl_replicate_box)

namespace Middle.Unrec

open Middle (noOcc noOcc_csubst csubst_noOcc BodiesClosed)
open Middle.LBoxNat (HSameS RealizerWF encLit_none_of evalS_closed evalS_fixed evalS_lambda isLimbs evalS_idem
  RGood)

variable {R : Realizer} {lenv lenv' L : GlobalDeclarations}

/-! ## Inversions of the evaluation of an application -/

theorem det {t v w : LBTerm} (h : LBEvalS R defaultFlags L t v) (h' : LBEvalS R defaultFlags L t w) : v = w :=
  AsmNat.LBEvalD.deterministic h.toD h'.toD

/-- The function of an application with a value has a value. -/
theorem fun_val {f a v : LBTerm} (h : LBEvalS R defaultFlags L (.app f a) v) :
    ∃ w, LBEvalS R defaultFlags L f w := by
  cases h with
  | box h => exact ⟨_, h⟩
  | beta h => exact ⟨_, h⟩
  | fix _ h => exact ⟨_, h⟩
  | fixValue _ h => exact ⟨_, h⟩
  | fix' h => cases h
  | construct _ _ h => exact ⟨_, h⟩
  | appCong h => exact ⟨_, h⟩
  | axPartial h => exact ⟨_, h⟩
  | axFull h => exact ⟨_, h⟩
  | atom h => simp [lbAtom] at h

/-- An application of a fixpoint to fewer arguments than its principal argument index is a value. -/
theorem fix_app_inv {ds : List (@FixDef LBTerm)} {i k : Nat} {fn f a v : LBTerm} {as : List LBTerm}
    (hc : cunfoldFix ds i = some (k, fn)) (hl : as.length < k)
    (hf : LBEvalS R defaultFlags L f (mkApps (.fix ds i) as)) (h : LBEvalS R defaultFlags L (.app f a) v) :
    ∃ av, v = .app (mkApps (.fix ds i) as) av ∧ LBEvalS R defaultFlags L a av := by
  cases h with
  | box h₁ =>
    have := congrArg EraseProof.headOf (det hf h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | beta h₁ =>
    have := congrArg EraseProof.headOf (det hf h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | fix _ h₁ _ h₄ =>
    obtain ⟨e1, e2, e3⟩ := EraseProof.Test.LBEval.mkApps_fix_inj (det hf h₁)
    subst e1; subst e2; subst e3
    rw [hc] at h₄
    simp only [Option.some.injEq, Prod.mk.injEq] at h₄
    omega
  | fixValue _ h₁ h₂ => exact ⟨_, by rw [det hf h₁], h₂⟩
  | fix' h => cases h
  | construct _ _ h₁ =>
    have := congrArg EraseProof.headOf (det hf h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | appCong h₁ h₂ =>
    rw [← det hf h₁] at h₂
    simp [isFixApp, isFixT, headOf_mkApps, EraseProof.headOf, defaultFlags] at h₂
  | axPartial h₁ =>
    have := congrArg EraseProof.headOf (det hf h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | axFull h₁ =>
    have := congrArg EraseProof.headOf (det hf h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | atom h => simp [lbAtom] at h

/-- The unfolding of the fixpoint of `Nat.rec`. -/
theorem NRec.cunfold (r : NRec) : cunfoldFix [⟨r.nm, r.fn NRec.self, 3⟩] 0 = some (3, r.fn (csubst r.fix 5 NRec.self)) :=
  rfl

/-- The value of the fixpoint of `Nat.rec` applied to three arguments. -/
theorem natrec_value {r : NRec} {m z s v : LBTerm}
    (h : LBEvalS R defaultFlags L (.app (.app (.app r.fix m) z) s) v) :
    ∃ mv zv sv, v = mkApps r.fix [mv, zv, sv] ∧ LBEvalS R defaultFlags L m mv ∧ LBEvalS R defaultFlags L z zv ∧
      LBEvalS R defaultFlags L s sv := by
  obtain ⟨w2, h2⟩ := fun_val h
  obtain ⟨w1, h1⟩ := fun_val h2
  have h0 : LBEvalS R defaultFlags L r.fix (mkApps r.fix []) := .atom rfl
  obtain ⟨mv, rfl, hm⟩ := fix_app_inv (as := []) r.cunfold (by simp) h0 h1
  obtain ⟨zv, rfl, hz⟩ := fix_app_inv (as := [mv]) r.cunfold (by simp) h1 h2
  obtain ⟨sv, rfl, hs⟩ := fix_app_inv (as := [mv, zv]) r.cunfold (by simp) h2 h
  exact ⟨mv, zv, sv, rfl, hm, hz, hs⟩

/-- The value of `(λ a. λ c. b) x`. -/
theorem lam2_value {na nc : BinderName} {b x v : LBTerm}
    (h : LBEvalS R defaultFlags L (.app (.lambda na (.lambda nc b)) x) v) :
    ∃ xv, v = .lambda nc (csubst xv 1 b) ∧ LBEvalS R defaultFlags L x xv := by
  cases h with
  | box h₁ => cases evalS_lambda h₁
  | beta h₁ _ h₂ h₃ =>
    cases evalS_lambda h₁
    exact ⟨_, evalS_lambda h₃, h₂⟩
  | fix _ h₁ =>
    have := congrArg EraseProof.headOf (evalS_lambda h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | fixValue _ h₁ =>
    have := congrArg EraseProof.headOf (evalS_lambda h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | fix' h => cases h
  | construct _ _ h₁ =>
    have := congrArg EraseProof.headOf (evalS_lambda h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | appCong h₁ h₂ => rw [evalS_lambda h₁] at h₂; simp [isLambdaT] at h₂
  | axPartial h₁ =>
    have := congrArg EraseProof.headOf (evalS_lambda h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | axFull h₁ =>
    have := congrArg EraseProof.headOf (evalS_lambda h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | atom h => simp [lbAtom] at h

/-- The head of the function of `natrec` is a fixpoint. -/
theorem absurd_natrec {r : NRec} {m z s v : LBTerm}
    (h : LBEvalS R defaultFlags L (.app (.app (.app r.fix m) z) s) v)
    (hv : ∀ ds i, EraseProof.headOf v ≠ .fix ds i) : False := by
  obtain ⟨mv, zv, sv, rfl, -⟩ := natrec_value h
  exact hv _ _ rfl

/-- The function of `dead` is a λ. -/
theorem absurd_dead {na nc : BinderName} {b x v : LBTerm}
    (h : LBEvalS R defaultFlags L (.app (.lambda na (.lambda nc b)) x) v)
    (hv : ∀ n b, EraseProof.headOf v ≠ .lambda n b) : False := by
  obtain ⟨xv, rfl, -⟩ := lam2_value h
  exact hv _ _ rfl

/-- If `f` evaluates to a λ and `a` to `a'`, and the application of the λ to `a'` evaluates to `r`, then so does `f a`. -/
theorem beta_of_app [RealizerWF R] {f a a' b r : LBTerm} {na : BinderName}
    (hf : LBEvalS R defaultFlags L f (.lambda na b)) (ha : LBEvalS R defaultFlags L a a')
    (h : LBEvalS R defaultFlags L (.app (.lambda na b) a') r) : LBEvalS R defaultFlags L (.app f a) r := by
  have hh : ∀ {g : LBTerm}, LBEvalS R defaultFlags L (.lambda na b) g → g = .lambda na b := evalS_lambda
  cases h with
  | box h₁ => cases hh h₁
  | beta h₁ h₂ h₃ h₄ =>
    cases hh h₁
    rw [evalS_fixed RealizerWF.fixed ha _ h₃] at h₄
    exact .beta hf h₂ ha h₄
  | fix _ h₁ =>
    have := congrArg EraseProof.headOf (hh h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | fixValue _ h₁ =>
    have := congrArg EraseProof.headOf (hh h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | fix' h => cases h
  | construct _ _ h₁ =>
    have := congrArg EraseProof.headOf (hh h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | appCong h₁ h₂ => rw [hh h₁] at h₂; simp [isLambdaT] at h₂
  | axPartial h₁ =>
    have := congrArg EraseProof.headOf (hh h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | axFull h₁ =>
    have := congrArg EraseProof.headOf (hh h₁); simp [headOf_mkApps, EraseProof.headOf] at this
  | atom h => simp [lbAtom] at h

/-! ## Members with arguments before the principal one -/

/-- The value of a fixpoint applied to at most the arguments before its principal one. -/
theorem pap_value {ds : List (@FixDef LBTerm)} {i k : Nat} {fn : LBTerm} (hc : cunfoldFix ds i = some (k, fn)) :
    ∀ (as : List LBTerm) {v : LBTerm}, as.length ≤ k → LBEvalS R defaultFlags L (mkApps (.fix ds i) as) v →
      ∃ vs, v = mkApps (.fix ds i) vs ∧ List.Forall₂ (LBEvalS R defaultFlags L) as vs := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro v _ h; exact ⟨[], det h (.atom rfl), .nil⟩
  | append_singleton init a ih =>
    intro v hl h
    rw [List.length_append, List.length_singleton] at hl
    rw [Middle.mkApps_snoc'] at h
    obtain ⟨w, hw⟩ := fun_val h
    obtain ⟨vs, rfl, hvs⟩ := ih (by omega) hw
    obtain ⟨av, rfl, ha⟩ := fix_app_inv hc (by rw [← hvs.length_eq]; omega) hw h
    exact ⟨vs ++ [av], (Middle.mkApps_snoc' _ _ _).symm, List.rel_append hvs (.cons ha .nil)⟩

/-- A term `λ x₀ … x_n. b` applied to `n` values at most, by substitution. -/
def bapp : LBTerm → List LBTerm → LBTerm
  | t, [] => t
  | .lambda _ b, v :: vs => bapp (csubst v 0 b) vs
  | t, _ :: _ => t

/-- `λ x₀ … x_k. b` applied to `k` arguments evaluates to a λ. -/
theorem lams_apply {as vs : List LBTerm} (h : List.Forall₂ (LBEvalS R defaultFlags L) as vs) :
    ∀ {f t : LBTerm}, lamOK as.length t = true → LBEvalS R defaultFlags L f t →
      LBEvalS R defaultFlags L (mkApps f as) (bapp t vs) ∧ ∃ na b, bapp t vs = .lambda na b ∧ isLimbs na = false := by
  induction h with
  | nil =>
    intro f t ht hf
    obtain ⟨na, b, rfl, hna⟩ := lamOK_inv ht
    exact ⟨hf, na, b, rfl, hna⟩
  | @cons _ v _ _ ha _ ih =>
    intro f t ht hf
    obtain ⟨na, b, rfl, hna⟩ := lamOK_inv ht
    simp only [List.length_cons, lamOK, Bool.and_eq_true] at ht
    have hb := lamOK_csubst v _ 0 ht.2
    refine ih hb (.beta hf (encLit_none_of hna) ha ?_)
    obtain ⟨_, _, e, -⟩ := lamOK_inv hb
    rw [e]
    exact .atom rfl

/-- Related terms `λ x₀ … x_k. b` applied to related closed values. -/
theorem uf_bapp : ∀ {vs vs' : List LBTerm}, UFL vs vs' → ∀ {t t' : LBTerm}, lamOK vs.length t = true → UF t t' →
    (∀ v ∈ vs, closedn 0 v = true) → UF (bapp t vs) (bapp t' vs')
  | _, _, .nil, t, t', _, h, _ => by cases t <;> cases t' <;> exact h
  | _, _, .cons hv hvs, t, t', ht, h, hc => by
    obtain ⟨na, b, rfl, hna⟩ := lamOK_inv ht
    obtain ⟨b', rfl, hb⟩ := uf_lambda_inv h hna
    simp only [List.length_cons, lamOK, Bool.and_eq_true] at ht
    have hc0 := hc _ List.mem_cons_self
    exact uf_bapp hvs (lamOK_csubst _ _ 0 ht.2) (UF.csubst hc0 (hv.closedn 0 hc0) hv hb 0)
      fun v hv => hc v (List.mem_cons_of_mem _ hv)

theorem lamOK_uf : ∀ {k : Nat} {t t' : LBTerm}, lamOK k t = true → UF t t' → lamOK k t' = true
  | 0, _, _, ht, h => by
    obtain ⟨na, b, rfl, hna⟩ := lamOK_inv ht
    obtain ⟨b', rfl, -⟩ := uf_lambda_inv h hna
    exact ht
  | k + 1, _, _, ht, h => by
    obtain ⟨na, b, rfl, hna⟩ := lamOK_inv ht
    obtain ⟨b', rfl, hb⟩ := uf_lambda_inv h hna
    simp only [lamOK, Bool.and_eq_true] at ht ⊢
    exact ⟨ht.1, lamOK_uf ht.2 hb⟩

/-- The function of `sat` is not evaluated to a value with another head. -/
theorem absurd_sat {ds : List (@FixDef LBTerm)} {i k : Nat} {nm : BinderName} {t v : LBTerm} {as : List LBTerm}
    (he : ds[i]? = some ⟨nm, t, k⟩) (hl : as.length = k) (h : LBEvalS R defaultFlags L (mkApps (.fix ds i) as) v)
    (hv : ∀ ds i, EraseProof.headOf v ≠ .fix ds i) : False := by
  obtain ⟨vs, rfl, -⟩ := pap_value (k := k) (fn := _) (by simp only [cunfoldFix, he, Option.map_some]; rfl) as (Nat.le_of_eq hl) h
  exact hv ds i (by rw [headOf_mkApps]; rfl)

/-! ## The body of the fixpoint of `Nat.rec` -/

theorem encLit_lam (na nb : BinderName) (b : LBTerm) : encLit? (.lambda na (.lambda nb b)) = none := by
  cases na with
  | anon => rfl
  | named s => simp only [encLit?, AsmNat.spine]; split <;> rfl

theorem encLit_case (na : BinderName) (ip : InductiveId × Nat) (d : LBTerm) (bs : List (List BinderName × LBTerm)) :
    encLit? (.lambda na (.case ip d bs)) = none := by
  cases na with
  | anon => rfl
  | named s => simp only [encLit?, AsmNat.spine]; split <;> rfl

/-- The body with the number `n`: `case (beq n 0) of [let p := sub n 1 in s p e, z]`. -/
def NRec.step (r : NRec) (n z s e : LBTerm) : LBTerm :=
  .case r.ip (.app (.app (.const r.beq) n) (.prim r.l0))
    [([], .letIn r.p (.app (.app (.const r.sub) n) (.prim r.l1)) (.app (.app s (.bvar 0)) e)), ([], z)]

/-- The four β steps of the body applied to closed values. The recursive call `e` becomes `e'`. -/
theorem fn_apply (r : NRec) {m z s mv zv sv : LBTerm} (e : LBTerm) (hzc : closedn 0 zv = true) (hsc : closedn 0 sv = true)
    (hm : LBEvalS R defaultFlags L m mv) (hz : LBEvalS R defaultFlags L z zv) (hs : LBEvalS R defaultFlags L s sv) :
    ∃ b : LBTerm, LBEvalS R defaultFlags L (.app (.app (.app (r.fn e) m) z) s) (.lambda r.n b) ∧
      encLit? (.lambda r.n b) = none ∧ ∀ nv, ∃ e', csubst nv 0 b = r.step nv zv sv e' ∧ (e = .box → e' = .box) := by
  have hz1 : ∀ k u, csubst u k zv = zv := fun k u => csubst_closedn u _ 0 k hzc (Nat.zero_le _)
  have hs1 : ∀ k u, csubst u k sv = sv := fun k u => csubst_closedn u _ 0 k hsc (Nat.zero_le _)
  refine ⟨r.body zv sv (csubst sv 2 (csubst zv 3 (csubst mv 4 e))), ?_, encLit_case _ _ _ _, fun nv => ?_⟩
  · refine .beta (.beta (.beta (.atom rfl) (encLit_lam _ _ _) hm (.atom rfl)) (encLit_lam _ _ _) hz (.atom rfl))
      (encLit_lam _ _ _) hs ?_
    simp only [NRec.body, csubst, csubstB, List.length_nil, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceEqDiff, ite_true, ite_false, hz1]
    exact .atom rfl
  · refine ⟨csubst nv 1 (csubst sv 2 (csubst zv 3 (csubst mv 4 e))), ?_, ?_⟩
    · simp [NRec.body, NRec.step, csubst, csubstB, hz1, hs1]
    · rintro rfl; rfl

/-! ## The simulation -/

/-- The same head shape, or a fixpoint and its unfolding. -/
def HU (R : Realizer) (lenv lenv' : GlobalDeclarations) (v v' : LBTerm) : Prop :=
  HSameS R lenv lenv' v v' ∨ isFixApp v = true

/-- `x'` evaluates to a value related to `v`. -/
def To (R : Realizer) (lenv lenv' : GlobalDeclarations) (v x' : LBTerm) : Prop :=
  ∃ v', LBEvalS R defaultFlags lenv' x' v' ∧ UF v v' ∧ HU R lenv lenv' v v'

/-- The motive: every term related to `t` evaluates to a value related to `v`. If `t` is an application that takes a β step, so does every term
related to the result of the substitution. -/
def Sim (R : Realizer) (lenv lenv' : GlobalDeclarations) (t v : LBTerm) : Prop :=
  closedn 0 t = true → (∀ {t' : LBTerm}, UF t t' → To R lenv lenv' v t') ∧
    ∀ {f a : LBTerm} {na : BinderName} {b av : LBTerm}, t = .app f a → LBEvalS R defaultFlags lenv f (.lambda na b) →
      LBEvalS R defaultFlags lenv a av → ∀ {x' : LBTerm}, UF (csubst av 0 b) x' → To R lenv lenv' v x'

/-- The second part of `Sim` for an application whose function has a value that is not a λ. -/
local macro "nobeta" h:ident : tactic => `(tactic|
  (intro f a na b av e hf ha; cases e; have := congrArg EraseProof.headOf (det $h hf);
   simp [headOf_mkApps, EraseProof.headOf] at this))

/-- The step of `natrec`: the source runs the unfolded fixpoint (`ih`), the target one step of it. -/
theorem natrec_step [RealizerWF R] (hcl : BodiesClosed lenv) (hG : RGood R lenv)
    {r : NRec} {m m' z z' b b' n' nv nv' v g1 e : LBTerm} {na nc : BinderName}
    (hna : isLimbs na = false) (hnc : isLimbs nc = false) (ho : noOcc 0 b = true) (hb : UF b b')
    (hc : closedn 0 (.app (.app (.app r.fix m) z) (.lambda na (.lambda nc b))) = true)
    {mv zv sv : LBTerm} (hm : LBEvalS R defaultFlags lenv m mv) (hz : LBEvalS R defaultFlags lenv z zv)
    (hs : LBEvalS R defaultFlags lenv (.lambda na (.lambda nc b)) sv)
    (hg : LBEvalS R defaultFlags lenv' (.app (.app (.app r.fix m') z') (.lambda na (.lambda nc b'))) g1)
    (hgu : UF (mkApps r.fix [mv, zv, sv]) g1)
    (hn' : LBEvalS R defaultFlags lenv' n' nv') (hnv : UF nv nv') (hnf : LBEvalS R defaultFlags lenv nv nv)
    (ih : ∀ {f a : LBTerm} {na : BinderName} {b av : LBTerm}, LBTerm.app (mkApps (r.fn e) [mv, zv, sv]) nv = .app f a →
      LBEvalS R defaultFlags lenv f (.lambda na b) → LBEvalS R defaultFlags lenv a av →
      ∀ {x' : LBTerm}, UF (csubst av 0 b) x' → To R lenv lenv' v x') :
    To R lenv lenv' v (.app (.app (.app (.app r.nofix m') z') (.lambda na (.lambda nc b'))) n') := by
  obtain rfl := evalS_lambda hs
  obtain ⟨mv', zv', sv', rfl, hm', hz', hs'⟩ := natrec_value hg
  obtain rfl := evalS_lambda hs'
  simp only [closedn, Bool.and_eq_true] at hc
  have hzc := evalS_closed hcl RealizerWF.closed hz hc.1.2
  have hsc : closedn 0 (.lambda na (.lambda nc b)) = true := by simpa only [closedn] using hc.2
  -- the values of the arguments are related
  have hzz : UF zv zv' := by
    obtain ⟨h', as', e1, -, hl⟩ := uf_mkApps_inv [mv, zv, .lambda na (.lambda nc b)] (h := r.fix)
      ⟨3, _, r.cunfold, by simp⟩ hgu
    cases hl with
    | cons _ hl => cases hl with
      | cons h2 hl => cases hl with
        | cons _ hl =>
          cases hl
          simp only [mkApps, LBTerm.app.injEq] at e1
          rw [e1.1.2]; exact h2
  have hbb : UF (.lambda na (.lambda nc b)) (.lambda na (.lambda nc b')) := .lambda (.lambda hb hnc) hna
  obtain ⟨sb, es, -, hsb⟩ := fn_apply (L := lenv) r e hzc hsc (evalS_idem hG hm) (evalS_idem hG hz) hs
  obtain ⟨tb, et, htl, htb⟩ := fn_apply (L := lenv') r .box (hzz.closedn 0 hzc) (hbb.closedn 0 hsc) hm' hz' hs'
  obtain ⟨e1, he1, -⟩ := hsb nv
  obtain ⟨e2, he2, hbox⟩ := htb nv'
  obtain rfl := hbox rfl
  obtain ⟨v', ev, su, hu⟩ := ih rfl es hnf (x' := csubst nv' 0 tb) (by
    rw [he1, he2]
    exact .case (.app (.app (.const _) hnv) (.prim _)) (.cons (.letIn (.app (.app (.const _) hnv) (.prim _))
      (.dead hna hnc ho hb (.bvar 0))) (.cons hzz .nil)))
  exact ⟨v', .beta et htl hn' ev, su, hu⟩

/-- The step of `sat`: the source runs the unfolded member (`ih`), the target the member itself. -/
theorem sat_step [RealizerWF R] (hG : RGood R lenv) {ds ds' : List (@FixDef LBTerm)} {i k : Nat} {nm na : BinderName}
    {b b' a' av av' g1 v : LBTerm} {as as' vs : List LBTerm} (hk : as.length = k) (hk' : as'.length = k)
    (he : ds[i]? = some ⟨nm, .lambda na b, k⟩) (hlam : lamOK k (.lambda na b) = true) (hn : noOccN ds.length b = true)
    (hd : UFD ds ds') (he' : ds'[i]? = some ⟨nm, .lambda na b', k⟩) (hcv : ∀ v ∈ vs, closedn 0 v = true)
    (hvs : List.Forall₂ (LBEvalS R defaultFlags lenv) as vs)
    (hg : LBEvalS R defaultFlags lenv' (mkApps (.fix ds' i) as') g1) (hgu : UF (mkApps (.fix ds i) vs) g1)
    (ha' : LBEvalS R defaultFlags lenv' a' av') (hau : UF av av') (hac : closedn 0 av = true)
    (hai : LBEvalS R defaultFlags lenv av av)
    (ih : ∀ {f a : LBTerm} {nx : BinderName} {c aw : LBTerm}, LBTerm.app (mkApps (.lambda na (lowN ds.length b)) vs) av = .app f a →
      LBEvalS R defaultFlags lenv f (.lambda nx c) → LBEvalS R defaultFlags lenv a aw →
      ∀ {x' : LBTerm}, UF (csubst aw 0 c) x' → To R lenv lenv' v x') :
    To R lenv lenv' v (.app (mkApps (.lambda na (lowN ds.length b')) as') a') := by
  have hlv : vs.length = k := hvs.length_eq.symm.trans hk
  obtain ⟨vs', rfl, hvs'⟩ := pap_value (k := k) (fn := _) (by simp only [cunfoldFix, he', Option.map_some]; rfl) as'
    (Nat.le_of_eq hk') hg
  -- the values of the arguments are related
  have hw : UFL vs vs' := by
    obtain ⟨h', ws, e, hh, hw⟩ := uf_mkApps_inv vs (h := .fix ds i) ⟨k, _, cunfoldFix_noOcc he hn, Nat.le_of_eq hlv⟩ hgu
    rcases uf_fix_inv hh with ⟨ds'', rfl, -⟩ | ⟨_, _, _, _, -, rfl, -⟩
    · rw [(EraseProof.Test.LBEval.mkApps_fix_inj e).2.2]; exact hw
    · have := congrArg EraseProof.headOf e; simp [headOf_mkApps, EraseProof.headOf] at this
  have hb : UF (.lambda na b) (.lambda na b') := by
    obtain ⟨b0, e0, h0⟩ := hd.get he
    rw [he'] at e0
    simp only [Option.some.injEq, FixDef.mk.injEq] at e0
    rw [e0.2.1]; exact h0
  obtain ⟨_, _, e, hna⟩ := lamOK_inv hlam
  cases e
  obtain ⟨_, e, hb'⟩ := uf_lambda_inv hb hna
  cases e
  have hT : UF (.lambda na (lowN ds.length b)) (.lambda na (lowN ds.length b')) := .lambda (UF.lowN _ hb') hna
  have hl := lamOK_lowN ds.length hlam
  have hidem : List.Forall₂ (LBEvalS R defaultFlags lenv) vs vs := by
    clear hcv hw hgu ih hlv hk
    induction hvs with
    | nil => exact .nil
    | cons h _ ih => exact .cons (evalS_idem hG h) ih
  obtain ⟨es, nx, c, ec, hnx⟩ := lams_apply hidem (by rw [hlv]; exact hl) (.atom rfl)
  obtain ⟨et, nx', c', ec', hnx'⟩ := lams_apply hvs' (by rw [hk']; exact lamOK_uf hl hT) (.atom rfl)
  have hcc := uf_bapp hw (by rw [hlv]; exact hl) hT hcv
  rw [ec] at es hcc
  rw [ec'] at et hcc
  obtain ⟨_, e, hcc⟩ := uf_lambda_inv hcc hnx
  cases e
  obtain ⟨v', ev, su, hu⟩ := ih rfl es hai (UF.csubst hac (hau.closedn 0 hac) hau hcc 0)
  exact ⟨v', .beta et (encLit_none_of hnx') ha' ev, su, hu⟩

/-- **Forward simulation of `UF` for the strict semantics of a well-formed realizer.** -/
theorem uf_sim [W : RealizerWF R] (hcl : BodiesClosed lenv) (hG : RGood R lenv) (hE : EnvUF lenv lenv') {t v : LBTerm}
    (h : LBEvalS R defaultFlags lenv t v) : Sim R lenv lenv' t v := by
  have hRc := RealizerWF.closed (R := R)
  have hP := hE.ctorParams
  have hI := hE.indParams
  induction h with
  | box h₁ h₂ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    refine ⟨fun {t'} hs => ?_, by nobeta h₁⟩
    cases hs with
    | app hf ha =>
      obtain ⟨f'', ef, sf, -⟩ := (ih₁ hc.1).1 hf
      obtain ⟨a'', ea, -, -⟩ := (ih₂ hc.2).1 ha
      rw [uf_box_inv sf] at ef
      exact ⟨.box, .box ef ea, .box, .inl (.refl hE.ax _)⟩
    | sat hF _ _ hl he => subst hF; exact (absurd_sat he hl h₁ (by simp [EraseProof.headOf])).elim
    | natrec hF =>
      subst hF
      exact (absurd_natrec h₁ (by simp [EraseProof.headOf])).elim
    | dead => exact (absurd_dead h₁ (by simp [EraseProof.headOf])).elim
  | @beta f na b a a' res h₁ hnl h₂ h₃ ih₁ ih₂ ih₃ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hac := evalS_closed hcl hRc h₂ hc.2
    have hfc := evalS_closed hcl hRc h₁ hc.1
    simp only [closedn] at hfc
    have ih := ih₃ (closedn_csubst hac _ 0 0 hfc (Nat.le_refl _))
    refine ⟨fun {t'} hs => ?_, fun e hf ha _ hx => ?_⟩
    · cases hs with
      | app hf ha =>
        obtain ⟨f'', ef, sf, -⟩ := (ih₁ hc.1).1 hf
        obtain ⟨a'', ea, sa, -⟩ := (ih₂ hc.2).1 ha
        cases sf with
        | lambda sb hl =>
          obtain ⟨r, er, sr, hr⟩ := ih.1 (UF.csubst hac (sa.closedn 0 hac) sa sb 0)
          exact ⟨r, .beta ef (encLit_none_of hl) ea er, sr, hr⟩
        | enc he _ => exact absurd hnl he
      | sat hF _ _ hl he => subst hF; exact (absurd_sat he hl h₁ (by simp [EraseProof.headOf])).elim
      | natrec hF =>
        subst hF
        exact (absurd_natrec h₁ (by simp [EraseProof.headOf])).elim
      | dead hna hnc ho hb hx =>
        obtain ⟨xv, e1, hxv⟩ := lam2_value h₁
        cases e1
        obtain ⟨f'', ef, sf, -⟩ := (ih₁ hc.1).1 (.app (.lambda (.lambda hb hnc) hna) hx)
        obtain ⟨b'', rfl, sb⟩ := uf_lambda_inv sf hnc
        have hxc := evalS_closed hcl hRc hxv (by simp only [closedn, Bool.and_eq_true] at hc; exact hc.1.2)
        have e : csubst a' 0 (csubst xv 1 _) = csubst .box 0 (csubst xv 1 _) :=
          csubst_noOcc a' .box _ 0 (noOcc_csubst hxc _ 0 0 ho (Nat.le_refl _))
        obtain ⟨r, er, sr, hr⟩ := ih.1 (by rw [e]; exact UF.csubst rfl rfl .box sb 0)
        exact ⟨r, .beta ef (encLit_none_of hnc) (.atom rfl) er, sr, hr⟩
    · cases e
      cases det h₁ hf
      cases det h₂ ha
      exact ih.1 hx
  | zeta h₁ h₂ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hbc := evalS_closed hcl hRc h₁ hc.1
    refine ⟨fun {t'} hs => ?_, fun e => by cases e⟩
    cases hs with
    | letIn hb hc' =>
      obtain ⟨b'', eb, sb, -⟩ := (ih₁ hc.1).1 hb
      obtain ⟨r, er, sr, hr⟩ := (ih₂ (closedn_csubst hbc _ 0 0 hc.2 (Nat.le_refl _))).1
        (UF.csubst hbc (sb.closedn 0 hbc) sb hc' 0)
      exact ⟨r, .zeta eb er, sr, hr⟩
  | @iota discr ind c args pars cdecl brs br res h₁ h₂ h₃ h₄ h₅ h₆ h₇ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hd := cl_mkApps.mp (evalS_closed hcl hRc h₂ hc.1)
    have hcl2 : ∀ t ∈ (args.drop pars).reverse, closedn 0 t = true := fun t ht =>
      hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
    have hic : closedn 0 (iotaRed pars args br) = true := by
      apply closedn_substl _ _ _ hcl2
      rw [List.length_reverse, h₆, Nat.zero_add]
      simpa using cl_getB hc.2 h₄
    refine ⟨fun {t'} hs => ?_, fun e => by cases e⟩
    cases hs with
    | case hd' hbs =>
      obtain ⟨v'', ev, sv, -⟩ := (ih₁ hc.1).1 hd'
      obtain ⟨as', rfl, sas⟩ := uf_ctorApps_inv sv
      obtain ⟨b', hb', sb'⟩ := hbs.get h₄
      obtain ⟨r, er, sr, hr⟩ := (ih₂ hic).1
        (t' := iotaRed pars as' (br.1, b')) (UF.substl (sas.drop _).reverse hcl2 sb')
      exact ⟨r, .iota h₁ ev (by rw [hP]; exact h₃) hb' (by rw [← sas.length]; exact h₅)
        (by rw [← (sas.drop _).length]; exact h₆) er, sr, hr⟩
  | @iotaSing discr ind pars brs n f res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc
    subst h₄
    simp only [closedn, Bool.and_eq_true] at hc
    have hsc : closedn 0 (substl (List.replicate n.length .box) f) = true := by
      apply closedn_substl _ _ _ (cl_replicate_box _)
      simpa using cl_getB (c := 0) hc.2 rfl
    refine ⟨fun {t'} hs => ?_, fun e => by cases e⟩
    cases hs with
    | case hd' hbs =>
      obtain ⟨v'', ev, sv, -⟩ := (ih₁ hc.1).1 hd'
      rw [uf_box_inv sv] at ev
      cases hbs with
      | cons hb hnil =>
        cases hnil
        obtain ⟨r, er, sr, hr⟩ := (ih₂ hsc).1 (UF.substl (UFL.refl_of fun x hx => by
          rw [List.eq_of_mem_replicate hx]; exact .box) (cl_replicate_box _) hb)
        exact ⟨r, .iotaSing h₁ ev (by rw [hI]; exact h₃) rfl er, sr, hr⟩
  | @fix f mfix idx argsv a av fn res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ ih₃ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hf := cl_mkApps.mp (evalS_closed hcl hRc h₂ hc.1)
    have h5c : closedn 0 (.app (mkApps fn argsv) av) = true := by
      simp only [closedn, Bool.and_eq_true]
      exact ⟨cl_mkApps.mpr ⟨cl_cunfoldFix hf.1 h₄, hf.2⟩, evalS_closed hcl hRc h₃ hc.2⟩
    refine ⟨fun {t'} hs => ?_, by nobeta h₂⟩
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := (ih₁ hc.1).1 hf'
      obtain ⟨a'', ea, sa, -⟩ := (ih₂ hc.2).1 ha'
      obtain ⟨h', as', rfl, sh, sas⟩ := uf_mkApps_inv (h := .fix mfix idx) argsv ⟨_, _, h₄, Nat.le_refl _⟩ sf
      rcases uf_fix_inv sh with ⟨mfix', rfl, sd⟩ | ⟨nm, na, b, b', he, rfl, hl, hn, sb⟩
      · obtain ⟨fn', hfn', sfn⟩ := cunfoldFix_uf sd (by simpa only [closedn] using hf.1) h₄
        obtain ⟨r, er, sr, hr⟩ := (ih₃ h5c).1 (.app (UF.mkApps sas sfn) sa)
        rw [sas.length] at hfn'
        exact ⟨r, .fix h₁ ef ea hfn' er, sr, hr⟩
      · rw [cunfoldFix_noOcc he hn] at h₄
        simp only [Option.some.injEq, Prod.mk.injEq] at h₄
        obtain ⟨h0, rfl⟩ := h₄
        obtain rfl := List.length_eq_zero_iff.mp h0.symm
        cases sas
        obtain ⟨r, er, sr, hr⟩ := (ih₃ h5c).1 (.app (.lambda (UF.lowN _ sb) hl) sa)
        exact ⟨r, beta_of_app ef ea er, sr, hr⟩
    | sat hF hG' _ hl he hlam hn hd he' has ha =>
      subst hF hG'
      obtain ⟨g1, eg, sg, -⟩ := (ih₁ hc.1).1 (UF.mkApps has (.fix hd))
      obtain ⟨a1, ea, sa, -⟩ := (ih₂ hc.2).1 ha
      obtain ⟨vs, e1, hvs⟩ := pap_value (cunfoldFix_noOcc he hn) _ (Nat.le_of_eq hl) h₂
      obtain ⟨e2, e3, e4⟩ := EraseProof.Test.LBEval.mkApps_fix_inj e1
      subst e2; subst e3; subst e4
      rw [cunfoldFix_noOcc he hn] at h₄
      simp only [Option.some.injEq, Prod.mk.injEq] at h₄
      obtain ⟨-, rfl⟩ := h₄
      exact sat_step hG hl (has.length ▸ hl) he hlam hn hd he' hf.2 hvs eg sg ea sa (evalS_closed hcl hRc h₃ hc.2)
        (evalS_idem hG h₃) (ih₃ h5c).2
    | natrec hF hG' h1 h2 h3 h4 hm hz hb hn =>
      subst hF hG'
      obtain ⟨g1, eg, sg, -⟩ := (ih₁ hc.1).1 (.app (.app (.app (UF.refl _ h1) hm) hz) (.lambda (.lambda hb h3) h2))
      obtain ⟨n1, en, sn, -⟩ := (ih₂ hc.2).1 hn
      obtain ⟨mv, zv, sv, e1, em, ez, es⟩ := natrec_value h₂
      obtain ⟨e2, e3, e4⟩ := EraseProof.Test.LBEval.mkApps_fix_inj e1
      subst e2; subst e3; subst e4
      rw [NRec.cunfold] at h₄
      simp only [Option.some.injEq, Prod.mk.injEq] at h₄
      obtain ⟨-, rfl⟩ := h₄
      exact natrec_step hcl hG h2 h3 h4 hb hc.1 em ez es eg sg en sn (evalS_idem hG h₃) (ih₃ h5c).2
    | dead => exact (absurd_dead h₂ (by simp [headOf_mkApps, EraseProof.headOf])).elim
  | @fixValue f mfix idx argsv a av narg fn h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hf := cl_mkApps.mp (evalS_closed hcl hRc h₂ hc.1)
    refine ⟨fun {t'} hs => ?_, by nobeta h₂⟩
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := (ih₁ hc.1).1 hf'
      obtain ⟨a'', ea, sa, -⟩ := (ih₂ hc.2).1 ha'
      obtain ⟨h', as', rfl, sh, sas⟩ := uf_mkApps_inv (h := .fix mfix idx) argsv ⟨_, _, h₄, Nat.le_of_lt h₅⟩ sf
      rcases uf_fix_inv sh with ⟨mfix', rfl, sd⟩ | ⟨nm, na, b, b', he, rfl, hl, hn, sb⟩
      · obtain ⟨fn', hfn', -⟩ := cunfoldFix_uf sd (by simpa only [closedn] using hf.1) h₄
        exact ⟨_, .fixValue h₁ ef ea hfn' (by rw [← sas.length]; exact h₅),
          .app (UF.mkApps sas (.fix sd)) sa, .inl HSameS.mkApps_fix⟩
      · rw [cunfoldFix_noOcc he hn] at h₄
        simp only [Option.some.injEq, Prod.mk.injEq] at h₄
        omega
    | sat hF _ _ hl he _ hn =>
      subst hF
      obtain ⟨vs, e1, hvs⟩ := pap_value (cunfoldFix_noOcc he hn) _ (Nat.le_of_eq hl) h₂
      obtain ⟨e2, e3, e4⟩ := EraseProof.Test.LBEval.mkApps_fix_inj e1
      subst e2; subst e3; subst e4
      rw [cunfoldFix_noOcc he hn] at h₄
      simp only [Option.some.injEq, Prod.mk.injEq] at h₄
      have := hvs.length_eq
      omega
    | natrec hF =>
      subst hF
      obtain ⟨mv, zv, sv, e1, -⟩ := natrec_value h₂
      obtain ⟨e2, e3, e4⟩ := EraseProof.Test.LBEval.mkApps_fix_inj e1
      subst e2; subst e3; subst e4
      rw [NRec.cunfold] at h₄
      simp only [Option.some.injEq, Prod.mk.injEq] at h₄
      simp only [List.length_cons, List.length_nil] at h₅
      omega
    | dead => exact (absurd_dead h₂ (by simp [headOf_mkApps, EraseProof.headOf])).elim
  | fix' h₁ => cases h₁
  | delta h₁ h₂ h₃ ih =>
    intro hc
    refine ⟨fun {t'} hs => ?_, fun e => by cases e⟩
    cases hs with
    | const =>
      obtain ⟨cb', b', hl', hb', sb⟩ := hE.const _ _ _ h₁ h₂
      obtain ⟨r, er, sr, hr⟩ := (ih (hcl _ _ _ h₁ h₂)).1 sb
      exact ⟨r, .delta hl' hb' er, sr, hr⟩
  | proj h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc
    simp only [closedn] at hc
    have hac := (cl_mkApps.mp (evalS_closed hcl hRc h₂ hc)).2 _ (List.mem_of_getElem? h₅)
    refine ⟨fun {t'} hs => ?_, fun e => by cases e⟩
    cases hs with
    | proj hd' =>
      obtain ⟨v'', ev, sv, -⟩ := (ih₁ hc).1 hd'
      obtain ⟨as', rfl, sas⟩ := uf_ctorApps_inv sv
      obtain ⟨a', ha', sa⟩ := sas.get h₅
      obtain ⟨r, er, sr, hr⟩ := (ih₂ hac).1 sa
      exact ⟨r, .proj h₁ ev (by rw [hP]; exact h₃) (by rw [← sas.length]; exact h₄) ha' er, sr, hr⟩
  | projProp h₁ h₂ h₃ ih₁ =>
    intro hc
    simp only [closedn] at hc
    refine ⟨fun {t'} hs => ?_, fun e => by cases e⟩
    cases hs with
    | proj hd' =>
      obtain ⟨v'', ev, sv, -⟩ := (ih₁ hc).1 hd'
      rw [uf_box_inv sv] at ev
      exact ⟨.box, .projProp h₁ ev (by rw [hI]; exact h₃), .box, .inl (.refl hE.ax _)⟩
  | construct h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    refine ⟨fun {t'} hs => ?_, by nobeta h₃⟩
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := (ih₁ hc.1).1 hf'
      obtain ⟨as', rfl, sas⟩ := uf_ctorApps_inv sf
      obtain ⟨a'', ea, sa, -⟩ := (ih₂ hc.2).1 ha'
      exact ⟨_, .construct h₁ (by rw [hE.ctor]; exact h₂) ef (by rw [← sas.length]; exact h₄) ea,
        .app (UF.mkApps sas (.construct .nil)) sa, .inl HSameS.mkApps_ctor⟩
    | sat hF _ _ hl he =>
      subst hF; exact (absurd_sat he hl h₃ (by simp [headOf_mkApps, EraseProof.headOf])).elim
    | natrec hF =>
      subst hF
      exact (absurd_natrec h₃ (by simp [headOf_mkApps, EraseProof.headOf])).elim
    | dead => exact (absurd_dead h₃ (by simp [headOf_mkApps, EraseProof.headOf])).elim
  | appCong h₁ h₂ h₃ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    refine ⟨fun {t'} hs => ?_, ?_⟩
    · cases hs with
      | app hf' ha' =>
        obtain ⟨f'', ef, sf, hsf⟩ := (ih₁ hc.1).1 hf'
        obtain ⟨a'', ea, sa, -⟩ := (ih₂ hc.2).1 ha'
        rcases hsf with ⟨⟨e1, e2, e3, e4, e5, e6⟩, e7⟩ | hx
        · rw [e1, e2, e3, e4, e5, e6, ← e7] at h₂
          exact ⟨_, .appCong ef h₂ ea, .app sf sa, .inl (HSameS.app ⟨⟨e1, e2, e3, e4, e5, e6⟩, e7⟩)⟩
        · simp [hx, defaultFlags] at h₂
      | sat hF _ _ hl he _ hn =>
        subst hF
        obtain ⟨vs, rfl, -⟩ := pap_value (cunfoldFix_noOcc he hn) _ (Nat.le_of_eq hl) h₁
        simp [isFixApp, isFixT, headOf_mkApps, EraseProof.headOf, defaultFlags] at h₂
      | natrec hF =>
        subst hF
        obtain ⟨mv, zv, sv, rfl, -⟩ := natrec_value h₁
        simp [isFixApp, isFixT, headOf_mkApps, NRec.fix, EraseProof.headOf, defaultFlags] at h₂
      | dead =>
        obtain ⟨xv, rfl, -⟩ := lam2_value h₁
        simp [isLambdaT] at h₂
    · intro f a na b av e hf ha
      cases e
      rw [det h₁ hf] at h₂
      simp [isLambdaT] at h₂
  | prim =>
    intro _
    refine ⟨fun {t'} hs => ?_, fun e => by cases e⟩
    rw [uf_prim_inv hs]
    exact ⟨_, .prim, .prim _, .inl (.refl hE.ax _)⟩
  | @atom t ha =>
    intro _
    refine ⟨fun {t'} hs => ?_, fun e => by subst e; simp [lbAtom] at ha⟩
    cases hs with
    | box => exact ⟨_, .atom rfl, .box, .inl (.refl hE.ax _)⟩
    | lambda sb hl => exact ⟨_, .atom rfl, .lambda sb hl,
        .inl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [isRAxApp, EraseProof.headOf]⟩⟩
    | enc he hc => exact ⟨_, .atom rfl, .enc he hc, .inl (.refl hE.ax _)⟩
    | fix sd => exact ⟨_, .atom rfl, .fix sd,
        .inl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [isRAxApp, EraseProof.headOf]⟩⟩
    | unfix he hl hn sb => exact ⟨_, .atom rfl, .unfix he hl hn sb, .inr rfl⟩
    | construct hl =>
      cases hl with
      | nil => exact ⟨_, .atom (by simp only [lbAtom, hE.ctor] at ha ⊢; exact ha), .construct .nil,
          .inl (.refl hE.ax _)⟩
      | cons => simp [lbAtom] at ha
    | prim p => simp [lbAtom] at ha
    | const => simp [lbAtom] at ha
    | bvar => simp [lbAtom] at ha
    | fvar => simp [lbAtom] at ha
    | app => simp [lbAtom] at ha
    | sat => simp [lbAtom] at ha
    | natrec => simp [lbAtom] at ha
    | dead => simp [lbAtom] at ha
    | case => simp [lbAtom] at ha
    | proj => simp [lbAtom] at ha
    | letIn => simp [lbAtom] at ha
  | axConst h₁ h₂ h₃ =>
    intro _
    refine ⟨fun {t'} hs => ?_, fun e => by cases e⟩
    cases hs with
    | const => exact ⟨_, .axConst (hE.ax.none h₁) h₂ h₃, .const _, .inl (.refl hE.ax _)⟩
  | axPartial h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    refine ⟨fun {t'} hs => ?_, by nobeta h₁⟩
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := (ih₁ hc.1).1 hf'
      obtain ⟨vs', rfl, svs⟩ := uf_constApps_inv sf
      obtain ⟨a'', ea, sa, -⟩ := (ih₂ hc.2).1 ha'
      refine ⟨_, .axPartial ef (hE.ax.none h₂) h₃ (by rw [← svs.length]; exact h₄) ea, ?_,
        .inl (HSameS.constApps hE.ax _ _)⟩
      exact UF.mkApps (svs.append (.cons sa .nil)) (.const _)
    | sat hF _ _ hl he =>
      subst hF; exact (absurd_sat he hl h₁ (by simp [headOf_mkApps, EraseProof.headOf])).elim
    | natrec hF =>
      subst hF
      exact (absurd_natrec h₁ (by simp [headOf_mkApps, EraseProof.headOf])).elim
    | dead => exact (absurd_dead h₁ (by simp [headOf_mkApps, EraseProof.headOf])).elim
  | axFull h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    refine ⟨fun {t'} hs => ?_, by nobeta h₁⟩
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := (ih₁ hc.1).1 hf'
      obtain ⟨vs', rfl, svs⟩ := uf_constApps_inv sf
      obtain ⟨a'', ea, sa, -⟩ := (ih₂ hc.2).1 ha'
      have e := (svs.append (.cons sa .nil)).eq_of fun x hx _ hx' => rarg_uf_eq (W.args h₃ h₆ x hx) hx'
      exact ⟨_, .axFull ef (hE.ax.none h₂) h₃ (by rw [← svs.length]; exact h₄) ea (by rw [e]; exact h₆),
        rval_uf (W.res h₃ h₆), .inl (.refl hE.ax _)⟩
    | sat hF _ _ hl he =>
      subst hF; exact (absurd_sat he hl h₁ (by simp [headOf_mkApps, EraseProof.headOf])).elim
    | natrec hF =>
      subst hF
      exact (absurd_natrec h₁ (by simp [headOf_mkApps, EraseProof.headOf])).elim
    | dead => exact (absurd_dead h₁ (by simp [headOf_mkApps, EraseProof.headOf])).elim

/-- **A closed term related to `t` evaluates to a value related to the value of `t`.** -/
theorem uf_eval [RealizerWF R] (hcl : BodiesClosed lenv) (hG : RGood R lenv) (hE : EnvUF lenv lenv') {t t' v : LBTerm}
    (h : LBEvalS R defaultFlags lenv t v) (hc : closedn 0 t = true) (hs : UF t t') :
    ∃ v', LBEvalS R defaultFlags lenv' t' v' ∧ UF v v' :=
  let ⟨v', ev, sv, _⟩ := (uf_sim hcl hG hE h hc).1 hs
  ⟨v', ev, sv⟩

end Middle.Unrec
