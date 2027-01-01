import NaturalModel.Er.Gen.Walk
import NaturalModel.Er.Gen.Self

/-!
# The measure of a definition by well-founded recursion

`WfSt E B η wm x`: the kernel data `x` are those of the measure `wm` (a type, a relation and a measure, definitions of the environment) for the definition `η`, and
the environment proves induction along the relation. `WfSt.dc`: then a kernel proof that a call is smaller gives the oracle `DcG`. Nothing here speaks of `Acc` or of
`WellFounded`: the theorem with the induction is all that is asked of the relation.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open NaturalModel.Struct3 NaturalModel.E4

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

/-- The constant `η` at the variables of the context. -/
def vapp {ℓ : Nat} (η : Head ζ (.const .def ℓ)) (m : Nat) : Metalean.Expr ζ ℓ m :=
  Metalean.Expr.appList (.const η .param) (List.ofFn fun i : Fin m => .var i)

/-- The kernel data of a measure by a relation. -/
structure WfD (ζ : Sigs) (ℓ K : Nat) where
  ηα : Head ζ (.const .def ℓ)
  ηr : Head ζ (.const .def ℓ)
  ηa : Head ζ (.const .def ℓ)
  Θ : Ctx ζ ℓ 0 (0 + K)
  T : Metalean.Expr ζ ℓ (0 + K)
  u : Metalean.Level ℓ
  p : Metalean.Expr ζ ℓ (0 + K)

/-- Three terms as a substitution. -/
abbrev tri {ℓ n : Nat} (a b c : Metalean.Expr ζ ℓ n) : Subst ζ ℓ 3 n :=
  Fin.snoc (α := fun _ => Metalean.Expr ζ ℓ n) (Fin.snoc (α := fun _ => Metalean.Expr ζ ℓ n)
    (Fin.snoc (α := fun _ => Metalean.Expr ζ ℓ n) Fin.elim0 a) b) c

/-- **What is known of the measure** of the definition `η` with `K` arguments. -/
structure WfSt (E : Env ζ) (B : Binds ζ) {ℓ K : Nat} (η : Head ζ (.const .def ℓ)) (wm : WfM) (x : WfD ζ ℓ K) : Prop where
  hα : B wm.α = some (.const x.ηα)
  hr : B wm.r = some (.const x.ηr)
  ha : B wm.arg = some (.const x.ηa)
  ctx : E[x.Θ] ⊢ ok
  fn : E[.nil] ⊢ .const η .param : x.Θ.pi x.T
  tα : E[x.Θ] ⊢ vapp x.ηα (0 + K) : .sort x.u
  tr : E[x.Θ] ⊢ vapp x.ηr (0 + K) : .forallE (vapp x.ηα (0 + K)) (.forallE (vapp x.ηα (0 + K)).wk (.sort .zero))
  ta : E[x.Θ] ⊢ vapp x.ηa (0 + K) : vapp x.ηα (0 + K)
  ind : E[x.Θ] ⊢ x.p : indB.subst (tri (vapp x.ηα (0 + K)) (vapp x.ηr (0 + K)) (vapp x.ηa (0 + K)))

/-- The measure at level arguments. -/
def WfD.lab {ℓ K : Nat} (x : WfD ζ ℓ K) (us : Fin ℓ → Metalean.Level 0) : WfLab ζ where
  k _ := 0 + K
  Θ _ := x.Θ{us}
  α _ := (vapp x.ηα (0 + K)){us}
  r _ := (vapp x.ηr (0 + K)){us}
  arg _ := (vapp x.ηa (0 + K)){us}

theorem vapp_tm {ℓ K n : Nat} (η : Head ζ (.const .def ℓ)) (us : Fin ℓ → Metalean.Level 0) (σ : Subst ζ 0 (0 + K) n) :
    ((vapp η (0 + K)){us}).subst σ = (Metalean.Expr.const η us).appList (List.ofFn σ) := by
  unfold vapp
  rw [ML.Expr.instL_appList, CasesWhred.subst_appList]
  refine congrArg _ ?_
  show List.map _ (List.map _ (List.ofFn _)) = _
  rw [List.map_ofFn, List.map_ofFn]
  rfl

/-- **A kernel proof that a call is smaller gives the oracle.** -/
theorem WfSt.dc {ℓ K : Nat} {η : Head ζ (.const .def ℓ)} {wm : WfM} {x : WfD ζ ℓ K} (S : WfSt E B η wm x)
    (us : Fin ℓ → Metalean.Level 0) {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {cur σ' : Subst ζ 0 (0 + K) n}
    (hcur : SubstWF E (x.Θ{us}) Γ cur) (hσ' : SubstWF E (x.Θ{us}) Γ σ')
    (hα : CvG E Γ G ((Metalean.Expr.const x.ηα us).appList (List.ofFn σ')) ((Metalean.Expr.const x.ηα us).appList (List.ofFn cur)))
    (hr : CvG E Γ G ((Metalean.Expr.const x.ηr us).appList (List.ofFn σ')) ((Metalean.Expr.const x.ηr us).appList (List.ofFn cur)))
    {pr A : Metalean.Expr ζ 0 n} (hpr : E[Γ] ⊢ pr : A)
    (hA : CvG E Γ G A (.app (.app ((Metalean.Expr.const x.ηr us).appList (List.ofFn cur)) ((Metalean.Expr.const x.ηa us).appList (List.ofFn σ')))
      ((Metalean.Expr.const x.ηa us).appList (List.ofFn cur)))) (N : Nat) :
    DcG E Γ G ⟨.wf (x.lab us), 0, N, List.nil, 0, List.ofFn fun a : Fin K => cur (Fin.natAdd 0 a)⟩
      (List.ofFn fun a : Fin K => σ' (Fin.natAdd 0 a)) := by
  have tα := S.tα.instLevel us
  have tr := S.tr.instLevel us
  have ta := S.ta.instLevel us
  have hctx := S.ctx.instLevel us
  obtain ⟨t, ht⟩ := indT (E := E) (x.u{us}) (.succ .zero)
  have tαc := tα.substitution hcur
  have trc : E[Γ] ⊢ ((vapp x.ηr (0 + K)){us}).subst cur : .forallE (((vapp x.ηα (0 + K)){us}).subst cur)
      (.forallE (((vapp x.ηα (0 + K)){us}).subst cur).wk (.sort .zero)) := by
    have h := tr.substitution hcur
    have e : ((vapp x.ηα (0 + K)).wk){us} = ((vapp x.ηα (0 + K)){us}).wk := by simp [Metalean.Expr.wk]
    rw [← Metalean.Expr.wk_subst_lift, ← e]
    exact h
  have hi := (S.ind.instLevel us).substitution hcur
  have e : ((indB.subst (tri (vapp x.ηα (0 + K)) (vapp x.ηr (0 + K)) (vapp x.ηa (0 + K)))){us}).subst cur =
      indW.subst (tri (((vapp x.ηα (0 + K)){us}).subst cur) (.lam (((vapp x.ηα (0 + K)){us}).subst cur) (.sort .zero))
        (((vapp x.ηr (0 + K)){us}).subst cur)) := by
    rw [← indB_subst _ _ _ (((vapp x.ηa (0 + K)){us}).subst cur), Metalean.Expr.instL_subst, Metalean.Expr.subst_subst]
    congr 1
    funext v
    fin_cases v <;> rfl
  rw [e] at hi
  have hC : E[Γ] ⊢ .lam (((vapp x.ηα (0 + K)){us}).subst cur) (.sort .zero) :
      .forallE (((vapp x.ηα (0 + K)){us}).subst cur) (.sort (.succ .zero)) :=
    .lamDF tαc .sortDF .sortDF .sortDF .sortDF
  refine .wf (x.lab us) 0 0 N _ _ _ σ' cur (x.u{us}) (.succ .zero) indW t _ _ pr A (Rc.ofFn_zero_add σ') (Rc.ofFn_zero_add cur)
    hctx hctx hσ' hcur ⟨_, tr⟩ ⟨_, tr⟩ ⟨_, tα⟩ ⟨_, tα⟩ ta ta ?_ ?_ ht ⟨_, (indW_typed _ _).choose_spec⟩ ?_ hi hpr ?_
  · simpa only [WfD.lab, vapp_tm] using hα
  · simpa only [WfD.lab, vapp_tm] using hr
  · have h0 : SubstWF E (.nil : Ctx ζ 0 0 0) Γ Fin.elim0 := fun v => v.elim0
    exact Metalean.SubstEq.extend trc (Metalean.SubstEq.extend hC (Metalean.SubstEq.extend tαc h0))
  · simpa only [WfD.lab, vapp_tm] using hA

/-- **The measure of the member `m` with `K` arguments** in a block of `Ns` members: the structural one, or that of `m.wf`, which is only for a block with one
member. -/
def MeasOK (E : Env ζ) (B : Binds ζ) {ℓ : Nat} (us : Fin ℓ → Metalean.Level 0) (Ns K : Nat) (m : SelfM) (wl : Option (WfLab ζ)) : Prop :=
  match m.wf with
  | none => wl = none
  | some wm => Ns = 1 ∧ ∃ (η : Head ζ (.const .def ℓ)) (x : WfD ζ ℓ K), B m.f = some (.const η) ∧ WfSt E B η wm x ∧ wl = some (x.lab us)

end NaturalModel.E4.Gen
