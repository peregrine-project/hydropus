import Middle.Typed.HeadTr
import Middle.Typed.CmpSrc

/-!
# `<` and `≤`: the heads, the types and the erasure

* `CmpHead σ E B ηs q d c`: the closed terms `q` and `d` are the relation and the instance of the comparison `c`;
* `DecideHead`, `IteHead`: the constants `Decidable.decide` and `ite`;
* `cmp_box`: the λ□ term of the proposition evaluates to `□`; `cmp_bool`: the λ□ term of the instance evaluates to
  the truth value;
* `ev_last1`, `ev_iteL`: `decide` and `ite` in λ□;
* `synT_dec`, `synT_ite`: the types of the two applications.

Counterpart: none.
-/

open Lean hiding Level
open EraseProof EraseProof.Machine AsmNat Pipeline.Spec
open EraseProof.Partial hiding substl_app substl_lambda
open Metalean (Defeq TypeEq EnvWF CtxWF Head Level)
open NaturalModel.SetModel.Real (RParams ErParams Ev substl_closed substl_app substl_lambda substl_bvar substl1
  csubst_substl1 evalHyps_holds)
open NaturalModel.Struct3 (ProofOracle OracleOK erS erS_app boxIf_of_not boxIf_of_pf ν0)
open LM.Glue (lbNum)

namespace Middle.Typed

/-! ## The comparisons in the table -/

/-- What the λ□ term of the instance evaluates to. -/
def Cmp.hv : Cmp → HV
  | .lt => .lt
  | .le => .op ``Nat.ble

/-- The number that is zero when the comparison holds. -/
def Cmp.pr : Cmp → PR
  | .lt => ltP
  | .le => .subP

theorem Cmp.hv_lb (c : Cmp) : c.hv.lb = opLam c.pr .bool := by cases c <;> rfl

theorem Cmp.pr_bnd (c : Cmp) : c.pr.bnd 2 = true := by cases c <;> rfl

theorem Cmp.pr_res (c : Cmp) (x y : Nat) : resOf c.pr .bool x y = .bool (c.f x y) := by
  cases c
  · show NatRes.bool (ltP.den (y :: x :: List.nil) == 0) = .bool (decide (x < y))
    rw [den_lt]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    omega
  · show NatRes.bool (PR.subP.den (y :: x :: List.nil) == 0) = .bool (decide (x ≤ y))
    rw [PR.den_sub]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    omega

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {ηs : Heads ζ}

/-! ## Types -/

/-- The type of a closed function of two arguments has a codomain in a sort other than `Prop`. -/
def npT2 (E : Metalean.Env ζ) (t : Metalean.Expr ζ 0 0) : Bool :=
  match synT E t with
  | some (.forallE _ (.forallE _ Z)) => match synT E Z with
    | some (.sort l) => l.eval ν0 != 0
    | _ => false
  | _ => false

/-- **The application of such a function is no proof.** -/
theorem npT2_sound {pf : ProofOracle ζ} (hE : EnvWF E) (hpf : OracleOK E pf) {t : Metalean.Expr ζ 0 0}
    (h : npT2 E t = true) {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n} {x y X : Metalean.Expr ζ 0 n}
    (hΓ : CtxWF E Γ) (hX : Defeq E Γ (.app (.app t.wkClosed x) y) (.app (.app t.wkClosed x) y) X) :
    pf Γ (.app (.app t.wkClosed x) y) = false := by
  unfold npT2 at h
  split at h
  · rename_i P Q Z hT
    split at h
    · rename_i l hl
      have h0 := synT_subst t (n := n) (fun i => i.elim0) hT
      rw [← wkClosed_eq] at h0
      simp only [Metalean.Expr.subst] at h0
      obtain ⟨σ, h1⟩ : ∃ σ : Metalean.Subst ζ 0 2 n,
          synT E (.app (.app t.wkClosed x) y) = some (Z.subst σ) := by
        simp only [synT, h0, Metalean.Expr.inst, Metalean.Expr.subst, Metalean.Expr.subst_subst]
        exact ⟨_, rfl⟩
      have h2 := synT_sound hE h1 hΓ hX
      obtain ⟨u, hu⟩ := h2.regular
      have h3 := synT_sound hE (synT_subst Z σ hl) hΓ hu
      simp only [Metalean.Expr.subst] at h3
      cases hp : pf Γ (.app (.app t.wkClosed x) y)
      · rfl
      · have h0 := (hpf Γ _ _ _ hΓ h2 h3).1 hp
        simp [h0] at h
    · cases h
  · cases h

/-- The type of `decide` is a function of two arguments to `Bool`. -/
def DecTy (E : Metalean.Env ζ) (ηs : Heads ζ) (t : Metalean.Expr ζ 0 0) : Prop :=
  ∃ P Q, synT E t = some (.forallE P (.forallE Q (tyM ηs .bool)))

theorem synT_dec {t : Metalean.Expr ζ 0 0} (h : DecTy E ηs t) {n : Nat} (x y : Metalean.Expr ζ 0 n) :
    synT E (.app (.app t.wkClosed x) y) = some (tyM ηs .bool) := by
  obtain ⟨P, Q, h⟩ := h
  have h0 := synT_subst t (n := n) (fun i => i.elim0) h
  rw [← wkClosed_eq] at h0
  simp only [Metalean.Expr.subst, tyM_subst] at h0
  simp only [synT, h0, Metalean.Expr.inst, Metalean.Expr.subst, tyM_subst]

/-- The type of `ite` is a function of five arguments whose result is the first. -/
def iteTyB (E : Metalean.Env ζ) (t : Metalean.Expr ζ 0 0) : Bool :=
  match synT E t with
  | some (.forallE _ (.forallE _ (.forallE _ (.forallE _ (.forallE _ (.var v)))))) => v.val == 0
  | _ => false

theorem synT_ite {t : Metalean.Expr ζ 0 0} (h : iteTyB E t = true) (A : STy) {n : Nat}
    (p i x y : Metalean.Expr ζ 0 n) :
    synT E (.app (.app (.app (.app (.app t.wkClosed (tyM ηs A)) p) i) x) y) = some (tyM ηs A) := by
  unfold iteTyB at h
  split at h
  · rename_i S P Q T₁ T₂ v hT
    have hv : v = (⟨0, by omega⟩ : Fin 5) := Fin.ext (by simpa using h)
    subst hv
    -- the application to the type is closed
    have h0 : ∃ P' Q' T₁' T₂', synT E (.app t (tyM ηs A)) =
        some (.forallE P' (.forallE Q' (.forallE T₁' (.forallE T₂' (tyM ηs A))))) := by
      have hz : (Metalean.Subst.id.extend (tyM ηs A : Metalean.Expr ζ 0 0)).lift.lift.lift.lift
          (⟨0, by omega⟩ : Fin 5) = tyM ηs A := by
        show (tyM ηs A : Metalean.Expr ζ 0 0).wk.wk.wk.wk = _
        simp only [tyM_wk]
      simp only [synT, hT, Metalean.Expr.inst, Metalean.Expr.subst]
      exact ⟨_, _, _, _, congrArg (fun z => some (Metalean.Expr.forallE _ (.forallE _ (.forallE _
        (.forallE _ z))))) hz⟩
    obtain ⟨P', Q', T₁', T₂', h0⟩ := h0
    have h1 := synT_subst _ (n := n) (fun i => i.elim0) h0
    rw [← wkClosed_eq, Metalean.Expr.wkClosed_app, tyM_wkClosed] at h1
    simp only [Metalean.Expr.subst, tyM_subst] at h1
    rw [synT, synT, synT, synT, h1]
    simp only [Metalean.Expr.inst, Metalean.Expr.subst, tyM_subst]
  · cases h

/-! ## The heads -/

/-- **`q` is the relation and `d` the instance of the comparison `c`.** -/
structure CmpHead (σ : EvalEnv) (E : Metalean.Env ζ) (B : Binds ζ) (ηs : Heads ζ) (q d : Lean.Expr) (c : Cmp) :
    Prop where
  bq : LBnd 0 q
  bd : LBnd 0 d
  cq : constHeadB B q = true
  cd : constHeadB B d = true
  tq : ∃ t, trH B ηs.N q = some t ∧ npH E B ηs.N q = true
  td : ∃ t, trH B ηs.N d = some t ∧ npH E B ηs.N d = true ∧ npT2 E t = true
  eq : evH q = some .box
  ed : evH d = some c.hv
  sq : propOKB σ q c = true
  sd : srcOp σ d = some c.nm
  decl : decDeclB σ c.o = true

/-- **The constant `Decidable.decide`.** -/
structure DecideHead (σ : EvalEnv) (E : Metalean.Env ζ) (B : Binds ζ) (ηs : Heads ζ)
    (us : List Lean.Level) : Prop where
  const : constHeadB B (.const ``Decidable.decide us) = true
  ty : ∃ t, trH B ηs.N (.const ``Decidable.decide us) = some t ∧ DecTy E ηs t
  src : decHeadB σ us = true

/-- **The constant `ite`.** -/
structure IteHead (σ : EvalEnv) (E : Metalean.Env ζ) (B : Binds ζ) (ηs : Heads ζ)
    (us : List Lean.Level) : Prop where
  const : constHeadB B (.const ``ite us) = true
  ty : ∃ t, trH B ηs.N (.const ``ite us) = some t ∧ iteTyB E t = true
  src : iteOKB σ us = true
  unf : ∃ ci b, σ.unfold? ``ite = some (ci, b)
  nat : σ.isAtom ``Nat = true
  bool : σ.isAtom ``Bool = true

/-- `Nat.le` is an atom. -/
theorem CmpHead.atom {σ : EvalEnv} {q d : Lean.Expr} {c : Cmp} (h : CmpHead σ E B ηs q d c) :
    atomHeadB σ ``Nat.le = true := by
  have := h.sq
  simp only [propOKB, Bool.and_eq_true] at this
  exact this.1.2

/-! ## Evaluation in λ□ -/

variable {fb : Bool} {ρ : RParams}

/-- β at a λ under a substitution by closed values. -/
theorem ev_lamS {δ : List LBTerm} (hδ : ∀ t ∈ δ, closedn 0 t = true) {f a x b r : LBTerm}
    (hf : Ev ρ f (substl δ (.lambda .anon b))) (ex : Ev ρ a x) (hx : closedn 0 x = true)
    (h : Ev ρ (substl (x :: δ) b) r) : Ev ρ (.app f a) r := by
  rw [substl_lambda] at hf
  refine NaturalModel.SetModel.Real.Ev.beta hf ex ?_
  rw [csubst_substl1 hx δ _ hδ]
  exact h

theorem ev_lamSelf (δ : List LBTerm) (b : LBTerm) :
    Ev ρ (substl δ (.lambda .anon b)) (substl δ (.lambda .anon b)) := by
  rw [substl_lambda]
  exact .atom rfl

/-- The function that returns its second argument. -/
theorem ev_last1 {f a b x y : LBTerm} (hf : Ev ρ f (lastL 1)) (ex : Ev ρ a x) (hx : closedn 0 x = true)
    (ey : Ev ρ b y) (hy : closedn 0 y = true) (hv : Ev ρ y y) : Ev ρ (.app (.app f a) b) y := by
  have h1 : ∀ t ∈ x :: List.nil, closedn 0 t = true := by simpa using hx
  have h2 : ∀ t ∈ y :: x :: List.nil, closedn 0 t = true := by simpa using ⟨hy, hx⟩
  refine ev_lamS h1 (ev_lamS (δ := List.nil) (by simp) hf ex hx (ev_lamSelf _ _)) ey hy ?_
  rw [substl_bvar _ _ h2 (by simp)]
  exact hv

/-- **`ite` in λ□** returns the value of the branch. -/
theorem ev_iteL (hL : LamOK fb ρ) (hb : fb = true) (b : Bool) {f a₁ a₂ a₃ a₄ a₅ x₁ x₂ x₄ x₅ : LBTerm}
    (hf : Ev ρ f iteL) (e₁ : Ev ρ a₁ x₁) (c₁ : closedn 0 x₁ = true) (e₂ : Ev ρ a₂ x₂)
    (c₂ : closedn 0 x₂ = true) (e₃ : Ev ρ a₃ (lbBool b)) (e₄ : Ev ρ a₄ x₄) (c₄ : closedn 0 x₄ = true)
    (v₄ : Ev ρ x₄ x₄) (e₅ : Ev ρ a₅ x₅) (c₅ : closedn 0 x₅ = true) (v₅ : Ev ρ x₅ x₅) :
    Ev ρ (.app (.app (.app (.app (.app f a₁) a₂) a₃) a₄) a₅) (if b then x₄ else x₅) := by
  have g₁ : ∀ t ∈ x₁ :: List.nil, closedn 0 t = true := List.forall_mem_cons.2 ⟨c₁, by simp⟩
  have g₂ : ∀ t ∈ x₂ :: x₁ :: List.nil, closedn 0 t = true := List.forall_mem_cons.2 ⟨c₂, g₁⟩
  have g₃ : ∀ t ∈ lbBool b :: x₂ :: x₁ :: List.nil, closedn 0 t = true :=
    List.forall_mem_cons.2 ⟨rfl, g₂⟩
  have g₄ : ∀ t ∈ x₄ :: lbBool b :: x₂ :: x₁ :: List.nil, closedn 0 t = true :=
    List.forall_mem_cons.2 ⟨c₄, g₃⟩
  have g₅ : ∀ t ∈ x₅ :: x₄ :: lbBool b :: x₂ :: x₁ :: List.nil, closedn 0 t = true :=
    List.forall_mem_cons.2 ⟨c₅, g₄⟩
  refine ev_lamS g₄ (ev_lamS g₃ (ev_lamS g₂ (ev_lamS g₁ (ev_lamS (δ := List.nil) (by simp) hf e₁ c₁
    (ev_lamSelf _ _)) e₂ c₂ (ev_lamSelf _ _)) e₃ rfl (ev_lamSelf _ _)) e₄ c₄ (ev_lamSelf _ _)) e₅ c₅ ?_
  rw [substl_caseB, substl_bvar _ _ g₅ (by simp), substl_bvar _ _ g₅ (by simp), substl_bvar _ _ g₅ (by simp)]
  refine hL.case hb b (hL.bool hb b) ?_
  cases b
  · exact v₅
  · exact v₄

/-- **The λ□ term of an operation at terms that evaluate to numbers** (`opLam_ev`). -/
theorem opLam_app (hL : LamOK fb ρ) {t : PR} (h : t.bnd 2 = true) {r : OpRes} (hb : r = .bool → fb = true)
    {f a b : LBTerm} {x y : Nat} (hf : Ev ρ f (opLam t r)) (ea : Ev ρ a (lbNum x)) (eb : Ev ρ b (lbNum y)) :
    Ev ρ (.app (.app f a) b) (resL (resOf t r x y)) := by
  obtain ⟨f1, y1, e1, e2, e3⟩ := (evalHyps_holds.appSplit _ _ _).1 (opLam_ev hL h hb x y)
  obtain ⟨f2, x1, e4, e5, e6⟩ := (evalHyps_holds.appSplit _ _ _).1 e1
  obtain rfl := (hL.numF y).2 _ e2
  obtain rfl := (hL.numF x).2 _ e5
  have e7 : f2 = opLam t r := NaturalModel.SetModel.Real.Ev.det e4 (.atom rfl)
  subst e7
  exact (evalHyps_holds.appSplit _ _ _).2
    ⟨f1, _, (evalHyps_holds.appSplit _ _ _).2 ⟨_, _, hf, ea, e6⟩, eb, e3⟩

/-! ## The erasure of the proposition and of the instance -/

variable {Ep : ErParams ζ} {pf : ProofOracle ζ}

/-- A typed constant of the table that is no proof is erased to the term of the table. -/
theorem erS_constH (hL : LamOK fb ρ) (hE : EnvWF E) (hEp : EpOKO E B Ep pf ηs) (hpf : OracleOK E pf)
    (hlev : LevOK E ηs) {h : Lean.Expr} {t0 : Metalean.Expr ζ 0 0} {v : HV} (h1 : trH B ηs.N h = some t0)
    (h2 : evH h = some v) (h3 : npH E B ηs.N h = true) {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n}
    {X : Metalean.Expr ζ 0 n} (hΓ : CtxWF E Γ) (hX : Defeq E Γ t0.wkClosed t0.wkClosed X)
    (hp : pf Γ t0.wkClosed = false) :
    closedn 0 (erS Ep pf Γ t0.wkClosed) = true ∧ Ev ρ (erS Ep pf Γ t0.wkClosed) v.lb := by
  obtain ⟨w, hw, ew⟩ := evH_sound hL h2
  rw [erS_head hE hEp hpf hlev h1 hw h3 hΓ hX (.inr hp)]
  exact ⟨lbH_closed hw, ew⟩

/-- **The proposition is erased to a term that evaluates to `□`.** -/
theorem cmp_box (hL : LamOK fb ρ) (hE : EnvWF E) (hEp : EpOKO E B Ep pf ηs) (hpf : OracleOK E pf)
    (hlev : LevOK E ηs) {h : Lean.Expr} {t0 : Metalean.Expr ζ 0 0} (h1 : trH B ηs.N h = some t0)
    (h2 : evH h = some .box) (h3 : npH E B ηs.N h = true) {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n}
    {a b X : Metalean.Expr ζ 0 n} {δ : List LBTerm} {aw bw : LBTerm} (hΓ : CtxWF E Γ)
    (hX : Defeq E Γ (.app (.app t0.wkClosed a) b) (.app (.app t0.wkClosed a) b) X)
    (ea : Ev ρ (substl δ (erS Ep pf Γ a)) aw) (eb : Ev ρ (substl δ (erS Ep pf Γ b)) bw) :
    Ev ρ (substl δ (erS Ep pf Γ (.app (.app t0.wkClosed a) b))) .box := by
  cases hp : pf Γ (.app (.app t0.wkClosed a) b) with
  | true =>
    rw [erS_app, boxIf_of_pf hp, substl_closed _ _ rfl]
    exact .atom rfl
  | false =>
    obtain ⟨_, _, hY, -, -⟩ := hX.app_inv
    obtain ⟨_, _, hZ, -, -⟩ := hY.app_inv
    have hp1 := pf_head hpf hΓ hX hp
    have hp2 := pf_head hpf hΓ hY hp1
    obtain ⟨hc, he⟩ := erS_constH hL hE hEp hpf hlev h1 h2 h3 hΓ hZ hp2
    rw [erS_app, boxIf_of_not hp, erS_app, boxIf_of_not hp1, substl_app, substl_app, substl_closed _ _ hc]
    exact .box (.box he ea) eb

/-- **The instance is erased to a term that evaluates to the truth value.** -/
theorem cmp_bool (hL : LamOK fb ρ) (hb : fb = true) (hE : EnvWF E) (hEp : EpOKO E B Ep pf ηs)
    (hpf : OracleOK E pf) (hlev : LevOK E ηs) {h : Lean.Expr} {t0 : Metalean.Expr ζ 0 0} {c : Cmp}
    (h1 : trH B ηs.N h = some t0) (h2 : evH h = some c.hv) (h3 : npH E B ηs.N h = true)
    (h4 : npT2 E t0 = true) {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n} {a b X : Metalean.Expr ζ 0 n}
    {δ : List LBTerm} {x y : Nat} (hΓ : CtxWF E Γ)
    (hX : Defeq E Γ (.app (.app t0.wkClosed a) b) (.app (.app t0.wkClosed a) b) X)
    (ea : Ev ρ (substl δ (erS Ep pf Γ a)) (lbNum x)) (eb : Ev ρ (substl δ (erS Ep pf Γ b)) (lbNum y)) :
    Ev ρ (substl δ (erS Ep pf Γ (.app (.app t0.wkClosed a) b))) (lbBool (c.f x y)) := by
  have hp := npT2_sound hE hpf h4 hΓ hX
  obtain ⟨_, _, hY, -, -⟩ := hX.app_inv
  obtain ⟨_, _, hZ, -, -⟩ := hY.app_inv
  have hp1 := pf_head hpf hΓ hX hp
  have hp2 := pf_head hpf hΓ hY hp1
  obtain ⟨hc, he⟩ := erS_constH hL hE hEp hpf hlev h1 h2 h3 hΓ hZ hp2
  rw [erS_app, boxIf_of_not hp, erS_app, boxIf_of_not hp1, substl_app, substl_app, substl_closed _ _ hc]
  rw [Cmp.hv_lb] at he
  have := opLam_app hL c.pr_bnd (fun _ => hb) he ea eb
  rw [c.pr_res] at this
  exact this

/-- The Metalean type of a simple type is erased to `□`. -/
theorem erS_tyM (A : STy) {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n} : erS Ep pf Γ (tyM ηs A) = .box := by
  cases A with
  | nat => rw [tyM, EraseProof.Machine.Iface15.natM, erS]
  | bool => rw [tyM, boolM, erS]
  | arr => rw [tyM, erS]

end

end Middle.Typed
