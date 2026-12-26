import NaturalModel.RealElim
import NaturalModel.DispSet
import EraseProof.TargetLift
import EraseProof.Test.LBEval

open Metalean.OldSet

/-!
# Erasure parameters and interpretations for the realizability display

Closing substitutions on λ□ terms (`substl_app`, `substl_lambda`, `substl_bvar`,
`csubst_substl1`). `ErParams` gives the λ□ erasure of the constants, constructors and recursors of
the global environment, and `ErParams.Closed` says that these erasures are closed. `RInterp` is a
realizability interpretation: a displayed interpretation with the realizers of displayed
valuations and their extension relation.

`EvalHyps.appSplit` (the evaluation of an application is the evaluation of the application of the
values of function and argument) holds (`evalHyps_holds`), by `LBEval.idem` and
`Test.LBEval.deterministic`.
-/

namespace NaturalModel.SetModel.Real

open Metalean ZFSet EraseProof

universe u

variable (ρ : RParams)

/-! ## λ□ facts -/

/-- `v` evaluates to itself and only to itself. -/
def Final (v : LBTerm) : Prop := Ev ρ v v ∧ ∀ w, Ev ρ v w → w = v

theorem mkApps_eq_of_notApp {t : LBTerm} (ht : ∀ p q, t ≠ .app p q) :
    ∀ (args : List LBTerm) (h : LBTerm), mkApps h args = t → args = [] ∧ h = t
  | [], _, e => ⟨rfl, e⟩
  | a :: as, h, e => by
    obtain ⟨_, e'⟩ := mkApps_eq_of_notApp ht as (.app h a) e
    exact absurd e'.symm (ht h a)

theorem final_box : Final ρ .box := by
  refine ⟨LBEval.atom (by simp [lbAtom]), fun w h => ?_⟩
  unfold Ev at h
  cases h <;> rfl

theorem final_lambda (na : BinderName) (b : LBTerm) : Final ρ (.lambda na b) := by
  refine ⟨LBEval.atom (by simp [lbAtom]), fun w h => ?_⟩
  unfold Ev at h
  cases h <;> rfl

/-- β with a final argument, both directions. -/
theorem ev_app_lambda {na : BinderName} {b w r : LBTerm} (hw : Final ρ w) :
    Ev ρ (.app (.lambda na b) w) r ↔ Ev ρ (csubst w 0 b) r := by
  constructor
  · intro h
    unfold Ev at h
    have hl := (final_lambda ρ na b).2
    cases h with
    | box hf _ => cases hl _ hf
    | beta hf ha hr =>
      cases hl _ hf
      rw [hw.2 _ ha] at hr
      exact hr
    | fix _ hf _ _ _ =>
      obtain ⟨_, e⟩ := mkApps_eq_of_notApp (t := .lambda na b) (fun _ _ h => LBTerm.noConfusion h) _ _ (hl _ hf)
      cases e
    | fixValue _ hf _ _ _ =>
      obtain ⟨_, e⟩ := mkApps_eq_of_notApp (t := .lambda na b) (fun _ _ h => LBTerm.noConfusion h) _ _ (hl _ hf)
      cases e
    | fix' _ hf _ _ _ => cases hl _ hf
    | construct _ _ hf _ _ =>
      obtain ⟨_, e⟩ := mkApps_eq_of_notApp (t := .lambda na b) (fun _ _ h => LBTerm.noConfusion h) _ _ (hl _ hf)
      cases e
    | appCong hf hc _ =>
      cases hl _ hf
      simp [isLambdaT] at hc
    | atom ha => simp [lbAtom] at ha
  · intro h
    exact LBEval.beta (LBEval.atom (by simp [lbAtom])) hw.1 h

/-! ## Closing substitutions -/

theorem substl_box : ∀ σ : List LBTerm, substl σ .box = .box
  | [] => rfl
  | _ :: σ => substl_box σ

theorem substl_app : ∀ (σ : List LBTerm) (f a : LBTerm),
    substl σ (.app f a) = .app (substl σ f) (substl σ a)
  | [], _, _ => rfl
  | _ :: σ, _, _ => substl_app σ _ _

/-- Closing substitution under one binder. -/
def substl1 (σ : List LBTerm) (b : LBTerm) : LBTerm := σ.foldl (fun b t => csubst t 1 b) b

theorem substl_lambda : ∀ (σ : List LBTerm) (na : BinderName) (b : LBTerm),
    substl σ (.lambda na b) = .lambda na (substl1 σ b)
  | [], _, _ => rfl
  | _ :: σ, na, _ => substl_lambda σ na _

theorem substl_closed : ∀ (σ : List LBTerm) (t : LBTerm), closedn 0 t = true → substl σ t = t
  | [], _, _ => rfl
  | s :: σ, t, h => by
    show substl σ (csubst s 0 t) = t
    rw [TargetSubst.csubst_closedn s t 0 0 h (Nat.le_refl _)]
    exact substl_closed σ t h

theorem substl_bvar : ∀ (σ : List LBTerm) (j : Nat), (∀ t ∈ σ, closedn 0 t = true) →
    (hj : j < σ.length) → substl σ (.bvar j) = σ[j]
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | s :: σ, 0, hσ, _ => by
    show substl σ (csubst s 0 (.bvar 0)) = s
    simp only [csubst, if_pos rfl]
    exact substl_closed σ s (hσ s List.mem_cons_self)
  | s :: σ, j + 1, hσ, hj => by
    show substl σ (csubst s 0 (.bvar (j + 1))) = _
    simp only [csubst, if_neg (Nat.succ_ne_zero j).symm, if_pos (Nat.succ_pos j),
      Nat.add_sub_cancel]
    exact substl_bvar σ j (fun t ht => hσ t (List.mem_cons_of_mem _ ht))
      (Nat.lt_of_succ_lt_succ hj)

/-- The substitution lemma for the `λ` case: substituting a closed argument for the bound
variable of a closed-under-`σ` body is closing with the extended substitution. -/
theorem csubst_substl1 {w : LBTerm} (hw : closedn 0 w = true) :
    ∀ (σ : List LBTerm) (b : LBTerm), (∀ t ∈ σ, closedn 0 t = true) →
      csubst w 0 (substl1 σ b) = substl (w :: σ) b
  | [], _, _ => rfl
  | s :: σ, b, hσ => by
    show csubst w 0 (substl1 σ (csubst s 1 b)) = substl σ (csubst s 0 (csubst w 0 b))
    rw [csubst_substl1 hw σ _ (fun t ht => hσ t (List.mem_cons_of_mem _ ht))]
    show substl σ (csubst w 0 (csubst s 1 b)) = _
    rw [TargetSubst.csubst_comm (hσ s List.mem_cons_self) hw b 0 0 (Nat.le_refl _)]

/-! ## Erasure of Metalean terms -/

variable {ζ : Sigs}

/-- The erasure of the global environment's entries. -/
structure ErParams (ζ : Sigs) where
  cst : ∀ {kind : ConstKind} {nl : Nat}, Head ζ (.const kind nl) → LBTerm
  ctor : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Nat → Nat → List LBTerm → LBTerm
  recr : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Nat → List LBTerm → LBTerm → LBTerm

/-- Inlining of `let`: `zn (let x := v; e) = (zn e)[zn v / x]` (structural). -/
def zn : {n : Nat} → Expr ζ 0 n → Expr ζ 0 n
  | _, .var v => .var v
  | _, .sort l => .sort l
  | _, .const η ls => .const η ls
  | _, .ind η s ls ps is => .ind η s ls (fun i => zn (ps i)) (fun i => zn (is i))
  | _, .ctor η s c ls ps fds recFds =>
    .ctor η s c ls (fun i => zn (ps i)) (fun i => zn (fds i)) (fun i => zn (recFds i))
  | _, .recr η s ls u ps ms mins is maj =>
    .recr η s ls u (fun i => zn (ps i)) (fun s => zn (ms s)) (fun s c => zn (mins s c))
      (fun i => zn (is i)) (zn maj)
  | _, .quot η l α r => .quot η l (zn α) (zn r)
  | _, .quotMk η l α r a => .quotMk η l (zn α) (zn r) (zn a)
  | _, .quotLift η l₁ l₂ α r β f h a =>
    .quotLift η l₁ l₂ (zn α) (zn r) (zn β) (zn f) (zn h) (zn a)
  | _, .quotInd η l α r β f a => .quotInd η l (zn α) (zn r) (zn β) (zn f) (zn a)
  | _, .app f a => .app (zn f) (zn a)
  | _, .lam A b => .lam (zn A) (zn b)
  | _, .forallE A B => .forallE (zn A) (zn B)
  | _, .letE _ v b => (zn b).inst (zn v)

/-- `zn` commutes with substitutions of variables for variables. -/
theorem zn_subst_vars : ∀ {m n : Nat} (e : Expr ζ 0 m) (σ : Subst ζ 0 m n),
    (∀ v, ∃ w, σ v = .var w) → zn (e.subst σ) = (zn e).subst σ := by
  intro m n e σ hσ
  induction e generalizing n with
  | var v => obtain ⟨w, hw⟩ := hσ v; simp [zn, hw]
  | lam A b ihA ihb =>
    have hl : ∀ v, ∃ w, σ.lift v = .var w := by
      intro v
      unfold Subst.lift
      split
      · obtain ⟨w, hw⟩ := hσ ⟨v.val, by assumption⟩
        exact ⟨_, by rw [hw]; rfl⟩
      · exact ⟨_, rfl⟩
    simp [zn, ihA σ hσ, ihb σ.lift hl]
  | forallE A B ihA ihB =>
    have hl : ∀ v, ∃ w, σ.lift v = .var w := by
      intro v
      unfold Subst.lift
      split
      · obtain ⟨w, hw⟩ := hσ ⟨v.val, by assumption⟩
        exact ⟨_, by rw [hw]; rfl⟩
      · exact ⟨_, rfl⟩
    simp [zn, ihA σ hσ, ihB σ.lift hl]
  | letE t v b iht ihv ihb =>
    have hl : ∀ v, ∃ w, σ.lift v = .var w := by
      intro v
      unfold Subst.lift
      split
      · obtain ⟨w, hw⟩ := hσ ⟨v.val, by assumption⟩
        exact ⟨_, by rw [hw]; rfl⟩
      · exact ⟨_, rfl⟩
    simp only [Expr.subst, zn]
    rw [ihb σ.lift hl, ihv σ hσ, Expr.inst_subst]
  | _ => simp_all [zn]

theorem zn_wk {n : Nat} (e : Expr ζ 0 n) : zn e.wk = (zn e).wk := by
  rw [← Expr.subst_wk, ← Expr.subst_wk]
  exact zn_subst_vars e _ fun v => ⟨_, rfl⟩

/-- `zn` commutes with substitution. -/
theorem zn_subst : ∀ {m n : Nat} (e : Expr ζ 0 m) (σ : Subst ζ 0 m n),
    zn (e.subst σ) = (zn e).subst (fun v => zn (σ v)) := by
  intro m n e σ
  have hl : ∀ {m n : Nat} (σ : Subst ζ 0 m n),
      (fun v => zn (σ.lift v)) = Subst.lift (fun v => zn (σ v)) := by
    intro m n σ
    funext v
    unfold Subst.lift
    split
    · exact zn_wk _
    · rfl
  induction e generalizing n with
  | var v => rfl
  | lam A b ihA ihb => simp only [Expr.subst, zn, ihA, ihb, hl]
  | forallE A B ihA ihB => simp only [Expr.subst, zn, ihA, ihB, hl]
  | letE t v b iht ihv ihb =>
    simp only [Expr.subst, zn]
    rw [ihb, ihv, hl, Expr.inst_subst]
  | _ => simp_all [zn]

/-- `zn` turns `ζ`-redexes into their contracta: `zn (let x := v; e) = zn (e[v/x])`. -/
theorem zn_letE {n : Nat} (t v : Expr ζ 0 n) (e : Expr ζ 0 (n + 1)) :
    zn (.letE t v e) = zn (e.inst v) := by
  show (zn e).inst (zn v) = zn (e.subst (Subst.id.extend v))
  rw [zn_subst]
  unfold Expr.inst
  congr 1
  funext w
  cases w using Fin.lastCases with
  | last => simp
  | cast w => simp [Subst.id, zn]

/-- Erasure of let-free Metalean terms (level-`0` universe parameters). -/
def erCore (Ep : ErParams ζ) : {n : Nat} → Expr ζ 0 n → LBTerm
  | n, .var v => .bvar (n - 1 - v.val)
  | _, .sort _ => .box
  | _, .const η _ => Ep.cst η
  | _, .ind .. => .box
  | _, .ctor η s c _ _ fds recFds =>
    Ep.ctor η s.val c.val (List.ofFn (fun f => erCore Ep (fds f)) ++ List.ofFn (fun f => erCore Ep (recFds f)))
  | _, .recr η s _ _ _ _ mins _ maj =>
    Ep.recr η s.val (List.flatten (List.ofFn fun s => List.ofFn fun c => erCore Ep (mins s c)))
      (erCore Ep maj)
  | _, .quot .. => .box
  | _, .quotMk _ _ _ _ a => erCore Ep a
  | _, .quotLift _ _ _ _ _ _ f _ a => .app (erCore Ep f) (erCore Ep a)
  | _, .quotInd _ _ _ _ _ f a => .app (erCore Ep f) (erCore Ep a)
  | _, .app f a => .app (erCore Ep f) (erCore Ep a)
  | _, .lam _ b => .lambda .anon (erCore Ep b)
  | _, .forallE .. => .box
  | _, .letE _ v b => .letIn .anon (erCore Ep v) (erCore Ep b)

/-- **Erasure of Metalean terms**: inline `let`, then erase. -/
def er (Ep : ErParams ζ) {n : Nat} (t : Expr ζ 0 n) : LBTerm := erCore Ep (zn t)

/-! ## Interpretations and their laws -/

/-- `w` realises the set `z` at `T` (membership included). -/
def RlZ {ℓ : Nat} {A : SU.{u} ℓ} (T : RTy A) (z : ZFSet.{u}) (w : LBTerm) : Prop :=
  ∃ h : z ∈ A.1, Rl T ⟨z, h⟩ w

/-- `t` evaluates, and every result realises `z` at `T`. -/
def CompZ {ℓ : Nat} {A : SU.{u} ℓ} (T : RTy A) (z : ZFSet.{u}) (t : LBTerm) : Prop :=
  (∃ w, Ev ρ t w) ∧ ∀ w, Ev ρ t w → RlZ T z w

/-- The property of λ□ evaluation used by the application case. -/
structure EvalHyps : Prop where
  appSplit : ∀ F A r, Ev ρ (.app F A) r ↔ ∃ wf wa, Ev ρ F wf ∧ Ev ρ A wa ∧ Ev ρ (.app wf wa) r

variable {ε : Atom ζ 0 → ZFSet.{u}}

/-- A realizability interpretation: a displayed interpretation of `realDisp` with the realizers
of displayed valuations and the extension relation of displayed valuations. -/
structure RInterp (ρ : RParams) (ε : Atom ζ 0 → ZFSet.{u}) extends
    DispInterp (realDisp.{u} ρ) ε where
  /-- The realizers of a displayed valuation, innermost variable first. -/
  rzs : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → ZFSet.{u}}, ctx Γ γ → List LBTerm
  /-- `γd'` extends `γd` by the realizer `w` of `x`. -/
  Ext : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → ZFSet.{u}} (A : Expr ζ 0 n), ctx Γ γ →
    (x : ZFSet.{u}) → LBTerm → ctx (Γ.snoc A) (Fin.snoc (α := fun _ => ZFSet.{u}) γ x) → Prop

variable {ρ} (I : RInterp ρ ε)

/-- The displayed type of a type expression, as an `RTy`. -/
abbrev RInterp.rty {n : Nat} (Γ : Ctx ζ 0 0 n) (γ : Fin n → ZFSet.{u}) (γd : I.ctx Γ γ)
    (A : Expr ζ 0 n) (ℓ : Nat) (h : ε[![]; γ]⟦A⟧ ∈ S_ ℓ) : RTy (⟨_, h⟩ : SU.{u} ℓ) :=
  I.ty Γ γ γd A ℓ h

/-- The laws of a realizability interpretation used by the case lemmas. -/
structure RLaws (E : Env ζ) : Prop where
  final : ∀ {n} (Γ : Ctx ζ 0 0 n) γ (γd : I.ctx Γ γ) A ℓ h z w, ε[![]] ⊨ γ : Γ →
    RlZ (I.rty Γ γ γd A ℓ h) z w → Final ρ w ∧ closedn 0 w = true
  ctxClosed : ∀ {n} (Γ : Ctx ζ 0 0 n) γ (γd : I.ctx Γ γ), ∀ t ∈ I.rzs γd, closedn 0 t = true
  ctxLen : ∀ {n} (Γ : Ctx ζ 0 0 n) γ (γd : I.ctx Γ γ), (I.rzs γd).length = n
  var : ∀ {n} (Γ : Ctx ζ 0 0 n) γ (γd : I.ctx Γ γ) (v : Fin n) ℓ h, ε[![]] ⊨ γ : Γ →
    ∀ hj : n - 1 - v.val < (I.rzs γd).length,
      RlZ (I.rty Γ γ γd (Γ.get v) ℓ h) (γ v) ((I.rzs γd)[n - 1 - v.val])
  sort : ∀ {n} (Γ : Ctx ζ 0 0 n) γ (γd : I.ctx Γ γ) l ℓ h z, ε[![]] ⊨ γ : Γ →
    z ∈ ε[![]; γ]⟦.sort l⟧ → RlZ (I.rty Γ γ γd (.sort l) ℓ h) z .box
  ext : ∀ {n} (Γ : Ctx ζ 0 0 n) γ (γd : I.ctx Γ γ) A x w γd', I.Ext A γd x w γd' →
    I.rzs γd' = w :: I.rzs γd
  pi : ∀ {n} (Γ : Ctx ζ 0 0 n) γ (γd : I.ctx Γ γ) (A : Expr ζ 0 n) (B : Expr ζ 0 (n + 1)) ℓ h f v,
    ε[![]] ⊨ γ : Γ → (RlZ (I.rty Γ γ γd (.forallE A B) ℓ h) f v ↔
      (f ∈ ε[![]; γ]⟦.forallE A B⟧ ∧ Final ρ v ∧ closedn 0 v = true ∧
        ∀ ℓA hA x w, RlZ (I.rty Γ γ γd A ℓA hA) x w →
          ∀ γd', I.Ext A γd x w γd' → ∀ ℓB hB,
            CompZ ρ (I.rty (Γ.snoc A) (Fin.snoc (α := fun _ => ZFSet.{u}) γ x) γd' B ℓB hB) (Aczel.app f x) (.app v w)))
  inst : ∀ {n} (Γ : Ctx ζ 0 0 n) γ (γd : I.ctx Γ γ) (A : Expr ζ 0 n) (B : Expr ζ 0 (n + 1))
    (a : Expr ζ 0 n) ℓA hA ℓ h w, ε[![]] ⊨ γ : Γ →
    RlZ (I.rty Γ γ γd A ℓA hA) (ε[![]; γ]⟦a⟧) w →
      ∃ γd', I.Ext A γd (ε[![]; γ]⟦a⟧) w γd' ∧ ∀ ℓB hB z r,
        (RlZ (I.rty Γ γ γd (B.inst a) ℓ h) z r ↔
          RlZ (I.rty (Γ.snoc A) (Fin.snoc (α := fun _ => ZFSet.{u}) γ (ε[![]; γ]⟦a⟧)) γd' B ℓB hB) z r)
  extEx : ∀ {n} (Γ : Ctx ζ 0 0 n) γ (γd : I.ctx Γ γ) (A : Expr ζ 0 n) ℓA hA x w, ε[![]] ⊨ γ : Γ →
    RlZ (I.rty Γ γ γd A ℓA hA) x w → ∃ γd', I.Ext A γd x w γd'
  wk : ∀ {n} (Γ : Ctx ζ 0 0 n) γ (γd : I.ctx Γ γ) (A B : Expr ζ 0 n) x w γd', I.Ext A γd x w γd' →
    ∀ ℓ h h' z r, ε[![]] ⊨ γ : Γ →
      (RlZ (I.rty (Γ.snoc A) (Fin.snoc (α := fun _ => ZFSet.{u}) γ x) γd' B.wk ℓ h) z r ↔
        RlZ (I.rty Γ γ γd B ℓ h') z r)
  quot : ∀ {n} (Γ : Ctx ζ 0 0 n) γ (γd : I.ctx Γ γ) (η : Head ζ .quot) (l : Level 0)
    (α r : Expr ζ 0 n) ℓ h q v, ε[![]] ⊨ γ : Γ →
      (RlZ (I.rty Γ γ γd (.quot η l α r) ℓ h) q v ↔
        ∃ ℓA hA x, RlZ (I.rty Γ γ γd α ℓA hA) x v ∧
          q = ε (.quotMk η l (ε[![]; γ]⟦α⟧) (ε[![]; γ]⟦r⟧) x))
  quotInst : ∀ {n} (Γ : Ctx ζ 0 0 n) γ (γd : I.ctx Γ γ) (η : Head ζ .quot) (l : Level 0)
    (α r β a : Expr ζ 0 n) x w γd', ε[![]] ⊨ γ : Γ →
    ε[![]; γ]⟦a⟧ = ε (.quotMk η l (ε[![]; γ]⟦α⟧) (ε[![]; γ]⟦r⟧) x) → I.Ext α γd x w γd' →
    ∀ ℓ h h' z r', (RlZ (I.rty (Γ.snoc α) (Fin.snoc (α := fun _ => ZFSet.{u}) γ x) γd'
        (.app β.wk (Quot.minorQuotMk η l α r)) ℓ h) z r' ↔
      RlZ (I.rty Γ γ γd (.app β a) ℓ h') z r')
  conv : ∀ {n} (Γ : Ctx ζ 0 0 n) (A B : Expr ζ 0 n) l, E[Γ] ⊢ A ≡ B : .sort l →
    ∀ γ (γd : I.ctx Γ γ) ℓ h h' z r, ε[![]] ⊨ γ : Γ →
      (RlZ (I.rty Γ γ γd A ℓ h) z r ↔ RlZ (I.rty Γ γ γd B ℓ h') z r)

/-- `appSplit` holds: by inversion of the application rules of `LBEval`, `LBEval.idem` (results
evaluate to themselves) and `Test.LBEval.deterministic` (`eval_deterministic`). -/
theorem evalHyps_holds : EvalHyps ρ := by
  refine ⟨fun F A r => ⟨fun h => ?_, fun ⟨wf, wa, hf, ha, hr⟩ => ?_⟩⟩
  · unfold Ev at h
    cases h with
    | box hf ha => exact ⟨_, _, hf, ha, .box hf.idem ha.idem⟩
    | beta hf ha hr => exact ⟨_, _, hf, ha, .beta hf.idem ha.idem hr⟩
    | fix hg hf ha hu hr => exact ⟨_, _, hf, ha, .fix hg hf.idem ha.idem hu hr⟩
    | fixValue hg hf ha hu hlt => exact ⟨_, _, hf, ha, .fixValue hg hf.idem ha.idem hu hlt⟩
    | fix' hg hf hu ha hr => exact ⟨_, _, hf, ha, .fix' hg hf.idem hu ha.idem hr⟩
    | construct hb hl hf hlt ha => exact ⟨_, _, hf, ha, .construct hb hl hf.idem hlt ha.idem⟩
    | appCong hf hc ha => exact ⟨_, _, hf, ha, .appCong hf.idem hc ha.idem⟩
    | atom h => simp [lbAtom] at h
  · unfold Ev at hf ha hr ⊢
    cases hr with
    | box hf' ha' =>
      obtain rfl := Test.LBEval.deterministic hf.idem hf'
      obtain rfl := Test.LBEval.deterministic ha.idem ha'
      exact .box hf ha
    | beta hf' ha' hr' =>
      obtain rfl := Test.LBEval.deterministic hf.idem hf'
      obtain rfl := Test.LBEval.deterministic ha.idem ha'
      exact .beta hf ha hr'
    | fix hg hf' ha' hu hr' =>
      obtain rfl := Test.LBEval.deterministic hf.idem hf'
      obtain rfl := Test.LBEval.deterministic ha.idem ha'
      exact .fix hg hf ha hu hr'
    | fixValue hg hf' ha' hu hlt =>
      obtain rfl := Test.LBEval.deterministic hf.idem hf'
      obtain rfl := Test.LBEval.deterministic ha.idem ha'
      exact .fixValue hg hf ha hu hlt
    | fix' hg hf' hu ha' hr' =>
      obtain rfl := Test.LBEval.deterministic hf.idem hf'
      obtain rfl := Test.LBEval.deterministic ha.idem ha'
      exact .fix' hg hf hu ha hr'
    | construct hb hl hf' hlt ha' =>
      obtain rfl := Test.LBEval.deterministic hf.idem hf'
      obtain rfl := Test.LBEval.deterministic ha.idem ha'
      exact .construct hb hl hf hlt ha
    | appCong hf' hc ha' =>
      obtain rfl := Test.LBEval.deterministic hf.idem hf'
      obtain rfl := Test.LBEval.deterministic ha.idem ha'
      exact .appCong hf hc ha
    | atom h => simp [lbAtom] at h

variable (Ep : ErParams ζ)

/-- **The realizability judgement.** -/
def RJ {n : Nat} (Γ : Ctx ζ 0 0 n) (t A : Expr ζ 0 n) : Prop :=
  ∀ (γ : Fin n → ZFSet.{u}), ε[![]] ⊨ γ : Γ → ∀ (γd : I.ctx Γ γ) (ℓ : Nat)
    (hA : ε[![]; γ]⟦A⟧ ∈ S_ ℓ), ε[![]; γ]⟦t⟧ ∈ ε[![]; γ]⟦A⟧ →
    CompZ ρ (I.rty Γ γ γd A ℓ hA) (ε[![]; γ]⟦t⟧) (substl (I.rzs γd) (er Ep t))

/-- Erasure keeps terms closed. -/
def ErClosed : Prop := ∀ {n : Nat} (t : Expr ζ 0 n), closedn n (er Ep t) = true

/-- Closedness of the erasures of the environment's entries. -/
structure ErParams.Closed (Ep : ErParams ζ) : Prop where
  cst : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)), closedn 0 (Ep.cst η) = true
  ctor : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s c k : Nat) (args : List LBTerm),
    (∀ a ∈ args, closedn k a = true) → closedn k (Ep.ctor η s c args) = true
  recr : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s k : Nat) (ms : List LBTerm) (m : LBTerm),
    (∀ a ∈ ms, closedn k a = true) → closedn k m = true → closedn k (Ep.recr η s ms m) = true

/-- `erCore` keeps terms closed, when the environment's erasures are closed. -/
theorem erCore_closed {Ep : ErParams ζ} (hc : Ep.Closed) :
    ∀ {n : Nat} (t : Expr ζ 0 n), closedn n (erCore Ep t) = true := by
  intro n t
  induction t with
  | var v => simp only [erCore, closedn]; exact decide_eq_true (by omega)
  | sort => rfl
  | const η => exact TargetLift.closedn_mono _ 0 _ (hc.cst η) (Nat.zero_le _)
  | ind => rfl
  | ctor η s c ls ps fds recFds _ ihf ihr =>
    apply hc.ctor
    intro a ha
    simp only [List.mem_append, List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [ihf i, ihr i]
  | recr η s ls l ps ms mins is maj _ _ ihm _ ihmaj =>
    apply hc.recr _ _ _ _ _ _ ihmaj
    intro a ha
    obtain ⟨l, hl, hal⟩ := List.mem_flatten.mp ha
    obtain ⟨s', rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨c', rfl⟩ := List.mem_ofFn.mp hal
    exact ihm s' c'
  | quot => rfl
  | quotMk _ _ _ _ _ _ _ iha => exact iha
  | quotLift _ _ _ _ _ _ _ _ _ _ _ _ ihf _ iha => simp only [erCore, closedn, ihf, iha, Bool.and_self]
  | quotInd _ _ _ _ _ _ _ _ _ _ ihf iha => simp only [erCore, closedn, ihf, iha, Bool.and_self]
  | app _ _ ihf iha => simp only [erCore, closedn, ihf, iha, Bool.and_self]
  | lam _ _ _ ihb => exact ihb
  | forallE => rfl
  | letE _ _ _ _ ihv ihb => simp only [erCore, closedn, ihv, ihb, Bool.and_self]

/-- Erasure keeps terms closed, when the environment's erasures are closed. -/
theorem erClosed {Ep : ErParams ζ} (hc : Ep.Closed) : ErClosed Ep :=
  fun t => erCore_closed hc (zn t)

/-! ## Case lemmas -/

variable {I Ep}

theorem compZ_final {ℓ : Nat} {A : SU.{u} ℓ} {T : RTy A} {z : ZFSet.{u}} {w : LBTerm}
    (hf : Final ρ w) (hr : RlZ T z w) : CompZ ρ T z w :=
  ⟨⟨w, hf.1⟩, fun w' h => (hf.2 w' h) ▸ hr⟩

/-- **`ζ`**: a `let` is realised when its contractum is (the erasures coincide, `zn_letE`). -/
theorem rj_zeta {n : Nat} {Γ : Ctx ζ 0 0 n} {t v r : Expr ζ 0 n} {e' : Expr ζ 0 (n + 1)}
    (ih : RJ I Ep Γ (e'.inst v) r) : RJ I Ep Γ (.letE t v e') r := by
  intro γ hγ γd ℓ h hmem
  have hd : ε[![]; γ]⟦.letE t v e'⟧ = ε[![]; γ]⟦e'.inst v⟧ := by
    rw [Expr.denote_inst]; rfl
  have c := ih γ hγ γd ℓ h (hd ▸ hmem)
  rw [hd]
  show CompZ ρ _ _ (substl (I.rzs γd) (erCore Ep (zn (.letE t v e'))))
  rw [zn_letE]
  exact c

/-- **Variables.** -/
theorem rj_var {E : Env ζ} (L : RLaws I E) {n : Nat} (Γ : Ctx ζ 0 0 n) (v : Fin n) :
    RJ I Ep Γ (.var v) (Γ.get v) := by
  intro γ hγ γd ℓ hA _
  have hlen := L.ctxLen Γ γ γd
  have hj : n - 1 - v.val < (I.rzs γd).length := by omega
  have hr := L.var Γ γ γd v ℓ hA hγ hj
  show CompZ ρ _ _ (substl (I.rzs γd) (.bvar (n - 1 - v.val)))
  rw [substl_bvar _ _ (L.ctxClosed Γ γ γd) hj]
  exact compZ_final (L.final Γ γ γd _ ℓ hA _ _ hγ hr).1 hr

/-- **Terms erased to `□` at a sort**: `Sort`, `Π`, inductive types, `Quot`. -/
theorem rj_box {E : Env ζ} (L : RLaws I E) {n : Nat} (Γ : Ctx ζ 0 0 n) (t : Expr ζ 0 n) (l : Level 0)
    (ht : er Ep t = .box) : RJ I Ep Γ t (.sort l) := by
  intro γ hγ γd ℓ hA hmem
  rw [ht, substl_box]
  exact compZ_final (final_box ρ) (L.sort Γ γ γd l ℓ hA _ hγ hmem)

/-- **`λ`.** -/
theorem rj_lam {E : Env ζ} (L : RLaws I E) (hcl : ErClosed Ep) {n : Nat} (Γ : Ctx ζ 0 0 n)
    (A : Expr ζ 0 n) (b B : Expr ζ 0 (n + 1)) (ih : RJ I Ep (Γ.snoc A) b B) :
    RJ I Ep Γ (.lam A b) (.forallE A B) := by
  intro γ hγ γd ℓ hP hmem
  have hσ := L.ctxClosed Γ γ γd
  have hlen := L.ctxLen Γ γ γd
  show CompZ ρ _ _ (substl (I.rzs γd) (.lambda .anon (er Ep b)))
  rw [substl_lambda]
  refine compZ_final (final_lambda ρ _ _) ((L.pi Γ γ γd A B ℓ hP _ _ hγ).mpr ⟨hmem, final_lambda ρ _ _, ?_, ?_⟩)
  · rw [← substl_lambda]
    refine TargetLift.closedn_substl _ _ 0 hσ ?_
    rw [hlen, Nat.zero_add]
    exact hcl (.lam A b)
  · intro ℓA hA x w hxw γd' hext ℓB hB
    obtain ⟨hx, _⟩ := hxw
    have hwf := L.final Γ γ γd A ℓA hA x w hγ ⟨hx, by assumption⟩
    -- the body at `x`
    have happ : Aczel.app (ε[![]; γ]⟦.lam A b⟧) x = ε[![]; Fin.snoc (α := fun _ => ZFSet.{u}) γ x]⟦b⟧ :=
      Aczel.app_lam hx
    have hbm : ε[![]; Fin.snoc (α := fun _ => ZFSet.{u}) γ x]⟦b⟧ ∈ ε[![]; Fin.snoc (α := fun _ => ZFSet.{u}) γ x]⟦B⟧ := by
      have h1 := Aczel.app_mem hmem hx
      rw [happ] at h1
      exact h1
    have hb := ih (Fin.snoc (α := fun _ => ZFSet.{u}) γ x) (SemCtx.snoc hγ hx) γd' ℓB hB hbm
    rw [L.ext Γ γ γd A x w γd' hext] at hb
    rw [happ]
    refine ⟨?_, fun r hr => ?_⟩
    · obtain ⟨r, hr⟩ := hb.1
      refine ⟨r, (ev_app_lambda ρ hwf.1).mpr ?_⟩
      rwa [csubst_substl1 hwf.2 _ _ hσ]
    · have hr' := (ev_app_lambda ρ hwf.1).mp hr
      rw [csubst_substl1 hwf.2 _ _ hσ] at hr'
      exact hb.2 r hr'

theorem compZ_mono {ℓ ℓ' : Nat} {A : SU.{u} ℓ} {A' : SU.{u} ℓ'} {T : RTy A} {T' : RTy A'}
    {z : ZFSet.{u}} {t : LBTerm} (h : ∀ r, RlZ T z r → RlZ T' z r) (c : CompZ ρ T z t) :
    CompZ ρ T' z t :=
  ⟨c.1, fun r hr => h r (c.2 r hr)⟩

section Sound

variable {E : Env ζ} (hdecl : SemDecls E ε ![]) (hrule : SemDeclRules E ε ![]) (hE : EnvWF E)
include hdecl hrule hE

/-- **Application.** -/
theorem rj_app (L : RLaws I E) (H : EvalHyps ρ) {n : Nat} {Γ : Ctx ζ 0 0 n} {A f a : Expr ζ 0 n}
    {B : Expr ζ 0 (n + 1)} {lA lP : Level 0}
    (hAd : E[Γ] ⊢ A : .sort lA) (hPd : E[Γ] ⊢ .forallE A B : .sort lP)
    (hfd : E[Γ] ⊢ f : .forallE A B) (had : E[Γ] ⊢ a : A)
    (ihf : RJ I Ep Γ f (.forallE A B)) (iha : RJ I Ep Γ a A) :
    RJ I Ep Γ (.app f a) (B.inst a) := by
  intro γ hγ γd ℓ h _
  have mf := (soundness hdecl hrule hE hfd γ hγ).mem
  have mP : ε[![]; γ]⟦.forallE A B⟧ ∈ S_ (lP.eval ![]) := (soundness hdecl hrule hE hPd γ hγ).mem
  have ma := (soundness hdecl hrule hE had γ hγ).mem
  have mA : ε[![]; γ]⟦A⟧ ∈ S_ (lA.eval ![]) := (soundness hdecl hrule hE hAd γ hγ).mem
  have CF := ihf γ hγ γd _ mP mf
  have CA := iha γ hγ γd _ mA ma
  have hB := h
  rw [Expr.denote_inst] at hB
  have key : ∀ wf wa, Ev ρ (substl (I.rzs γd) (er Ep f)) wf →
      Ev ρ (substl (I.rzs γd) (er Ep a)) wa →
      ∃ γd', CompZ ρ (I.rty (Γ.snoc A) (Fin.snoc (α := fun _ => ZFSet.{u}) γ (ε[![]; γ]⟦a⟧)) γd' B ℓ hB)
          (Aczel.app (ε[![]; γ]⟦f⟧) (ε[![]; γ]⟦a⟧)) (.app wf wa) ∧
        ∀ z r, RlZ (I.rty (Γ.snoc A) (Fin.snoc (α := fun _ => ZFSet.{u}) γ (ε[![]; γ]⟦a⟧)) γd' B ℓ hB) z r →
          RlZ (I.rty Γ γ γd (B.inst a) ℓ h) z r := by
    intro wf wa hf ha
    have hwf := CF.2 wf hf
    have hwa := CA.2 wa ha
    obtain ⟨γd', hext, hiff⟩ := L.inst Γ γ γd A B a _ mA ℓ h wa hγ hwa
    have hpi := (L.pi Γ γ γd A B _ mP _ wf hγ).mp hwf
    exact ⟨γd', hpi.2.2.2 _ mA _ wa hwa γd' hext ℓ hB, fun z r hr => (hiff ℓ hB z r).mpr hr⟩
  show CompZ ρ _ _ (substl (I.rzs γd) (.app (er Ep f) (er Ep a)))
  rw [substl_app]
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨wf, hf⟩ := CF.1
    obtain ⟨wa, ha⟩ := CA.1
    obtain ⟨γd', C, _⟩ := key wf wa hf ha
    obtain ⟨r, hr⟩ := C.1
    exact ⟨r, (H.appSplit _ _ _).mpr ⟨wf, wa, hf, ha, hr⟩⟩
  · obtain ⟨wf, wa, hf, ha, hr'⟩ := (H.appSplit _ _ _).mp hr
    obtain ⟨γd', C, hc⟩ := key wf wa hf ha
    exact hc _ r (C.2 r hr')

/-- **Conversion** (`defeqDF`). -/
theorem rj_conv (L : RLaws I E) {n : Nat} {Γ : Ctx ζ 0 0 n} {t A B : Expr ζ 0 n} {l : Level 0}
    (hAB : E[Γ] ⊢ A ≡ B : .sort l) (ih : RJ I Ep Γ t A) : RJ I Ep Γ t B := by
  intro γ hγ γd ℓ h hmem
  have e := (soundness hdecl hrule hE hAB γ hγ).eq
  have hA : ε[![]; γ]⟦A⟧ ∈ S_ ℓ := e ▸ h
  have hm : ε[![]; γ]⟦t⟧ ∈ ε[![]; γ]⟦A⟧ := e ▸ hmem
  exact compZ_mono (fun r hr => (L.conv Γ A B l hAB γ γd ℓ hA h _ r hγ).mp hr) (ih γ hγ γd ℓ hA hm)

/-- **Quotient construction.** -/
theorem rj_quotMk (L : RLaws I E) {n : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot} {l : Level 0}
    {α r α' r' a : Expr ζ 0 n} (hα : E[Γ] ⊢ α : .sort l) (ha : E[Γ] ⊢ a : α)
    (iha : RJ I Ep Γ a α)
    (heq : ∀ γ, ε[![]] ⊨ γ : Γ → ε[![]; γ]⟦α'⟧ = ε[![]; γ]⟦α⟧ ∧ ε[![]; γ]⟦r'⟧ = ε[![]; γ]⟦r⟧) :
    RJ I Ep Γ (.quotMk η l α' r' a) (.quot η l α r) := by
  intro γ hγ γd ℓ h _
  have mα : ε[![]; γ]⟦α⟧ ∈ S_ (l.eval ![]) := (soundness hdecl hrule hE hα γ hγ).mem
  have CA := iha γ hγ γd _ mα (soundness hdecl hrule hE ha γ hγ).mem
  have hq : ε[![]; γ]⟦.quotMk η l α' r' a⟧ =
      ε (.quotMk η l (ε[![]; γ]⟦α⟧) (ε[![]; γ]⟦r⟧) (ε[![]; γ]⟦a⟧)) := by
    show ε (.quotMk η l (ε[![]; γ]⟦α'⟧) (ε[![]; γ]⟦r'⟧) (ε[![]; γ]⟦a⟧)) = _
    rw [(heq γ hγ).1, (heq γ hγ).2]
  show CompZ ρ _ _ (substl (I.rzs γd) (er Ep a))
  exact ⟨CA.1, fun w hw => (L.quot Γ γ γd η l α r ℓ h _ w hγ).mpr ⟨_, mα, _, CA.2 w hw, hq⟩⟩

/-- **Quotient lifting.** `hsem` is the semantic ι-rule of `Quot.lift` at a representative given
as a set (from `QuotIotaSem` in `real_fundamental`). -/
theorem rj_quotLift (L : RLaws I E) {n : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot}
    {l₁ l₂ : Level 0} {α r β α' r' β' f h a : Expr ζ 0 n}
    (hf : E[Γ] ⊢ f : .forallE α β.wk) (ha : E[Γ] ⊢ a : .quot η l₁ α r)
    (ihf : RJ I Ep Γ f (.forallE α β.wk)) (iha : RJ I Ep Γ a (.quot η l₁ α r))
    (hsem : ∀ γ, ε[![]] ⊨ γ : Γ → ∀ x, x ∈ ε[![]; γ]⟦α⟧ →
      ε[![]; γ]⟦a⟧ = ε (.quotMk η l₁ (ε[![]; γ]⟦α⟧) (ε[![]; γ]⟦r⟧) x) →
      ε[![]; γ]⟦.quotLift η l₁ l₂ α' r' β' f h a⟧ = Aczel.app (ε[![]; γ]⟦f⟧) x) :
    RJ I Ep Γ (.quotLift η l₁ l₂ α' r' β' f h a) β := by
  intro γ hγ γd ℓ hB _
  have ⟨lP, hP⟩ := Defeq.regular hf
  have ⟨lQ, hQ⟩ := Defeq.regular ha
  have mP : ε[![]; γ]⟦.forallE α β.wk⟧ ∈ S_ (lP.eval ![]) := (soundness hdecl hrule hE hP γ hγ).mem
  have mQ : ε[![]; γ]⟦.quot η l₁ α r⟧ ∈ S_ (lQ.eval ![]) := (soundness hdecl hrule hE hQ γ hγ).mem
  have CF := ihf γ hγ γd _ mP (soundness hdecl hrule hE hf γ hγ).mem
  have CA := iha γ hγ γd _ mQ (soundness hdecl hrule hE ha γ hγ).mem
  have key : ∀ wf wa, Ev ρ (substl (I.rzs γd) (er Ep f)) wf →
      Ev ρ (substl (I.rzs γd) (er Ep a)) wa →
      CompZ ρ (I.rty Γ γ γd β ℓ hB) (ε[![]; γ]⟦.quotLift η l₁ l₂ α' r' β' f h a⟧) (.app wf wa) := by
    intro wf wa hf' ha'
    obtain ⟨ℓA, hA, x, hx, hq⟩ := (L.quot Γ γ γd η l₁ α r _ mQ _ wa hγ).mp (CA.2 wa ha')
    obtain ⟨γd', hext⟩ := L.extEx Γ γ γd α ℓA hA x wa hγ hx
    have hBw : ε[![]; Fin.snoc (α := fun _ => ZFSet.{u}) γ x]⟦β.wk⟧ ∈ S_ ℓ := by
      rw [Expr.denote_wk]; exact hB
    have C := ((L.pi Γ γ γd α β.wk _ mP _ wf hγ).mp (CF.2 wf hf')).2.2.2 ℓA hA x wa hx γd' hext ℓ hBw
    have hs := hsem γ hγ x hx.1 hq
    refine ⟨C.1, fun r' hr => ?_⟩
    rw [hs]
    exact (L.wk Γ γ γd α β x wa γd' hext ℓ hBw hB _ r' hγ).mp (C.2 r' hr)
  show CompZ ρ _ _ (substl (I.rzs γd) (.app (er Ep f) (er Ep a)))
  rw [substl_app]
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨wf, hf'⟩ := CF.1
    obtain ⟨wa, ha'⟩ := CA.1
    obtain ⟨r, hr⟩ := (key wf wa hf' ha').1
    exact ⟨r, (evalHyps_holds.appSplit _ _ _).mpr ⟨wf, wa, hf', ha', hr⟩⟩
  · obtain ⟨wf, wa, hf', ha', hr'⟩ := (evalHyps_holds.appSplit _ _ _).mp hr
    exact (key wf wa hf' ha').2 r hr'

/-- **Quotient induction** (`Quot.ind f a` erases to `f a`), under the law `quotInst`: the
displayed type of `β a` at a class is the displayed type of `β (Quot.mk x)` at the
representative `x` of the class. The denotations agree because propositions are subsingletons in
the set model. -/
theorem rj_quotInd (L : RLaws I E) {n : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot} {l : Level 0}
    {α r β α' r' β' f a : Expr ζ 0 n}
    (hf : E[Γ] ⊢ f : Quot.minorType η l α r β) (ha : E[Γ] ⊢ a : .quot η l α r)
    (hβa : E[Γ] ⊢ .app β a : .prop)
    (ihf : RJ I Ep Γ f (Quot.minorType η l α r β)) (iha : RJ I Ep Γ a (.quot η l α r)) :
    RJ I Ep Γ (.quotInd η l α' r' β' f a) (.app β a) := by
  intro γ hγ γd ℓ hB hmem
  have ⟨lP, hP⟩ := Defeq.regular hf
  have ⟨lQ, hQ⟩ := Defeq.regular ha
  have mP : ε[![]; γ]⟦Quot.minorType η l α r β⟧ ∈ S_ (lP.eval ![]) :=
    (soundness hdecl hrule hE hP γ hγ).mem
  have mQ : ε[![]; γ]⟦.quot η l α r⟧ ∈ S_ (lQ.eval ![]) := (soundness hdecl hrule hE hQ γ hγ).mem
  have m0 : ε[![]; γ]⟦.app β a⟧ ∈ S_ 0 := (soundness hdecl hrule hE hβa γ hγ).mem
  have CF := ihf γ hγ γd _ mP (soundness hdecl hrule hE hf γ hγ).mem
  have CA := iha γ hγ γd _ mQ (soundness hdecl hrule hE ha γ hγ).mem
  have key : ∀ wf wa, Ev ρ (substl (I.rzs γd) (er Ep f)) wf →
      Ev ρ (substl (I.rzs γd) (er Ep a)) wa →
      CompZ ρ (I.rty Γ γ γd (.app β a) ℓ hB) (ε[![]; γ]⟦.quotInd η l α' r' β' f a⟧) (.app wf wa) := by
    intro wf wa hf' ha'
    have hwa := CA.2 wa ha'
    obtain ⟨ℓA, hA, x, hx, hq⟩ := (L.quot Γ γ γd η l α r _ mQ _ wa hγ).mp hwa
    obtain ⟨γd', hext⟩ := L.extEx Γ γ γd α ℓA hA x wa hγ hx
    have e : ε[![]; Fin.snoc (α := fun _ => ZFSet.{u}) γ x]⟦.app β.wk (Quot.minorQuotMk η l α r)⟧ =
        ε[![]; γ]⟦.app β a⟧ := by
      show Aczel.app _ (ε (.quotMk η l _ _ (Fin.snoc (α := fun _ => ZFSet.{u}) γ x (Fin.last n)))) = _
      simp only [Expr.denote_wk, Fin.snoc_last]
      rw [← hq]
      rfl
    have hB' : ε[![]; Fin.snoc (α := fun _ => ZFSet.{u}) γ x]⟦.app β.wk (Quot.minorQuotMk η l α r)⟧ ∈
        S_ ℓ := e ▸ hB
    have C := ((L.pi Γ γ γd α (.app β.wk (Quot.minorQuotMk η l α r)) _ mP _ wf hγ).mp
      (CF.2 wf hf')).2.2.2 ℓA hA x wa hx γd' hext ℓ hB'
    refine ⟨C.1, fun r₀ hr => ?_⟩
    have h1 := (L.quotInst Γ γ γd η l α r β a x wa γd' hγ hq hext ℓ hB' hB _ r₀).mp (C.2 r₀ hr)
    obtain ⟨hz, h2⟩ := h1
    have hzq : Aczel.app (ε[![]; γ]⟦f⟧) x = ε[![]; γ]⟦.quotInd η l α' r' β' f a⟧ :=
      congrArg Subtype.val ((sprop_subsingleton ⟨_, m0⟩).elim ⟨_, hz⟩ ⟨_, hmem⟩)
    exact hzq ▸ ⟨hz, h2⟩
  show CompZ ρ _ _ (substl (I.rzs γd) (.app (er Ep f) (er Ep a)))
  rw [substl_app]
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨wf, hf'⟩ := CF.1
    obtain ⟨wa, ha'⟩ := CA.1
    obtain ⟨r, hr⟩ := (key wf wa hf' ha').1
    exact ⟨r, (evalHyps_holds.appSplit _ _ _).mpr ⟨wf, wa, hf', ha', hr⟩⟩
  · obtain ⟨wf, wa, hf', ha', hr'⟩ := (evalHyps_holds.appSplit _ _ _).mp hr
    exact (key wf wa hf' ha').2 r hr'

end Sound

/-! ## The fundamental lemma -/

section Full

variable {E : Env ζ} (hdecl : SemDecls E ε ![]) (hrule : SemDeclRules E ε ![]) (hE : EnvWF E)

variable (I Ep) in
/-- The motive of the induction on derivations: both sides are realised. -/
def Mot {n : Nat} (Γ : Ctx ζ 0 0 n) (e₁ e₂ T : Expr ζ 0 n) : Prop :=
  RJ I Ep Γ e₁ T ∧ RJ I Ep Γ e₂ T

set_option hygiene false in
local notation:65 "⊩[" Γ "] " e₁:51 " ≡ " e₂:51 " : " t:lead => Mot I Ep Γ e₁ e₂ t
set_option hygiene false in
local notation:65 "⊩[" Γ "] " e:51 " : " t:lead => Mot I Ep Γ e e t

variable (E ε) in
/-- The semantic ι-rule of `Quot.lift` at a representative given as a set: Metalean's
`Quot.SemRules.quotIota` states it for representatives given as terms; at the valuation extended
by `x` with the representative `var (Fin.last n)` and the other arguments weakened, it gives this
statement (the weakening step is not carried out here). -/
structure QuotIotaSem : Prop where
  liftMk : ∀ {n : Nat} (γ : Fin n → ZFSet.{u}) {η : Head ζ .quot} {l₁ l₂ : Level 0}
    {α r β f h : Expr ζ 0 n} (x : ZFSet.{u}),
    SemDefeq ε ![] γ α α (.sort l₁) → SemDefeq ε ![] γ r r (Quot.relType α) →
    SemDefeq ε ![] γ β β (.sort l₂) → SemDefeq ε ![] γ f f (.forallE α β.wk) →
    SemDefeq ε ![] γ h h (Quot.compatType (E.get η).eqHead l₂ α r β f) →
    x ∈ ε[![]; γ]⟦α⟧ →
    ε (.quotLift η l₁ l₂ (ε[![]; γ]⟦α⟧) (ε[![]; γ]⟦r⟧) (ε[![]; γ]⟦β⟧) (ε[![]; γ]⟦f⟧) (ε[![]; γ]⟦h⟧)
      (ε (.quotMk η l₁ (ε[![]; γ]⟦α⟧) (ε[![]; γ]⟦r⟧) x))) = Aczel.app (ε[![]; γ]⟦f⟧) x

variable (I Ep E) in
/-- **The open cases** of the fundamental lemma: closure of the realizability judgement under the
rules for constants, constructors and recursors. Each field is the case of the induction for that rule, with
the realizability of the rule's judgemental premises as hypotheses. -/
structure OpenCases : Prop where
  /-- Closure under `constDF`. -/
  const : ∀ {n nlevels kind} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.const kind nlevels)} {ls l},
    (⊩[Γ] (E.get η).constType{ls}.wkClosed : .sort l) →
    ⊩[Γ] .const η ls : (E.get η).constType{ls}.wkClosed

  /-- Closure under `ctorDF`. -/
  ctor : ∀ {n} {Γ : Ctx ζ 0 0 n} {ι} {η : Head ζ (.inductive ι)} {s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂} {fieldLevels : Fin (ι.ctors s c).nfields → Level 0} {recFieldLevels : Fin (ι.ctors s c).nrecFields → Level 0},
    (∀ p, ⊩[Γ] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ f, ⊩[Γ] fds₁ f ≡ fds₂ f : (((E.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))) →
    (∀ f, ⊩[Γ] recFds₁ f ≡ recFds₂ f : (((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁)) →
    (∀ f, ⊩[Γ] ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f ≡ ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f : .sort (fieldLevels f)) →
    (∀ f, ⊩[Γ] ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f ≡ ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₂ fds₂ f : .sort (recFieldLevels f)) →
    (⊩[Γ] .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) ≡ .ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂) : .sort (E.get η).block.level{ls}) →
    ⊩[Γ] .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ : .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁)

  /-- Closure under `recrDF`. -/
  recr : ∀ {n} {Γ : Ctx ζ 0 0 n} {ι} {η : Head ζ (.inductive ι)} {s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂},
    ((E.get η).block.RecAllowed l) →
    (∀ p, ⊩[Γ] ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ s, ⊩[Γ] ms₁ s ≡ ms₂ s : (E.get η).block.motiveType η ls ps₁ l s) →
    (∀ s c, ⊩[Γ] mins₁ s c ≡ mins₂ s c : (E.get η).block.caseFnType η ls ps₁ ms₁ s c) →
    (∀ i, ⊩[Γ] is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    (⊩[Γ] maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁) →
    (⊩[Γ] Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡ Inductive.motiveResult (ms₂ s) is₂ maj₂ : .sort l) →
    ⊩[Γ] .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ ≡ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ : Inductive.motiveResult (ms₁ s) is₁ maj₁


include hdecl hrule hE in
/-- **The fundamental lemma of the realizability display**, with the open cases as hypotheses:
both sides of every derivable judgement are realised. -/
theorem real_fundamental (L : RLaws I E) (hc : Ep.Closed) (Q : QuotIotaSem ε E)
    (O : OpenCases I Ep E) {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ T : Expr ζ 0 n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : T) : Mot I Ep Γ e₁ e₂ T := by
  induction h with
  | @var n Γ v l _ _ => exact ⟨rj_var L Γ v, rj_var L Γ v⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | sortDF => exact ⟨rj_box L _ _ _ rfl, rj_box L _ _ _ rfl⟩
  | indDF _ _ _ _ => exact ⟨rj_box L _ _ _ rfl, rj_box L _ _ _ rfl⟩
  | forallEDF _ _ _ _ _ _ => exact ⟨rj_box L _ _ _ rfl, rj_box L _ _ _ rfl⟩
  | quotDF _ _ _ _ => exact ⟨rj_box L _ _ _ rfl, rj_box L _ _ _ rfl⟩
  | appDF ht ht' hf ha hi _ _ ihf iha _ =>
    exact ⟨rj_app hdecl hrule hE L evalHyps_holds ht (.forallEDF ht ht' ht') hf.left ha.left ihf.1 iha.1,
      rj_conv hdecl hrule hE L hi.symm
        (rj_app hdecl hrule hE L evalHyps_holds ht (.forallEDF ht ht' ht') hf.right ha.right ihf.2 iha.2)⟩
  | @lamDF n Γ l₁ l₂ t₁ t₂ e₁ e₂ t' ht ht'₁ ht'₂ _ _ _ _ _ ihe₁ ihe₂ =>
    exact ⟨rj_lam L (erClosed hc) Γ t₁ e₁ t' ihe₁.1,
      rj_conv hdecl hrule hE L (.forallEDF ht.symm ht'₂ ht'₁) (rj_lam L (erClosed hc) Γ t₂ e₂ t' ihe₂.2)⟩
  | defeqDF hT _ _ ihe => exact ⟨rj_conv hdecl hrule hE L hT ihe.1, rj_conv hdecl hrule hE L hT ihe.2⟩
  | @beta n Γ l₁ l₂ e t e' t' ht ht' he' he _ _ _ _ ihe' ihe _ ihres =>
    exact ⟨rj_app hdecl hrule hE L evalHyps_holds ht (.forallEDF ht ht' ht') (.lamDF ht ht' ht' he' he') he
      (rj_lam L (erClosed hc) Γ t e' t' ihe'.1) ihe.1, ihres.1⟩
  | zeta _ _ _ _ _ _ _ i3 => exact ⟨rj_zeta i3.1, i3.1⟩
  | @eta n Γ l₁ l₂ e t t' _ _ p2 p3 _ _ _ _ i3 i4 =>
    have hvar : E[Γ.snoc t] ⊢ .var (Fin.last n) : t.wk := by
      have h := Defeq.var (Γ := Γ.snoc t) (v := Fin.last n) (l := l₁) (by rw [Ctx.get_last]; exact p2)
      rwa [Ctx.get_last] at h
    have rvar : RJ I Ep (Γ.snoc t) (.var (Fin.last n)) t.wk := by
      have h := rj_var (Ep := Ep) L (Γ.snoc t) (Fin.last n)
      rwa [Ctx.get_last] at h
    have ⟨_, hP⟩ := Defeq.regular p3
    have happ := rj_app hdecl hrule hE L evalHyps_holds p2 hP p3 hvar i3.1 rvar
    rw [Expr.inst_wkFrom_last] at happ
    exact ⟨rj_lam L (erClosed hc) Γ t _ t' happ, i4.1⟩
  | etaStruct _ _ _ _ _ i1 i2 => exact ⟨i2.1, i1.1⟩
  | proofIrrel _ _ _ _ i1 i2 => exact ⟨i1.1, i2.1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i7 i8 => exact ⟨i7.1, i8.1⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ i6 i7 => exact ⟨i6.1, i7.1⟩
  | delta _ _ i0 i1 => exact ⟨(O.const i0).1, i1.1⟩
  | constDF p0 i0 => exact O.const i0
  | ctorDF p0 p1 p2 p3 p4 p5 i0 i1 i2 i3 i4 i5 => exact O.ctor i0 i1 i2 i3 i4 i5
  | recrDF p0 p1 p2 p3 p4 p5 p6 i1 i2 i3 i4 i5 i6 => exact O.recr p0 i1 i2 i3 i4 i5 i6
  | @quotMkDF n Γ η l α₁ α₂ r₁ r₂ a₁ a₂ p0 p1 p2 _ _ i2 =>
    have hq := Defeq.quotDF (η := η) p0 p1
    exact ⟨rj_quotMk hdecl hrule hE L p0.left p2.left i2.1 (fun _ _ => ⟨rfl, rfl⟩),
      rj_conv hdecl hrule hE L hq.symm
        (rj_quotMk hdecl hrule hE L p0.right (Defeq.defeqDF p0 p2.right) (rj_conv hdecl hrule hE L p0 i2.2)
          (fun γ hγ => ⟨rfl, rfl⟩))⟩
  | @quotLiftDF n Γ η l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ p0 p1 p2 p3 p4 p5 _ _ _ i3 _ i5 =>
    have side1 : ∀ γ, ε[![]] ⊨ γ : Γ → ∀ x, x ∈ ε[![]; γ]⟦α₁⟧ →
        ε[![]; γ]⟦a₁⟧ = ε (.quotMk η l₁ (ε[![]; γ]⟦α₁⟧) (ε[![]; γ]⟦r₁⟧) x) →
        ε[![]; γ]⟦.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁⟧ = Aczel.app (ε[![]; γ]⟦f₁⟧) x := by
      intro γ hγ x hx hq
      show ε (.quotLift η l₁ l₂ _ _ _ _ _ (ε[![]; γ]⟦a₁⟧)) = _
      rw [hq]
      exact Q.liftMk γ x (soundness hdecl hrule hE p0.left γ hγ) (soundness hdecl hrule hE p1.left γ hγ)
        (soundness hdecl hrule hE p2.left γ hγ) (soundness hdecl hrule hE p3.left γ hγ)
        (soundness hdecl hrule hE p4.left γ hγ) hx
    refine ⟨rj_quotLift hdecl hrule hE L p3.left p5.left i3.1 i5.1 side1,
      rj_quotLift hdecl hrule hE L p3.right p5.right i3.2 i5.2 ?_⟩
    intro γ hγ x hx hq
    have e0 := (soundness hdecl hrule hE p0 γ hγ).eq
    have e1 := (soundness hdecl hrule hE p1 γ hγ).eq
    have e2 := (soundness hdecl hrule hE p2 γ hγ).eq
    have e3 := (soundness hdecl hrule hE p3 γ hγ).eq
    have e4 := (soundness hdecl hrule hE p4 γ hγ).eq
    have e5 := (soundness hdecl hrule hE p5 γ hγ).eq
    have := side1 γ hγ x hx (e5.trans hq)
    show ε (.quotLift η l₁ l₂ (ε[![]; γ]⟦α₂⟧) (ε[![]; γ]⟦r₂⟧) (ε[![]; γ]⟦β₂⟧) (ε[![]; γ]⟦f₂⟧)
      (ε[![]; γ]⟦h₂⟧) (ε[![]; γ]⟦a₂⟧)) = _
    rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5]
    exact this
  | @quotIndDF n Γ η l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ p0 p1 p2 p3 p4 p5 _ _ _ i3 i4 _ =>
    have ⟨_, hQ⟩ := Defeq.regular p4
    have hβa₂ : E[Γ] ⊢ .app β₁ a₂ ≡ .app β₁ a₁ : .prop :=
      Defeq.appDF (l₂ := .succ .zero) hQ Defeq.sortDF p2.left p4.symm Defeq.sortDF
    exact ⟨rj_quotInd hdecl hrule hE L p3.left p4.left p5.left i3.1 i4.1,
      rj_conv hdecl hrule hE L hβa₂
        (rj_quotInd hdecl hrule hE L p3.right p4.right hβa₂.left i3.2 i4.2)⟩

include hdecl hrule hE in
/-- The fundamental lemma for typing judgements. -/
theorem real_fundamental_typing (L : RLaws I E) (hc : Ep.Closed) (Q : QuotIotaSem ε E)
    (O : OpenCases I Ep E) {n : Nat} {Γ : Ctx ζ 0 0 n} {t A : Expr ζ 0 n}
    (h : E[Γ] ⊢ t : A) : RJ I Ep Γ t A :=
  (real_fundamental hdecl hrule hE L hc Q O h).1

end Full

end NaturalModel.SetModel.Real
