import Hydropus.IO.RunEq
import Hydropus.IO.Total
import EraseProof.Partial.TrMSubst7
import Middle.Inline.Hyd.Fast.Oracle

/-!
# One equation for a run

`Trace (EqObs …)` has an equation in the environment for each question of the driver. Here the premise is **one** proposition: the environment proves `run F (F 0) rs = o`
for the kit `F`. In Lean this follows from `f a₁ … aₙ = b` by the law of the program (`run_kit`, `law_trace`).
-/

set_option autoImplicit false

namespace Hydropus.IO

open Lean Erasure EraseProof AsmNat
open Metalean (EnvWF Env Sigs Head Defeq)
open NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach NaturalModel.Struct3 NaturalModel.E4
open EraseProof.Test.NVL (nSig nBlock mN)
open EraseProof.InstPre
open EraseProof.Partial (closeCtx7 subs_closeCtx7)
open EraseProof.SrcDefeq (trM_forallE_inv)

variable {ζ : Sigs}

/-! ## Terms with values for the bound variables -/

/-- The bound variables `0, 1, …` stand for the closed terms `vs`. -/
def lets (vs : List (Metalean.Expr ζ 0 0)) : MLCtx ζ (List.nil : List Name).length 0 := vs.map fun v => (none, .vlet v)

section open_

variable {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} (henv : ProgEnv P ζ E B) (hE : EnvWF E)
include henv hE

omit hE in
/-- The body of a binder at a value. -/
theorem open_body {vs : List (Metalean.Expr ζ 0 0)} {A a : Metalean.Expr ζ 0 0} {b' S : Metalean.Expr ζ 0 1} {b : Lean.Expr}
    (h : TrM E B .nil (Metalean.Ctx.nil.snoc A) ((lets vs).pushLam none) b b') (ha : E[.nil] ⊢ a : A) (hb : E[Metalean.Ctx.nil.snoc A] ⊢ b' : S) :
    TrM E B .nil .nil (lets (a :: vs)) b (b'.inst a) := by
  have h1 := (PreTr.ofTrM h).subst (subs_closeCtx7 (Metalean.Subst.id.extend a) ((lets vs).pushLam none))
  rw [liftLooseBVars'_zero] at h1
  have h2 : closeCtx7 (Metalean.Subst.id.extend a) ((lets vs).pushLam none) = lets (a :: vs) := by
    have h0 : (Metalean.Subst.id.extend a) (Fin.last 0) = a := Metalean.Subst.extend_last _ _
    simp only [closeCtx7, lets, MLCtx.pushLam, MLDecl.denote, MLDecl.wk, List.map_cons, List.map_map, Function.comp_def, Metalean.Expr.wk_subst_extend,
      Metalean.Expr.subst_id, Metalean.Expr.subst, h0]
  rw [h2] at h1
  exact PreTr.recover henv.metaOrderOK h1 (Thin.id .nil) .nil ⟨_, by rw [Metalean.Expr.rename_id]; exact (Defeq.inst_congr hb ha).left⟩

omit henv in
/-- Two translations of one type have the same elements. -/
theorem conv_tr {vs : List (Metalean.Expr ζ 0 0)} {e : Lean.Expr} {V₁ V₂ S p : Metalean.Expr ζ 0 0} (h₁ : TrM E B .nil .nil (lets vs) e V₁)
    (h₂ : TrM E B .nil .nil (lets vs) e V₂) (h : E[.nil] ⊢ V₂ : S) (hp : E[.nil] ⊢ p : V₁) : E[.nil] ⊢ p : V₂ := by
  obtain ⟨_, hV⟩ := hp.regular
  exact Defeq.defeqDF (DCong.defeq₂ hE (h₁.dcong h₂ (LocCong.refl _)) .nil .nil (DCong.CtxConv.refl .nil) ⟨_, h⟩ hV) hp

/-- **A proof of a universal proposition at a value.** `A₀` is any translation of the domain. -/
theorem spec {vs : List (Metalean.Expr ζ 0 0)} {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {V A₀ a p : Metalean.Expr ζ 0 0}
    (h : TrM E B .nil .nil (lets vs) (.forallE x A b bi) V) (hp : E[.nil] ⊢ p : V) (hA : TrM E B .nil .nil (lets vs) A A₀) (ha : E[.nil] ⊢ a : A₀) :
    ∃ V', TrM E B .nil .nil (lets (a :: vs)) b V' ∧ E[.nil] ⊢ .app p a : V' := by
  obtain ⟨A', b', rfl, h1, h2⟩ := trM_forallE_inv h
  obtain ⟨_, hV⟩ := hp.regular
  obtain ⟨_, _, h3, h4, -⟩ := hV.forallE_ty_inv
  have ha' := conv_tr hE hA h1 h3 ha
  exact ⟨_, open_body henv h2 ha' h4, Defeq.app hp ha'⟩

end open_

/-! ## The constants -/

/-- The type of a constant without universe parameters, as a term of `Lean.Expr`. -/
elab "typeOf% " n:ident : term => do
  let c ← Elab.realizeGlobalConstNoOverloadWithInfo n
  return toExpr (← getConstInfo c).type

/-- The definitions of `RunEq.lean` that the statements mention, with their types. -/
def runDefs : List (Name × Lean.Expr) :=
  (``KitFn, typeOf% KitFn) :: (``Resp, typeOf% Resp) :: (``Out, typeOf% Out) :: (``noResp, typeOf% noResp) :: (``resp, typeOf% resp) ::
    (``outEnd, typeOf% outEnd) :: (``outWait, typeOf% outWait) :: (``outStep, typeOf% outStep) :: (``run, typeOf% run) :: .nil

/-- The lemmas of `RunEq.lean`, with their statements. -/
def runThms : List (Name × Lean.Expr) :=
  (``run_end_kind, typeOf% run_end_kind) :: (``run_end_arg, typeOf% run_end_arg) :: (``run_wait_kind, typeOf% run_wait_kind) ::
    (``run_wait_arg, typeOf% run_wait_arg) :: (``run_step_kind, typeOf% run_step_kind) :: (``run_step_arg, typeOf% run_step_arg) ::
      (``run_step_next, typeOf% run_step_next) :: .nil

/-- **The declarations have the definitions and the lemmas of `RunEq.lean`**, by name, kind and statement. Their values are not compared. -/
def runEqB (P : List ConstantInfo) : Bool :=
  (natCtorsB P && (findDecl P ``Eq).isSome) && runDefs.all (fun d => match findDecl P d.1 with
    | some (.defnInfo v) => decide (v.levelParams = .nil ∧ v.type = d.2)
    | _ => false) &&
  runThms.all fun d => match findDecl P d.1 with
    | some ci => decide (ci.levelParams = .nil ∧ ci.type = d.2)
    | none => false

/-- The constant `n` is no inductive type, constructor or recursor, and it is the closed term `t`. -/
def Cst (E : Env ζ) (B : Binds ζ) (n : Name) (t : Metalean.Expr ζ 0 0) : Prop :=
  (∀ us, ¬ SpecialHead B (.const n us)) ∧ ∀ vs, TrM E B .nil .nil (lets vs) (.const n .nil) t

/-- A translation of a constant is one at all values of the bound variables. -/
theorem const_any {E : Env ζ} {B : Binds ζ} {vs₀ : List (Metalean.Expr ζ 0 0)} {n : Name} {us : List Level} {t : Metalean.Expr ζ 0 0}
    (h : TrM E B .nil .nil (lets vs₀) (.const n us) t) (vs : List (Metalean.Expr ζ 0 0)) : TrM E B .nil .nil (lets vs) (.const n us) t := by
  have := RelInst.TrM.const_subst h (Γ₂ := .nil) (Δ₂ := lets vs) Metalean.Subst.id
  rwa [Metalean.Expr.subst_id] at this

section constants

variable {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} (henv : ProgEnv P ζ E B) (hE : EnvWF E)
include henv hE

theorem typed_of {n : Name} {ci : ConstantInfo} {ty : Lean.Expr} (h : findDecl P n = some ci) (hl : ci.levelParams = .nil) (hty : ci.type = ty) :
    ∃ T t : Metalean.Expr ζ 0 0, TrM E B .nil .nil (lets .nil) ty T ∧ TrM E B .nil .nil (lets .nil) (.const n .nil) t ∧ E[.nil] ⊢ t : T := by
  have hn : ci.name = n := (findDecl_eq_some h).2
  obtain ⟨_, -, hc⟩ := henv.lookup hE h
  subst hty hn
  unfold ConstTyped at hc
  rw [hl] at hc
  obtain ⟨T, t, h1, h2, h3⟩ := hc
  exact ⟨T, t, h1, h2, h3⟩

theorem def_of (h : runEqB P = true) {n : Name} {ty : Lean.Expr} (hm : (n, ty) ∈ runDefs) :
    ∃ T t : Metalean.Expr ζ 0 0, TrM E B .nil .nil (lets .nil) ty T ∧ Cst E B n t ∧ E[.nil] ⊢ t : T := by
  simp only [runEqB, Bool.and_eq_true] at h
  have h := List.all_eq_true.1 h.1.2 _ hm
  dsimp only at h
  split at h
  case h_2 => cases h
  rename_i v hv
  obtain ⟨hl, hty⟩ := of_decide_eq_true h
  obtain ⟨T, t, h1, h2, h3⟩ := typed_of henv hE hv hl hty
  obtain ⟨η, hB, -⟩ := henv.lookup_def hv
  refine ⟨T, t, h1, ⟨fun us ⟨c, us', b, hc, hb, hs⟩ => ?_, fun vs => ?_⟩, h3⟩
  · cases hc
    rw [hB] at hb
    cases hb
    cases hs
  · exact const_any h2 vs

theorem thm_of (h : runEqB P = true) {n : Name} {ty : Lean.Expr} (hm : (n, ty) ∈ runThms) :
    ∃ T t : Metalean.Expr ζ 0 0, TrM E B .nil .nil (lets .nil) ty T ∧ E[.nil] ⊢ t : T := by
  simp only [runEqB, Bool.and_eq_true] at h
  have h := List.all_eq_true.1 h.2 _ hm
  dsimp only at h
  split at h
  case h_2 => cases h
  rename_i v hv
  obtain ⟨hl, hty⟩ := of_decide_eq_true h
  obtain ⟨T, t, h1, h2, h3⟩ := typed_of henv hE hv hl hty
  exact ⟨T, t, h1, h3⟩

end constants

/-! ## Rules for terms -/

section terms

variable {E : Env ζ} {B : Binds ζ} {vs : List (Metalean.Expr ζ 0 0)} {f a : Lean.Expr} {f' a' : Metalean.Expr ζ 0 0}

/-- The head of `f` is a bound variable or a constant as in `Cst`. -/
def Plain (B : Binds ζ) (f : Lean.Expr) : Prop := ¬ SpecialHead B f

theorem Plain.app (h : Plain B f) : Plain B (.app f a) := fun ⟨c, us, b, hc, hb, hs⟩ => h ⟨c, us, b, hc, hb, hs⟩
theorem plain_bvar (i : Nat) : Plain B (.bvar i) := fun ⟨_, _, _, hc, _, _⟩ => nomatch hc

theorem tr_app (hp : Plain B f) (hf : TrM E B .nil .nil (lets vs) f f') (ha : TrM E B .nil .nil (lets vs) a a') :
    TrM E B .nil .nil (lets vs) (.app f a) (.app f' a') := .app hp hf ha

/-- An equation of data. -/
theorem tr_eq {ηQ : Head ζ (.inductive Metalean.Eq.sig)} (hQ : B ``Eq = some (.ind ηQ 0)) {A x y : Lean.Expr} {A' x' y' : Metalean.Expr ζ 0 0}
    (hA : TrM E B .nil .nil (lets vs) A A') (hx : TrM E B .nil .nil (lets vs) x x') (hy : TrM E B .nil .nil (lets vs) y y') :
    TrM E B .nil .nil (lets vs) (.app (.app (.app (.const ``Eq (.cons (.succ .zero) .nil)) A) x) y) (Metalean.Quot.eqApp ηQ (.succ .zero) A' x' y') := by
  have hl : TrLevels List.nil (.cons (.succ .zero) .nil) 1 = some ![Metalean.Level.succ .zero] := by
    simp only [TrLevels, List.mapM_cons, List.mapM_nil, TrLevel, Option.map_some, Option.pure_def, Option.bind_eq_bind, Option.bind_some, List.length_singleton,
      ↓reduceDIte, Option.some.injEq]
    funext i; fin_cases i; rfl
  have hs := SatTr.indSat (E := E) (lps := List.nil) (n := 0) (us := .cons (.succ .zero) .nil) (η := ηQ) (s := 0) (ls := ![.succ .zero]) ![A', x'] ![y'] List.nil hl
  have he : List.ofFn ![A', x'] ++ List.ofFn ![y'] ++ List.nil = .cons A' (.cons x' (.cons y' .nil)) := by simp [List.ofFn_succ]
  have hs := he ▸ hs
  refine TrM.special (as := .cons A (.cons x (.cons y .nil))) (as' := .cons A' (.cons x' (.cons y' .nil))) hQ rfl rfl (fun i a a' h h' => ?_) hs
  match i, h, h' with
  | 0, h, h' => cases h; cases h'; exact hA
  | 1, h, h' => cases h; cases h'; exact hx
  | 2, h, h' => cases h; cases h'; exact hy
  | _ + 3, h, _ => cases h

end terms

/-! ## The values of `Resp` and `Out` -/

/-- The responses as a term of Lean. -/
def respE : List Nat → Lean.Expr
  | .nil => .const ``noResp .nil
  | .cons r rs => .app (.app (.const ``resp .nil) (.lit (.natVal r))) (respE rs)

/-- The operations and the result as a term of Lean. For the operations and results of a trace; the last line has no meaning. -/
def outE : List (Nat × Nat) → Option Nat → Lean.Expr
  | .cons (c, a) .nil, none => .app (.app (.const ``outWait .nil) (.lit (.natVal (c + 1)))) (.lit (.natVal a))
  | .cons (c, a) ops, res => .app (.app (.app (.const ``outStep .nil) (.lit (.natVal (c + 1)))) (.lit (.natVal a))) (outE ops res)
  | .nil, some n => .app (.const ``outEnd .nil) (.lit (.natVal n))
  | .nil, none => .const ``noResp .nil

/-- **The proposition `run F (F 0) rs = o`** in Lean, where the bound variable is the kit `F`. -/
def runProp (rs : List Nat) (ops : List (Nat × Nat)) (res : Option Nat) : Lean.Expr :=
  .app (.app (.app (.const ``Eq (.cons (.succ .zero) .nil)) (.const ``Out .nil))
    (.app (.app (.app (.const ``Hydropus.IO.run .nil) (.bvar 0)) (.app (.bvar 0) (.lit (.natVal 0)))) (respE rs))) (outE ops res)

/-- The definitions of `RunEq.lean` in an environment, with their types; `Tr` is the type of trees. -/
structure RunC (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (Tr : Metalean.Expr ζ 0 0) where
  K : Metalean.Expr ζ 0 0
  R : Metalean.Expr ζ 0 0
  O : Metalean.Expr ζ 0 0
  nr : Metalean.Expr ζ 0 0
  rs : Metalean.Expr ζ 0 0
  e : Metalean.Expr ζ 0 0
  w : Metalean.Expr ζ 0 0
  s : Metalean.Expr ζ 0 0
  run : Metalean.Expr ζ 0 0
  cK : Cst E B ``KitFn K
  cR : Cst E B ``Resp R
  cO : Cst E B ``Out O
  cnr : Cst E B ``noResp nr
  crs : Cst E B ``Hydropus.IO.resp rs
  ce : Cst E B ``outEnd e
  cw : Cst E B ``outWait w
  cs : Cst E B ``outStep s
  crun : Cst E B ``Hydropus.IO.run run
  tK : E[.nil] ⊢ K : .sort (.succ .zero)
  tO : E[.nil] ⊢ O : .sort (.succ .zero)
  tnr: E[.nil] ⊢ nr : R
  trs : ∀ {r x}, E[.nil] ⊢ r : mN ηN → E[.nil] ⊢ x : R → E[.nil] ⊢ .app (.app rs r) x : R
  te : ∀ {n}, E[.nil] ⊢ n : mN ηN → E[.nil] ⊢ .app e n : O
  tw : ∀ {k a}, E[.nil] ⊢ k : mN ηN → E[.nil] ⊢ a : mN ηN → E[.nil] ⊢ .app (.app w k) a : O
  ts : ∀ {k a o}, E[.nil] ⊢ k : mN ηN → E[.nil] ⊢ a : mN ηN → E[.nil] ⊢ o : O → E[.nil] ⊢ .app (.app (.app s k) a) o : O
  trun : ∀ {f t x}, E[.nil] ⊢ f : K → E[.nil] ⊢ t : Tr → E[.nil] ⊢ x : R → E[.nil] ⊢ .app (.app (.app run f) t) x : O

section runC

variable {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} (henv : ProgEnv P ζ E B) (hE : EnvWF E) {ηN : Head ζ (.inductive nSig)}
  (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
include henv hE hNat

omit henv hE in
theorem tr_nat (vs : List (Metalean.Expr ζ 0 0)) : TrM E B .nil .nil (lets vs) (.const ``Nat .nil) (mN ηN) := by
  have h : TrM E B .nil .nil (lets vs) (.const ``Nat .nil) (EraseProof.Machine.Iface15.natM ηN) := EraseProof.Machine.Iface15.trM_nat hNat
  exact h

theorem runC_of (h : runEqB P = true) {Tr : Metalean.Expr ζ 0 0} (hTr : ∀ vs, TrM E B .nil .nil (lets vs) (.const ``Tree .nil) Tr) : Nonempty (RunC E B ηN Tr) := by
  have hN := tr_nat (E := E) hNat
  obtain ⟨TK, K, hTK, cK, tK⟩ := def_of henv hE h (n := ``KitFn) (List.mem_cons_self ..)
  obtain ⟨TR, R, hTR, cR, tR⟩ := def_of henv hE h (n := ``Resp) (.tail _ (.head _))
  obtain ⟨TO, O, hTO, cO, tO⟩ := def_of henv hE h (n := ``Out) (.tail _ (.tail _ (.head _)))
  obtain ⟨T1, nr, h1, cnr, t1⟩ := def_of henv hE h (n := ``noResp) (.tail _ (.tail _ (.tail _ (.head _))))
  obtain ⟨T2, rs, h2, crs, t2⟩ := def_of henv hE h (n := ``Hydropus.IO.resp) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  obtain ⟨T3, e, h3, ce, t3⟩ := def_of henv hE h (n := ``outEnd) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  obtain ⟨T4, w, h4, cw, t4⟩ := def_of henv hE h (n := ``outWait) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  obtain ⟨T5, s, h5, cs, t5⟩ := def_of henv hE h (n := ``outStep) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  obtain ⟨T6, run, h6, crun, t6⟩ := def_of henv hE h (n := ``Hydropus.IO.run) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  have sort1 : TrM E B .nil .nil (lets .nil) (.sort (.succ .zero)) (Metalean.Expr.sort (.succ .zero) : Metalean.Expr ζ 0 0) := .sort rfl
  have tR : E[.nil] ⊢ R : .sort (.succ .zero) := conv_tr hE hTR sort1 .sortDF tR
  have tO : E[.nil] ⊢ O : .sort (.succ .zero) := conv_tr hE hTO sort1 .sortDF tO
  refine ⟨⟨K, R, O, nr, rs, e, w, s, run, cK, cR, cO, cnr, crs, ce, cw, cs, crun, conv_tr hE hTK sort1 .sortDF tK, tO, conv_tr hE h1 (cR.2 _) tR t1, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r x hr hx
    obtain ⟨_, g1, q1⟩ := spec henv hE h2 t2 (hN _) hr
    obtain ⟨_, g2, q2⟩ := spec henv hE g1 q1 (cR.2 _) hx
    exact conv_tr hE g2 (cR.2 _) tR q2
  · intro n hn
    obtain ⟨_, g1, q1⟩ := spec henv hE h3 t3 (hN _) hn
    exact conv_tr hE g1 (cO.2 _) tO q1
  · intro k a hk ha
    obtain ⟨_, g1, q1⟩ := spec henv hE h4 t4 (hN _) hk
    obtain ⟨_, g2, q2⟩ := spec henv hE g1 q1 (hN _) ha
    exact conv_tr hE g2 (cO.2 _) tO q2
  · intro k a o hk ha ho
    obtain ⟨_, g1, q1⟩ := spec henv hE h5 t5 (hN _) hk
    obtain ⟨_, g2, q2⟩ := spec henv hE g1 q1 (hN _) ha
    obtain ⟨_, g3, q3⟩ := spec henv hE g2 q2 (cO.2 _) ho
    exact conv_tr hE g3 (cO.2 _) tO q3
  · intro f t x hf ht hx
    obtain ⟨_, g1, q1⟩ := spec henv hE h6 t6 (cK.2 _) hf
    obtain ⟨_, g2, q2⟩ := spec henv hE g1 q1 (hTr _) ht
    obtain ⟨_, g3, q3⟩ := spec henv hE g2 q2 (cR.2 _) hx
    exact conv_tr hE g3 (cO.2 _) tO q3

end runC

/-! ## The equation gives the trace -/

section main

variable {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)} {Tr : Metalean.Expr ζ 0 0} (C : RunC E B ηN Tr)

/-- `respE` in the environment. -/
def RunC.respM : List Nat → Metalean.Expr ζ 0 0
  | .nil => C.nr
  | .cons r rs => .app (.app C.rs (natLitM ηN r)) (respM rs)

/-- `outE` in the environment. -/
def RunC.outM : List (Nat × Nat) → Option Nat → Metalean.Expr ζ 0 0
  | .cons (c, a) .nil, none => .app (.app C.w (natLitM ηN (c + 1))) (natLitM ηN a)
  | .cons (c, a) ops, res => .app (.app (.app C.s (natLitM ηN (c + 1))) (natLitM ηN a)) (outM ops res)
  | .nil, some n => .app C.e (natLitM ηN n)
  | .nil, none => C.nr

theorem Trace.ne {N : Obs → Nat → Prop} {t : Obs} {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat} (h : Trace N t rs ops res) : ¬ (ops = .nil ∧ res = none) := by
  cases h <;> simp

theorem outE_step {c a : Nat} {ops : List (Nat × Nat)} {res : Option Nat} (h : ¬ (ops = .nil ∧ res = none)) :
    outE ((c, a) :: ops) res = .app (.app (.app (.const ``outStep .nil) (.lit (.natVal (c + 1)))) (.lit (.natVal a))) (outE ops res) := by
  match ops, res, h with
  | .nil, none, h => exact absurd ⟨rfl, rfl⟩ h
  | .nil, some _, _ => rfl
  | .cons _ _, _, _ => rfl

theorem RunC.outM_step {c a : Nat} {ops : List (Nat × Nat)} {res : Option Nat} (h : ¬ (ops = .nil ∧ res = none)) :
    C.outM ((c, a) :: ops) res = .app (.app (.app C.s (natLitM ηN (c + 1))) (natLitM ηN a)) (C.outM ops res) := by
  match ops, res, h with
  | .nil, none, h => exact absurd ⟨rfl, rfl⟩ h
  | .nil, some _, _ => rfl
  | .cons _ _, _, _ => rfl

section typing
variable (hn : (E.get ηN).block = nBlock)
include hn

theorem RunC.respM_ty : ∀ rs, E[.nil] ⊢ C.respM rs : C.R
  | .nil => C.tnr
  | .cons r rs => C.trs (NaturalModel.Struct3.SK.NT.natLit_typed hn r) (respM_ty rs)

theorem RunC.outM_ty {N : Obs → Nat → Prop} {t : Obs} {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat} (h : Trace N t rs ops res) :
    E[.nil] ⊢ C.outM ops res : C.O := by
  have lit : ∀ n, E[.nil] ⊢ (natLitM ηN n : Metalean.Expr ζ 0 0) : mN ηN := fun n => NaturalModel.Struct3.SK.NT.natLit_typed hn n
  induction h with
  | done _ _ => exact C.te (lit _)
  | wait _ _ => exact C.tw (lit _) (lit _)
  | step _ _ h ih => rw [C.outM_step h.ne]; exact C.ts (lit _) (lit _) ih

end typing

section translation
variable (hL : ∀ vs n, TrM E B .nil .nil (lets vs) (.lit (.natVal n)) (natLitM ηN n))
include hL

theorem RunC.respM_tr (vs : List (Metalean.Expr ζ 0 0)) : ∀ rs, TrM E B .nil .nil (lets vs) (respE rs) (C.respM rs)
  | .nil => C.cnr.2 vs
  | .cons r rs => tr_app (Plain.app (C.crs.1 _)) (tr_app (C.crs.1 _) (C.crs.2 vs) (hL vs r)) (respM_tr vs rs)

theorem RunC.outM_tr (vs : List (Metalean.Expr ζ 0 0)) {N : Obs → Nat → Prop} {t : Obs} {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat}
    (h : Trace N t rs ops res) : TrM E B .nil .nil (lets vs) (outE ops res) (C.outM ops res) := by
  induction h with
  | done _ _ => exact tr_app (C.ce.1 _) (C.ce.2 vs) (hL vs _)
  | wait _ _ => exact tr_app (Plain.app (C.cw.1 _)) (tr_app (C.cw.1 _) (C.cw.2 vs) (hL vs _)) (hL vs _)
  | step _ _ h ih =>
    rw [outE_step h.ne, C.outM_step h.ne]
    exact tr_app (Plain.app (Plain.app (C.cs.1 _))) (tr_app (Plain.app (C.cs.1 _)) (tr_app (C.cs.1 _) (C.cs.2 vs) (hL vs _)) (hL vs _)) ih

omit hL in
theorem RunC.run_tr {vs : List (Metalean.Expr ζ 0 0)} {F t x : Lean.Expr} {F' t' x' : Metalean.Expr ζ 0 0} (h1 : TrM E B .nil .nil (lets vs) F F')
    (h2 : TrM E B .nil .nil (lets vs) t t') (h3 : TrM E B .nil .nil (lets vs) x x') :
    TrM E B .nil .nil (lets vs) (.app (.app (.app (.const ``Hydropus.IO.run .nil) F) t) x) (.app (.app (.app C.run F') t') x') :=
  tr_app (Plain.app (Plain.app (C.crun.1 _))) (tr_app (Plain.app (C.crun.1 _)) (tr_app (C.crun.1 _) (C.crun.2 vs) h1) h2) h3

omit C in
/-- A question `F i t j` to the kit that is a bound variable. -/
theorem ask_tr {vs : List (Metalean.Expr ζ 0 0)} {x i j : Nat} {t : Lean.Expr} {f t' : Metalean.Expr ζ 0 0} (h1 : TrM E B .nil .nil (lets vs) (.bvar x) f)
    (h2 : TrM E B .nil .nil (lets vs) t t') : TrM E B .nil .nil (lets vs) (.app (.app (.app (.bvar x) (.lit (.natVal i))) t) (.lit (.natVal j)))
      (.app (.app (.app f (natLitM ηN i)) t') (natLitM ηN j)) :=
  tr_app (Plain.app (Plain.app (plain_bvar _))) (tr_app (Plain.app (plain_bvar _)) (tr_app (plain_bvar _) h1 (hL vs i)) h2) (hL vs j)

end translation

variable (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
  (hL : ∀ vs n, TrM E B .nil .nil (lets vs) (.lit (.natVal n)) (natLitM ηN n)) (hP : runEqB P = true)
  {ηQ : Head ζ (.inductive Metalean.Eq.sig)} (hQ : B ``Eq = some (.ind ηQ 0)) (hQb : (E.get ηQ).block = Metalean.Eq.block)
  (hTr : ∀ vs, TrM E B .nil .nil (lets vs) (.const ``Tree .nil) Tr) {f : Metalean.Expr ζ 0 0} (K : KitTy E ηN f Tr) (hf : E[.nil] ⊢ f : C.K)
include henv hE hNat hn hL hP hQ hQb hTr K hf

/-- The equation for the tree `t`. -/
def RunC.EqAt (C : RunC E B ηN Tr) (ηQ : Head ζ (.inductive Metalean.Eq.sig)) (f : Metalean.Expr ζ 0 0) (t : Obs) (rs : List Nat) (ops : List (Nat × Nat)) (res : Option Nat) : Prop :=
  ∃ p, E[.nil] ⊢ p : Metalean.Quot.eqApp ηQ (.succ .zero) C.O (.app (.app (.app C.run f) (t.tm ηN f)) (C.respM rs)) (C.outM ops res)

/-- **The induction over the responses.** The first trace gives the shape only. -/
theorem RunC.trace {N : Obs → Nat → Prop} {t : Obs} {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat} (T : Trace N t rs ops res) (ht : t.Node)
    (H : C.EqAt ηQ f t rs ops res) : Trace (fun a j => ProvEq E ηN (a.tm ηN f) j) t rs ops res := by
  have lit : ∀ n, E[.nil] ⊢ (natLitM ηN n : Metalean.Expr ζ 0 0) : mN ηN := fun n => NaturalModel.Struct3.SK.NT.natLit_typed hn n
  have hN := tr_nat (E := E) hNat
  have tN : E[.nil] ⊢ (mN ηN : Metalean.Expr ζ 0 0) : .sort (.succ .zero) := EraseProof.Test.NVL.mN_typed hn
  have nat : ∀ {vs : List (Metalean.Expr ζ 0 0)} {x y : Lean.Expr} {x' y' V p : Metalean.Expr ζ 0 0}, TrM E B .nil .nil (lets vs) x x' → TrM E B .nil .nil (lets vs) y y' →
      E[.nil] ⊢ x' : mN ηN → E[.nil] ⊢ y' : mN ηN →
      TrM E B .nil .nil (lets vs) (.app (.app (.app (.const ``Eq (.cons (.succ .zero) .nil)) (.const ``Nat .nil)) x) y) V → E[.nil] ⊢ p : V →
      E[.nil] ⊢ p : Metalean.Quot.eqApp ηQ (.succ .zero) (mN ηN) x' y' :=
    fun h1 h2 h3 h4 h5 h6 => conv_tr hE h5 (tr_eq hQ (hN _) h1 h2) (Metalean.Quot.eqApp_congr hQb tN h3 h4) h6
  have eqO : ∀ {vs : List (Metalean.Expr ζ 0 0)} {x y : Lean.Expr} {x' y' : Metalean.Expr ζ 0 0}, TrM E B .nil .nil (lets vs) x x' → TrM E B .nil .nil (lets vs) y y' →
      TrM E B .nil .nil (lets vs) (.app (.app (.app (.const ``Eq (.cons (.succ .zero) .nil)) (.const ``Out .nil)) x) y) (Metalean.Quot.eqApp ηQ (.succ .zero) C.O x' y') :=
    fun h1 h2 => tr_eq hQ (C.cO.2 _) h1 h2
  induction T with
  | @done t rs n _ _ =>
    obtain ⟨p, hp⟩ := H
    have q : ∀ {nm : Name} {ty : Lean.Expr} {i : Nat} {r : Lean.Expr} {r' : Metalean.Expr ζ 0 0}, (nm, ty) ∈ runThms →
        ty = (.forallE `F (.const ``KitFn .nil) (.forallE `t (.const ``Tree .nil) (.forallE `rs (.const ``Resp .nil) (.forallE `n (.const ``Nat .nil)
          (.forallE `h (.app (.app (.app (.const ``Eq (.cons (.succ .zero) .nil)) (.const ``Out .nil)) (.app (.app (.app (.const ``Hydropus.IO.run .nil) (.bvar 3)) (.bvar 2)) (.bvar 1)))
            (.app (.const ``outEnd .nil) (.bvar 0)))
            (.app (.app (.app (.const ``Eq (.cons (.succ .zero) .nil)) (.const ``Nat .nil))
              (.app (.app (.app (.bvar 4) (.lit (.natVal 1))) (.bvar 3)) (.lit (.natVal i)))) r) .default) .default) .default) .default) .default) →
        (∀ p, TrM E B .nil .nil (lets [p, natLitM ηN n, C.respM rs, t.tm ηN f, f]) r r') → E[.nil] ⊢ r' : mN ηN →
        ∃ p, E[.nil] ⊢ p : Metalean.Quot.eqApp ηQ (.succ .zero) (mN ηN) ((t.ask i).tm ηN f) r' := by
      intro nm ty i r r' hm hty hr hr'
      obtain ⟨_, _, g0, q0⟩ := thm_of henv hE hP hm
      rw [hty] at g0
      obtain ⟨_, g1, q1⟩ := spec henv hE g0 q0 (C.cK.2 _) hf
      obtain ⟨_, g2, q2⟩ := spec henv hE g1 q1 (hTr _) (K.node hn ht)
      obtain ⟨_, g3, q3⟩ := spec henv hE g2 q2 (C.cR.2 _) (C.respM_ty hn rs)
      obtain ⟨_, g4, q4⟩ := spec henv hE g3 q3 (hN _) (lit n)
      obtain ⟨_, g5, q5⟩ := spec henv hE g4 q4 (eqO (C.run_tr (.bvar rfl) (.bvar rfl) (.bvar rfl)) (tr_app (C.ce.1 _) (C.ce.2 _) (.bvar rfl))) hp
      exact ⟨_, nat (ask_tr hL (.bvar rfl) (.bvar rfl)) (hr _) (K.asked hn ht i) hr' g5 q5⟩
    refine .done ⟨ηQ, ?_⟩ ⟨ηQ, ?_⟩
    · obtain ⟨p, h⟩ := q (nm := ``run_end_kind) (i := 0) (r := .lit (.natVal 0)) (.head _) rfl (fun _ => hL _ 0) (lit 0)
      exact ⟨p, hQb, h⟩
    · obtain ⟨p, h⟩ := q (nm := ``run_end_arg) (i := 1) (r := .bvar 1) (.tail _ (.head _)) rfl (fun _ => .bvar rfl) (lit n)
      exact ⟨p, hQb, h⟩
  | @wait t c a _ _ =>
    obtain ⟨p, hp⟩ := H
    have q : ∀ {nm : Name} {ty : Lean.Expr} {i : Nat} {r : Lean.Expr} {r' : Metalean.Expr ζ 0 0}, (nm, ty) ∈ runThms →
        ty = (.forallE `F (.const ``KitFn .nil) (.forallE `t (.const ``Tree .nil) (.forallE `k (.const ``Nat .nil) (.forallE `a (.const ``Nat .nil)
          (.forallE `h (.app (.app (.app (.const ``Eq (.cons (.succ .zero) .nil)) (.const ``Out .nil)) (.app (.app (.app (.const ``Hydropus.IO.run .nil) (.bvar 3)) (.bvar 2)) (.const ``noResp .nil)))
            (.app (.app (.const ``outWait .nil) (.bvar 1)) (.bvar 0)))
            (.app (.app (.app (.const ``Eq (.cons (.succ .zero) .nil)) (.const ``Nat .nil))
              (.app (.app (.app (.bvar 4) (.lit (.natVal 1))) (.bvar 3)) (.lit (.natVal i)))) r) .default) .default) .default) .default) .default) →
        (∀ p, TrM E B .nil .nil (lets [p, natLitM ηN a, natLitM ηN (c + 1), t.tm ηN f, f]) r r') → E[.nil] ⊢ r' : mN ηN →
        ∃ p, E[.nil] ⊢ p : Metalean.Quot.eqApp ηQ (.succ .zero) (mN ηN) ((t.ask i).tm ηN f) r' := by
      intro nm ty i r r' hm hty hr hr'
      obtain ⟨_, _, g0, q0⟩ := thm_of henv hE hP hm
      rw [hty] at g0
      obtain ⟨_, g1, q1⟩ := spec henv hE g0 q0 (C.cK.2 _) hf
      obtain ⟨_, g2, q2⟩ := spec henv hE g1 q1 (hTr _) (K.node hn ht)
      obtain ⟨_, g3, q3⟩ := spec henv hE g2 q2 (hN _) (lit (c + 1))
      obtain ⟨_, g4, q4⟩ := spec henv hE g3 q3 (hN _) (lit a)
      obtain ⟨_, g5, q5⟩ := spec henv hE g4 q4 (eqO (C.run_tr (.bvar rfl) (.bvar rfl) (C.cnr.2 _))
        (tr_app (Plain.app (C.cw.1 _)) (tr_app (C.cw.1 _) (C.cw.2 _) (.bvar rfl)) (.bvar rfl))) hp
      exact ⟨_, nat (ask_tr hL (.bvar rfl) (.bvar rfl)) (hr _) (K.asked hn ht i) hr' g5 q5⟩
    refine .wait ⟨ηQ, ?_⟩ ⟨ηQ, ?_⟩
    · obtain ⟨p, h⟩ := q (nm := ``run_wait_kind) (i := 0) (r := .bvar 2) (.tail _ (.tail _ (.head _))) rfl (fun _ => .bvar rfl) (lit (c + 1))
      exact ⟨p, hQb, h⟩
    · obtain ⟨p, h⟩ := q (nm := ``run_wait_arg) (i := 1) (r := .bvar 1) (.tail _ (.tail _ (.tail _ (.head _)))) rfl (fun _ => .bvar rfl) (lit a)
      exact ⟨p, hQb, h⟩
  | @step t c a r₀ rs ops res _ _ T ih =>
    obtain ⟨p, hp⟩ := H
    rw [C.outM_step T.ne] at hp
    have q : ∀ {nm : Name} {ty b : Lean.Expr}, (nm, ty) ∈ runThms →
        ty = (.forallE `F (.const ``KitFn .nil) (.forallE `t (.const ``Tree .nil) (.forallE `r (.const ``Nat .nil) (.forallE `rs (.const ``Resp .nil) (.forallE `k (.const ``Nat .nil)
          (.forallE `a (.const ``Nat .nil) (.forallE `o (.const ``Out .nil)
          (.forallE `h (.app (.app (.app (.const ``Eq (.cons (.succ .zero) .nil)) (.const ``Out .nil))
              (.app (.app (.app (.const ``Hydropus.IO.run .nil) (.bvar 6)) (.bvar 5)) (.app (.app (.const ``resp .nil) (.bvar 4)) (.bvar 3))))
            (.app (.app (.app (.const ``outStep .nil) (.bvar 2)) (.bvar 1)) (.bvar 0)))
            b .default) .default) .default) .default) .default) .default) .default) .default) →
        ∃ V p', TrM E B .nil .nil (lets [p, C.outM ops res, natLitM ηN a, natLitM ηN (c + 1), C.respM rs, natLitM ηN r₀, t.tm ηN f, f]) b V ∧ E[.nil] ⊢ p' : V := by
      intro nm ty b hm hty
      obtain ⟨_, _, g0, q0⟩ := thm_of henv hE hP hm
      rw [hty] at g0
      obtain ⟨_, g1, q1⟩ := spec henv hE g0 q0 (C.cK.2 _) hf
      obtain ⟨_, g2, q2⟩ := spec henv hE g1 q1 (hTr _) (K.node hn ht)
      obtain ⟨_, g3, q3⟩ := spec henv hE g2 q2 (hN _) (lit r₀)
      obtain ⟨_, g4, q4⟩ := spec henv hE g3 q3 (C.cR.2 _) (C.respM_ty hn rs)
      obtain ⟨_, g5, q5⟩ := spec henv hE g4 q4 (hN _) (lit (c + 1))
      obtain ⟨_, g6, q6⟩ := spec henv hE g5 q5 (hN _) (lit a)
      obtain ⟨_, g7, q7⟩ := spec henv hE g6 q6 (C.cO.2 _) (C.outM_ty hn T)
      obtain ⟨_, g8, q8⟩ := spec henv hE g7 q7 (eqO (C.run_tr (.bvar rfl) (.bvar rfl)
          (tr_app (Plain.app (C.crs.1 _)) (tr_app (C.crs.1 _) (C.crs.2 _) (.bvar rfl)) (.bvar rfl)))
        (tr_app (Plain.app (Plain.app (C.cs.1 _))) (tr_app (Plain.app (C.cs.1 _)) (tr_app (C.cs.1 _) (C.cs.2 _) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))) hp
      exact ⟨_, _, g8, q8⟩
    refine .step ⟨ηQ, ?_⟩ ⟨ηQ, ?_⟩ (ih (.next r₀ ht) ?_)
    · obtain ⟨_, p', g, h⟩ := q (nm := ``run_step_kind) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) rfl
      exact ⟨p', hQb, nat (ask_tr hL (.bvar rfl) (.bvar rfl)) (.bvar rfl) (K.asked hn ht 0) (lit (c + 1)) g h⟩
    · obtain ⟨_, p', g, h⟩ := q (nm := ``run_step_arg) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) rfl
      exact ⟨p', hQb, nat (ask_tr hL (.bvar rfl) (.bvar rfl)) (.bvar rfl) (K.asked hn ht 1) (lit a) g h⟩
    · obtain ⟨_, p', g, h⟩ := q (nm := ``run_step_next) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) rfl
      have nx := tr_app (Plain.app (Plain.app (Plain.app (plain_bvar 7)))) (tr_app (Plain.app (Plain.app (plain_bvar 7))) (tr_app (Plain.app (plain_bvar 7))
        (tr_app (plain_bvar 7) (TrM.bvar rfl) (hL _ 2)) (TrM.bvar (i := 6) rfl)) (TrM.bvar (i := 5) rfl)) (hL [p, C.outM ops res, natLitM ηN a, natLitM ηN (c + 1), C.respM rs, natLitM ηN r₀, t.tm ηN f, f] 0)
      exact ⟨p', conv_tr hE g (eqO (C.run_tr (.bvar rfl) nx (.bvar rfl)) (.bvar rfl))
        (Metalean.Quot.eqApp_congr hQb C.tO (C.trun hf (K.node hn (.next r₀ ht)) (C.respM_ty hn rs)) (C.outM_ty hn T)) h⟩

end main

/-! ## The premise of a call as one proposition -/

/-- **The environment proves `run F (F 0) rs = o` for the kit `F := e`**: `o` has the operations `ops` and the result `res`. The term `e` is a kit, also by its type `KitFn`. -/
def ProvesRun (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (e : Lean.Expr) (rs : List Nat) (ops : List (Nat × Nat)) (res : Option Nat) : Prop :=
  ∃ f Tr K V p, TrM E B .nil .nil .nil e f ∧ KitTy E ηN f Tr ∧ TrM E B .nil .nil .nil (.const ``Tree .nil) Tr ∧ TrM E B .nil .nil .nil (.const ``KitFn .nil) K ∧
    E[.nil] ⊢ f : K ∧ TrM E B .nil .nil (lets [f]) (runProp rs ops res) V ∧ E[.nil] ⊢ p : V

/-- **One proposition for a call gives the trace of `kit_total`.** `T` says that `rs`, `ops` and `res` fit together; for a call this holds by definition. -/
theorem ProvesRun.trace {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)} (S : StdEnv P E B ηN) (hP : runEqB P = true) {e : Lean.Expr}
    {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat} (T : Trace (fun _ _ => True) .start rs ops res) (h : ProvesRun E B ηN e rs ops res) :
    Trace (EqObs E B ηN e e) .start rs ops res := by
  obtain ⟨f, Tr, K₀, V, p, h1, K, h2, h3, h4, h5, h6⟩ := h
  have hB := hP
  simp only [runEqB, Bool.and_eq_true] at hB
  obtain ⟨⟨o₀, hz⟩, o₁, hs⟩ := natCtorsB_snd S.prog S.nat hB.1.1.1
  have hL : ∀ vs n, TrM E B .nil .nil (lets vs) (.lit (.natVal n)) (natLitM ηN n) := fun vs n => .lit S.nat hz hs
  have hTr : ∀ vs, TrM E B .nil .nil (lets vs) (.const ``Tree .nil) Tr := const_any (vs₀ := .nil) h2
  obtain ⟨C⟩ := runC_of S.prog S.wf S.nat hP hTr
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hB.1.1.2
  obtain ⟨b, hb, -⟩ := S.prog.lookup S.wf hci
  obtain ⟨ηQ, hQ, hQb⟩ := S.eq (by rw [hb]; exact nofun)
  have hf : E[.nil] ⊢ f : C.K := conv_tr S.wf (vs := .nil) h3 (C.cK.2 .nil) C.tK h4
  have hv : TrM E B .nil .nil (lets [f]) (.bvar 0) f := .bvar rfl
  have hV : TrM E B .nil .nil (lets [f]) (runProp rs ops res) (Metalean.Quot.eqApp ηQ (.succ .zero) C.O
      (.app (.app (.app C.run f) (Obs.start.tm ηN f)) (C.respM rs)) (C.outM ops res)) :=
    tr_eq hQ (C.cO.2 _) (C.run_tr hv (tr_app (plain_bvar _) hv (hL _ 0)) (C.respM_tr hL _ rs)) (C.outM_tr hL _ T)
  have H := C.trace S.prog S.wf S.nat S.block hL hP hQ hQb hTr K hf T .start ⟨p, conv_tr S.wf h5 hV
    (Metalean.Quot.eqApp_congr hQb C.tO (C.trun hf K.start (C.respM_ty S.block rs)) (C.outM_ty S.block T)) h6⟩
  exact H.mono_ask (fun t i n ht h => EqObs.of_proof S.block h1 K (K.asked S.block ht i) h) .start

end Hydropus.IO
