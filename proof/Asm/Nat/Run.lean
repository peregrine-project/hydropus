import Asm.Nat.Oracle
import EraseProof.Core.Frame
import EraseProof.Core.State
import EraseProof.Test.Run

/-!
# The eraser's run on an operation that it emits as an axiom

At the pure backend, under `extern := .preferAxiom`, the eraser emits a definition tagged
`@[extern]`, such as Lean's `Nat.add`, as a λ□ axiom.

* `addAxiom_run`: `addAxiom n`, for a constant `n` that is not registered, returns the state
  `regAx st n`, which registers `n` and declares it without a body.
* `visitMutual_extern`: `visitMutual` on such a definition, alone in its block and without an inline
  attribute, does the same.
* `OpEmit pc cfg n`: the constant `n` is an axiom of the declarations, or such a definition.
-/

open Lean Erasure EraseProof EraseProof.TravFrame
open EraseProof.Test (withApp_const)

namespace AsmNat
variable {pc : PureCtx} {st : ErasureState} {tc : TravCtx} {ps : PureState} {fuel : Nat}

theorem runPure_read' : (read : EraseT PureM TravCtx).runPure st tc pc ps = .ok ((tc, st), ps) :=
  rfl

theorem visitExpr_app_step {f a : Expr}
    (hE : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals (.app f a) = .ok false) :
    (visitExpr (m := PureM) (fuel + 1) (.app f a)).runPure st tc pc ps =
      (visitApp (m := PureM) fuel (.app f a)).runPure st tc pc ps := by
  rw [visitExpr]
  rw [runPure_read_bind, runPure_read_bind, runPure_bind, runPure_liftM, isErasable_run, hE]
  rfl

theorem visitExpr_lit_step {l : Literal}
    (hE : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals (.lit l) = .ok false) :
    (visitExpr (m := PureM) (fuel + 1) (.lit l)).runPure st tc pc ps =
      (visitLiteral (m := PureM) fuel l).runPure st tc pc ps := by
  rw [visitExpr]
  rw [runPure_read_bind, runPure_read_bind, runPure_bind, runPure_liftM, isErasable_run, hE]
  rfl


theorem visitApp_app2 {n : Name} {A B : Expr} :
    (visitApp (m := PureM) (fuel + 1) (.app (.app (.const n List.nil) A) B)).runPure st tc pc ps =
      (visitConstApp (m := PureM) fuel (.app (.app (.const n List.nil) A) B)).runPure st tc pc ps := by
  rw [visitApp]
  rfl

theorem withApp_app2 {γ : Sort _} (n : Name) (us : List Level) (A B : Expr)
    (k : Expr → Array Expr → γ) :
    (Expr.app (.app (.const n us) A) B).withApp k = k (.const n us) #[A, B] := by
  krfl

theorem visitConstApp_ax2 {n : Name} {A B : Expr} {av : AxiomVal}
    (hf : findConst pc.decls n = some (.axiomInfo av)) :
    (visitConstApp (m := PureM) (fuel + 1) (.app (.app (.const n List.nil) A) B)).runPure st tc pc ps =
      ((visitConst (m := PureM) fuel (.const n List.nil)) >>= fun f =>
        visitAppArgs (m := PureM) fuel f #[A, B]).runPure st tc pc ps := by
  rw [visitConstApp, withApp_app2]
  have hc : Erasure.casesInfo? pc.decls n = none := by
    unfold Erasure.casesInfo?
    split
    · simp [hf]
    · rfl
  have ha : Erasure.ctorArity? pc.decls n = none := by
    simp [Erasure.ctorArity?, hf]
  have h1 : (ReaderT.run (Backend.casesInfo? (m := PureM) n) pc).run ps =
      .ok (Erasure.casesInfo? pc.decls n, ps) := rfl
  have h2 : (ReaderT.run (Backend.ctorArity? (m := PureM) n) pc).run ps =
      .ok (Erasure.ctorArity? pc.decls n, ps) := rfl
  have h3 : (ReaderT.run (Backend.findConst? (m := PureM) n) pc).run ps =
      .ok (findConst pc.decls n, ps) := rfl
  have hb : ∀ {α β : Type} (a : α) (f : α → Except EraseError β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  simp only [runPure_bind, runPure_liftM, h1, h2, h3, hc, ha, hf, hb]

/-- The state after `addAxiom n`. -/
def regAx (st : ErasureState) (n : Name) : ErasureState :=
  ErasureState.mk st.inductives (st.constants.insert n (toKername n))
    ((toKername n, GlobalDecl.constantDecl ⟨none⟩) :: st.gdecls) st.inlinings st.inlinedSizes

theorem hbind {α β : Type} (a : α) (f : α → Except EraseError β) : (Except.ok a >>= f) = f a := rfl

theorem visitConst_run {n : Name} {us : List Level} (hfix : tc.fixvars = none) :
    (visitConst (m := PureM) (fuel + 1) (.const n us)).runPure st tc pc ps =
      (do let r ← (get_constant_kername (m := PureM) fuel n).runPure st tc pc ps
          pure ((LBTerm.const r.1.1, r.1.2), r.2)) := by
  rw [visitConst]
  simp only [runPure_read_bind, hfix, Option.bind_none]
  rfl

theorem get_constant_kername_reg {n : Name} {kn : Kername} (h : st.constants[n]? = some kn) :
    (get_constant_kername (m := PureM) (fuel + 1) n).runPure st tc pc ps = .ok ((kn, st), ps) := by
  rw [get_constant_kername]
  show (match st.constants.get? n with
    | some kn => (pure kn : EraseT PureM Kername)
    | _ => _).runPure st tc pc ps = _
  rw [Erasure.AssocMap.get?_eq_getElem?, h]
  rfl

theorem addAxiom_run {n : Name} (h : st.constants[n]? = none) :
    (addAxiom (m := PureM) n).runPure st tc pc ps =
      .ok (((), regAx st n), ps) := by
  have hmem : ¬ n ∈ st.constants := by
    rw [Erasure.AssocMap.mem_iff_isSome_getElem?, h]
    exact Bool.false_ne_true
  simp only [EraseT.runPure, addAxiom, Erasure.AssocMap.contains_iff_mem, StateT.run_bind,
    StateT.run_get, pure_bind, hmem, ↓reduceIte, StateT.run_modify, ReaderT.run_pure,
    StateT.run_pure]
  rfl

theorem visitMutual_ax {n : Name} {av : AxiomVal}
    (hf : findConst pc.decls n = some (.axiomInfo av)) (hn : av.name = n)
    (hinl : pc.view.inlineAttr? n = none) (h : st.constants[n]? = none) :
    (visitMutual (m := PureM) (fuel + 1) n).runPure st tc pc ps =
      .ok (((), regAx st n), ps) := by
  rw [visitMutual]
  have h1 : (ReaderT.run (Backend.declInfo? (m := PureM) tc.config n) pc).run ps =
      .ok (some (.axiomInfo av), ps) := by
    show Except.ok ((findConst pc.decls n).map _, ps) = _
    rw [hf]
    rfl
  have h2 : (ReaderT.run (Backend.inlineAttr? (m := PureM) n) pc).run ps = .ok (none, ps) := by
    show Except.ok (pc.view.inlineAttr? n, ps) = _
    rw [hinl]
  have h3 : ∀ (s : String), (getOrFail (some (ConstantInfo.axiomInfo av)) s : EraseT PureM ConstantInfo).runPure st tc pc ps =
      .ok ((.axiomInfo av, st), ps) := fun _ => rfl
  have h4 : ∀ (s : String), (ReaderT.run (Backend.log (m := PureM) s) pc).run ps = .ok ((), ps) :=
    fun _ => rfl
  have hall : (ConstantInfo.axiomInfo av).all = [n] := by rw [← hn]; rfl
  have h5 : (ReaderT.run (Backend.isExtern (m := PureM) n) pc).run ps =
      .ok (pc.view.isExtern n, ps) := rfl
  have hval : (ConstantInfo.axiomInfo av).value? true = none := rfl
  simp only [runPure_bind, runPure_read', runPure_liftM, h1, h2, h3, h4, h5, hbind, hall, hval,
    List.length_singleton, beq_self_eq_true, Bool.true_and, ↓reduceIte, Bool.false_eq_true,
    addAxiom_run h]

-- The kernel check of this rewrite of `visitMutual`'s body takes about 80 s.
set_option maxHeartbeats 4000000 in
/-- `visitMutual` on a definition tagged `@[extern]` under `extern := .preferAxiom`: `addAxiom`. -/
theorem visitMutual_extern {n : Name} {dv : DefinitionVal}
    (h1 : (ReaderT.run (Backend.declInfo? (m := PureM) tc.config n) pc).run ps =
      .ok (some (.defnInfo dv), ps))
    (hall : dv.all = [n]) (hext : pc.view.isExtern n = true)
    (hcfg : tc.config.extern = .preferAxiom)
    (hinl : pc.view.inlineAttr? n = none) (h : st.constants[n]? = none) :
    (visitMutual (m := PureM) (fuel + 1) n).runPure st tc pc ps =
      .ok (((), regAx st n), ps) := by
  rw [visitMutual]
  have h2 : (ReaderT.run (Backend.inlineAttr? (m := PureM) n) pc).run ps = .ok (none, ps) := by
    show Except.ok (pc.view.inlineAttr? n, ps) = _
    rw [hinl]
  have h3 : ∀ (s : String), (getOrFail (some (ConstantInfo.defnInfo dv)) s :
      EraseT PureM ConstantInfo).runPure st tc pc ps = .ok ((.defnInfo dv, st), ps) := fun _ => rfl
  have h4 : ∀ (s : String), (ReaderT.run (Backend.log (m := PureM) s) pc).run ps = .ok ((), ps) :=
    fun _ => rfl
  have h5 : (ReaderT.run (Backend.isExtern (m := PureM) n) pc).run ps =
      .ok (pc.view.isExtern n, ps) := rfl
  have hall' : (ConstantInfo.defnInfo dv).all = [n] := hall
  have hval : (ConstantInfo.defnInfo dv).value? true = some dv.value := rfl
  simp only [runPure_bind, runPure_read', runPure_liftM, h1, h2, h3, h4, h5, hbind, hall', hval,
    hext, hcfg, List.length_singleton, beq_self_eq_true, Bool.true_and, ↓reduceIte,
    Bool.false_eq_true, addAxiom_run h]

/-- `declInfo?` on a definition: a definition with the same block. -/
theorem declInfo_defn {n : Name} {dv : DefinitionVal}
    (hf : findConst pc.decls n = some (.defnInfo dv)) :
    ∃ dv' : DefinitionVal, (ReaderT.run (Backend.declInfo? (m := PureM) tc.config n) pc).run ps =
      .ok (some (.defnInfo dv'), ps) ∧ dv'.all = dv.all := by
  cases hp : preDef? pc.view tc.config (.defnInfo dv) with
  | none =>
    refine ⟨dv, ?_, rfl⟩
    show Except.ok ((findConst pc.decls n).map _, ps) = _
    rw [hf]
    simp only [Option.map_some, hp]
  | some pre =>
    refine ⟨{ dv with value := pre }, ?_, rfl⟩
    show Except.ok ((findConst pc.decls n).map _, ps) = _
    rw [hf]
    simp only [Option.map_some, hp]

theorem regAx_get (st : ErasureState) (n : Name) :
    (regAx st n).constants[n]? = some (toKername n) := by
  simp [regAx]

theorem get_constant_kername_ax {n : Name} {av : AxiomVal}
    (hf : findConst pc.decls n = some (.axiomInfo av)) (hn : av.name = n)
    (hinl : pc.view.inlineAttr? n = none) (h : st.constants[n]? = none) :
    (get_constant_kername (m := PureM) (fuel + 2) n).runPure st tc pc ps =
      .ok ((toKername n, regAx st n), ps) := by
  rw [get_constant_kername]
  show (match st.constants.get? n with
    | some kn => (pure kn : EraseT PureM Kername)
    | _ => _).runPure st tc pc ps = _
  rw [Erasure.AssocMap.get?_eq_getElem?, h]
  simp only [runPure_bind, visitMutual_ax hf hn hinl h, hbind]
  show (getOrFail ((regAx st n).constants[n]?) _ : EraseT PureM Kername).runPure _ tc pc ps = _
  rw [regAx_get]
  rfl

theorem hpureR {α : Type} (x : α) :
    (pure x : EraseT PureM α).runPure st tc pc ps = .ok ((x, st), ps) := rfl

theorem visitAppArgs_two (f : LBTerm) (A B : Expr) :
    (visitAppArgs (m := PureM) (fuel + 1) f #[A, B]).runPure st tc pc ps =
      (do let rA ← (visitExpr (m := PureM) fuel A).runPure st tc pc ps
          let rB ← (visitExpr (m := PureM) fuel B).runPure rA.1.2 tc pc rA.2
          pure ((LBTerm.app (.app f rA.1.1) rB.1.1, rB.1.2), rB.2)) := by
  rw [visitAppArgs]
  simp only [List.foldlM_toArray, List.foldlM_cons, List.foldlM_nil]
  simp only [runPure_bind]
  rcases (visitExpr (m := PureM) fuel A).runPure st tc pc ps with _ | r
  · rfl
  · simp only [hbind, hpureR]
    rcases (visitExpr (m := PureM) fuel B).runPure r.1.2 tc pc r.2 with _ | r'
    · rfl
    · rfl


/-! ## Unary operations -/

theorem visitApp_app1 {n : Name} {A : Expr} :
    (visitApp (m := PureM) (fuel + 1) (.app (.const n List.nil) A)).runPure st tc pc ps =
      (visitConstApp (m := PureM) fuel (.app (.const n List.nil) A)).runPure st tc pc ps := by
  rw [visitApp]
  rfl

theorem withApp_app1' {γ : Sort _} (n : Name) (us : List Level) (A : Expr)
    (k : Expr → Array Expr → γ) :
    (Expr.app (.const n us) A).withApp k = k (.const n us) #[A] := by
  krfl

theorem visitConstApp_ax1 {n : Name} {A : Expr} {av : AxiomVal}
    (hf : findConst pc.decls n = some (.axiomInfo av)) :
    (visitConstApp (m := PureM) (fuel + 1) (.app (.const n List.nil) A)).runPure st tc pc ps =
      ((visitConst (m := PureM) fuel (.const n List.nil)) >>= fun f =>
        visitAppArgs (m := PureM) fuel f #[A]).runPure st tc pc ps := by
  rw [visitConstApp, withApp_app1']
  have hc : Erasure.casesInfo? pc.decls n = none := by
    unfold Erasure.casesInfo?
    split
    · simp [hf]
    · rfl
  have ha : Erasure.ctorArity? pc.decls n = none := by
    simp [Erasure.ctorArity?, hf]
  have h1 : (ReaderT.run (Backend.casesInfo? (m := PureM) n) pc).run ps =
      .ok (Erasure.casesInfo? pc.decls n, ps) := rfl
  have h2 : (ReaderT.run (Backend.ctorArity? (m := PureM) n) pc).run ps =
      .ok (Erasure.ctorArity? pc.decls n, ps) := rfl
  have h3 : (ReaderT.run (Backend.findConst? (m := PureM) n) pc).run ps =
      .ok (findConst pc.decls n, ps) := rfl
  simp only [runPure_bind, runPure_liftM, h1, h2, h3, hc, ha, hf, hbind]

theorem visitAppArgs_one (f : LBTerm) (A : Expr) :
    (visitAppArgs (m := PureM) (fuel + 1) f #[A]).runPure st tc pc ps =
      (do let rA ← (visitExpr (m := PureM) fuel A).runPure st tc pc ps
          pure ((LBTerm.app f rA.1.1, rA.1.2), rA.2)) := by
  rw [visitAppArgs]
  simp only [List.foldlM_toArray, List.foldlM_cons, List.foldlM_nil]
  simp only [runPure_bind]
  rcases (visitExpr (m := PureM) fuel A).runPure st tc pc ps with _ | r
  · rfl
  · rfl

/-! ## Operations: axioms, or definitions tagged `@[extern]` -/

/-- How the eraser emits an operation as a λ□ axiom: it is an axiom of the declarations, or a
definition of a single-declaration block tagged `@[extern]` in the view (Lean's `Nat.add`, …) under
`extern := .preferAxiom`, and not a recognized `casesOn`. -/
def OpEmit (pc : PureCtx) (cfg : ErasureConfig) (n : Name) : Prop :=
  (∃ av, findConst pc.decls n = some (.axiomInfo av)) ∨
  (∃ dv, findConst pc.decls n = some (.defnInfo dv) ∧ dv.all = [n] ∧
    pc.view.isExtern n = true ∧ Erasure.casesInfo? pc.decls n = none ∧ cfg.extern = .preferAxiom)

theorem OpEmit.casesInfo {cfg : ErasureConfig} {n : Name} (h : OpEmit pc cfg n) :
    Erasure.casesInfo? pc.decls n = none := by
  rcases h with ⟨av, hf⟩ | ⟨_, _, _, _, hc, _⟩
  · unfold Erasure.casesInfo?
    split
    · simp [hf]
    · rfl
  · exact hc

theorem visitConstApp_op2 {n : Name} {A B : Expr} (hE : OpEmit pc tc.config n) :
    (visitConstApp (m := PureM) (fuel + 1) (.app (.app (.const n List.nil) A) B)).runPure st tc pc ps =
      ((visitConst (m := PureM) fuel (.const n List.nil)) >>= fun f =>
        visitAppArgs (m := PureM) fuel f #[A, B]).runPure st tc pc ps := by
  rcases hE with ⟨av, hf⟩ | ⟨dv, hf, -, -, hc, -⟩
  · exact visitConstApp_ax2 hf
  · rw [visitConstApp, withApp_app2]
    have ha : Erasure.ctorArity? pc.decls n = none := by
      simp [Erasure.ctorArity?, hf]
    have h1 : (ReaderT.run (Backend.casesInfo? (m := PureM) n) pc).run ps =
        .ok (Erasure.casesInfo? pc.decls n, ps) := rfl
    have h2 : (ReaderT.run (Backend.ctorArity? (m := PureM) n) pc).run ps =
        .ok (Erasure.ctorArity? pc.decls n, ps) := rfl
    have h3 : (ReaderT.run (Backend.findConst? (m := PureM) n) pc).run ps =
        .ok (findConst pc.decls n, ps) := rfl
    simp only [runPure_bind, runPure_liftM, h1, h2, h3, hc, ha, hf, hbind]

theorem visitConstApp_op1 {n : Name} {A : Expr} (hE : OpEmit pc tc.config n) :
    (visitConstApp (m := PureM) (fuel + 1) (.app (.const n List.nil) A)).runPure st tc pc ps =
      ((visitConst (m := PureM) fuel (.const n List.nil)) >>= fun f =>
        visitAppArgs (m := PureM) fuel f #[A]).runPure st tc pc ps := by
  rcases hE with ⟨av, hf⟩ | ⟨dv, hf, -, -, hc, -⟩
  · exact visitConstApp_ax1 hf
  · rw [visitConstApp, withApp_app1']
    have ha : Erasure.ctorArity? pc.decls n = none := by
      simp [Erasure.ctorArity?, hf]
    have h1 : (ReaderT.run (Backend.casesInfo? (m := PureM) n) pc).run ps =
        .ok (Erasure.casesInfo? pc.decls n, ps) := rfl
    have h2 : (ReaderT.run (Backend.ctorArity? (m := PureM) n) pc).run ps =
        .ok (Erasure.ctorArity? pc.decls n, ps) := rfl
    have h3 : (ReaderT.run (Backend.findConst? (m := PureM) n) pc).run ps =
        .ok (findConst pc.decls n, ps) := rfl
    simp only [runPure_bind, runPure_liftM, h1, h2, h3, hc, ha, hf, hbind]

theorem visitMutual_op {n : Name} (hE : OpEmit pc tc.config n)
    (hinl : pc.view.inlineAttr? n = none) (h : st.constants[n]? = none) :
    (visitMutual (m := PureM) (fuel + 1) n).runPure st tc pc ps = .ok (((), regAx st n), ps) := by
  rcases hE with ⟨av, hf⟩ | ⟨dv, hf, hall, hext, _, hcfg⟩
  · have hn : av.name = n := by
      have := List.find?_some hf
      exact beq_iff_eq.mp this
    exact visitMutual_ax hf hn hinl h
  · obtain ⟨dv', h1, hall'⟩ := declInfo_defn (tc := tc) (ps := ps) hf
    exact visitMutual_extern h1 (hall'.trans hall) hext hcfg hinl h

theorem get_constant_kername_op {n : Name} (hE : OpEmit pc tc.config n)
    (hinl : pc.view.inlineAttr? n = none) (h : st.constants[n]? = none) :
    (get_constant_kername (m := PureM) (fuel + 2) n).runPure st tc pc ps =
      .ok ((toKername n, regAx st n), ps) := by
  rw [get_constant_kername]
  show (match st.constants.get? n with
    | some kn => (pure kn : EraseT PureM Kername)
    | _ => _).runPure st tc pc ps = _
  rw [Erasure.AssocMap.get?_eq_getElem?, h]
  simp only [runPure_bind, visitMutual_op hE hinl h, hbind]
  show (getOrFail ((regAx st n).constants[n]?) _ : EraseT PureM Kername).runPure _ tc pc ps = _
  rw [regAx_get]
  rfl

/-! ## The state invariant -/

/-- Every registered constant's kername is `toKername` of it and an axiom of the λ□
environment. -/
structure AxSt (st : ErasureState) : Prop where
  reg : ∀ n kn, st.constants[n]? = some kn →
    kn = toKername n ∧ lookupConst st.gdecls kn = some ⟨none⟩

theorem axSt_empty : AxSt ({} : ErasureState) := by
  refine ⟨fun n kn h => ?_⟩
  simp at h

theorem lookupConst_cons_ax (L : GlobalDeclarations) (k kn : Kername)
    (hL : lookupConst L kn = some ⟨none⟩) :
    lookupConst ((k, .constantDecl ⟨none⟩) :: L) kn = some ⟨none⟩ := by
  unfold lookupConst at hL ⊢
  rw [List.find?_cons]
  cases (k == kn) <;> simp [hL]

theorem lookupConst_cons_self (L : GlobalDeclarations) (kn : Kername) :
    lookupConst ((kn, .constantDecl ⟨none⟩) :: L) kn = some ⟨none⟩ := by
  unfold lookupConst
  rw [List.find?_cons]
  simp [EraseProof.StateLemmas.kername_beq_self]

/-- Registrations are kept. -/
def Mono (st st' : ErasureState) : Prop :=
  ∀ (n : Name) (kn : Kername), st.constants[n]? = some kn → st'.constants[n]? = some kn

theorem Mono.refl (st : ErasureState) : Mono st st := fun _ _ h => h

theorem Mono.trans {s₁ s₂ s₃ : ErasureState} (h₁ : Mono s₁ s₂) (h₂ : Mono s₂ s₃) : Mono s₁ s₃ :=
  fun n kn h => h₂ n kn (h₁ n kn h)

theorem regAx_getElem? (st : ErasureState) (n n' : Name) :
    (regAx st n).constants[n']? = if n == n' then some (toKername n) else st.constants[n']? := by
  simp only [regAx]
  rw [Erasure.AssocMap.getElem?_insert]

theorem mono_regAx {st : ErasureState} {n : Name} (h : st.constants[n]? = none) :
    Mono st (regAx st n) := by
  intro n' kn h'
  rw [regAx_getElem?]
  split
  · rename_i he
    have : n = n' := beq_iff_eq.mp he
    subst this
    rw [h] at h'
    cases h'
  · exact h'

theorem AxSt.regAx {st : ErasureState} (H : AxSt st) (n : Name) : AxSt (regAx st n) := by
  refine ⟨fun n' kn h => ?_⟩
  rw [regAx_getElem?] at h
  split at h
  · rename_i he
    have : n = n' := beq_iff_eq.mp he
    subst this
    cases h
    exact ⟨rfl, lookupConst_cons_self _ _⟩
  · obtain ⟨h1, h2⟩ := H.reg n' kn h
    exact ⟨h1, lookupConst_cons_ax _ _ _ h2⟩

/-! ## The run -/

/-- The literals of an expression are at most `machineMaxLiteral`. -/
def NExp.Lits : NExp → Prop
  | .lit k => k ≤ machineMaxLiteral
  | .app1 _ _ a => a.Lits
  | .app2 _ _ a b => a.Lits ∧ b.Lits

theorem NExp.Frag.lits : ∀ {e : NExp}, e.Frag → e.Lits
  | .lit _, h => h
  | .app1 _ _ a, h => NExp.Frag.lits (e := a) h.2
  | .app2 _ _ a b, h => ⟨NExp.Frag.lits (e := a) h.2.1, NExp.Frag.lits (e := b) h.2.2⟩

/-- No operation of the expression has an inline attribute in the view. -/
def NExp.NoInline (view : EnvView) : NExp → Prop
  | .lit _ => True
  | .app1 n _ a => view.inlineAttr? n = none ∧ a.NoInline view
  | .app2 n _ a b => view.inlineAttr? n = none ∧ a.NoInline view ∧ b.NoInline view

/-- Every operation of the expression is registered. -/
def NExp.Reg (st : ErasureState) : NExp → Prop
  | .lit _ => True
  | .app1 n _ a => (st.constants[n]?).isSome ∧ a.Reg st
  | .app2 n _ a b => (st.constants[n]?).isSome ∧ a.Reg st ∧ b.Reg st

theorem NExp.Reg.mono {st st' : ErasureState} (hm : Mono st st') :
    ∀ {e : NExp}, e.Reg st → e.Reg st'
  | .lit _, _ => trivial
  | .app1 n _ _, ⟨h, ha⟩ => by
    refine ⟨?_, NExp.Reg.mono hm ha⟩
    obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp h
    rw [hm n kn hk]; rfl
  | .app2 n _ _ _, ⟨h, ha, hb⟩ => by
    refine ⟨?_, NExp.Reg.mono hm ha, NExp.Reg.mono hm hb⟩
    obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp h
    rw [hm n kn hk]; rfl

/-- The registered operations are axioms of the λ□ environment. -/
theorem NExp.Reg.axs {st : ErasureState} (H : AxSt st) : ∀ {e : NExp}, e.Reg st → e.Axs st.gdecls
  | .lit _, _ => trivial
  | .app1 n _ _, ⟨h, ha⟩ => by
    obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨rfl, hl⟩ := H.reg n kn hk
    exact ⟨hl, NExp.Reg.axs H ha⟩
  | .app2 n _ _ _, ⟨h, ha, hb⟩ => by
    obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨rfl, hl⟩ := H.reg n kn hk
    exact ⟨hl, NExp.Reg.axs H ha, NExp.Reg.axs H hb⟩

/-- The fuel the run needs. -/
def NExp.need : NExp → Nat
  | .lit _ => 3
  | .app1 _ _ a => a.need + 4
  | .app2 _ _ a b => max a.need b.need + 4

theorem NExp.need_ge : ∀ e : NExp, 3 ≤ e.need
  | .lit _ => le_rfl
  | .app1 _ _ a => by simp only [NExp.need]; omega
  | .app2 _ _ a b => by simp only [NExp.need]; omega

theorem findConst_name {decls : List ConstantInfo} {n : Name} {av : AxiomVal}
    (h : findConst decls n = some (.axiomInfo av)) : av.name = n := by
  have := List.find?_some h
  exact beq_iff_eq.mp this

theorem oracleFuel_eq : oracleFuel = (2 ^ 20 - 3) + 3 := by decide

/-- The head of an application of an operation: the kername, registered. -/
theorem head_run {n : Name} (hE : OpEmit pc tc.config n)
    (hinl : pc.view.inlineAttr? n = none) (hfix : tc.fixvars = none) (H : AxSt st) (g : Nat) :
    ∃ st₁, (visitConst (m := PureM) (g + 4) (.const n List.nil)).runPure st tc pc ps =
      .ok ((LBTerm.const (toKername n), st₁), ps) ∧ AxSt st₁ ∧ Mono st st₁ ∧
      (st₁.constants[n]?).isSome := by
  rw [visitConst_run hfix]
  cases hc : st.constants[n]? with
  | some kn =>
    obtain ⟨rfl, _⟩ := H.reg n kn hc
    refine ⟨st, ?_, H, Mono.refl st, by rw [hc]; rfl⟩
    rw [show g + 3 = (g + 2) + 1 from rfl, get_constant_kername_reg hc]
    rfl
  | none =>
    refine ⟨regAx st n, ?_, H.regAx n, mono_regAx hc, by rw [regAx_get]; rfl⟩
    rw [show g + 3 = (g + 1) + 2 from rfl, get_constant_kername_op hE hinl hc]
    rfl

/-- Every operation of the expression is emitted as an axiom (`OpEmit`). -/
def NExp.Emit (pc : PureCtx) (cfg : ErasureConfig) : NExp → Prop
  | .lit _ => True
  | .app1 n _ a => OpEmit pc cfg n ∧ a.Emit pc cfg
  | .app2 n _ a b => OpEmit pc cfg n ∧ a.Emit pc cfg ∧ b.Emit pc cfg

/-- **The run of the traversal on the fragment.** -/
theorem run_nexp (hD : OracleDecls pc.decls) (hcfg : tc.config.nat = .machine)
    (hfix : tc.fixvars = none) :
    ∀ (e : NExp), e.Lits → e.OpsAx pc.decls → e.Emit pc tc.config → e.NoInline pc.view →
      ∀ fuel, e.need ≤ fuel →
      ∀ st, AxSt st → ∃ st', (visitExpr (m := PureM) fuel e.toExpr).runPure st tc pc ps =
        .ok ((e.toLB, st'), ps) ∧ AxSt st' ∧ Mono st st' ∧ e.Reg st' := by
  have hE : ∀ e : NExp, e.OpsAx pc.decls →
      Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals e.toExpr = .ok false := by
    intro e hax
    rw [oracleFuel_eq]
    exact isErasable_nexp hD e hax _ _
  intro e
  induction e with
  | lit k =>
    intro hk _ _ _ fuel hfu st H
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 := ⟨fuel - 2, by simp [NExp.need] at hfu; omega⟩
    refine ⟨st, ?_, H, Mono.refl st, trivial⟩
    have h1 := hE (.lit k) trivial
    simp only [NExp.toExpr] at h1 ⊢
    rw [visitExpr_lit_step h1, visitLiteral_machine_le hcfg hk, enc_small hk]
    rfl
  | app1 n F a iha =>
    intro hk hax hem hinl fuel hfu st H
    obtain ⟨hop, haxa⟩ := hax
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 4 := ⟨fuel - 4, by simp [NExp.need] at hfu; omega⟩
    have hg : a.need ≤ g := by simp [NExp.need] at hfu; omega
    have hg3 : 3 ≤ g := le_trans (NExp.need_ge a) hg
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
    obtain ⟨st₁, h1, H1, m1, r1⟩ := head_run (ps := ps) hem.1 hinl.1 hfix H g'
    obtain ⟨st₂, h2, H2, m2, r2⟩ := iha hk haxa hem.2 hinl.2 (g' + 3) hg st₁ H1
    refine ⟨st₂, ?_, H2, m1.trans m2, ?_, r2⟩
    · have he := hE (.app1 n F a) ⟨hop, haxa⟩
      simp only [NExp.toExpr] at he ⊢
      rw [visitExpr_app_step he, visitApp_app1, visitConstApp_op1 hem.1, runPure_bind, h1, hbind,
        visitAppArgs_one, h2, hbind]
      rfl
    · have hm : Mono st₁ st₂ := m2
      obtain ⟨kn, hk'⟩ := Option.isSome_iff_exists.mp r1
      rw [hm n kn hk']; rfl
  | app2 n F a b iha ihb =>
    intro hk hax hem hinl fuel hfu st H
    obtain ⟨hop, haxa, haxb⟩ := hax
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 4 := ⟨fuel - 4, by simp [NExp.need] at hfu; omega⟩
    have hga : a.need ≤ g := by simp [NExp.need] at hfu; omega
    have hgb : b.need ≤ g := by simp [NExp.need] at hfu; omega
    have hg3 : 3 ≤ g := le_trans (NExp.need_ge a) hga
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
    obtain ⟨st₁, h1, H1, m1, r1⟩ := head_run (ps := ps) hem.1 hinl.1 hfix H g'
    obtain ⟨st₂, h2, H2, m2, r2⟩ := iha hk.1 haxa hem.2.1 hinl.2.1 (g' + 3) hga st₁ H1
    obtain ⟨st₃, h3, H3, m3, r3⟩ := ihb hk.2 haxb hem.2.2 hinl.2.2 (g' + 3) hgb st₂ H2
    refine ⟨st₃, ?_, H3, (m1.trans m2).trans m3, ?_, NExp.Reg.mono m3 r2, r3⟩
    · have he := hE (.app2 n F a b) ⟨hop, haxa, haxb⟩
      simp only [NExp.toExpr] at he ⊢
      rw [visitExpr_app_step he, visitApp_app2, visitConstApp_op2 hem.1, runPure_bind, h1, hbind,
        visitAppArgs_two, h2, hbind, h3, hbind]
      rfl
    · obtain ⟨kn, hk'⟩ := Option.isSome_iff_exists.mp r1
      rw [m3 n kn (m2 n kn hk')]; rfl

/-- **The pure eraser on the fragment**: `erasePure` emits `NExp.toLB` and declares every
operation as a λ□ axiom. -/
theorem erasePure_nexp {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    (hD : OracleDecls decls) (hcfg : cfg.nat = .machine) (e : NExp) (hl : e.Lits)
    (hax : e.OpsAx decls) (hem : e.Emit ⟨decls, view⟩ cfg) (hinl : e.NoInline view)
    (hfuel : e.need ≤ travFuel) :
    ∃ lenv inl, erasePure view cfg decls e.toExpr = .ok (.untyped lenv (some e.toLB), inl) ∧
      e.Axs lenv := by
  obtain ⟨st', hrun, H, _, hr⟩ := run_nexp (pc := ⟨decls, view⟩) (tc := { «config» := cfg })
    (ps := {}) hD hcfg rfl e hl hax hem hinl travFuel hfuel {} axSt_empty
  refine ⟨st'.gdecls, st'.inlinings, ?_, NExp.Reg.axs H hr⟩
  unfold erasePure
  rw [hrun]
  rfl

/-- The fragment's run, with the realisation: the program the pure eraser emits for an
expression of the fragment evaluates under `LBEvalP RNat` to `enc` of its value, and realises the
value at `anat` in `asmModelR ρ RNat` over the emitted environment. No open step. -/
theorem erasePure_machine_realises {view : EnvView} {cfg : ErasureConfig}
    {decls : List ConstantInfo} (hD : OracleDecls decls) (hcfg : cfg.nat = .machine) (e : NExp)
    (hf : e.Frag) (hax : e.OpsAx decls) (hem : e.Emit ⟨decls, view⟩ cfg) (hinl : e.NoInline view)
    (hfuel : e.need ≤ travFuel) :
    ∃ lenv inl, erasePure view cfg decls e.toExpr = .ok (.untyped lenv (some e.toLB), inl) ∧
      (∀ fl, LcnfProof.Sim.LBEvalP RNat fl lenv e.toLB (enc e.den)) ∧
      ∀ ρ : NaturalModel.SetModel.Real.RParams, ρ.lenv = lenv →
        CompR.{u} ρ RNat anat (natEl e.den) e.toLB := by
  obtain ⟨lenv, inl, hrun, hax'⟩ := erasePure_nexp hD hcfg e (NExp.Frag.lits hf) hax hem hinl hfuel
  refine ⟨lenv, inl, hrun, fun fl => e.evalP hf hax', fun ρ hρ => ?_⟩
  subst hρ
  exact e.realises hf hax'

/-! ## A first program through the general theorem -/

namespace NonVacuity

theorem oracleDecls_DN : OracleDecls DN :=
  ⟨⟨EraseProof.Test.NVL.Nat_ind, rfl, rfl, rfl⟩⟩

theorem n1_opsAx : n1.OpsAx DN :=
  ⟨OpTy.ax rfl rfl rfl, ⟨OpTy.ax rfl rfl rfl, trivial, trivial⟩, trivial⟩

theorem n1_emit : n1.Emit ⟨DN, viewN⟩ cfgM :=
  ⟨.inl ⟨_, rfl⟩, ⟨.inl ⟨_, rfl⟩, trivial, trivial⟩, trivial⟩

theorem n1_noInline : n1.NoInline viewN := ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩

/-- The erasure of `2 ^ 100 + 1` from `erasePure_machine_realises`, without a kernel run of the
eraser. -/
theorem e1_general : ∃ lenv inl,
    erasePure viewN cfgM DN n1.toExpr = .ok (.untyped lenv (some n1.toLB), inl) ∧
      (∀ fl, LcnfProof.Sim.LBEvalP RNat fl lenv n1.toLB (enc n1.den)) ∧
      ∀ ρ : NaturalModel.SetModel.Real.RParams, ρ.lenv = lenv →
        CompR.{0} ρ RNat anat (natEl n1.den) n1.toLB :=
  erasePure_machine_realises oracleDecls_DN rfl n1 n1_frag n1_opsAx n1_emit n1_noInline (by decide)

end NonVacuity

end AsmNat
