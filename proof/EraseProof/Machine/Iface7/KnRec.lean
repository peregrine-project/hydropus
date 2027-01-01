import EraseProof.Machine.Iface7.KnCases
import EraseProof.Machine.Iface6.EnvFacts

/-!
# The registration of the λ□ constant `Nat.rec` keeps `KnI`

`KnI` (`KnFrame.lean`) is the invariant for distinct kernames. `visitRec` registers
the inductives of the recursor's block (found by `getConst`, so in the closure) and, for
`Nat.rec` at machine `Nat`s, the λ□ constant `Nat.rec` by `addNatRecMachine` unless it is
registered. `addNatRecMachine` first declares the axioms `Nat.beq`, `Nat.sub` and the
inductive `Bool`; these register no `Nat.rec` (`RegIn`), so `Nat.rec` is still
unregistered at its push (`KnI.pushReg`).

* `regIn_none`: a run in the registration frame of the names other than `n` keeps `n`
  unregistered;
* `knI_addNatRecMachine`, `InvIn.ensureNatRecMachineK`: the registration of `Nat.rec` keeps `KnI`;
* `findDecl_ind_of_getConstRun`: an inductive that `getConst` returns is in the closure.

`Iface8/KnAllI.lean` uses these lemmas for `visitRec` itself.

Counterpart: MetaRocq's `fresh_global` (`MR common/theories/EnvironmentTyping.v`).
-/

open Lean Erasure EraseProof AsmNat Middle.LBoxNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

section
variable {pc : PureCtx} {C : TravCtx → Prop}

/-- A run that registers only names other than `n` keeps `n` unregistered. -/
theorem regIn_none {α : Type} {x : EraseT PureM α} {n : Name} (hR : RegIn pc C (· ≠ n) x)
    {tc : TravCtx} (hC : C tc) {st st' : ErasureState} {a : α} (hr : RunsP tc pc x st a st')
    (hn : st.constants[n]? = none) : st'.constants[n]? = none := by
  obtain ⟨ps, ps', h⟩ := hr
  cases h' : st'.constants[n]? with
  | none => rfl
  | some kn => exact absurd rfl (hR st tc ps a st' ps' hC h n kn hn h')

/-- **`addNatRecMachine` keeps `KnI` from a state in which `Nat.rec` is unregistered**, at a
closure that has `Nat.beq`, `Nat.sub` (no block names) and `Nat.rec`. Counterpart:
`fresh_global` (MetaRocq, `MR common/theories/EnvironmentTyping.v`). -/
theorem knI_addNatRecMachine {cfg : ErasureConfig} {σ : EvalEnv}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls) (hinj : KernameInj σ.decls)
    (hbeq : (findDecl σ.decls ``Nat.beq).isSome) (hbeqB : KnNotBlock σ ``Nat.beq)
    (hsub : (findDecl σ.decls ``Nat.sub).isSome) (hsubB : KnNotBlock σ ``Nat.sub)
    (hNRd : (findDecl σ.decls ``Nat.rec).isSome)
    {tc : TravCtx} (hC : tc.config = cfg) {st st' : ErasureState} {u : PUnit}
    (hs : KnI σ st) (hn : st.constants[``Nat.rec]? = none)
    (h : RunsP tc pc (Erasure.addNatRecMachine (m := PureM)) st u st') : KnI σ st' := by
  unfold Erasure.addNatRecMachine at h
  obtain ⟨_, s1, h1, g1⟩ := h.bind
  have k1 := (InvIn.ensureAxiom (pc := pc) (C := fun tc => tc.config = cfg) hinj hbeq hbeqB
    (.inl beq_mem_natAxNames)).runs
    hC hs h1
  have n1 := regIn_none (C := fun tc => tc.config = cfg)
    (RegIn.ensureAxiom (S := (· ≠ ``Nat.rec)) (by decide)) hC h1 hn
  obtain ⟨_, s2, h2, g2⟩ := g1.bind
  have k2 := (InvIn.ensureAxiom (pc := pc) (C := fun tc => tc.config = cfg) hinj hsub hsubB
    (.inl sub_mem_natAxNames)).runs
    hC k1 h2
  have n2 := regIn_none (C := fun tc => tc.config = cfg)
    (RegIn.ensureAxiom (S := (· ≠ ``Nat.rec)) (by decide)) hC h2 n1
  obtain ⟨ci, s3, h3, g3⟩ := g2.bind
  obtain ⟨hs3, hfc⟩ := RunsP.getConst h3
  subst hs3
  split at g3
  · rename_i bool
    obtain ⟨p, s4, h4, g4⟩ := g3.bind
    rw [hdecls] at hfc
    have hiv : findDecl σ.decls bool.name = some (.inductInfo bool) := by
      have hn' : bool.name = ``Bool := (findDecl_eq_some hfc).2
      rw [hn']; exact hfc
    obtain ⟨hnd, -, -⟩ := hIB bool.name bool hiv
    have k4 := (InvIn.register_inductiveB hdecls hirr hext hbn hIB hiv).runs hC k2 h4
    have n4 := regIn_none (C := fun tc => tc.config = cfg)
      (RegIn.register_inductive (S := (· ≠ ``Nat.rec)) hdecls hirr hext hnd) hC h4 n2
    obtain ⟨boolId, masks⟩ := p
    have := RunsP.modify g4
    subst this
    exact k4.pushReg hinj hNRd (knNotBlock_natRec σ) (.inr (.inl rfl)) n4 _
  · exact (RunsP.fail g3).elim


/-- **`ensureNatRecMachine` keeps `KnI`** for a recursor of the closure: it pushes the λ□ `Nat.rec`
only when `Nat.rec` is unregistered. Counterpart: `fresh_global` (MetaRocq,
`MR common/theories/EnvironmentTyping.v`). -/
theorem InvIn.ensureNatRecMachineK {cfg : ErasureConfig} {σ : EvalEnv}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls) (hinj : KernameInj σ.decls)
    (hbeq : (findDecl σ.decls ``Nat.beq).isSome) (hbeqB : KnNotBlock σ ``Nat.beq)
    (hsub : (findDecl σ.decls ``Nat.sub).isSome) (hsubB : KnNotBlock σ ``Nat.sub)
    {r : RecursorVal} (hr : (findDecl σ.decls r.name).isSome) :
    InvIn pc (fun tc => tc.config = cfg) (KnI σ) (Erasure.ensureNatRecMachine (m := PureM) r) := by
  intro st tc ps x st' ps' hC hs h
  have hR : RunsP tc pc (Erasure.ensureNatRecMachine (m := PureM) r) st x st' := ⟨ps, ps', h⟩
  unfold Erasure.ensureNatRecMachine at hR
  obtain ⟨tc', s1, h1, g1⟩ := hR.bind
  obtain ⟨htc, hs1⟩ := RunsP.read h1
  subst htc hs1
  split at g1
  · rename_i hcond
    obtain ⟨s, s2, h2, g2⟩ := g1.bind
    obtain ⟨hss, hs2⟩ := RunsP.get h2
    subst hss hs2
    split at g2
    · obtain ⟨-, rfl⟩ := RunsP.pure g2
      exact hs
    · rename_i hnc
      have hname : r.name = ``Nat.rec := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact hcond.1
      have hNR : (findDecl σ.decls ``Nat.rec).isSome := hname ▸ hr
      have hn : s2.constants[``Nat.rec]? = none := by
        simp only [Bool.not_eq_true] at hnc
        simpa [Erasure.AssocMap.contains_iff_mem, Erasure.AssocMap.mem_iff_isSome_getElem?] using hnc
      exact knI_addNatRecMachine hdecls hirr hext hbn hIB hinj hbeq hbeqB hsub hsubB hNR hC hs hn g2
  · obtain ⟨-, rfl⟩ := RunsP.pure g1
    exact hs


/-- **The constant step at any term keeps `KnI`**: a non-constant is unreachable (`panic`, the
state kept). -/
theorem InvIn.visitConst_anyK {cfg : ErasureConfig} {σ : EvalEnv} {fuel : Nat} {x : Lean.Expr}
    (hconst : ∀ c us, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitConst (m := PureM) fuel (.const c us))) :
    InvIn pc (fun tc => tc.config = cfg) (KnI σ) (Erasure.visitConst (m := PureM) fuel x) := by
  cases x with
  | const c us => exact hconst c us
  | _ =>
    cases fuel with
    | zero => rw [Erasure.visitConst]; exact InvIn.liftM
    | succ k =>
      rw [Erasure.visitConst]
      all_goals first
        | (intro st tc ps r st' ps' _ hs hr
           unfold panicWithPosWithDecl _root_.panic _root_.panicCore at hr
           cases hr
           exact hs)
        | (intro _ _ h; cases h)

theorem findDecl_ind_of_getConstRun {σ : EvalEnv} {t : Name}
    (hdecls : pc.decls = σ.decls) {tc : TravCtx} {st st' : ErasureState} {a : InductiveVal}
    (h : RunsP tc pc (do
      let .inductInfo iv ← Erasure.getConst (m := PureM) t
        | Backend.fail (m := PureM) s!"visitRec: {t} is not an inductive type"
      pure iv) st a st') :
    findDecl σ.decls a.name = some (.inductInfo a) ∧ st' = st := by
  obtain ⟨ci, s1, h1, g1⟩ := h.bind
  obtain ⟨hs1, hfc⟩ := RunsP.getConst h1
  subst hs1
  cases ci with
  | inductInfo iv' =>
    obtain ⟨ha, hst⟩ := RunsP.pure g1
    rw [hdecls] at hfc
    have hn : iv'.name = t := (findDecl_eq_some hfc).2
    refine ⟨?_, hst⟩
    rw [ha, hn]; exact hfc
  | _ => exact (RunsP.fail g1).elim

-- `visitRec`'s body: the block's inductives and constructors, the `Nat.rec` branch, the
-- registration loop and the fixpoint, walked step by step.
set_option maxHeartbeats 4000000 in
/-- **The recursor sub-arm keeps `KnI`** for a recursor of the closure when the runs of
`visitExpr`, the arguments' fold and the constant step at the fuel do. Counterpart: none. -/
theorem InvIn.visitRecK {cfg : ErasureConfig} {σ : EvalEnv} {fuel : Nat} {r : RecursorVal}
    {e : Lean.Expr}
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls) (hinj : KernameInj σ.decls)
    (hbeq : (findDecl σ.decls ``Nat.beq).isSome) (hbeqB : KnNotBlock σ ``Nat.beq)
    (hsub : (findDecl σ.decls ``Nat.sub).isSome) (hsubB : KnNotBlock σ ``Nat.sub)
    (hr : (findDecl σ.decls r.name).isSome)
    (hV : ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ) (visitExpr (m := PureM) fuel x))
    (hA : ∀ t (args : Array Lean.Expr), InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitAppArgs (m := PureM) fuel t args))
    (hconst : ∀ c us, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitConst (m := PureM) fuel (.const c us))) :
    InvIn pc (fun tc => tc.config = cfg) (KnI σ) (Erasure.visitRec (m := PureM) (fuel + 1) r e) := by
  have hcx : ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitConst (m := PureM) fuel x) := fun x => InvIn.visitConst_anyK hconst
  rw [Erasure.visitRec]
  refine ResIn.toInvIn (P := fun _ : LBTerm => True) ?_
  refine ResIn.bind (Pa := fun ivs : List InductiveVal =>
    ∀ iv ∈ ivs, findDecl σ.decls iv.name = some (.inductInfo iv)) ?_ fun ivs hivs => ?_
  · refine ResIn.mapM_all fun t _ => ?_
    intro st tc ps a st' ps' _ hs hrun
    obtain ⟨hf, rfl⟩ := findDecl_ind_of_getConstRun hdecls ⟨ps, ps', hrun⟩
    exact ⟨hf, hs⟩
  refine ResIn.of_invIn ?_ fun _ => trivial
  repeat' with_reducible_and_instances first
    | exact hV _
    | exact hA _ _
    | exact hcx _
    | exact InvIn.ensureNatRecMachineK hdecls hirr hext hbn hIB hinj hbeq hbeqB hsub hsubB hr
    | exact InvIn.register_inductiveB hdecls hirr hext hbn hIB (hivs _ ‹_›)
    | exact InvIn.getConstK
    | exact InvIn.getOrFail _ _
    | exact InvIn.liftM
    | exact InvIn.pure _
    | refine InvIn.withAppEtaToMinArity (k := fun _ args => _) fun args => ?_
    | refine InvIn.forIn_list (fun _ _ _ => ?_) _
    | refine InvIn.mapM_list (fun _ => ?_) _
    | refine InvIn.read_bind fun _ _ => ?_
    | refine InvIn.bind ?_ fun _ => ?_
    | refine InvIn.ite (fun _ => ?_) (fun _ => ?_)
    | split
    | rw [FrameM.withApp_eq]
    | dsimp only

end

section
variable {pc : PureCtx} {C : TravCtx → Prop}

theorem findDecl_rec_of_run {σ : EvalEnv} (hdecls : pc.decls = σ.decls) {n : Name}
    {r : RecursorVal}
    (h : ∃ st tc ps st' ps', C tc ∧
      (_root_.liftM (Backend.findConst? (m := PureM) n) : EraseT PureM _).runPure st tc pc ps =
        .ok ((some (.recInfo r), st'), ps')) :
    (findDecl σ.decls r.name).isSome := by
  obtain ⟨st, tc, ps, st', ps', -, hg⟩ := h
  obtain ⟨-, ha⟩ := RunsP.findConst ⟨ps, ps', hg⟩
  rw [hdecls] at ha
  have hn : r.name = n := (findDecl_eq_some ha.symm).2
  rw [hn, show findDecl σ.decls n = some (.recInfo r) from ha.symm]; rfl

/-- **The dispatch of an application whose head is a constant**, with the recursor's lookup
passed to the recursor sub-arm. Counterpart: none. -/
theorem InvIn.visitConstAppR {cfg : ErasureConfig} {σ : EvalEnv} {I : ErasureState → Prop}
    (hdecls : pc.decls = σ.decls) {m : Nat} {e : Lean.Expr}
    {c : Name} {us : List Level} (hhead : e.getAppFn = .const c us)
    (hcases : ∀ ci args,
      InvIn pc (fun tc => tc.config = cfg) I (Erasure.visitCases (m := PureM) m ci args))
    (hctor : ∀ args,
      InvIn pc (fun tc => tc.config = cfg) I (Erasure.visitConstructor (m := PureM) m c args))
    (hrec : ∀ r, (findDecl σ.decls r.name).isSome →
      InvIn pc (fun tc => tc.config = cfg) I (Erasure.visitRec (m := PureM) m r e))
    (hconst : InvIn pc (fun tc => tc.config = cfg) I
      (Erasure.visitConst (m := PureM) m (.const c us)))
    (hV : ∀ a, InvIn pc (fun tc => tc.config = cfg) I (visitExpr (m := PureM) m a))
    (hA : ∀ t args, InvIn pc (fun tc => tc.config = cfg) I
      (Erasure.visitAppArgs (m := PureM) m t args)) :
    InvIn pc (fun tc => tc.config = cfg) I (Erasure.visitConstApp (m := PureM) (m + 1) e) := by
  rw [Erasure.visitConstApp, FrameM.withApp_eq, hhead]
  dsimp only
  repeat' with_reducible_and_instances first
    | exact InvIn.liftM
    | exact hrec _ (findDecl_rec_of_run hdecls ‹_›)
    | exact hcases _ _
    | exact hctor _
    | exact hconst
    | exact hV _
    | exact hA _ _
    | refine InvIn.withAppEtaToMinArity (k := fun _ args => _) fun args => ?_
    | exact InvIn.getOrFail _ _
    | refine InvIn.bind_run ?_ fun _ _ => ?_
    | split

/-- **The fuel induction of `KnI` with one sub-arm left**: `visitMutual`. Counterpart:
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitExpr_allK1 {cfg : ErasureConfig} {σ : EvalEnv} (hnat : cfg.nat = .machine)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls) (hinj : KernameInj σ.decls)
    (hB : ∀ ci, findDecl σ.decls ``Bool = some ci → ∃ iv, ci = .inductInfo iv)
    (hbeq : (findDecl σ.decls ``Nat.beq).isSome) (hbeqB : KnNotBlock σ ``Nat.beq)
    (hsub : (findDecl σ.decls ``Nat.sub).isSome) (hsubB : KnNotBlock σ ``Nat.sub)
    (hmut : ∀ i, (∀ j ≤ i, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
        (visitExpr (m := PureM) j x)) → ∀ c st tc ps st' ps', tc.config = cfg → KnI σ st →
      st.constants[c]? = none →
      (visitMutual (m := PureM) i c).runPure st tc pc ps = .ok (((), st'), ps') → KnI σ st') :
    ∀ n x, InvIn pc (fun tc => tc.config = cfg) (KnI σ) (visitExpr (m := PureM) n x) := by
  have hconst : ∀ m, (∀ j ≤ m, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (visitExpr (m := PureM) j x)) → ∀ c us, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
        (Erasure.visitConst (m := PureM) m (.const c us)) :=
    fun m ih c us => InvIn.visitConstI fun i hi st tc ps st' ps' hC hs hn hv =>
      hmut i (fun j hj => ih j (by omega)) c st tc ps st' ps' hC hs hn hv
  have hA : ∀ m, (∀ j ≤ m, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (visitExpr (m := PureM) j x)) → ∀ t (args : Array Lean.Expr),
        InvIn pc (fun tc => tc.config = cfg) (KnI σ) (Erasure.visitAppArgs (m := PureM) m t args) := by
    intro m ih t args
    cases m with
    | zero => exact InvIn.visitAppArgs_zero
    | succ i => exact InvIn.visitAppArgs fun a _ => ih i (by omega) a
  have hctor : ∀ m, (∀ j ≤ m, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (visitExpr (m := PureM) j x)) → ∀ c args, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
        (Erasure.visitConstructor (m := PureM) m c args) := by
    intro m ih c args
    cases m with
    | zero => exact InvIn.visitConstructor_zero
    | succ k =>
      refine InvIn.visitConstructorK hdecls hirr hext hbn hIB
        (hA k fun j hj => ih j (by omega)) (fun l => ?_) (hconst k fun j hj => ih j (by omega))
      cases k with
      | zero => exact InvIn.visitLiteral_zero
      | succ i => exact InvIn.visitLiteral hnat fun n => ih i (by omega) _
  have hcases := InvIn.visitCasesAllK (cfg := cfg) hdecls hirr hext hbn hIB hB
  refine InvIn.visitExpr_allK hnat hdecls hirr hext hbn hIB fun m ih e => ?_
  cases m with
  | zero => exact InvIn.visitConstApp_zero
  | succ j =>
    by_cases hc : ∃ c us, e.getAppFn = .const c us
    · obtain ⟨c, us, hc⟩ := hc
      have ih' : ∀ i ≤ j, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
          (visitExpr (m := PureM) i x) := fun i hi => ih i (by omega)
      refine InvIn.visitConstAppR hdecls hc (hcases j ih') (hctor j ih' c) (fun r hr => ?_)
        (hconst j ih' c us) (ih j (by omega)) (hA j ih')
      cases j with
      | zero => rw [Erasure.visitRec]; exact InvIn.liftM
      | succ k =>
        have ihk : ∀ i ≤ k, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
            (visitExpr (m := PureM) i x) := fun i hi => ih i (by omega)
        exact InvIn.visitRecK hdecls hirr hext hbn hIB hinj hbeq hbeqB hsub hsubB hr
          (ih k (by omega)) (hA k ihk) (hconst k ihk)
    · rw [Erasure.visitConstApp, FrameM.withApp_eq]
      split
      · rename_i heq
        exact absurd ⟨_, _, heq⟩ hc
      · intro st tc ps r st' ps' _ hs hr
        unfold panicWithPosWithDecl _root_.panic _root_.panicCore at hr
        cases hr
        exact hs

end

/-- **`NoShadow` of the eraser's output with one sub-arm left** (the premise `hns` of the
bundles): `noShadow_of_invIn` with `InvIn.visitExpr_allK1`, at a closure with `CoreEnvM`,
`KernameInj`, `AxDeclOKM`, `BoolDecl` and the plain constants `Nat.beq`, `Nat.sub`, when
`visitMutual` keeps `KnI`. Counterpart: `fresh_global` (MetaRocq,
`MR common/theories/EnvironmentTyping.v`). -/
theorem noShadow_of_mut {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    {e : Lean.Expr} (hG : CoreEnvM E B P decls view cfg) (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hirr : cfg.remove_irrel_constr_args = false)
    (hbd : BoolDecl (evalEnvOf view cfg decls))
    (hbeq : (findDecl decls ``Nat.beq).isSome)
    (hbeqB : KnNotBlock (evalEnvOf view cfg decls) ``Nat.beq)
    (hsub : (findDecl decls ``Nat.sub).isSome)
    (hsubB : KnNotBlock (evalEnvOf view cfg decls) ``Nat.sub)
    (hmut : ∀ i, (∀ j ≤ i, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
        (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) j x)) →
      ∀ c st tc ps st' ps', tc.config = cfg → KnI (evalEnvOf view cfg decls) st →
      st.constants[c]? = none →
      (visitMutual (m := PureM) i c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
      KnI (evalEnvOf view cfg decls) st') :
    ∀ (pr : Program) (inl : List Kername), erasePureD view cfg decls e = .ok (pr, inl) →
      ∀ lenv tb, pr = .untyped lenv tb → NoShadow lenv := by
  have hext : ∀ cn cv, findDecl (evalEnvOf view cfg decls).decls cn = some (.ctorInfo cv) →
      cfg.1 = .preferAxiom → view.isExtern cn = false := by
    intro cn cv hc hcfg
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  exact noShadow_of_invIn hG hinj hax hm hpa hirr
    (InvIn.visitExpr_allK1 hm rfl hirr hext hG.bn (indBlocksOK_of hG.prog hG.sub) hinj
      (boolInd_of_boolDecl hbd) hbeq hbeqB hsub hsubB hmut travFuel e)

end EraseProof.Machine.Iface7
