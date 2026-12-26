import EraseProof.Machine.Iface4.StateXNat
import EraseProof.Core.StepsRec

/-!
# The run of `visitRec` at a recursor that stays a constant

At `nat := .machine`, `visitRec` keeps an application of `Nat.rec` an application of a λ□ constant
(`recStaysConstant`): it reads the block's inductives and constructors, calls
`ensureNatRecMachine`, then erases the head with `visitConst` and the arguments with
`visitAppArgs` (`LeanToLambdaBox/Erasure.lean`). An application of `Nat.rec` with fewer arguments than
its arity is η-expanded first.

* `stayArgs`: the part of the run on the arguments; `stayArgs_sat`, `stayArgs_short`: it is
  `visitAppArgs` at a saturated spine, and the η-expansion at a short spine of `Nat.rec`.
* `visitRec_stay_run`: the run of `visitRec` on such a recursor is the run of
  `ensureNatRecMachine`, then of `visitConst` on the head, then of `stayArgs` on the arguments
  (the block reads keep the state, `Steps.mapM_run_lookup`).
* `visitConst_natRec_reg`: `visitConst` on a registered `Nat.rec` that is no fix variable returns
  the λ□ constant `Nat.rec` and keeps the state.
* `keepsPS_ensureNatRecMachine`: `ensureNatRecMachine` keeps the pure state.

Counterpart: none (MetaRocq has no recursors).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame

section
variable {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}

/-- The arguments of an application that `visitRec` applies the λ□ constant of a recursor that
stays a constant to: below the arity of `Nat.rec`, the application is η-expanded first;
otherwise the arguments are visited in place. -/
def stayArgs (fuel : Nat) (rv : RecursorVal) (e : Lean.Expr) (f' : LBTerm) :
    EraseT PureM LBTerm :=
  if rv.name == ``Nat.rec && (e.withApp fun _ as => as).size <
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 then
    withAppEtaToMinArity (m := PureM) fuel e
      (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1)
      fun _ args => visitAppArgs (m := PureM) fuel f' args
  else visitAppArgs (m := PureM) fuel f' (e.withApp fun _ as => as)

/-- At a saturated spine, `stayArgs` visits the arguments in place. -/
theorem stayArgs_sat {fuel : Nat} {rv : RecursorVal} {e : Lean.Expr} {f' : LBTerm}
    (hsat : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤
      (Steps.spineArgs e).length) :
    stayArgs fuel rv e f' = visitAppArgs (m := PureM) fuel f' (e.withApp fun _ as => as) := by
  have hs : (e.withApp fun _ as => as).size = (Steps.spineArgs e).length := by
    rw [← withApp_toList e, Array.length_toList]
  unfold stayArgs
  rw [if_neg]
  simp only [hs, Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt]
  exact fun _ => hsat

/-- At a spine of `Nat.rec` with fewer arguments than its arity, `stayArgs` η-expands. -/
theorem stayArgs_short {fuel : Nat} {rv : RecursorVal} {e : Lean.Expr} {f' : LBTerm}
    (hr : rv.name = ``Nat.rec)
    (hlt : (Steps.spineArgs e).length <
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) :
    stayArgs fuel rv e f' = withAppEtaToMinArity (m := PureM) fuel e
      (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1)
      fun _ args => visitAppArgs (m := PureM) fuel f' args := by
  have hs : (e.withApp fun _ as => as).size = (Steps.spineArgs e).length := by
    rw [← withApp_toList e, Array.length_toList]
  unfold stayArgs
  rw [if_pos]
  simp only [hs, hr, Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true, true_and]
  exact hlt

/-- **The run of `visitRec` on a recursor that stays a constant**: `ensureNatRecMachine`, then
`visitConst` on the head and `stayArgs` on the arguments (`visitAppArgs` at a saturated spine,
`stayArgs_sat`; the η-expansion at a short spine of `Nat.rec`, `stayArgs_short`). Counterpart:
none. -/
theorem visitRec_stay_run {fuel : Nat} {rv : RecursorVal} {ivs : List InductiveVal}
    {cvs : List ConstructorVal} {e : Lean.Expr} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs)) (hcfg : tc.config = cfg)
    (hstay : recStaysConstant cfg.nat rv ivs cvs = true)
    (hrun : (visitRec (m := PureM) (fuel + 1) rv e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ∃ st₁ ps₁ f' st₂ ps₂,
      (ensureNatRecMachine (m := PureM) rv).runPure st tc ⟨decls, view⟩ ps = .ok (((), st₁), ps₁) ∧
      (visitConst (m := PureM) fuel e.getAppFn).runPure st₁ tc ⟨decls, view⟩ ps₁ =
        .ok ((f', st₂), ps₂) ∧
      (stayArgs fuel rv e f').runPure st₂ tc ⟨decls, view⟩ ps₂ = .ok ((r, st'), ps') := by
  rw [visitRec, runPure_bind] at hrun
  obtain ⟨⟨⟨ivs', st₁⟩, ps₁⟩, hivs0, hr1⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨hivs, rfl, rfl⟩ := mapM_run_lookup (g := (evalEnvOf view cfg decls).indOf?)
    (fun x st ps b st' ps' h => by
      rw [runPure_bind] at h
      obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, h1, h⟩ := OracleWhnf.ok_of_bind h
      obtain ⟨hci, rfl, rfl⟩ := getConst_run h1
      cases ci <;> cases h
      refine ⟨?_, rfl, rfl⟩
      simp only [EvalEnv.indOf?, evalEnvOf]
      rw [show findDecl decls x = _ from hci]) _ hivs0
  dsimp only at hr1
  rw [runPure_bind] at hr1
  obtain ⟨⟨⟨cvs', st₂⟩, ps₂⟩, hcvs0, hr2⟩ := OracleWhnf.ok_of_bind hr1
  obtain ⟨hcvs, rfl, rfl⟩ := mapM_run_lookup (g := (evalEnvOf view cfg decls).ctorOf?)
    (fun x st ps b st' ps' h => by
      rw [runPure_bind] at h
      obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, h1, h⟩ := OracleWhnf.ok_of_bind h
      obtain ⟨hci, rfl, rfl⟩ := getConst_run h1
      cases ci <;> cases h
      refine ⟨?_, rfl, rfl⟩
      simp only [EvalEnv.ctorOf?, evalEnvOf]
      rw [show findDecl decls x = _ from hci]) _ hcvs0
  dsimp only at hr2
  have hblk' : (evalEnvOf view cfg decls).recBlock? rv = some (ivs', cvs') := by
    unfold EvalEnv.recBlock?
    rw [hivs]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hcvs]
    rfl
  rw [hblk] at hblk'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hblk')
  rw [runPure_read_bind, hcfg, hstay] at hr2
  simp only [↓reduceIte] at hr2
  rw [runPure_bind] at hr2
  obtain ⟨⟨⟨u, st₃⟩, ps₃⟩, hens, hr3⟩ := OracleWhnf.ok_of_bind hr2
  rw [withApp_eq, runPure_bind] at hr3
  obtain ⟨⟨⟨f', st₅⟩, ps₅⟩, hvc, hva⟩ := OracleWhnf.ok_of_bind hr3
  exact ⟨st₃, ps₃, f', st₅, ps₅, hens, hvc, hva⟩

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {tc : TravCtx}
  {pc : PureCtx}

/-- **`ensureNatRecMachine` at `Nat.rec` under `.machine` registers `Nat.rec`** with its kername,
from `StateOKMN`. Counterpart: none. -/
theorem ensureNatRecMachine_regN {P : List ConstantInfo} {r : RecursorVal} {s u s'}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls)
    (hdecls : pc.decls = σ.decls)
    (hirr : ∀ iv, (∃ ci ∈ σ.decls, ci = .inductInfo iv) → tc.config.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ σ.decls, PhaseIDecl pc.view tc.config σ.decls ci)
    (hbn : BlockNamesInj σ.decls) (hax : AxDeclOKM E B σ)
    {cr : ConstantInfo} (hcr : findDecl σ.decls ``Nat.rec = some cr) (hnb : KnNotBlock σ ``Nat.rec)
    (hr : r.name = ``Nat.rec) (hm : tc.config.nat.isMachine = true)
    (hok : StateOKMN E B σ s)
    (h : RunsP tc pc (ensureNatRecMachine (m := PureM) r) s u s') :
    s'.constants[``Nat.rec]? = some (toKername ``Nat.rec) := by
  have hreg : ∀ {st : ErasureState}, StateOKMN E B σ st →
      (st.constants.contains ``Nat.rec) = true →
      st.constants[``Nat.rec]? = some (toKername ``Nat.rec) := by
    intro st hst hc
    rcases hst with ⟨hn, -⟩ | ⟨s0, bid, -, -, rfl, -⟩
    · rw [AssocMap.contains_eq_isSome_getElem?, hn] at hc
      cases hc
    · exact AssocMap.getElem?_insert_self
  unfold ensureNatRecMachine at h
  obtain ⟨ctx, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.read
  simp only [show (r.name == ``Nat.rec && ctx.config.nat.isMachine) = true by simp [hr, hm],
    ↓reduceIte] at k1
  obtain ⟨st, s2, h2, k2⟩ := k1.bind
  obtain ⟨rfl, rfl⟩ := h2.get
  cases hcn : s2.constants.contains ``Nat.rec
  · simp only [hcn] at k2
    have hnew : s2.constants[``Nat.rec]? = none := by
      rw [AssocMap.contains_eq_isSome_getElem?] at hcn
      exact Option.not_isSome_iff_eq_none.1 (by rw [hcn]; decide)
    have hok0 : StateOKM E B σ s2 := by
      rcases hok with ⟨-, h0⟩ | ⟨s0, bid, -, -, rfl, -⟩
      · exact h0
      · simp [AssocMap.getElem?_insert_self] at hnew
    obtain ⟨s0, bid, -, -, -, rfl, -⟩ :=
      addNatRecMachine_okN henv hE hsub hinj hdecls hirr hph hbn hax hok0 hcr hnb hnew k2
    exact AssocMap.getElem?_insert_self
  · simp only [hcn] at k2
    obtain ⟨-, rfl⟩ := k2.pure
    exact hreg hok hcn

/-- **`visitConst` on a registered `Nat.rec`** that is no fix variable: the λ□ constant `Nat.rec`,
the state kept. Counterpart: none. -/
theorem visitConst_natRec_reg {j : Nat} {st st' : ErasureState} {ps ps' : PureState}
    {r : LBTerm} {us : List Level}
    (hfx : (tc.fixvars.bind fun m => m[``Nat.rec]?) = none)
    (hreg : st.constants[``Nat.rec]? = some (toKername ``Nat.rec))
    (hrun : (visitConst (m := PureM) j (.const ``Nat.rec us)).runPure st tc pc ps =
      .ok ((r, st'), ps')) :
    r = .const (toKername ``Nat.rec) ∧ st' = st ∧ ps' = ps := by
  cases j with
  | zero => rw [visitConst] at hrun; cases hrun
  | succ i =>
  rw [visitConst] at hrun
  rw [runPure_read_bind] at hrun
  rw [hfx] at hrun
  dsimp only at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨kn₁, st₁⟩, ps₁⟩, hk, hrun⟩ := OracleWhnf.ok_of_bind hrun
  cases hrun
  cases i with
  | zero => rw [get_constant_kername] at hk; cases hk
  | succ h =>
  obtain ⟨hcase, -⟩ := get_constant_kername_ok hk
  rcases hcase with ⟨hreg', rfl, rfl⟩ | ⟨hnew, -⟩
  · rw [hreg] at hreg'
    cases hreg'
    exact ⟨rfl, rfl, rfl⟩
  · rw [hreg] at hnew
    cases hnew

end

/-- `ensureAxiom` keeps the pure state. -/
theorem keepsPS_ensureAxiom {pc : PureCtx} (n : Name) : KeepsPS pc (ensureAxiom (m := PureM) n) := by
  unfold ensureAxiom
  refine KeepsPS.bind KeepsPS.get fun s => ?_
  split
  · exact KeepsPS.pure _
  · exact KeepsPS.addAxiom n

/-- **`ensureNatRecMachine` keeps the pure state** (it allocates no free variable). -/
theorem keepsPS_ensureNatRecMachine {pc : PureCtx} (r : RecursorVal) :
    KeepsPS pc (ensureNatRecMachine (m := PureM) r) := by
  unfold ensureNatRecMachine
  refine KeepsPS.read_bind fun c => ?_
  split
  · refine KeepsPS.bind KeepsPS.get fun s => ?_
    split
    · exact KeepsPS.pure _
    · unfold addNatRecMachine
      refine KeepsPS.bind (keepsPS_ensureAxiom _) fun _ => ?_
      refine KeepsPS.bind (keepsPS_ensureAxiom _) fun _ => ?_
      refine KeepsPS.bind (KeepsPS.getConst _) fun ci => ?_
      split
      · exact KeepsPS.bind (KeepsPS.register_inductive _) fun _ => KeepsPS.modify _
      · exact fun _ _ _ _ _ _ h => by cases h
  · exact KeepsPS.pure _

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The run of `visitRec` at `Nat.rec` under `.machine`, from `StateOKMX`**: the run of
`stayArgs` (`visitAppArgs` at a saturated spine) from the λ□ constant `Nat.rec` on the spine's arguments, from a state with
`StateOKMX` in which `ErasesDepsMR` relates the constant. The premises are those of
`addNatRecMachine_okN`, the recursor's block and that `Nat.rec` is no fix variable of the
traversal context. Counterpart: none. -/
theorem visitRec_natRec_runN {P : List ConstantInfo} {fuel : Nat} {rv : RecursorVal}
    {ivs : List InductiveVal} {cvs : List ConstructorVal} {e : Lean.Expr} {us : List Level}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv decls P) (hinj : KernameInj decls)
    (hirr : ∀ iv, (∃ ci ∈ decls, ci = .inductInfo iv) → cfg.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci)
    (hbn : BlockNamesInj decls) (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    {cr : ConstantInfo} (hcr : findDecl decls ``Nat.rec = some cr)
    (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hcfg : tc.config = cfg) (hm : cfg.nat = .machine) (hr : rv.name = ``Nat.rec)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hstay : recStaysConstant cfg.nat rv ivs cvs = true)
    (hfn : e.getAppFn = .const ``Nat.rec us)
    (hfx : (tc.fixvars.bind fun m => m[``Nat.rec]?) = none)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (hrun : (visitRec (m := PureM) (fuel + 1) rv e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ∃ st₂, StateOKMX E B (evalEnvOf view cfg decls) st₂ ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st₂.gdecls (.const (toKername ``Nat.rec)) ∧
      (stayArgs fuel rv e (.const (toKername ``Nat.rec))).runPure st₂ tc ⟨decls, view⟩ ps =
        .ok ((r, st'), ps') := by
  obtain ⟨st₁, ps₁, f', st₂, ps₂, hens, hvc, hva⟩ := visitRec_stay_run hblk hcfg hstay hrun
  have hirr' : ∀ iv, (∃ ci ∈ (evalEnvOf view cfg decls).decls, ci = .inductInfo iv) →
      tc.config.remove_irrel_constr_args = false := fun iv h => by rw [hcfg]; exact hirr iv h
  have hph' : ∀ ci ∈ (evalEnvOf view cfg decls).decls,
      PhaseIDecl (⟨decls, view⟩ : PureCtx).view tc.config (evalEnvOf view cfg decls).decls ci := by
    rw [hcfg]; exact hph
  have hmach : tc.config.nat.isMachine = true := by rw [hcfg, hm]; rfl
  obtain ⟨ok₁, -, hreg⟩ := ensureNatRecMachine_okX (pc := ⟨decls, view⟩) henv hE hsub hinj rfl
    hirr' hph' hbn hax hcr hnb hok ⟨_, _, hens⟩
  have hreg₁ := hreg hr hmach
  rw [hfn] at hvc
  obtain ⟨rfl, rfl, rfl⟩ := visitConst_natRec_reg hfx hreg₁ hvc
  have hps := keepsPS_ensureNatRecMachine rv _ _ _ _ _ _ hens
  subst hps
  exact ⟨_, ok₁, (ok₁.natRec hreg₁).2, hva⟩

end

end EraseProof.Machine.Iface4
