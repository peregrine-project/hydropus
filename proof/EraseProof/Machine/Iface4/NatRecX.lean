import EraseProof.Machine.Iface4.NatRecStep
import EraseProof.Machine.Iface4.AppN

/-!
# The run of `visitRec` at `Nat.rec`

Under `nat := .machine` the traversal keeps `Nat.rec` as a λ□ constant. `visitRec_natRec_runNX`
splits a run of `visitRec` at a `Nat.rec` spine in two parts. The first part registers `Nat.rec`:
it reaches a state that satisfies the invariant `StateOKMX`, whose λ□ environment extends the
initial one (`LenvExt`) and relates the constant `Nat.rec` by `ErasesDepsMR`. The second part visits
the arguments of the spine from that state.

Counterpart: none (MetaRocq has no machine encoding of `Nat.rec`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The run of `visitRec` at `Nat.rec`**: it passes through a state `st₂` with `StateOKMX`, whose
λ□ environment extends the initial one and relates the constant `Nat.rec` by `ErasesDepsMR`; the
rest of the run visits the arguments of the spine from `st₂`. Counterpart: none. -/
theorem visitRec_natRec_runNX {P : List ConstantInfo} {fuel : Nat} {rv : RecursorVal}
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
    ∃ st₂, StateOKMX E B (evalEnvOf view cfg decls) st₂ ∧ LenvExt st.gdecls st₂.gdecls ∧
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
  obtain ⟨ok₁, hx₁, hreg⟩ := ensureNatRecMachine_okX (pc := ⟨decls, view⟩) henv hE hsub hinj rfl
    hirr' hph' hbn hax hcr hnb hok ⟨_, _, hens⟩
  have hreg₁ := hreg hr hmach
  rw [hfn] at hvc
  obtain ⟨rfl, rfl, rfl⟩ := visitConst_natRec_reg hfx hreg₁ hvc
  have hps := keepsPS_ensureNatRecMachine rv _ _ _ _ _ _ hens
  subst hps
  exact ⟨_, ok₁, hx₁, (ok₁.natRec hreg₁).2, hva⟩

/-- **The recursor step at `Nat.rec`, with the extension and the counter**
(`visitRec_natRec_stepN` with `LenvExt` and `ps.next ≤ ps'.next`). Counterpart: none. -/
theorem visitRec_natRec_stepNX {P : List ConstantInfo} {j : Nat} {rv : RecursorVal}
    {ivs : List InductiveVal} {cvs : List ConstructorVal} {us : List Level} {as : List Lean.Expr}
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv decls P) (hinj : KernameInj decls)
    (hirr : ∀ iv, (∃ ci ∈ decls, ci = .inductInfo iv) → cfg.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ decls, PhaseIDecl view cfg decls ci)
    (hbn : BlockNamesInj decls) (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    (hrc : findDecl decls ``Nat.rec = some (.recInfo rv))
    (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hcfg : tc.config = cfg) (hm : cfg.nat = .machine) (hr : rv.name = ``Nat.rec)
    (hall : rv.all = [``Nat])
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hstay : recStaysConstant cfg.nat rv ivs cvs = true)
    (hfx : (tc.fixvars.bind fun m => m[``Nat.rec]?) = none)
    (hsat : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ as.length)
    (hargs : ∀ a ∈ as, ArgSpecN E B view cfg decls lps Γ Δ tc j a)
    (hmot : ∀ m, as[rv.numParams]? = some m → MotiveBoxN E B view cfg decls tc j m)
    (htyp : ∀ a ∈ as, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hctx : Steps.CtxOK E B lps Γ Δ cfg tc ps)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (hrun : (visitRec (m := PureM) (j + 2) rv (mkAppN (.const ``Nat.rec us) as.toArray)).runPure
      st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const ``Nat.rec us) as.toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  have hfn := Pipeline.Spec.getAppFn_mkAppN_const' ``Nat.rec us as
  obtain ⟨st₂, ok₂, hx₂, hd₂, hva⟩ := visitRec_natRec_runNX (fuel := j + 1) henv hE hsub hinj hirr
    hph hbn hax hrc hnb hcfg hm hr hblk hstay hfn hfx hok hrun
  have hA : ((mkAppN (.const ``Nat.rec us) as.toArray).withApp fun _ as => as) = as.toArray := by
    grind [withApp_toList, steps_spineArgs_eq, Pipeline.Spec.spineArgs_mkAppN]
  rw [stayArgs_sat (by rw [steps_spineArgs_eq, Pipeline.Spec.spineArgs_mkAppN]; exact hsat), hA,
    visitAppArgs, ← Array.foldlM_toList, List.toList_toArray] at hva
  obtain ⟨args', hF, rfl, hdeps, hok', hbox⟩ :=
    visitAppArgs_loopNB as rv.numParams hargs hmot htyp hctx ok₂ hd₂ hva
  obtain ⟨args'', hF', heq, -, -, hx', hn'⟩ :=
    visitAppArgs_loopNN as hargs htyp hctx ok₂ hd₂ hva
  exact ⟨ErasesMR.natRec (show findDecl (evalEnvOf view cfg decls).decls ``Nat.rec = _ from hrc)
    hall hsat hF.length_eq (forall₂_getElem? hF) hbox, hdeps, hok', LenvExt.trans hx₂ hx', hn'⟩


/-- **The `Nat.rec` step from `visitExpr`**: on a saturated `Nat.rec` spine of a fragment `Q` that
passes to the arguments, with a closed motive that the oracle erases (`motiveErasableB`) and
arguments with typed translations (`htyp`; the recursor's minor premises are typed under premises
of their own elsewhere, `rec_args_typed`), from the specification at `j + 1` of the
terms of `Q`, `visitExpr (j + 6)` erases the spine by `ErasesMR.natRec` (or the oracle's `□`),
keeps `StateOKMX`, extends the λ□ environment and does not decrease the counter.
Counterpart: none. -/
theorem argSpecN_natRec {P : List ConstantInfo} (hG : CoreEnvM E B P decls view cfg)
    (hinj : KernameInj decls) (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    (hcl : ClosedDecls decls) (hm : cfg.nat = .machine) {Q : Lean.Expr → Prop}
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {j : Nat}
    (ih : ∀ e, Q e → ExprSpecN E B view cfg decls (j + 1) e) {rv : RecursorVal}
    {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hrc : findDecl decls ``Nat.rec = some (.recInfo rv))
    (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hcs : casesInfo? decls ``Nat.rec = none) (hr : rv.name = ``Nat.rec)
    (hall : rv.all = [``Nat])
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hstay : recStaysConstant cfg.nat rv ivs cvs = true) {f a : Lean.Expr} {us : List Level}
    (hfn : (Lean.Expr.app f a).getAppFn = .const ``Nat.rec us) (hq : Q (.app f a))
    (hsat : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤
      (Steps.spineArgs (.app f a)).length)
    (hmot : ∀ m, (Steps.spineArgs (.app f a))[rv.numParams]? = some m →
      motiveErasableB decls m = true)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {tc : TravCtx} (hfx : (tc.fixvars.bind fun m => m[``Nat.rec]?) = none)
    (htyp : ∀ x ∈ Steps.spineArgs (.app f a), ∃ x', TrM E B lps Γ Δ x x' ∧ ∃ A, E[Γ] ⊢ x' : A) :
    ArgSpecN E B view cfg decls lps Γ Δ tc (j + 6) (.app f a) := by
  intro t he ht st ps r st' ps' hctx hok hrun
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht hor),
      .box, hok, LenvExt.refl, Nat.le_refl _⟩
  have hsp : mkAppN (.const ``Nat.rec us) (Steps.spineArgs (.app f a)).toArray = .app f a := by
    rw [← hfn]; exact mkAppN_spine _
  have hQ : Q (Lean.Expr.app f a).getAppFn ∧ ∀ x ∈ Steps.spineArgs (.app f a), Q x :=
    foldl_pred hQapp (by rw [← mkAppN_toArray, mkAppN_spine]; exact hq)
  have hca : ctorArity? decls ``Nat.rec = none := by
    unfold ctorArity?
    rw [show findConst decls ``Nat.rec = findDecl decls ``Nat.rec from rfl, hrc]
  rw [visitApp] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne _ us)
  rw [visitConstApp, withApp_eq] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne _ us)
  rename_i c' us' hc'
  rw [hfn] at hc'
  cases hc'
  rw [runPure_bind, show (liftM (Backend.casesInfo? (m := PureM) ``Nat.rec) :
      EraseT PureM (Option CasesInfo)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((casesInfo? decls ``Nat.rec, st), ps) = _; rw [hcs], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.ctorArity? (m := PureM) ``Nat.rec) :
      EraseT PureM (Option Nat)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((ctorArity? decls ``Nat.rec, st), ps) = _; rw [hca], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.findConst? (m := PureM) ``Nat.rec) :
      EraseT PureM (Option ConstantInfo)).runPure st tc ⟨decls, view⟩ ps =
        .ok ((some (.recInfo rv), st), ps) by
    show Except.ok ((findConst decls ``Nat.rec, st), ps) = _
    rw [show findConst decls ``Nat.rec = findDecl decls ``Nat.rec from rfl, hrc], ok_bind'] at hrun
  dsimp only at hrun
  rw [← hsp] at hrun
  have h := visitRec_natRec_stepNX (j := j + 1) (us := us) (as := Steps.spineArgs (.app f a))
    hG.prog hG.wf hG.sub hinj hG.irr hG.phase hG.bn hax hrc hnb hctx.config hm hr hall hblk hstay
    hfx hsat (fun x hx => ih x (hQ.2 x hx) (lps := lps) (Γ := Γ) (Δ := Δ) (tc := tc))
    (fun m hm' => motiveBoxN_of_B hcl (hmot m hm')) htyp hctx hok hrun
  rw [hsp] at h
  exact h

end

end EraseProof.Machine.Iface4
