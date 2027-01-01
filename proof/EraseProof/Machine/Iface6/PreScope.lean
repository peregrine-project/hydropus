import EraseProof.Machine.Iface6.FrameD

/-!
# The scope of the pre-definition runs

`visitMutual` runs `visitExpr` on the compiled pre-definition of a constant `c` in a context that
binds `c` as a fix variable. This file bounds the constants that such a run registers, from the
frame at those contexts (`Iface6/FrameD.lean`):

* `RegIn.visitConst_fixD`: in a context binding `c` as a fix variable, the constant step on `c`
  registers nothing (it is the fix variable);
* `regIn_preScope`: at a scope `T ⊇ NatIntX` closed up to the axiom branch, every run of
  `visitExpr` on a term whose constants are `c` or in `T`, in a context of the configuration that
  binds `c`, registers only constants of `T ∪ NatRegX` (the constants of `T` take the constant
  step at the configuration's contexts, `regIn_scopeTA`).

Counterpart: the `tFix` case of MetaRocq's `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps TravFrame EraseProof.Machine.Iface5

/-- The fix variables bind `c`. -/
def BindsFix (c : Name) (fv : Option (Erasure.AssocMap Name FVarId)) : Prop :=
  (fv.bind fun m => m[c]?).isSome = true

section
variable {pc : PureCtx} {S : Name → Prop}

/-- **The constant step on a fix variable registers nothing**: in a context binding `c` as a fix
variable, `visitConst` on `c` returns the fix variable. -/
theorem RegIn.visitConst_fixD {cfg : ErasureConfig} {c : Name} {us : List Level} {j : Nat} :
    RegIn pc (fun tc => tc.config = cfg ∧ BindsFix c tc.fixvars) S
      (Erasure.visitConst (m := PureM) j (.const c us)) := by
  intro st tc ps r st' ps' hC hrun
  show NewIn S st st'
  cases j with
  | zero => rw [Erasure.visitConst] at hrun; cases hrun
  | succ i =>
  rw [Erasure.visitConst] at hrun
  rw [runPure_read_bind] at hrun
  cases hfx : (tc.fixvars.bind fun m => m[c]?) with
  | some id =>
    rw [hfx] at hrun
    dsimp only at hrun
    cases hrun
    exact NewIn.refl
  | none =>
    have h2 := hC.2
    unfold BindsFix at h2
    rw [hfx] at h2
    cases h2

/-- **The registration scope of the pre-definition runs**: at a scope `T ⊇ NatIntX` closed up to
the axiom branch, every run of `visitExpr` at every fuel, in a context of the configuration that
binds `c` as a fix variable, on a term whose constants are `c` or constants of `T`, registers only
constants of `T` or of `NatRegX`. -/
theorem regIn_preScope {cfg : ErasureConfig} {σ : EvalEnv} {T : Name → Prop} {c : Name}
    (hX : ∀ d, NatIntX d → T d) (hT : TClosedA pc cfg T) (hnat : cfg.nat = .machine)
    (hint : cfg.intCtors = true) (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hbool : ∀ ci, findConst pc.decls ``Bool = some ci → ci.inductiveVal!.all.Nodup)
    (hnoidx : ∀ n ci, Erasure.casesInfo? pc.decls n = some ci → ∀ iv,
      findConst pc.decls ci.indName = some (.inductInfo iv) → ∀ c ∈ iv.ctors, ∀ cv,
        findConst pc.decls c = some (.ctorInfo cv) →
          (substFields iv.type iv.numParams cv.type).all Option.isNone = true) :
    ∀ n e, InT (fun d => T d ∨ d = c) e →
      RegIn pc (fun tc => tc.config = cfg ∧ BindsFix c tc.fixvars) (fun d => T d ∨ NatRegX d)
        (visitExpr (m := PureM) n e) := by
  have hcfg := regIn_scopeTA hX hT hnat hint hdecls hirr hext hnd hbool hnoidx
  refine RegInD.visitExpr_allB (termClosed_inT fun d hd => .inl (hX d hd)) hnat hint hdecls hirr hext
    hnd hbool hnoidx
    (fun r => RegIn.anti ((RegIn.ensureNatRecMachine hdecls hirr hext
      (fun _ h => hnd _ _ h) r).mono fun _ h => .inr h) fun _ h => h.1)
    (fun n _ d us hd hvis => ?_)
  rcases hd d (by simp [nameOccurs]) with hdT | rfl
  · refine RegIn.anti (RegIn.visitConst_TA hT (fun _ h => .inl h) (fun j _ x hx => hcfg j x hx)
      (fun d' hd' => ?_) hvis) fun _ h => h.1
    have : d' = d := by simpa [nameOccurs] using hd'
    exact this ▸ hdT
  · exact RegIn.visitConst_fixD

end

/-! ### `MutualSpecN` without the pre-definition premise -/

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **`MutualSpecN` from closed scopes for the value and the pre-definition**: the value branch
as `mutualSpecN_of_scopeT`, the fixpoint branch from `regIn_preScope` at a closed scope `T`
without `c` that holds the pre-definition's constants other than `c` (premise `hTp`). Counterpart:
`erase_global_deps` (`MR E/ErasureFunction.v:1602`) with `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem mutualSpecN_of_scopeTP {σ : EvalEnv} (hG : CoreEnvM E B P decls view cfg)
    {Q : Lean.Expr → Prop} (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    (ih : ∀ e, Q e → ExprSpecN E B view cfg decls fuel e) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci)
    (hem : EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)
    (hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcr : c ≠ ``Nat.rec)
    (hcs : casesInfo? decls c = none) (hxc : ¬ NatRegX c)
    (hnat : cfg.nat = .machine) (hint : cfg.intCtors = true)
    (hdecls : decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false)
    (hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hbool : ∀ ci, findConst decls ``Bool = some ci → ci.inductiveVal!.all.Nodup)
    (hnoidx : ∀ n ci, Erasure.casesInfo? decls n = some ci → ∀ iv,
      findConst decls ci.indName = some (.inductInfo iv) → ∀ c ∈ iv.ctors, ∀ cv,
        findConst decls c = some (.ctorInfo cv) →
          (substFields iv.type iv.numParams cv.type).all Option.isNone = true)
    (hT : ∀ v, ci.value? (allowOpaque := true) = some v → ∃ T : Name → Prop,
      (∀ d, NatIntX d → T d) ∧ TClosedA ⟨decls, view⟩ cfg T ∧ InT T v ∧ ¬ T c)
    (hTp : ∀ p, preDef? view cfg ci = some p → ∃ T : Name → Prop,
      (∀ d, NatIntX d → T d) ∧ TClosedA ⟨decls, view⟩ cfg T ∧
        InT (fun d => T d ∨ d = c) p ∧ ¬ T c) :
    MutualSpecN E B view cfg decls (fuel + 1) c := by
  refine mutualSpecN_ofT hG hM hD ih hci hem hnt hcr hcs ?_ ?_
  · intro v hv sb st₂ tc' p₀ p₂ t hc hok hnew hrun
    obtain ⟨T, hX, hTc, hvT, hcT⟩ := hT v hv
    have hR := regIn_scopeTA (pc := ⟨decls, view⟩) hX hTc hnat hint hdecls hirr hext hnd hbool hnoidx
      fuel v hvT
    exact stay_of_regScope (regScopeN_of_regIn hR) (fun h => h.elim hcT hxc) hc hok hnew hrun
  · intro p hp sb st₂ tc' p₀ p₂ t hfb hc hok hnew hrun
    obtain ⟨T, hX, hTc, hpT, hcT⟩ := hTp p hp
    have hR := regIn_preScope (pc := ⟨decls, view⟩) (c := c) hX hTc hnat hint hdecls hirr hext hnd
      hbool hnoidx fuel p hpT
    exact stay_of_regScope (C := fun tc => tc.config = cfg ∧ BindsFix c tc.fixvars)
      (regScopeN_of_regIn hR) (fun h => h.elim hcT hxc) ⟨hc, hfb⟩ hok hnew hrun

/-- **`MutualSpecN` from the acyclicity through the constant, without the pre-definition
premise**: `mutualSpecN_of_scopeTP` with the closed scope of the constants that do not reach `c`
(`tClosedA_notReach`), under `RealisedAxV` (`axBranch_natIntX`). Open premises: no constant of the
value (`hv`) and no constant of the pre-definition other than `c` (`hp`) reaches `c`, `hnoidx`,
`hall`, `hint`, `hdum`. Counterpart: `erase_global_deps` (`MR E/ErasureFunction.v:1602`) with
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem mutualSpecN_of_noReachPV {σ : EvalEnv} (hG : CoreEnvM E B P decls view cfg)
    {Q : Lean.Expr → Prop} (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    (ih : ∀ e, Q e → ExprSpecN E B view cfg decls fuel e) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci)
    (hem : EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)
    (hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcr : c ≠ ``Nat.rec)
    (hcs : casesInfo? decls c = none) (hcX : ¬ NatIntX c)
    (hnat : cfg.nat = .machine)
    (hdecls : decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false)
    (hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hbool : ∀ ci, findConst decls ``Bool = some ci → ci.inductiveVal!.all.Nodup)
    (hnoidx : ∀ n ci, Erasure.casesInfo? decls n = some ci → ∀ iv,
      findConst decls ci.indName = some (.inductInfo iv) → ∀ c ∈ iv.ctors, ∀ cv,
        findConst decls c = some (.ctorInfo cv) →
          (substFields iv.type iv.numParams cv.type).all Option.isNone = true)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum : AxBranch ⟨decls, view⟩ cfg `_inhabitedExprDummy)
    (hv : ∀ v, ci.value? (allowOpaque := true) = some v →
      ∀ d, nameOccurs d v = true → ¬ Reaches ⟨decls, view⟩ cfg d c)
    (hp : ∀ p, preDef? view cfg ci = some p →
      ∀ d, nameOccurs d p = true → d ≠ c → ¬ Reaches ⟨decls, view⟩ cfg d c) :
    MutualSpecN E B view cfg decls (fuel + 1) c := by
  have hX := not_reaches_natIntX hcX (axBranch_natIntX hrax hall hdum)
  refine mutualSpecN_of_scopeTP hG hM hD ih hci hem hnt hcr hcs (not_natRegX_of hcX hcr) hnat
    hint hdecls hirr hext hnd hbool hnoidx (fun v hvv => hT_of_noReach hX (hv v hvv))
    fun p hpp => ⟨fun d => ¬ Reaches ⟨decls, view⟩ cfg d c, hX, tClosedA_notReach,
      fun d hd => ?_, fun h => h (.refl c)⟩
  by_cases hdc : d = c
  · exact .inr hdc
  · exact .inl (hp p hpp d hd hdc)

/-- **`MutualSpecN` from `CoreEnvM` and the acyclicity through the constant**:
`mutualSpecN_of_noReachPV` with the side conditions of the frame from `CoreEnvM` (the index
fields, `NoIndexFields`; the blocks without duplicates, `ProgEnv.ind_all`; no `@[extern]`
constructor under `.preferAxiom`, the phase field), as `erasePureD_travMR_of_exprSpecN`
derives them. Open premises: `hirr`, `hrax` (`RealisedAxV`, an end-to-end premise), `hall`,
`hint`, `hdum`, and the acyclicity `hv`, `hp`. Counterpart: `erase_global_deps`
(`MR E/ErasureFunction.v:1602`) with `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem mutualSpecN_of_noReachG (hG : CoreEnvM E B P decls view cfg)
    {Q : Lean.Expr → Prop} (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    (ih : ∀ e, Q e → ExprSpecN E B view cfg decls fuel e) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci)
    (hem : EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)
    (hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcr : c ≠ ``Nat.rec)
    (hcs : casesInfo? decls c = none) (hcX : ¬ NatIntX c)
    (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum : AxBranch ⟨decls, view⟩ cfg `_inhabitedExprDummy)
    (hv : ∀ v, ci.value? (allowOpaque := true) = some v →
      ∀ d, nameOccurs d v = true → ¬ Reaches ⟨decls, view⟩ cfg d c)
    (hp : ∀ p, preDef? view cfg ci = some p →
      ∀ d, nameOccurs d p = true → d ≠ c → ¬ Reaches ⟨decls, view⟩ cfg d c) :
    MutualSpecN E B view cfg decls (fuel + 1) c := by
  have hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false := fun cn cv hc hcfg => by
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  have hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup := fun n iv hc =>
    (RegisterInd.ProgEnv.ind_all hG.prog (Extend.findDecl_sub hG.sub hc)).1
  have hbool : ∀ ci, findConst decls ``Bool = some ci → ci.inductiveVal!.all.Nodup := by
    intro ci h
    cases ci with
    | inductInfo iv => exact hnd _ _ h
    | _ => exact List.nodup_nil
  exact mutualSpecN_of_noReachPV (σ := evalEnvOf view cfg decls) hG hM hD ih hci hem hnt hcr hcs
    hcX hnat rfl hirr hext hnd hbool (fun n ci hci iv hiv => hG.idx n ci iv hci hiv) hrax hall
    hint hdum hv hp

end

end EraseProof.Machine.Iface6
