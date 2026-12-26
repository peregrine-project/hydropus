import EraseProof.Machine.Iface6.StepsN
import EraseProof.Machine.Iface7.DecOp

/-!
# The erasure of a program from the restricted specification

`erasePureD_travMR_of_exprSpecNR`: the output of `erasePureD` is an erasure of the program, from
the specification `ExprSpecNR` of `visitExpr` on the main term. `ExprSpecNR` is restricted to a
fragment `Q`, to contexts whose fix-variable occurrences are
at the definition's levels, and to start states with a predicate `R`.
The traversal starts in the context `{ config := cfg }`, which has no fix variables, from the
state after `declareNatMachineDeps` (`hdecl`: it satisfies `R`). `erasePureD_travMR_of_stepsNR` gives
the same conclusion from the steps `StepsNR`, by the induction `stepIHNR_of_stepsNR`
(`Iface6/StepsN.lean`). Both theorems assume that the output has `NoShadow` (`hns`).

Counterpart: MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`) with MetaRocq's
`erase_global_erases_deps` (`MR E/ErasureFunctionProperties.v:172`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps StateLemmas

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The erasure of a program from the restricted specification**: a successful run of `erasePureD`
returns a closed λ□ environment and a main term. The main term is an erasure of `e`, its
dependencies and the entries of the environment are erased, and the machine operations are present
in the environment. The hypotheses ask `ExprSpecNR` at `travFuel` on the main term, which is in the
fragment (`hq`), the state after `declareNatMachineDeps` in `R` (`hdecl`), and `NoShadow` of the
output (`hns`). Counterpart:
MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`) with MetaRocq's `erase_global_erases_deps`
(`MR E/ErasureFunctionProperties.v:172`). -/
theorem erasePureD_travMR_of_exprSpecNR (hG : CoreEnvM E B P decls view cfg)
    (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hirr : cfg.remove_irrel_constr_args = false)
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdd : Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls))
    {lps : List Name} {e : Lean.Expr} {t : Metalean.Expr ζ lps.length 0}
    {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop} {Q : Lean.Expr → Prop}
    (hspec : ExprSpecNR E B view cfg decls R Q travFuel e) (hq : Q e)
    (hdecl : ∀ u s ps', (declareNatMachineDeps (m := PureM)).runPure {} { «config» := cfg }
      ⟨decls, view⟩ {} = .ok ((u, s), ps') → R s none)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec)
    {p : Program} {inl : List Kername} (hrun : erasePureD view cfg decls e = .ok (p, inl))
    (hns : ∀ lenv tb, p = .untyped lenv tb → NoShadow lenv) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv ∧
      MachineLenv E B (evalEnvOf view cfg decls) lenv ∧
      EntriesMR E B (evalEnvOf view cfg decls) lenv ∧ LcnfProof.LBEnv.G0.N.AxResOK lenv := by
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hd, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) List.nil cfg
      { «config» := cfg } ps₁ :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  have hok₁ := (declare_okX (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
      hG.sub hinj rfl hG.irr hG.phase hG.bn hax StateOKMX.empty ⟨_, _, hd⟩).1
  obtain ⟨her, hdeps, hok', hx, -⟩ := hspec hq (fun _ _ _ _ h => by cases h) he hty hctx hok₁
    (hdecl _ _ _ hd) hvis
  -- the operations' axioms
  have hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false := fun cn cv hc hcfg => by
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  have hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup := fun n iv hc =>
    (RegisterInd.ProgEnv.ind_all hG.prog (Extend.findDecl_sub hG.sub hc)).1
  obtain ⟨bs, hbs, hg⟩ := Machine.declare_run (tc := { «config» := cfg }) (pc := ⟨decls, view⟩)
    hm hpa hirr hext hnd ⟨_, _, hd⟩
  have hax4 : ∀ n ∈ natAxNames, lookupConst st'.gdecls (toKername n) = some ⟨none⟩ :=
    fun n hn => lookupConst_of_lenvExt hx (by rw [hg]; exact lookup_natAx hbs hn)
  -- `Bool` and `Decidable`
  have hEI₁ := declare_boolM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
    hG.sub hinj rfl hG.irr hG.phase hG.bn hax StateOKM.empty hm ⟨_, _, hd⟩
  have hEB := StateLemmas.ErasesInd.ext hx hEI₁
  -- `Decidable` only when the λ□ environment holds a `Decidable`-valued operation
  have hDec : Iface7.DecOpL st'.gdecls → DecDeclM (evalEnvOf view cfg decls) ∧
      ErasesInd E B (evalEnvOf view cfg decls) st'.gdecls ``Decidable := fun hL => by
    have hdd' := hdd (Iface7.decOpIn_of_decOpL hok' hL)
    obtain ⟨ivD, hivD⟩ := Iface7.decidable_of_decDeclM hdd'
    have hED₁ := declare_decM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
      hG.sub hinj rfl hG.irr hG.phase hG.bn hax StateOKM.empty hm hivD ⟨_, _, hd⟩
    exact ⟨hdd', StateLemmas.ErasesInd.ext hx hED₁⟩
  have hres : LcnfProof.LBEnv.G0.N.AxResOK st'.gdecls :=
    Iface7.axResOK_of_partsD (boolPart_of (casesEnvS_bool_of hG.prog hG.sub hbd hnpB hEB))
      (fun hL => decPart_of hG.prog hG.sub (hDec hL).1 (hDec hL).2)
  have hent : EntriesMR E B (evalEnvOf view cfg decls) st'.gdecls :=
    entriesMR_of (entriesLMR_of_stateOKMX hok' fun c kn hc hne => by
      obtain ⟨-, ci, -, hci, -⟩ := hok'.registered c kn hc
      exact hkd c ci hci hne) (hns _ _ rfl)
  refine ⟨st'.gdecls, r, rfl, her, hdeps, hok'.closed,
    ⟨hax4 _ (by simp [natAxNames]), hax4 _ (by simp [natAxNames]),
      ⟨rfl, hax4 _ (by simp [natAxNames]), hax4 _ (by simp [natAxNames]),
        casesEnvS_bool_of hG.prog hG.sub hbd hnpB hEB⟩,
      ⟨Iface7.resDeps_resD hbd hEB hDec, fun b hl => (StateOKMX.body_deps hok' hl rfl).toM⟩,
      Middle.SatLBInst.rgoodS_of_axResOK hres⟩, hent, hres⟩

/-- **The erasure of a program from the steps `StepsNR`** (the induction
`stepIHNR_of_stepsNR` at `travFuel`). Counterpart: MetaRocq's `erases_erase`
(`MR E/ErasureFunction.v:1228`), by induction with one case per construct. -/
theorem erasePureD_travMR_of_stepsNR (hG : CoreEnvM E B P decls view cfg)
    {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop} {Q : Lean.Expr → Prop}
    (hS : StepsNR E B decls view cfg R Q) (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hirr : cfg.remove_irrel_constr_args = false)
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdd : Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls))
    {lps : List Name} {e : Lean.Expr} {t : Metalean.Expr ζ lps.length 0} (hq : Q e)
    (hdecl : ∀ u s ps', (declareNatMachineDeps (m := PureM)).runPure {} { «config» := cfg }
      ⟨decls, view⟩ {} = .ok ((u, s), ps') → R s none)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec)
    {p : Program} {inl : List Kername} (hrun : erasePureD view cfg decls e = .ok (p, inl))
    (hns : ∀ lenv tb, p = .untyped lenv tb → NoShadow lenv) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv ∧
      MachineLenv E B (evalEnvOf view cfg decls) lenv ∧
      EntriesMR E B (evalEnvOf view cfg decls) lenv ∧ LcnfProof.LBEnv.G0.N.AxResOK lenv :=
  erasePureD_travMR_of_exprSpecNR hG hinj hax hm hpa hirr hbd hnpB hdd
    ((stepIHNR_of_stepsNR hS hG travFuel).expr travFuel le_rfl e) hq hdecl he hty hkd hrun hns

end

end EraseProof.Machine.Iface6
