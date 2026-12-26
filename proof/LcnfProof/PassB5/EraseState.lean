import LcnfProof.PassB5.ErasesWfix
import EraseProof.Final
import LcnfProof.PassB4.Kername

/-!
# The eraser's output environment satisfies the relaxed `wfix`

A run of `erasePure` has the traversal's state invariant `StateOK` at its final state, whose λ□
environment is the output's. `erasePure_stateOK` returns the invariant. From it, every constant body of the output environment
erases its Lean declaration (the invariant's clause for registered constants), so it satisfies
`G0.wfix` (`wfix0_of_erasesDecl`; the fixpoint of a compiled pre-definition has
`principalArgIdx = 0`), and an entry that `lookupConst` finds is never the block of a registered
inductive (the invariant's clauses for entries and for inductives). `lenvWfix0_of_stateOK`: hence
the output environment satisfies `G0.LenvWfix`.
-/

open Lean Erasure
open Metalean (EnvWF Defeq)

namespace EraseProof.LB5

open LcnfProof.LBEnv Steps

/-- A run of `erasePure` with the traversal's invariant at the final state. -/
theorem erasePure_stateOK {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {lps : List Name} {e : Expr} {view : EnvView}
    {cfg : ErasureConfig} {p : Program} {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsOK E B view cfg P) {t : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil [] e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hcol : collectDeps view cfg e = .ok decls) (hrun : erasePure view cfg decls e = .ok (p, inl)) :
    ∃ st tb, p = .untyped st.gdecls (some tb) ∧
      Erases E B lps (evalEnvOf view cfg decls) .nil [] e tb ∧
      StateOK E B (evalEnvOf view cfg decls) st := by
  have h : StepsB :=
    ⟨Steps.stepsB_ctor,
      Steps.stepsB_cases_of_sat fun hG ih hci =>
        StepsCases.casesSatSpec_of_case StepsCases.casesCaseSpec hG ih hci,
      Steps.stepsB_quot, Steps.stepsB_rec, Steps.stepsB_proj, Steps.stepsB_lit⟩
  have hG := coreEnv_of_collectDeps henv hwf hview hpre he hcol
  obtain ⟨-, -, -, -, -, hcE, -, ⟨hrfE, -⟩, -, -, -⟩ := collectDeps_spec henv hview hpre he hcol
  unfold erasePure at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) [] cfg { «config» := cfg } {} :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  have hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome) := fun c hc => by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hc
    refine ⟨ci, hci, fun v hv hthm hcs d hd => ?_⟩
    rw [TravFrame.declView_value] at hv
    rcases hq : preDef? view cfg ci with _ | q
    · rw [hq] at hv
      exact ConstsIn.nameOccurs (hG.value_consts hci hv hthm hcs).1 hd
    · rw [hq] at hv
      cases hv
      have hcsn : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone := by
        simp [EvalEnv.casesOn?, (findDecl_eq_some hci).2, hcs]
      exact ConstsIn.nameOccurs (hG.preRead ci (findDecl_eq_some hci).1 _ hq hcsn).1 hd
  obtain ⟨her, -, hgr⟩ := (stepIH_of_stepsB h hG travFuel).expr travFuel (Nat.le_refl _) e hctx
    hsc (fun d _ hd => ⟨fun _ => ConstsIn.nameOccurs hcE hd.nameOccurs, fun h => (nomatch h)⟩)
    (collectDeps_machineFree henv hview hpre he hcol).1
    (collectDeps_natPlain henv hview hpre he hcol).1 hrfE StateOK.empty he hty hvis
  exact ⟨_, _, rfl, her, hgr.inv⟩

/-- An erased declaration body satisfies the relaxed `wfix`. -/
theorem wfix0_of_erasesDecl {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {σ : EvalEnv} {ci : ConstantInfo} {cb : ConstantBody} {b : LBTerm}
    (h : ErasesDecl E B σ ci cb) (hb : cb.cst_body = some b) : G0.wfix b = true := by
  unfold ErasesDecl at h
  split at h
  · rw [h] at hb; cases hb
  · rcases h with ⟨-, h⟩ | ⟨-, -, b', h1, h2⟩ | ⟨-, pre, x, b', t, -, h1, -, -, -, h2, -, -⟩
    · rw [h] at hb; cases hb
    · rw [h1] at hb; cases hb
      exact G0.Erases.wfix0 h2
    · rw [h1] at hb; cases hb
      simp only [G0.wfix, G0.wfixD, beq_self_eq_true, Bool.true_or, Bool.true_and, Bool.and_true]
      exact G0.wfix_toBvar _ 0 _ (G0.Erases.wfix0 h2)

theorem lookupInd_ne_of_lookupConst {lenv : GlobalDeclarations} {kn : Kername} {cb : ConstantBody}
    {j : Nat} (h : lookupConst lenv kn = some cb) : lookupInd lenv ⟨kn, j⟩ = none := by
  unfold lookupConst at h
  unfold lookupInd
  split at h
  · rename_i k cb' hf
    simp only at hf ⊢
    rw [hf]
  · cases h

/-- **The output environment of the pure traversal satisfies the relaxed `wfix`.** -/
theorem lenvWfix0_of_stateOK {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {σ : EvalEnv} {st : ErasureState} (hok : StateOK E B σ st) : G0.LenvWfix st.gdecls := by
  intro kn cb body hl hb
  -- the entry that `lookupConst` finds
  have hl' := hl
  unfold lookupConst at hl'
  split at hl'
  · rename_i k cb' hf
    cases hl'
    have hk0 := _root_.List.find?_some hf
    have hk : k = kn := eq_of_beq hk0
    subst hk
    have hm := List.mem_of_find?_eq_some hf
    rcases hok.entries _ hm with ⟨c, hc⟩ | ⟨T, r, hT, hr⟩
    · obtain ⟨-, ci, cb2, -, -, hl2, hd, -⟩ := hok.registered c _ hc
      rw [hl] at hl2
      cases hl2
      exact wfix0_of_erasesDecl hd hb
    · exfalso
      obtain ⟨hid, hEI, -⟩ := hok.inductives T r hT
      obtain ⟨iv, hiv, hall⟩ := hEI
      unfold IndIdOf at hid
      rw [hiv] at hid
      simp only [Option.map_eq_some_iff] at hid
      obtain ⟨j, hj, hr1⟩ := hid
      have hne : iv.all ≠ [] := by
        intro h0; rw [h0] at hj; simp at hj
      obtain ⟨n0, hn0⟩ : ∃ n0, iv.all[0]? = some n0 := by
        cases hA : iv.all with
        | nil => exact absurd hA hne
        | cons a _ => exact ⟨a, rfl⟩
      obtain ⟨_, mib, ob, -, hli, -⟩ := hall 0 n0 hn0
      have hkn : blockKername iv = r.1.mutualBlockName := by rw [← hr1]
      rw [hkn, hr] at hli
      rw [lookupInd_ne_of_lookupConst hl] at hli
      cases hli
  · cases hl'

end EraseProof.LB5
