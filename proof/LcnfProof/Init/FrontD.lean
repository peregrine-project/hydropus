import LcnfProof.Total.KFront
import LcnfProof.Init.Bridge

/-!
# The LCNF front with deterministic λ□ runs

The simulation of the LCNF front (`LcnfProof/Sim`) builds runs of `LBEvalPD`, the deterministic
λ□ semantics in which `appCong` does not apply to a realised axiom;
`erase_lcnf_correct_evalDeclTD` is the main theorem with that conclusion. This file carries it
through the LCNF front:

* `keq_lambdabox_vdataTD`: `keq_lambdabox_vdataT` with an `LBEvalPD` run;
* `LBoxDT`: λ□ programs with `natRealizer` evaluated by `LBEvalPD`, first-order results;
* `lcnfFrontND`, `lcnfFrontKND tableOf`: `lcnfFrontN` and `lcnfFrontKN tableOf` into `LBoxDT`, with
  the same compiler, check and relation.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF EraseProof.Nest
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline LcnfProof.Total
open Front.Lcnf Front.Lcnf.Check LcnfProof.LBEnv

namespace LcnfProof.Init

/-- **`keq_lambdabox_vdataT` with a deterministic run** (the proof of `keq_lambdabox_vdataT` with
`erase_lcnf_correct_evalDeclTD`). -/
theorem keq_lambdabox_vdataTD {σ : EvalEnv} {C : Expr → Expr → Prop} (pc : PureCtx)
    (comps : List Component) (f : Name) (fuel : Nat)
    (hdecls : ∀ c, findDecl σ.decls c = findConst pc.decls c) (hwf : CtorsWF σ)
    (hN : NatOK σ (progOfComps (findConst pc.decls) comps).withSucc)
    {d : Lean.Compiler.LCNF.Decl .pure}
    {body : Code .pure} {ci : ConstantInfo} {e : Expr}
    (hd : (progOfComps (findConst pc.decls) comps).decl? f = some d)
    (hp : d.params.isEmpty = true)
    (hb : d.value = .code body) (hu : σ.unfold? f = some (ci, e))
    (hc : VCode σ C (progOfComps (findConst pc.decls) comps).withSucc [] RCtx.none [] []
      (Pure.instLevels ci.levelParams [] e) body)
    (hfr : LetFresh [] body)
    {ic : Bool} (hchk : checkAll pc comps f ic = true) {vT : Val}
    (hTyped : evalDeclT (findConst pc.decls) (progOfComps (findConst pc.decls) comps) fuel f =
      .ok vT)
    (hTrans : ∃ lenv main ws,
      eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws))
    {v : Expr} (hev : SrcEval σ C (.const f []) v) :
    ∃ lenv main ws,
      eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws) ∧
      LBEvalPD (natRealizer (findConst pc.decls)) defaultFlags lenv main
        (srcErase σ v []) := by
  obtain ⟨fuel', w, hrun, hrel⟩ := vdecl_sim hwf hN hd hp hb hu hc hfr hev
  have hrunT := evalDecl_ext (withSucc_ext _ _) (evalDeclT_evalDecl hTyped)
  have hw : vT = w := by
    have h1 := evalDecl_mono hrunT (Nat.le_max_left fuel fuel')
    have h2 := evalDecl_mono hrun (Nat.le_max_right fuel fuel')
    rw [h1] at h2
    cases h2; rfl
  subst hw
  have hrb : srcErase σ v [] = readback (findConst pc.decls) vT := by
    rw [srcErase_readback hwf hrel]
    congr 1
    funext c
    exact hdecls c
  rw [hrb]
  simp only [checkAll, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfr', hE⟩, hC⟩, hNP⟩, hB⟩, hD⟩, hL⟩, hN'⟩, hI⟩, hK⟩, hR⟩, hP⟩ := hchk
  exact erase_lcnf_correct_evalDeclTD pc comps f fuel vT (check_frag_sound hfr')
    (VRel.firstOrder hrel) (ctxOf pc comps) rfl (check_env_sound hE) (ctxOf_heads pc comps)
    (check_bool_sound hB) (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl) (check_dec_sound hD)
    (check_comps_sound hC) (check_noPure_sound hNP) (check_last_sound hL) (check_nc_sound hN')
    (check_inj_sound hI) (check_blk_sound hK) (check_BR_sound hR) (check_prop_sound hP) hTyped
    hTrans

/-- λ□ programs with the reading of the builtins (`natRealizer` at the declarations `F`), evaluated
deterministically (`LBEvalPD`), with first-order results. -/
def LBoxDT : Lang where
  Prog := (Name → Option ConstantInfo) × GlobalDeclarations × LBTerm
  Val := LBTerm
  Eval p w := LBEvalPD (natRealizer p.1) defaultFlags p.2.1 p.2.2 w ∧ FOTermN w

/-- **The LCNF front on every kernel value, into deterministic λ□** (`lcnfFrontN` with
`keq_lambdabox_vdataTD`). -/
def lcnfFrontND : Pass LeanLcnfN LBoxDT where
  Err := EraseError
  compile p := lcnfCompile p.1
  check p := lcnfCheck p.1
  Rel p v w := w = srcErase p.1.σ v []
  correct := by
    rintro ⟨p, H⟩ ⟨F, lenv, main⟩ v hk hq hev
    obtain ⟨rfl, ws, hr⟩ := lcnfCompile_ok hq
    simp only [lcnfCheck, lcnfCheckD, Bool.and_eq_true] at hk
    obtain ⟨hchk, hT⟩ := hk
    obtain ⟨vT, hTyped⟩ := typedRunOkD_spec hT
    obtain ⟨d, body, ci, e, hd, hp, hb, hu, hc, hfresh⟩ := H.hcode
    obtain ⟨lenv', main', ws', hr', hlb⟩ := keq_lambdabox_vdataTD (C := p.C) p.pc p.comps p.f
      p.fuel H.hdecls H.hwf H.hN hd hp hb hu hc hfresh hchk hTyped ⟨lenv, main, ws, hr⟩ hev
    rw [hr] at hr'
    cases hr'
    exact ⟨_, ⟨hlb, srcErase_foTerm _ _ _ (by simp)⟩, rfl⟩

/-- **The checked LCNF front with a table of callee obligations, into deterministic λ□**
(`lcnfFrontKN tableOf` with `lcnfFrontND`). -/
noncomputable def lcnfFrontKND (tableOf : LcnfSrc → List (Name × Option Nat)) :
    Pipeline.Pass LeanLcnfCN LBoxDT where
  Err := EraseError
  compile p := lcnfCompile p.toProg
  check p := frontKB p (tableOf p)
  Rel p v w := w = srcErase p.toProg.σ v []
  correct := by
    intro p q v hk hq hv
    have hc : lcnfCheck p.toProg = true := by
      simp only [frontKB, baseB, Bool.and_eq_true] at hk
      exact hk.1.1.1.1.1.1
    exact lcnfFrontND.correct (p := ⟨p.toProg, hyp_of_frontKB hk⟩) hc hq hv

/-- A run of `LBoxDT` is a run of `LBoxPT` (`LBEvalPD.toP`). -/
theorem lboxDT_toP {q : LBoxDT.Prog} {w : LBTerm} (h : LBoxDT.Eval q w) : LBoxPT.Eval q w :=
  ⟨LBEvalPD.toP h.1, h.2⟩

end LcnfProof.Init
