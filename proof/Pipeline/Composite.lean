import Pipeline.Front
import Pipeline.Instances

/-!
# The composite passes from Lean

* `leanPure = front ≫ₚ (bridge ≫ₚ passBPass)`: Lean to λpure, correct by `Pass.comp_correct`
  (`leanPure_correct`). Its check is, on the intermediate programs, the check of `front` on `p`,
  then `envCheck lenv tb && inputCheck lenv tb`. `lean_pure_correct_checked` states it with the
  hypotheses spelled out.
* `lean_pure_correct_fo_gaps`: the same conclusion without `envCheck`, under the field
  `erasedToEnv` of `LBoxSemGaps` (proved in `Pipeline/ErasedToEnv.lean`).
* `leanRocq T = front ≫ₚ rocqRoute T`: Lean to the output of Peregrine's middle-end, under the
  Rocq theorem `T : PeregrineThm` (`lean_rocq_correct`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof LcnfProof.LBEnv
open Metalean (Defeq)

namespace Pipeline

open LcnfProof.PassB LcnfProof.Impure IRSem.LBox

/-! ## Lean to λpure -/

/-- Lean to λpure: the front, the change of semantics to λ□env, pass B. -/
def leanPure : Pass LeanFO PureL :=
  front.comp (bridge.comp passBPass)

/-- **Correctness of Lean to λpure**, an instance of `Pass.comp_correct`. -/
theorem leanPure_correct {p : LeanFO.Prog} {P : IProg} {v : Expr}
    (hc : leanPure.check p = true) (hP : leanPure.compile p = .ok P) (hv : LeanFO.Eval p v) :
    ∃ w, IRSem.Pure.Ref P mainName w ∧ leanPure.Rel p v w :=
  leanPure.correct hc hP hv

theorem passB_eq {lenv : GlobalDeclarations} {tb : LBTerm} {out : PassBOut}
    (h : passBOut lenv tb = .ok out) : passB (lenv, tb) = .ok (progOfDecls out.decls) := by
  unfold passB passBDecls
  rw [h]
  rfl

/-- The composite compiler from its stages. -/
theorem leanPure_compile {p : LeanFO.Prog} {lenv : GlobalDeclarations} {tb : LBTerm}
    {out : PassBOut} (hq : frontCompile p.1 = .ok (lenv, tb)) (hout : passBOut lenv tb = .ok out) :
    leanPure.compile p = .ok (progOfDecls out.decls) :=
  Pass.comp_compile_ok.mpr ⟨(lenv, tb), hq,
    Pass.comp_compile_ok.mpr ⟨(lenv, tb), rfl, passB_eq hout⟩⟩

/-- The composite check from its stages. -/
theorem leanPure_check {p : LeanFO.Prog} {lenv : GlobalDeclarations} {tb : LBTerm}
    (hq : frontCompile p.1 = .ok (lenv, tb)) (hk : envCheck lenv tb = true)
    (hin : inputCheck lenv tb = true) : leanPure.check p = true :=
  Pass.comp_check_of (A := front) hq (frontCheck_of_frontCompile hq)
    (Pass.comp_check_of (A := bridge) (B := passBPass) (q := (lenv, tb)) rfl hk hin)

/-- The composite relation, unfolded at the intermediate programs. -/
theorem leanPure_rel {p : LeanFO.Prog} {lenv : GlobalDeclarations} {tb : LBTerm} {v : Expr}
    {w : IVal} (hq : frontCompile p.1 = .ok (lenv, tb)) (h : leanPure.Rel p v w) :
    ∃ rv, FOVal rv ∧ rbE rv = foErase p.1.σ v [] ∧ PassBRel lenv rv w := by
  obtain ⟨q, u, hq', hu, q', rv, hb, ⟨hf, hr⟩, hB⟩ := h
  have e : q = (lenv, tb) := by
    have : front.compile p = .ok (lenv, tb) := hq
    rw [this] at hq'
    cases hq'
    rfl
  subst e
  cases hb
  exact ⟨rv, hf, hr.trans hu, hB⟩

/-- **Lean to λpure, checked form**: under the hypotheses of `erase_correct_firstorder` (the
undecidable ones in `FrontHypS`, the fragment test and the run of `#erase` in the front's compiler), the
Boolean conditions `envCheck` and `inputCheck` on the emitted λ□ program and the success of pass
B, the λpure program evaluates to a value `w`, which represents (`PassBRel`) the first-order λ□env
value whose read-back is the structural erasure of the Lean value `v`. -/
theorem lean_pure_correct_checked {p : FrontProg} (H : FrontHypS p) {lenv : GlobalDeclarations}
    {tb : LBTerm} {out : PassBOut} {v : Expr} (hq : frontCompile p = .ok (lenv, tb))
    (hk : envCheck lenv tb = true) (hin : inputCheck lenv tb = true)
    (hout : passBOut lenv tb = .ok out)
    (hev : SrcEval p.σ (SrcConv p.E p.B p.lps) p.e v) (hfo : FirstOrderValue p.σ v) :
    ∃ n w, LcnfProof.Impure.evalDecl (progOfDecls out.decls) n mainName = .ok w ∧
      ∃ rv, FOVal rv ∧ rbE rv = foErase p.σ v [] ∧ PassBRel lenv rv w := by
  obtain ⟨w, ⟨n, hn⟩, hR⟩ := leanPure_correct (p := ⟨p, H⟩)
    (leanPure_check (p := ⟨p, H⟩) hq hk hin) (leanPure_compile (p := ⟨p, H⟩) hq hout) ⟨hev, hfo⟩
  exact ⟨n, w, hn, leanPure_rel (p := ⟨p, H⟩) hq hR⟩

/-- **Lean to λpure under `LBoxSemGaps.erasedToEnv`**: the hypotheses of
`erase_correct_firstorder`, the success of pass B on the emitted program and `inputCheck`; no
`envCheck`. -/
theorem lean_pure_correct_fo_gaps (hG : ErasedToEnv) {P decls : List ConstantInfo}
    {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView} {cfg : ErasureConfig}
    {lps : List Name} {e v : Expr} {t : Metalean.Expr ζ lps.length 0} {lenv : GlobalDeclarations}
    {tb : LBTerm} {inl : List Kername} {out : PassBOut}
    (henv : ProgEnv P ζ E B) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsB E B view cfg P) (he : TrM E B lps .nil [] e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hfrag : collectDeps view cfg e = .ok decls)
    (hrun : eraseEntry view cfg e = pure (.untyped lenv (some tb), inl))
    (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B lps) e v)
    (hfo : FirstOrderValue (evalEnvOf view cfg P) v)
    (hout : passBOut lenv tb = .ok out) (hin : inputCheck lenv tb = true) :
    ∃ n w, LcnfProof.Impure.evalDecl (progOfDecls out.decls) n mainName = .ok w ∧
      ∃ rv, FOVal rv ∧ rbE rv = foErase (evalEnvOf view cfg P) v [] ∧ PassBRel lenv rv w := by
  obtain ⟨lenv', tb', hp, hlb, hsat⟩ :=
    Boundary.erase_correct_firstorder_sat henv hwf hview hpre he hty hfrag hrun hev hfo
  cases hp
  obtain ⟨rv, d, hf, hr⟩ :=
    hG henv hwf hview hpre he hty hfrag hrun hlb (foSat_foTerm hsat)
  obtain ⟨w, ⟨n, hn⟩, hR⟩ := passBPass.correct (p := (lenv, tb)) hin (passB_eq hout) ⟨d, hf⟩
  exact ⟨n, w, hn, rv, hf, hr, hR⟩

/-- `lean_pure_correct_fo_gaps` from the structure `LBoxSemGaps`. -/
theorem lean_pure_correct_fo_of_gaps (G : LBoxSemGaps) {P decls : List ConstantInfo}
    {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView} {cfg : ErasureConfig}
    {lps : List Name} {e v : Expr} {t : Metalean.Expr ζ lps.length 0} {lenv : GlobalDeclarations}
    {tb : LBTerm} {inl : List Kername} {out : PassBOut}
    (henv : ProgEnv P ζ E B) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsB E B view cfg P) (he : TrM E B lps .nil [] e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hfrag : collectDeps view cfg e = .ok decls)
    (hrun : eraseEntry view cfg e = pure (.untyped lenv (some tb), inl))
    (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B lps) e v)
    (hfo : FirstOrderValue (evalEnvOf view cfg P) v)
    (hout : passBOut lenv tb = .ok out) (hin : inputCheck lenv tb = true) :
    ∃ n w, LcnfProof.Impure.evalDecl (progOfDecls out.decls) n mainName = .ok w ∧
      ∃ rv, FOVal rv ∧ rbE rv = foErase (evalEnvOf view cfg P) v [] ∧ PassBRel lenv rv w :=
  lean_pure_correct_fo_gaps G.erasedToEnv henv hwf hview hpre he hty hfrag hrun hev hfo hout hin

/-! ## Lean to Peregrine's output -/

/-- Lean to the output of Peregrine's middle-end. -/
def leanRocq (T : PeregrineThm) : Pass LeanFO T.lang :=
  front.comp (rocqRoute T)

/-- **Lean to Peregrine's output**: under `FrontHypS`, the success of `#erase` and of Peregrine's
middle-end on the embedded program, and Peregrine's check, the target program evaluates to the
compiled form of the embedded structural erasure of the Lean value. -/
theorem lean_rocq_correct (T : PeregrineThm) {p : FrontProg} (H : FrontHypS p)
    {lenv : GlobalDeclarations} {tb : LBTerm} {q : T.TProg} {v : Expr}
    (hq : frontCompile p = .ok (lenv, tb))
    (hk : T.check (Boundary.embEnv lenv, Boundary.emb tb) = true)
    (hT : T.compile (Boundary.embEnv lenv, Boundary.emb tb) = .ok q)
    (hev : SrcEval p.σ (SrcConv p.E p.B p.lps) p.e v) (hfo : FirstOrderValue p.σ v) :
    T.TEval q (T.valCompile (Boundary.embEnv lenv, Boundary.emb tb)
      (Boundary.emb (foErase p.σ v []))) := by
  have hr : (rocqRoute T).compile (lenv, tb) = .ok q :=
    Pass.comp_compile_ok.mpr ⟨_, rfl, hT⟩
  have hc : (leanRocq T).check ⟨p, H⟩ = true :=
    Pass.comp_check_of (A := front) (B := rocqRoute T) hq (frontCheck_of_frontCompile hq)
      (Pass.comp_check_of (A := embPass) (B := T.pass) (q := (_, _)) rfl rfl hk)
  obtain ⟨w, hw, hR⟩ := (leanRocq T).correct hc (Pass.comp_compile_ok.mpr ⟨_, hq, hr⟩) ⟨hev, hfo⟩
  obtain ⟨q₁, u, hq₁, hu, q₂, u', hq₂, hu', hw'⟩ := hR
  have e₁ : q₁ = (lenv, tb) := by
    have : front.compile ⟨p, H⟩ = .ok (lenv, tb) := hq
    rw [this] at hq₁
    cases hq₁
    rfl
  subst e₁
  cases hq₂
  have hw'' : w = T.valCompile _ u' := hw'
  rw [hw'', hu', hu] at hw
  exact hw

end Pipeline
