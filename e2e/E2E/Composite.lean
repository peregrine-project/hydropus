import E2E.Emitter
import Pipeline.Composite

/-!
# Lean to VeIR

* `leanPureD = front ≫ₚ (bridge ≫ₚ passBD)`: Lean to λpure declarations (as `leanPure`, with the
  declaration array as target).
* `leanVeir l = leanPureD.toR ≫ emitR l` (`PassR.comp`, with the failure preservation of
  `emitR l`): Lean to VeIR;
  `leanVeir_correct` is `PassR.comp_correct`; `lean_veir_correct_checked` spells it out at the
  intermediate programs (with `envCheck`, the check of `bridge`).
* `lean_veir_correct`: the end-to-end theorem without `envCheck` (`erasedToEnv`, through
  `lean_pure_correct_fo_nogaps`), with both parts of the emitter's correctness: every run of the model of
  the emitted program fails or returns a value related to the λpure result, which represents the
  structural erasure of the Lean value; every terminating run of the model is VeIR's run.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof LcnfProof.LBEnv
open Metalean (Defeq)
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline IRSem.LBox

namespace E2E

/-- Lean to λpure declarations: the front, the change of semantics to λ□env, pass B. -/
def leanPureD : Pass LeanFO PureDL :=
  front.comp (bridge.comp passBD)

/-- **Lean to VeIR** as a refinement pass. -/
def leanVeir (l : Nat) : PassR LeanFO (VeirL l) :=
  PassR.comp leanPureD.toR (emitR l) (emitR_failPres l)

/-- **Correctness of Lean to VeIR**, an instance of `PassR.comp_correct`. -/
theorem leanVeir_correct (l : Nat) {p : LeanFO.Prog} {q : VProg} {v : Expr}
    (hc : (leanVeir l).check p = true) (hq : (leanVeir l).compile p = .ok q)
    (hv : LeanFO.Eval p v) :
    (∃ r, (VeirL l).Eval q r ∧ (leanVeir l).Rel p v r) ∨ (VeirL l).Fails q :=
  PassR.comp_correct leanPureD.toR (emitR l) (emitR_failPres l) hc hq hv

theorem leanVeir_compile {l : Nat} {p : LeanFO.Prog} {lenv : GlobalDeclarations} {tb : LBTerm}
    {ds : Array (Decl .impure)} {q : VProg} (hf : frontCompile p.1 = .ok (lenv, tb))
    (hds : LcnfProof.PassB.passBDecls lenv tb = .ok ds) (hq : emitCompile ds = .ok q) :
    (leanVeir l).compile p = .ok q :=
  compileComp_ok.mpr ⟨ds, Pass.comp_compile_ok.mpr ⟨(lenv, tb), hf,
    Pass.comp_compile_ok.mpr ⟨(lenv, tb), rfl, hds⟩⟩, hq⟩

theorem leanVeir_check {l : Nat} {p : LeanFO.Prog} {lenv : GlobalDeclarations} {tb : LBTerm}
    {ds : Array (Decl .impure)} (hf : frontCompile p.1 = .ok (lenv, tb))
    (hds : LcnfProof.PassB.passBDecls lenv tb = .ok ds) (hk : envCheck lenv tb = true)
    (hin : LcnfProof.PassB.inputCheck lenv tb = true) (he : emitCheck l ds = true) :
    (leanVeir l).check p = true := by
  have h1 : leanPureD.compile p = .ok ds :=
    Pass.comp_compile_ok.mpr ⟨(lenv, tb), hf, Pass.comp_compile_ok.mpr ⟨(lenv, tb), rfl, hds⟩⟩
  have h2 : leanPureD.check p = true :=
    Pass.comp_check_of (A := front) hf (frontCheck_of_frontCompile hf)
      (Pass.comp_check_of (A := bridge) (B := passBD) (q := (lenv, tb)) rfl hk hin)
  have h1' : leanPureD.toR.compile p = .ok ds := h1
  have e := checkComp_eq (k₁ := leanPureD.toR.check) (k₂ := (emitR l).check) h1'
  show checkComp leanPureD.toR.compile leanPureD.toR.check (emitR l).check p = true
  rw [e, Bool.and_eq_true]
  exact ⟨h2, he⟩

/-- The composite relation at the intermediate programs. -/
theorem leanVeir_rel {l : Nat} {p : LeanFO.Prog} {lenv : GlobalDeclarations} {tb : LBTerm}
    {ds : Array (Decl .impure)} {v : Expr} {r : MemoryState × Array RuntimeValue}
    (hf : frontCompile p.1 = .ok (lenv, tb)) (hds : LcnfProof.PassB.passBDecls lenv tb = .ok ds)
    (h : (leanVeir l).Rel p v r) :
    ∃ w rv, FOVal rv ∧ rbE rv = foErase p.1.σ v [] ∧ PassBRel lenv rv w ∧ EmitRel ds w r := by
  obtain ⟨ds', w, hds', hw, hR⟩ := h
  have h1 : leanPureD.compile p = .ok ds :=
    Pass.comp_compile_ok.mpr ⟨(lenv, tb), hf, Pass.comp_compile_ok.mpr ⟨(lenv, tb), rfl, hds⟩⟩
  have e : ds' = ds := by
    have : leanPureD.toR.compile p = .ok ds := h1
    rw [this] at hds'; cases hds'; rfl
  subst e
  obtain ⟨q₁, u, hq₁, hu, q₂, rv, hb, ⟨hfo, hr⟩, hB⟩ := hw
  have e₁ : q₁ = (lenv, tb) := by
    have : front.compile p = .ok (lenv, tb) := hf
    rw [this] at hq₁; cases hq₁; rfl
  subst e₁
  cases hb
  exact ⟨w, rv, hfo, hr.trans hu, hB, hR⟩

/-- **Lean to VeIR, checked form** (the composite pass at its intermediate programs): under
`FrontHypS`, the success of `#erase`, `envCheck` and `inputCheck` on the λ□ program, the success
of pass B, of the emitter and of VeIR's parser, and the emitter's checks, either VeIR's
interpretation of the module returns a value that realises a λpure value `w` (`EmitRel`) which
represents the first-order λ□env value whose read-back is the structural erasure of the Lean value,
or the model of the emitted program fails at every fuel. -/
theorem lean_veir_correct_checked (l : Nat) {p : FrontProg} (H : FrontHypS p)
    {lenv : GlobalDeclarations} {tb : LBTerm} {ds : Array (Decl .impure)} {q : VProg} {v : Expr}
    (hf : frontCompile p = .ok (lenv, tb)) (hk : envCheck lenv tb = true)
    (hin : LcnfProof.PassB.inputCheck lenv tb = true)
    (hds : LcnfProof.PassB.passBDecls lenv tb = .ok ds)
    (hq : emitCompile ds = .ok q) (he : emitCheck l ds = true)
    (hev : SrcEval p.σ (SrcConv p.E p.B p.lps) p.e v) (hfo : FirstOrderValue p.σ v) :
    (∃ r, interpretSym q.M rootSym #[] (q.m₀ l) = .ok r ∧
      ∃ w rv, FOVal rv ∧ rbE rv = foErase p.σ v [] ∧ PassBRel lenv rv w ∧ EmitRel ds w r) ∨
    (∀ k, ∃ op, q.model l k = .fail op) := by
  rcases leanVeir_correct l (p := ⟨p, H⟩) (leanVeir_check (p := ⟨p, H⟩) hf hds hk hin he)
    (leanVeir_compile (p := ⟨p, H⟩) hf hds hq) ⟨hev, hfo⟩ with ⟨r, hr, hR⟩ | hF
  · exact .inl ⟨r, hr, leanVeir_rel (p := ⟨p, H⟩) hf hds hR⟩
  · exact .inr hF

/-- **Lean to VeIR** (`lean_veir_correct`). Hypotheses: those of `erase_correct_firstorder` (the
undecidable ones: `henv`, `hwf`, `hview`, `hpre`, `he`, `hty`; the fragment test `hfrag` and the
run of `#erase` `hrun`), the success of pass B (`hout`), of the emitter and VeIR's parser (`hq`),
and the emitter's checks (`hk`). Conclusion: the λpure program evaluates to `w`, which represents
(`PassBRel`) a first-order λ□env value whose read-back is the structural erasure of the Lean value;
(i) every run of the model of the emitted program from VeIR's start memory, at every fuel,
fails or returns a value realising `w` at the result representation `rt` of the entry; (ii) every
terminating run of the model is VeIR's run (`interpretSym` returns the same memory and value). -/
theorem lean_veir_correct (l : Nat) {P decls : List ConstantInfo}
    {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView} {cfg : ErasureConfig}
    {lps : List Name} {e v : Expr} {t : Metalean.Expr ζ lps.length 0} {lenv : GlobalDeclarations}
    {tb : LBTerm} {inl : List Kername} {out : LcnfProof.PassB.PassBOut} {q : VProg}
    (henv : ProgEnv P ζ E B) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsB E B view cfg P) (he : TrM E B lps .nil [] e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hfrag : collectDeps view cfg e = .ok decls)
    (hrun : eraseEntry view cfg e = pure (.untyped lenv (some tb), inl))
    (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B lps) e v)
    (hfo : FirstOrderValue (evalEnvOf view cfg P) v)
    (hout : LcnfProof.PassB.passBOut lenv tb = .ok out)
    (hq : emitCompile out.decls = .ok q) (hk : emitCheck l out.decls = true) :
    ∃ n w, LcnfProof.Impure.evalDecl (LcnfProof.PassB.progOfDecls out.decls) n
        LcnfProof.PassB.mainName = .ok w ∧
      (∃ rv, FOVal rv ∧ rbE rv = foErase (evalEnvOf view cfg P) v [] ∧ PassBRel lenv rv w) ∧
      ∃ d rt, SigT (pg out.decls) LcnfProof.PassB.mainName d [] rt ∧
      (∀ k, OkOrFail (q.model l k) fun r => Extends (q.m₀ l) r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv (rtD out.decls) r.1 rt (toPV w) rv) ∧
      (∀ k r, q.model l k = .ok r →
        interpretSym q.M rootSym #[] (q.m₀ l) = .ok r ∧ Extends (q.m₀ l) r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv (rtD out.decls) r.1 rt (toPV w) rv) := by
  obtain ⟨n, w, hw, hR⟩ := lean_pure_correct_fo_nogaps henv hwf hview hpre he hty hfrag hrun hev
    hfo hout
  exact ⟨n, w, hw, hR, emit_correct hk hq hw⟩

/-- `lean_veir_correct` in the refinement form of `PassR`: VeIR's interpretation returns a value
realising the λpure result, or the model fails at every fuel. -/
theorem lean_veir_correct_refines (l : Nat) {P decls : List ConstantInfo}
    {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView} {cfg : ErasureConfig}
    {lps : List Name} {e v : Expr} {t : Metalean.Expr ζ lps.length 0} {lenv : GlobalDeclarations}
    {tb : LBTerm} {inl : List Kername} {out : LcnfProof.PassB.PassBOut} {q : VProg}
    (henv : ProgEnv P ζ E B) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsB E B view cfg P) (he : TrM E B lps .nil [] e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hfrag : collectDeps view cfg e = .ok decls)
    (hrun : eraseEntry view cfg e = pure (.untyped lenv (some tb), inl))
    (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B lps) e v)
    (hfo : FirstOrderValue (evalEnvOf view cfg P) v)
    (hout : LcnfProof.PassB.passBOut lenv tb = .ok out)
    (hq : emitCompile out.decls = .ok q) (hk : emitCheck l out.decls = true) :
    (∃ r, interpretSym q.M rootSym #[] (q.m₀ l) = .ok r ∧
      ∃ w rv, FOVal rv ∧ rbE rv = foErase (evalEnvOf view cfg P) v [] ∧ PassBRel lenv rv w ∧
        EmitRel out.decls w r) ∨
    (∀ k, ∃ op, q.model l k = .fail op) := by
  obtain ⟨n, w, hw, ⟨rv, hfo', hr, hB⟩, -⟩ :=
    lean_veir_correct l henv hwf hview hpre he hty hfrag hrun hev hfo hout hq hk
  rcases (emitR l).correct hk hq ⟨n, hw⟩ with ⟨r, hr', hR⟩ | hF
  · exact .inl ⟨r, hr', w, rv, hfo', hr, hB, hR⟩
  · exact .inr hF

end E2E
