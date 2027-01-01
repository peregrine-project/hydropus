import E2E.Composite
import Middle.Shrink.Pass
import Middle.Known.Sim

/-!
# Lean to VeIR with the middle-end passes

* `knownPass : Pass PureDL PureDL`: known-function calls (`knownDs`), correct by
  `knownDs_evalDecl`; relation `VR` (values equal up to the translation of join-point bodies).
* `leanPureM n = front ≫ₚ shrinkPass {} n ≫ₚ bridge ≫ₚ passBD ≫ₚ knownPass`: Lean to λpure
  declarations with `n` rounds of shrink reduction before the change of semantics to λ□env and
  pass B, and known-function calls after pass B.
* `leanVeirM l n = (leanPureM n).toR ≫ emitR l` (`PassR.comp`): Lean to VeIR;
  `leanVeirM_correct` is `PassR.comp_correct`.
* `lean_veir_middle_correct`: the composite spelled out at the intermediate programs, as
  `lean_veir_correct_checked`: the hypotheses are `FrontHyp`, the success of the front,
  the checks of the shrink pass on the front's output (`shrinkCheck`), of the change of semantics
  and of pass B on the shrunk program (`envCheck`, `inputCheck`), the success of pass B, of the
  emitter and parser on the translated declarations, and the emitter's checks on them.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof LcnfProof.LBEnv
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline IRSem.LBox E2E

namespace Middle

open Known

/-- Known-function calls as a pass on λpure declarations. -/
def knownPass : Pass PureDL PureDL where
  Err := Empty
  compile ds := .ok (knownDs ds)
  check _ := true
  Rel ds w w' := VR (arOf ds) w w'
  correct := by
    intro ds q w _ hq hw
    cases hq
    obtain ⟨n, hn⟩ := hw
    obtain ⟨w', e, hr⟩ := knownDs_evalDecl hn
    exact ⟨w', ⟨n, e⟩, hr⟩

/-- Lean to λpure declarations with the middle-end passes. -/
def leanPureM (n : Nat) : Pass LeanFO PureDL :=
  front.comp ((shrinkPass {} n).comp (bridge.comp (passBD.comp knownPass)))

/-- **Lean to VeIR with the middle-end passes**, as a refinement pass. -/
def leanVeirM (l n : Nat) : PassR LeanFO (VeirL l) :=
  PassR.comp (leanPureM n).toR (emitR l) (emitR_failPres l)

/-- **Correctness of Lean to VeIR with the middle-end passes**, an instance of
`PassR.comp_correct`. -/
theorem leanVeirM_correct (l n : Nat) {p : LeanFO.Prog} {q : VProg} {v : Expr}
    (hc : (leanVeirM l n).check p = true) (hq : (leanVeirM l n).compile p = .ok q)
    (hv : LeanFO.Eval p v) :
    (∃ r, (VeirL l).Eval q r ∧ (leanVeirM l n).Rel p v r) ∨ (VeirL l).Fails q :=
  PassR.comp_correct (leanPureM n).toR (emitR l) (emitR_failPres l) hc hq hv

theorem leanPureM_compile {n : Nat} {p : LeanFO.Prog} {lenv : GlobalDeclarations} {tb : LBTerm}
    {ds : Array (Decl .impure)} (hf : frontCompile p.1 = .ok (lenv, tb))
    (hds : LcnfProof.PassB.passBDecls (shrIter {} n (lenv, tb)).1 (shrIter {} n (lenv, tb)).2 =
      .ok ds) :
    (leanPureM n).compile p = .ok (knownDs ds) :=
  Pass.comp_compile_ok.mpr ⟨(lenv, tb), hf, Pass.comp_compile_ok.mpr ⟨_, rfl,
    Pass.comp_compile_ok.mpr ⟨_, rfl, Pass.comp_compile_ok.mpr ⟨ds, hds, rfl⟩⟩⟩⟩

theorem leanVeirM_compile {l n : Nat} {p : LeanFO.Prog} {lenv : GlobalDeclarations} {tb : LBTerm}
    {ds : Array (Decl .impure)} {q : VProg} (hf : frontCompile p.1 = .ok (lenv, tb))
    (hds : LcnfProof.PassB.passBDecls (shrIter {} n (lenv, tb)).1 (shrIter {} n (lenv, tb)).2 =
      .ok ds)
    (hq : emitCompile (knownDs ds) = .ok q) :
    (leanVeirM l n).compile p = .ok q :=
  compileComp_ok.mpr ⟨knownDs ds, leanPureM_compile hf hds, hq⟩

theorem leanVeirM_check {l n : Nat} {p : LeanFO.Prog} {lenv : GlobalDeclarations} {tb : LBTerm}
    {ds : Array (Decl .impure)} (hf : frontCompile p.1 = .ok (lenv, tb))
    (hs : shrinkCheck (lenv, tb) = true)
    (hk : envCheck (shrIter {} n (lenv, tb)).1 (shrIter {} n (lenv, tb)).2 = true)
    (hin : LcnfProof.PassB.inputCheck (shrIter {} n (lenv, tb)).1 (shrIter {} n (lenv, tb)).2 = true)
    (hds : LcnfProof.PassB.passBDecls (shrIter {} n (lenv, tb)).1 (shrIter {} n (lenv, tb)).2 =
      .ok ds)
    (he : emitCheck l (knownDs ds) = true) :
    (leanVeirM l n).check p = true := by
  have h2 : (leanPureM n).check p = true :=
    Pass.comp_check_of (A := front) hf (frontCheck_of_frontCompile hf)
      (Pass.comp_check_of (A := shrinkPass {} n) (q := shrIter {} n (lenv, tb)) rfl hs
        (Pass.comp_check_of (A := bridge) (q := shrIter {} n (lenv, tb)) rfl hk
          (Pass.comp_check_of (A := passBD) (B := knownPass) hds hin rfl)))
  have h1' : (leanPureM n).toR.compile p = .ok (knownDs ds) := leanPureM_compile hf hds
  have e := checkComp_eq (k₁ := (leanPureM n).toR.check) (k₂ := (emitR l).check) h1'
  show checkComp (leanPureM n).toR.compile (leanPureM n).toR.check (emitR l).check p = true
  rw [e, Bool.and_eq_true]
  exact ⟨h2, he⟩

/-- The composite relation at the intermediate programs. -/
theorem leanVeirM_rel {l n : Nat} {p : LeanFO.Prog} {lenv : GlobalDeclarations} {tb : LBTerm}
    {ds : Array (Decl .impure)} {v : Expr} {r : MemoryState × Array RuntimeValue}
    (hf : frontCompile p.1 = .ok (lenv, tb))
    (hds : LcnfProof.PassB.passBDecls (shrIter {} n (lenv, tb)).1 (shrIter {} n (lenv, tb)).2 =
      .ok ds)
    (h : (leanVeirM l n).Rel p v r) :
    ∃ w w' rv, FOVal rv ∧ rbE rv = foErase p.1.σ v [] ∧
      PassBRel (shrIter {} n (lenv, tb)).1 rv w ∧ VR (arOf ds) w w' ∧
      EmitRel (knownDs ds) w' r := by
  obtain ⟨ds', w', hds', hw, hR⟩ := h
  have e : ds' = knownDs ds := by
    have : (leanPureM n).toR.compile p = .ok (knownDs ds) := leanPureM_compile hf hds
    rw [this] at hds'; cases hds'; rfl
  subst e
  obtain ⟨q₁, u, hq₁, hu, q₂, u₂, hq₂, hs, q₃, rv, hb, ⟨hfo, hr⟩, q₄, w, hq₄, hB, hK⟩ := hw
  have e₁ : q₁ = (lenv, tb) := by
    have : front.compile p = .ok (lenv, tb) := hf
    rw [this] at hq₁; cases hq₁; rfl
  subst e₁
  cases hq₂
  cases hb
  have e₄ : q₄ = ds := by
    have : passBD.compile (shrIter {} n (lenv, tb)) = .ok ds := hds
    rw [this] at hq₄; cases hq₄; rfl
  subst e₄
  have hs' : u₂ = u := hs
  subst hs'
  exact ⟨w, w', rv, hfo, hr.trans hu, hB, hK, hR⟩

/-- **Lean to VeIR with the middle-end passes, checked form.** Under `FrontHypS`, the success of
`#erase`'s pure path, the check of the shrink pass, `envCheck` and `inputCheck` on the program
after `n` rounds of shrinking, the success of pass B on it, of the emitter and of VeIR's parser
on the declarations after the known-call pass, and the emitter's checks on them: either VeIR's
interpretation returns a value that realises (`EmitRel`) a λpure value `w'` of the translated
program, related (`VR`) to the value `w` of pass B's program, which represents the first-order
λ□env value whose read-back is the structural erasure of the Lean value; or the model of the
emitted program fails at every fuel. -/
theorem lean_veir_middle_correct (l n : Nat) {p : FrontProg} (H : FrontHypS p)
    {lenv : GlobalDeclarations} {tb : LBTerm} {ds : Array (Decl .impure)} {q : VProg} {v : Expr}
    (hf : frontCompile p = .ok (lenv, tb)) (hs : shrinkCheck (lenv, tb) = true)
    (hk : envCheck (shrIter {} n (lenv, tb)).1 (shrIter {} n (lenv, tb)).2 = true)
    (hin : LcnfProof.PassB.inputCheck (shrIter {} n (lenv, tb)).1 (shrIter {} n (lenv, tb)).2 = true)
    (hds : LcnfProof.PassB.passBDecls (shrIter {} n (lenv, tb)).1 (shrIter {} n (lenv, tb)).2 =
      .ok ds)
    (hq : emitCompile (knownDs ds) = .ok q) (he : emitCheck l (knownDs ds) = true)
    (hev : SrcEval p.σ (SrcConv p.E p.B p.lps) p.e v) (hfo : FirstOrderValue p.σ v) :
    (∃ r, interpretSym q.M rootSym #[] (q.m₀ l) = .ok r ∧
      ∃ w w' rv, FOVal rv ∧ rbE rv = foErase p.σ v [] ∧
        PassBRel (shrIter {} n (lenv, tb)).1 rv w ∧ VR (arOf ds) w w' ∧
        EmitRel (knownDs ds) w' r) ∨
    (∀ k, ∃ op, q.model l k = .fail op) := by
  rcases leanVeirM_correct l n (p := ⟨p, H⟩)
    (leanVeirM_check (p := ⟨p, H⟩) hf hs hk hin hds he)
    (leanVeirM_compile (p := ⟨p, H⟩) hf hds hq) ⟨hev, hfo⟩ with ⟨r, hr, hR⟩ | hF
  · exact .inl ⟨r, hr, leanVeirM_rel (p := ⟨p, H⟩) hf hds hR⟩
  · exact .inr hF

/-- **Lean to VeIR with the middle-end passes**, with the conditions of the intermediate programs
discharged: `envCheck` on the front's output implies `shrinkCheck` on it and `envCheck` and
`inputCheck` on the shrunk program (both checks carry over along `shrIter`). The remaining
hypotheses are those of `lean_veir_correct_checked` (with the emitter on the
translated declarations). -/
theorem lean_veir_middle_correct' (l n : Nat) {p : FrontProg} (H : FrontHypS p)
    {lenv : GlobalDeclarations} {tb : LBTerm} {ds : Array (Decl .impure)} {q : VProg} {v : Expr}
    (hf : frontCompile p = .ok (lenv, tb)) (hk : envCheck lenv tb = true)
    (hds : LcnfProof.PassB.passBDecls (shrIter {} n (lenv, tb)).1 (shrIter {} n (lenv, tb)).2 =
      .ok ds)
    (hq : emitCompile (knownDs ds) = .ok q) (he : emitCheck l (knownDs ds) = true)
    (hev : SrcEval p.σ (SrcConv p.E p.B p.lps) p.e v) (hfo : FirstOrderValue p.σ v) :
    (∃ r, interpretSym q.M rootSym #[] (q.m₀ l) = .ok r ∧
      ∃ w w' rv, FOVal rv ∧ rbE rv = foErase p.σ v [] ∧
        PassBRel (shrIter {} n (lenv, tb)).1 rv w ∧ VR (arOf ds) w w' ∧
        EmitRel (knownDs ds) w' r) ∨
    (∀ k, ∃ op, q.model l k = .fail op) := by
  have h' := hk
  simp only [envCheck, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨hc, -⟩, hb⟩, -⟩ := h'
  have hs : shrinkCheck (lenv, tb) = true := by
    simp only [shrinkCheck, Bool.and_eq_true]; exact ⟨hc, hb⟩
  exact lean_veir_middle_correct l n H hf hs (shrIter_envCheck {} n hk)
    (shrIter_inputCheck {} n hc (NaturalModel.LBEvalFuel.bodiesClosed_of_B hb)) hds hq he hev hfo

end Middle
