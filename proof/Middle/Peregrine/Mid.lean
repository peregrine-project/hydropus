import Middle.Peregrine.Pass
import Middle.Peregrine.Recursor
import Middle.E2E.Composite

/-!
# The λ□ middle end: shrinking and the ported Peregrine passes

`pgProg n p` applies to the λ□ program `p`, in order: recursor inlining (`recProg`), `n` rounds of
shrinking (`shrIter`), applied lets (`alProg`), case/function permutation (`cfProg`), `n` rounds of
shrinking, common subexpressions at application arguments (`cseProg`), dead-argument elimination
for constants (`deargProg`), identity cases (`cidProg`) and constant lifting (`liftProg`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof LcnfProof.LBEnv EraseProof.Boundary
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline IRSem.LBox E2E

namespace Middle.PG

open Known

/-- The inputs of the stages and the output. -/
def pgStages (n : Nat) (p : GlobalDeclarations × LBTerm) : List (GlobalDeclarations × LBTerm) :=
  let p1 := recProg p
  let p2 := shrIter {} n p1
  let p3 := alProg p2
  let p3' := cfProg p3
  let p4 := shrIter {} n p3'
  let p4' := cseProg p4
  let p5 := deargProg p4'
  let p6 := cidProg p5
  p :: p1 :: p2 :: p3 :: p3' :: p4 :: p4' :: p5 :: p6 :: liftProg p6 :: List.nil

/-- **The λ□ middle end**: the composite of the passes. -/
def pgProg (n : Nat) (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  liftProg (cidProg (deargProg (cseProg (shrIter {} n (cfProg (alProg (shrIter {} n (recProg p))))))))

/-- The check: every stage (input and output) is closed, with closed stored bodies. -/
def pgCheck (n : Nat) (p : GlobalDeclarations × LBTerm) : Bool :=
  (pgStages n p).all shrinkCheck

theorem shrinkCheck_spec {p : GlobalDeclarations × LBTerm} (h : shrinkCheck p = true) :
    BodiesClosed p.1 ∧ closedn 0 p.2 = true := by
  simp only [shrinkCheck, Bool.and_eq_true] at h
  exact ⟨NaturalModel.LBEvalFuel.bodiesClosed_of_B h.2, h.1⟩

/-- **The λ□ middle end preserves first-order results.** -/
theorem pgProg_correct (n : Nat) {p : GlobalDeclarations × LBTerm} {v : LBTerm}
    (hk : pgCheck n p = true) (hv : Ref p.1 p.2 v) (hs : FoSat p.1 v) :
    Ref (pgProg n p).1 (pgProg n p).2 v ∧ FoSat (pgProg n p).1 v := by
  have hm := List.all_eq_true.mp hk
  have h0 := hm p (by simp [pgStages])
  have h1 := hm (recProg p) (by simp [pgStages])
  have h2 := hm (shrIter {} n (recProg p)) (by simp [pgStages])
  have h3 := hm (alProg (shrIter {} n (recProg p))) (by simp [pgStages])
  have h3' := hm (cfProg (alProg (shrIter {} n (recProg p)))) (by simp [pgStages])
  have h4 := hm (shrIter {} n (cfProg (alProg (shrIter {} n (recProg p))))) (by simp [pgStages])
  have h4' := hm (cseProg (shrIter {} n (cfProg (alProg (shrIter {} n (recProg p))))))
    (by simp [pgStages])
  have h5 := hm (deargProg (cseProg (shrIter {} n (cfProg (alProg (shrIter {} n (recProg p)))))))
    (by simp [pgStages])
  have h6 := hm (cidProg (deargProg (cseProg (shrIter {} n
    (cfProg (alProg (shrIter {} n (recProg p))))))))
    (by simp [pgStages])
  have h7 := hm (liftProg (cidProg (deargProg (cseProg (shrIter {} n
    (cfProg (alProg (shrIter {} n (recProg p)))))))))
    (by simp [pgStages])
  obtain ⟨b0, c0⟩ := shrinkCheck_spec h0
  have s1 := recProg_correct b0 c0 hv hs
  obtain ⟨b1, c1⟩ := shrinkCheck_spec h1
  have s2 := shrIter_correct {} n b1 c1 s1.1 s1.2
  have pc : ∀ (T : PSTrans) {q : GlobalDeclarations × LBTerm}, shrinkCheck q = true →
      shrinkCheck (T.f q) = true → psCheck T q = true := by
    intro T q a b; simp only [psCheck, a, b, Bool.and_self]
  have s3 := psT_correct alT' (pc alT' h2 h3) s2.1 s2.2
  have s3' := psT_correct cfT' (pc cfT' h3 h3') s3.1 s3.2
  obtain ⟨b3, c3⟩ := shrinkCheck_spec h3'
  have s4 := shrIter_correct {} n b3 c3 s3'.1 s3'.2
  have s4' := psT_correct cseT' (pc cseT' h4 h4') s4.1 s4.2
  have s5 := psT_correct deargT' (pc deargT' h4' h5) s4'.1 s4'.2
  have s6 := psT_correct cidT' (pc cidT' h5 h6) s5.1 s5.2
  exact psT_correct liftT' (pc liftT' h6 h7) s6.1 s6.2

/-- **The λ□ middle end as a pass.** -/
def pgMidPass (n : Nat) : Pass LBoxFO LBoxFO where
  Err := Empty
  compile p := .ok (pgProg n p)
  check := pgCheck n
  Rel _ v w := w = v
  correct := by
    rintro p q v hk hq ⟨hv, hs⟩
    cases hq
    exact ⟨v, pgProg_correct n hk hv hs, rfl⟩

/-- Lean to λpure declarations with the λ□ middle end and known calls. -/
def leanPurePG (n : Nat) : Pass LeanFO PureDL :=
  front.comp ((pgMidPass n).comp (bridge.comp (passBD.comp knownPass)))

/-- **Lean to VeIR with the λ□ middle end**, as a refinement pass. -/
def leanVeirPG (l n : Nat) : PassR LeanFO (VeirL l) :=
  PassR.comp (leanPurePG n).toR (emitR l) (emitR_failPres l)

/-- **Correctness of Lean to VeIR with the λ□ middle end**, an instance of `PassR.comp_correct`. -/
theorem leanVeirPG_correct (l n : Nat) {p : LeanFO.Prog} {q : VProg} {v : Expr}
    (hc : (leanVeirPG l n).check p = true) (hq : (leanVeirPG l n).compile p = .ok q)
    (hv : LeanFO.Eval p v) :
    (∃ r, (VeirL l).Eval q r ∧ (leanVeirPG l n).Rel p v r) ∨ (VeirL l).Fails q :=
  PassR.comp_correct (leanPurePG n).toR (emitR l) (emitR_failPres l) hc hq hv

theorem leanPurePG_compile {n : Nat} {p : LeanFO.Prog} {lenv : GlobalDeclarations} {tb : LBTerm}
    {ds : Array (Decl .impure)} (hf : frontCompile p.1 = .ok (lenv, tb))
    (hds : LcnfProof.PassB.passBDecls (pgProg n (lenv, tb)).1 (pgProg n (lenv, tb)).2 = .ok ds) :
    (leanPurePG n).compile p = .ok (knownDs ds) :=
  Pass.comp_compile_ok.mpr ⟨(lenv, tb), hf, Pass.comp_compile_ok.mpr ⟨_, rfl,
    Pass.comp_compile_ok.mpr ⟨_, rfl, Pass.comp_compile_ok.mpr ⟨ds, hds, rfl⟩⟩⟩⟩

theorem leanVeirPG_compile {l n : Nat} {p : LeanFO.Prog} {lenv : GlobalDeclarations} {tb : LBTerm}
    {ds : Array (Decl .impure)} {q : VProg} (hf : frontCompile p.1 = .ok (lenv, tb))
    (hds : LcnfProof.PassB.passBDecls (pgProg n (lenv, tb)).1 (pgProg n (lenv, tb)).2 = .ok ds)
    (hq : emitCompile (knownDs ds) = .ok q) :
    (leanVeirPG l n).compile p = .ok q :=
  compileComp_ok.mpr ⟨knownDs ds, leanPurePG_compile hf hds, hq⟩

theorem leanVeirPG_check {l n : Nat} {p : LeanFO.Prog} {lenv : GlobalDeclarations} {tb : LBTerm}
    {ds : Array (Decl .impure)} (hf : frontCompile p.1 = .ok (lenv, tb))
    (hs : pgCheck n (lenv, tb) = true)
    (hk : envCheck (pgProg n (lenv, tb)).1 (pgProg n (lenv, tb)).2 = true)
    (hin : LcnfProof.PassB.inputCheck (pgProg n (lenv, tb)).1 (pgProg n (lenv, tb)).2 = true)
    (hds : LcnfProof.PassB.passBDecls (pgProg n (lenv, tb)).1 (pgProg n (lenv, tb)).2 = .ok ds)
    (he : emitCheck l (knownDs ds) = true) :
    (leanVeirPG l n).check p = true := by
  have h2 : (leanPurePG n).check p = true :=
    Pass.comp_check_of (A := front) hf (frontCheck_of_frontCompile hf)
      (Pass.comp_check_of (A := pgMidPass n) (q := pgProg n (lenv, tb)) rfl hs
        (Pass.comp_check_of (A := bridge) (q := pgProg n (lenv, tb)) rfl hk
          (Pass.comp_check_of (A := passBD) (B := knownPass) hds hin rfl)))
  have h1' : (leanPurePG n).toR.compile p = .ok (knownDs ds) := leanPurePG_compile hf hds
  have e := checkComp_eq (k₁ := (leanPurePG n).toR.check) (k₂ := (emitR l).check) h1'
  show checkComp (leanPurePG n).toR.compile (leanPurePG n).toR.check (emitR l).check p = true
  rw [e, Bool.and_eq_true]
  exact ⟨h2, he⟩

/-- The composite relation at the intermediate programs. -/
theorem leanVeirPG_rel {l n : Nat} {p : LeanFO.Prog} {lenv : GlobalDeclarations} {tb : LBTerm}
    {ds : Array (Decl .impure)} {v : Expr} {r : MemoryState × Array RuntimeValue}
    (hf : frontCompile p.1 = .ok (lenv, tb))
    (hds : LcnfProof.PassB.passBDecls (pgProg n (lenv, tb)).1 (pgProg n (lenv, tb)).2 = .ok ds)
    (h : (leanVeirPG l n).Rel p v r) :
    ∃ w w' rv, FOVal rv ∧ rbE rv = foErase p.1.σ v [] ∧
      PassBRel (pgProg n (lenv, tb)).1 rv w ∧ VR (arOf ds) w w' ∧
      EmitRel (knownDs ds) w' r := by
  obtain ⟨ds', w', hds', hw, hR⟩ := h
  have e : ds' = knownDs ds := by
    have : (leanPurePG n).toR.compile p = .ok (knownDs ds) := leanPurePG_compile hf hds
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
    have : passBD.compile (pgProg n (lenv, tb)) = .ok ds := hds
    rw [this] at hq₄; cases hq₄; rfl
  subst e₄
  have hs' : u₂ = u := hs
  subst hs'
  exact ⟨w, w', rv, hfo, hr.trans hu, hB, hK, hR⟩

/-- **Lean to VeIR with the passes and the ported Peregrine passes, checked form.** Under
`FrontHypS`, the success of `#erase`'s pure path, the check of the λ□ middle end on the front's
output (`pgCheck`: closed inputs of the stages), `envCheck` and `inputCheck` on its output, the
success of pass B on that output, of the emitter and of VeIR's parser on the declarations after
the known-call pass, and the emitter's checks on them: either VeIR's interpretation returns a
value that realises (`EmitRel`) a λpure value `w'` of the translated program, related (`VR`) to
the value `w` of pass B's program, which represents the first-order λ□env value whose read-back is
the structural erasure of the Lean value; or the model of the emitted program fails at every
fuel. -/
theorem lean_veir_pg_correct (l n : Nat) {p : FrontProg} (H : FrontHypS p)
    {lenv : GlobalDeclarations} {tb : LBTerm} {ds : Array (Decl .impure)} {q : VProg} {v : Expr}
    (hf : frontCompile p = .ok (lenv, tb)) (hs : pgCheck n (lenv, tb) = true)
    (hk : envCheck (pgProg n (lenv, tb)).1 (pgProg n (lenv, tb)).2 = true)
    (hin : LcnfProof.PassB.inputCheck (pgProg n (lenv, tb)).1 (pgProg n (lenv, tb)).2 = true)
    (hds : LcnfProof.PassB.passBDecls (pgProg n (lenv, tb)).1 (pgProg n (lenv, tb)).2 = .ok ds)
    (hq : emitCompile (knownDs ds) = .ok q) (he : emitCheck l (knownDs ds) = true)
    (hev : SrcEval p.σ (SrcConv p.E p.B p.lps) p.e v) (hfo : FirstOrderValue p.σ v) :
    (∃ r, interpretSym q.M rootSym #[] (q.m₀ l) = .ok r ∧
      ∃ w w' rv, FOVal rv ∧ rbE rv = foErase p.σ v [] ∧
        PassBRel (pgProg n (lenv, tb)).1 rv w ∧ VR (arOf ds) w w' ∧
        EmitRel (knownDs ds) w' r) ∨
    (∀ k, ∃ op, q.model l k = .fail op) := by
  rcases leanVeirPG_correct l n (p := ⟨p, H⟩)
    (leanVeirPG_check (p := ⟨p, H⟩) hf hs hk hin hds he)
    (leanVeirPG_compile (p := ⟨p, H⟩) hf hds hq) ⟨hev, hfo⟩ with ⟨r, hr, hR⟩ | hF
  · exact .inl ⟨r, hr, leanVeirPG_rel (p := ⟨p, H⟩) hf hds hR⟩
  · exact .inr hF

end Middle.PG
