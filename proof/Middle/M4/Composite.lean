import Middle.M4.Passes
import Middle.Peregrine.Params
import Middle.Peregrine.Mid
import Middle.Shrink.Fun
import Middle.LBoxNat.ParamsKS

/-!
# Lean with binary `Nat` to VeIR: the λ□ passes and the conclusion

Two definitions for the route from Lean to VeIR over pass B with `Nat` builtins.

* `m4Prog n p`: the λ□ program given to pass B. It applies the λ□ passes `pgProg n`, the removal of
  constructor parameters (`dpProgK natKeep`, which keeps those of `Bool` and `Decidable`) and the
  shrinking `shrIter {} n`.
* `VeirNum rt l ds q v`: the conclusion about the emitted VeIR program `q`: its result realises
  the number `v`, or the model of the Lean runtime fails.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat AsmNat.Machine
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E.NatW E2E.NatE2E

namespace Middle.M4

open LcnfProof.Impure

/-! ## Pass B, the λpure passes and the emitter -/

/-- Pass B with `Nat` builtins and the λpure passes. -/
def passBM4 : Pass LBoxS PureNL := passBN.comp pureM4

/-- Pass B, the λpure passes and the emitter. -/
def tailM4 (rt : LeanRt) (l : Nat) : PassR LBoxS (VeirNL rt l) :=
  PassR.comp passBM4.toR (emitNR rt l) (emitNR_failPres rt l)

/-- The conclusion: VeIR's result realises the number `v`, or the model of the Lean
runtime fails. -/
def VeirNum (rt : LeanRt) (l : Nat) (ds : Array (Decl .impure)) (q : VProgN) (v : Nat) : Prop :=
  (∃ r, interpretSym (q.M rt) E2E.rootSym #[] (q.m₀ rt l) = .ok r ∧
    ∃ d rty, SigT (IProg.ofDeclsP (wrapDs ds)) LcnfProof.PassB.mainName d List.nil rty ∧
      ∃ rv, r.2 = #[rv] ∧
        Rv (rtOfP (wrapDs ds) (EmitRelN.widthsN ds) rt.N) r.1 rty (.num v) rv) ∨
  (∀ k, ∃ op, q.model rt l k = .fail op)

/-- **Pass B, the λpure passes and the emitter on a program whose strict binary evaluation
returns the encoding of `v`.** -/
theorem tail_m4 (rt : LeanRt) (l : Nat) {lenv : GlobalDeclarations} {tb : LBTerm}
    {out : LcnfProof.PassB.PassBOut} {q : VProgN} {v : Nat}
    (hk : LcnfProof.PassB.N.natChecks lenv tb = true)
    (hout : LcnfProof.PassB.N.passBOut lenv tb = .ok out)
    (hq : emitCompileN (m4Ds out.decls) = .ok q) (he : emitCheckN l (m4Ds out.decls) = true)
    (hv : LcnfProof.PassB.N.LBEvalS LcnfProof.PassB.N.RNatS defaultFlags lenv tb (enc v)) :
    VeirNum rt l (m4Ds out.decls) q v := by
  have hds : passBN.compile (lenv, tb) = .ok out.decls := by
    show (LcnfProof.PassB.N.passBOut lenv tb).map (·.decls) = _
    rw [hout]; rfl
  have hc1 : passBM4.compile (lenv, tb) = .ok (m4Ds out.decls) :=
    Pass.comp_compile_ok.mpr ⟨out.decls, hds, pureM4_compile _⟩
  have hk1 : passBM4.check (lenv, tb) = true := Pass.comp_check_of hds hk (pureM4_check _)
  have hc : (tailM4 rt l).check (lenv, tb) = true := by
    show checkComp passBM4.compile passBM4.check (emitCheckN l) (lenv, tb) = true
    unfold checkComp
    split
    · rename_i e he'
      rw [hc1] at he'
      cases he'
    · rename_i ds' hds'
      rw [hc1] at hds'
      cases hds'
      rw [hk1, he]; rfl
  have hc' : (tailM4 rt l).compile (lenv, tb) = .ok q := compileComp_ok.mpr ⟨_, hc1, hq⟩
  rcases (tailM4 rt l).correct hc hc' hv with ⟨r, hr, hR⟩ | hF
  · left
    obtain ⟨ds', w, hds', hw, hE⟩ := hR
    have e : ds' = m4Ds out.decls := by
      have h2 : passBM4.compile (lenv, tb) = .ok ds' := hds'
      rw [hc1] at h2; cases h2; rfl
    subst e
    obtain ⟨q₁, u, hq₁, ⟨-, hnum⟩, hU⟩ := hw
    have e₁ : q₁ = out.decls := by rw [hds] at hq₁; cases hq₁; rfl
    subst e₁
    have hu := hnum v rfl
    subst hu
    have hw' := (pureM4_rel hU).num
    subst hw'
    obtain ⟨d, rty, hs, rv, h1, h2⟩ := hE
    exact ⟨r, hr, d, rty, hs, rv, h1, by simpa using h2⟩
  · exact .inr hF

/-! ## The composite without the λ□ passes -/

/-- The front, pass B with `Nat` builtins and the λpure passes. -/
def leanPureM4B : Pass LeanNat PureNL := frontN.comp passBM4

/-- **Lean (binary `Nat`) to VeIR with pass B and the λpure passes.** -/
def leanVeirM4B (rt : LeanRt) (l : Nat) : PassR LeanNat (VeirNL rt l) :=
  PassR.comp leanPureM4B.toR (emitNR rt l) (emitNR_failPres rt l)

theorem leanVeirM4B_correct (rt : LeanRt) (l : Nat) {p : LeanNat.Prog} {q : VProgN} {v : Nat}
    (hc : (leanVeirM4B rt l).check p = true) (hq : (leanVeirM4B rt l).compile p = .ok q)
    (hv : LeanNat.Eval p v) :
    (∃ r, (VeirNL rt l).Eval q r ∧ (leanVeirM4B rt l).Rel p v r) ∨ (VeirNL rt l).Fails q :=
  PassR.comp_correct leanPureM4B.toR (emitNR rt l) (emitNR_failPres rt l) hc hq hv

/-- The front's evaluation: the λ□ program of a `NatHyp` program evaluates to the encoding of the
source value in the strict semantics. -/
theorem front_eval {p : NatProg} (H : NatHyp p) {lenv : GlobalDeclarations} {tb : LBTerm}
    {v : Nat} (hf : frontNCompile p = .ok (lenv, tb)) (hev : SrcNatM List.nil p.k.toExpr v) :
    LcnfProof.PassB.N.LBEvalS LcnfProof.PassB.N.RNatS defaultFlags lenv tb (enc v) := by
  have hfc : frontN.check ⟨p, H⟩ = true := by
    obtain ⟨-, hc, -⟩ := frontNCompile_ok hf
    show frontNCheck p = true
    simp [frontNCheck, hc]
  obtain ⟨w, hw, hr⟩ := frontN.correct (p := ⟨p, H⟩) (q := (lenv, tb)) hfc hf hev
  have e : w = enc v := hr
  subst e
  exact hw

/-- **Lean with binary `Nat` to VeIR, pass B and the λpure passes of the middle end, at the
intermediate programs.** For a Lean program `p` of the fragment under `NatHyp` whose
source value is `v`, compiled by the `.machine` front to `(lenv, tb)`, by pass B with `Nat`
builtins to `out` (with `natChecks`), by the λpure passes to `m4Ds out.decls` and by
the wrapper translation, the emitter and VeIR's parser to `q` (with the emitter's
checks): VeIR's interpretation of the module with the runtime `rt` returns a word that realises
`v`, or the run-time model fails at every fuel. -/
theorem lean_veir_m4b_correct (rt : LeanRt) (l : Nat) {p : NatProg} (H : NatHyp p)
    {lenv : GlobalDeclarations} {tb : LBTerm} {out : LcnfProof.PassB.PassBOut} {q : VProgN}
    {v : Nat}
    (hf : frontNCompile p = .ok (lenv, tb))
    (hk : LcnfProof.PassB.N.natChecks lenv tb = true)
    (hout : LcnfProof.PassB.N.passBOut lenv tb = .ok out)
    (hq : emitCompileN (m4Ds out.decls) = .ok q) (he : emitCheckN l (m4Ds out.decls) = true)
    (hev : SrcNatM List.nil p.k.toExpr v) :
    VeirNum rt l (m4Ds out.decls) q v :=
  tail_m4 rt l hk hout hq he (front_eval H hf hev)

/-! ## The composite with the λ□ passes -/

/-- The λ□ program given to pass B: the λ□ passes `pgProg n`, the removal of constructor parameters
outside the keep set `natKeep` (`Bool`, `Decidable`: the result types of the realised `Nat`
operations keep their parameters, so that the program agrees with the layout of the `Decidable`
builtins' results) and the shrinking `shrIter {} n`; `none` if the removal of parameters fails. -/
def m4Prog (n : Nat) (p : GlobalDeclarations × LBTerm) : Option (GlobalDeclarations × LBTerm) :=
  (LBoxNat.dpProgK LBoxNat.natKeep (PG.pgProg n p)).map (shrIter {} n)

/-- **The open step of the λ□ passes on binary programs.** The λ□ passes preserve the strict
binary evaluation of the program `p` (`LBEvalS RNatS`, with the realised `Nat`
axioms): every value of `p` is a value of their output `q`. -/
structure LBoxHyp (p q : GlobalDeclarations × LBTerm) : Prop where
  lbox : ∀ w, LcnfProof.PassB.N.LBEvalS LcnfProof.PassB.N.RNatS defaultFlags p.1 p.2 w →
    LcnfProof.PassB.N.LBEvalS LcnfProof.PassB.N.RNatS defaultFlags q.1 q.2 w

/-- **Lean with binary `Nat` to VeIR through the merged middle end, at the intermediate
programs.** For a Lean program `p` of the fragment under `NatHyp` whose source value is
`v`, compiled by the `.machine` front to `(lenv, tb)`, by the λ□ passes (the ports, the
removal of constructor parameters, shrinking) to `pq'`, under the open step `LBoxHyp` of the λ□
passes on this program, by pass B with `Nat` builtins to `out` (with `natChecks`), by the λpure
passes of the middle end to `m4Ds out.decls`, and by the wrapper translation, the emitter
and VeIR's parser to `q` (with the emitter's checks): VeIR's interpretation of the module with
the runtime `rt` returns a word that realises `v`, or the run-time model fails at every fuel. -/
theorem lean_veir_m4_correct (rt : LeanRt) (l n : Nat) {p : NatProg} (H : NatHyp p)
    {lenv : GlobalDeclarations} {tb : LBTerm} {pq' : GlobalDeclarations × LBTerm}
    {out : LcnfProof.PassB.PassBOut} {q : VProgN} {v : Nat}
    (hf : frontNCompile p = .ok (lenv, tb))
    (hm : m4Prog n (lenv, tb) = some pq') (HL : LBoxHyp (lenv, tb) pq')
    (hk : LcnfProof.PassB.N.natChecks pq'.1 pq'.2 = true)
    (hout : LcnfProof.PassB.N.passBOut pq'.1 pq'.2 = .ok out)
    (hq : emitCompileN (m4Ds out.decls) = .ok q) (he : emitCheckN l (m4Ds out.decls) = true)
    (hev : SrcNatM List.nil p.k.toExpr v) :
    VeirNum rt l (m4Ds out.decls) q v := by
  have _ := hm
  exact tail_m4 rt l hk hout hq he (HL.lbox _ (front_eval H hf hev))

end Middle.M4
