import E2E.EmitterNat

/-!
# Lean with unbounded `Nat` to VeIR with Lean's runtime

The composite `leanVeirN rt l`: the eraser under `nat := .machine`, pass B with machine numbers
(`passBN`), and the wrapper translation with the emitter and VeIR's parser
(`emitNR rt l`), composed by `Pass.comp` and `PassR.comp`; correct by `PassR.comp_correct`
(`leanVeirN_correct`). `lean_veir_nat_correct` states the composite at the intermediate programs:
for a Lean program of the fragment with value `v`, VeIR's interpretation of the emitted module
with Lean's runtime `rt` returns a word that realises the number `v` (a box below `2^63`, a
runtime number object of `rt.N` above), or the emitter's model fails at every fuel. The hypotheses
on the source are `NatHyp`; the only hypothesis on the runtime is the field `spec` of `LeanRt`
(`RuntimeSpec`); the others are Boolean checks.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat AsmNat.Machine
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E.NatW

namespace E2E.NatE2E

/-- The front and pass B. -/
def frontPassB : Pass LeanNat PureNL := frontN.comp passBN

/-- **The composite**: Lean (`.machine` fragment) to VeIR with Lean's runtime `rt`, heap limit
`l`. -/
def leanVeirN (rt : LeanRt) (l : Nat) : PassR LeanNat (VeirNL rt l) :=
  PassR.comp frontPassB.toR (emitNR rt l) (emitNR_failPres rt l)

/-- **Correctness of the composite**, by `PassR.comp_correct`. -/
theorem leanVeirN_correct (rt : LeanRt) (l : Nat) {p : LeanNat.Prog} {q : VProgN} {v : Nat}
    (hc : (leanVeirN rt l).check p = true) (hq : (leanVeirN rt l).compile p = .ok q)
    (hv : LeanNat.Eval p v) :
    (∃ r, (VeirNL rt l).Eval q r ∧ (leanVeirN rt l).Rel p v r) ∨ (VeirNL rt l).Fails q :=
  PassR.comp_correct frontPassB.toR (emitNR rt l) (emitNR_failPres rt l) hc hq hv

/-- The relation of the composite at a number: the result word realises the number. -/
theorem leanVeirN_rel {rt : LeanRt} {l : Nat} {p : LeanNat.Prog} {ds : Array (Decl .impure)}
    {v : Nat} {r : MemoryState × Array RuntimeValue}
    (hds : frontPassB.compile p = .ok ds) (h : (leanVeirN rt l).Rel p v r) :
    ∃ d rty, SigT (IProg.ofDeclsP (wrapDs ds)) LcnfProof.PassB.mainName d List.nil rty ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP (wrapDs ds) (EmitRelN.widthsN ds) rt.N) r.1 rty (.num v) rv := by
  obtain ⟨ds', w, hds', ⟨q', u, hq', hu, ⟨-, hnum⟩⟩, hE⟩ := h
  have hds'' : frontPassB.compile p = .ok ds' := hds'
  rw [hds] at hds''
  cases hds''
  have hu' : u = enc v := hu
  have hw := hnum v hu'
  subst hw
  obtain ⟨d, rty, hs, rv, h1, h2⟩ := hE
  exact ⟨d, rty, hs, rv, h1, by simpa using h2⟩

/-- **Lean with unbounded `Nat` to VeIR, at the intermediate programs.** For a Lean program `p`
of the fragment under `NatHyp` whose source value is `v`, compiled by the `.machine`
front to `(lenv, tb)`, by pass B to `ds` (with `natChecks`), and by the wrapper
translation, the emitter and VeIR's parser to `q` (with the emitter's checks): VeIR's
interpretation of the module with the runtime `rt` at the entry returns a value whose word
realises the number `v` at the representation `rt.N` of runtime numbers, or the run-time model
fails at every fuel. -/
theorem lean_veir_nat_correct (rt : LeanRt) (l : Nat) {p : NatProg} (H : NatHyp p)
    {lenv : GlobalDeclarations} {tb : LBTerm} {out : LcnfProof.PassB.PassBOut} {q : VProgN} {v : Nat}
    (hf : frontNCompile p = .ok (lenv, tb))
    (hk : LcnfProof.PassB.N.natChecks lenv tb = true)
    (hout : LcnfProof.PassB.N.passBOut lenv tb = .ok out)
    (hq : emitCompileN out.decls = .ok q) (he : emitCheckN l out.decls = true)
    (hev : SrcNatM List.nil p.k.toExpr v) :
    (∃ r, interpretSym (q.M rt) rootSym #[] (q.m₀ rt l) = .ok r ∧
      ∃ d rty, SigT (IProg.ofDeclsP (wrapDs out.decls)) LcnfProof.PassB.mainName d List.nil rty ∧
        ∃ rv, r.2 = #[rv] ∧
          Rv (rtOfP (wrapDs out.decls) (EmitRelN.widthsN out.decls) rt.N) r.1 rty (.num v) rv) ∨
    (∀ k, ∃ op, q.model rt l k = .fail op) := by
  have hfc : frontN.check ⟨p, H⟩ = true := by
    obtain ⟨-, hc, -⟩ := frontNCompile_ok hf
    show frontNCheck p = true
    simp [frontNCheck, hc]
  have hds : passBN.compile (lenv, tb) = .ok out.decls := by
    show (LcnfProof.PassB.N.passBOut lenv tb).map (·.decls) = _
    rw [hout]; rfl
  have hfp : frontPassB.compile ⟨p, H⟩ = .ok out.decls :=
    Pass.comp_compile_ok.mpr ⟨(lenv, tb), hf, hds⟩
  have hfpc : frontPassB.check ⟨p, H⟩ = true := Pass.comp_check_of hf hfc hk
  have hc : (leanVeirN rt l).check ⟨p, H⟩ = true := by
    show checkComp frontPassB.compile frontPassB.check (emitCheckN l) ⟨p, H⟩ = true
    unfold checkComp
    split
    · rename_i e he'
      rw [hfp] at he'
      cases he'
    · rename_i ds' hds'
      rw [hfp] at hds'
      cases hds'
      rw [hfpc, he]; rfl
  have hc' : (leanVeirN rt l).compile ⟨p, H⟩ = .ok q :=
    compileComp_ok.mpr ⟨out.decls, hfp, hq⟩
  rcases leanVeirN_correct rt l hc hc' hev with ⟨r, hr, hR⟩ | hfail
  · exact .inl ⟨r, hr, leanVeirN_rel hfp hR⟩
  · exact .inr hfail

end E2E.NatE2E
