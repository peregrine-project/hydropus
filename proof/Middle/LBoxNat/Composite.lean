import Middle.LBoxNat.ParamsKS
import Middle.LBoxNat.PgRoute
import Middle.M4.CompositeV
import PureVeirTest.RtWitness
import PureVeirTest.MainBNonVacuity
import Asm.Nat.MachineInst

/-!
# The λ□ passes composed, over the strict semantics

`LBEvalS R` is the strict λ□ evaluation in which the realizer `R` computes the axioms.
`m4ProgK K n` composes the λ□ passes: the nine stages of `pgProg n`, the removal of the parameters
of the inductives outside the keep set `K` (`dpProgK K`), and `n` rounds of shrinking.

`m4ProgK_evalV`: if the input evaluates strictly to an argument value (`RArg`), the output
evaluates to the same value. It assumes that `K` keeps the result and argument blocks of `R`
(`KeepsRes R K`) and the blocks of the value, and the decidable check `m5CheckR R K n`: closed
terms and bodies at the stages, no λ with the binder `limbs` at their inputs, and the realizer's
own check. `m5Check` is the check for `RNatS` and `natKeep`.

Counterpart: none.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat AsmNat.Machine
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E.NatW E2E.NatE2E
open LcnfProof.PassB.N (LBEvalS RNatS evalS evalS_sound decS decS_enc)
open LcnfProof.Sim (Realizer)

namespace Middle.LBoxNat

open LcnfProof.Impure

/-- The checks of the composite: those of the shrinking stages of `pgProg n` (`pgCheckS`), closed
terms and closed bodies after `pgProg n` and after `dpProgK natKeep`, and no binder `limbs` in
the first `n` rounds of the final shrinking. -/
def m5Check (n : Nat) (p : GlobalDeclarations × LBTerm) : Bool :=
  pgCheckS n p && shrinkCheck (PG.pgProg n p) &&
    match dpProgK natKeep (PG.pgProg n p) with
    | some q => shrinkCheck q && noLimbsStages {} n q
    | none => false

/-! ## The λ□ passes for a realizer with a check -/

/-- The λ□ passes of the route with the keep set `K`: `pgProg n`, `dpProgK K`, `n` rounds
of shrinking (`M4.m4Prog n = m4ProgK natKeep n`). -/
def m4ProgK (K : Keep) (n : Nat) (p : GlobalDeclarations × LBTerm) :
    Option (GlobalDeclarations × LBTerm) :=
  (dpProgK K (PG.pgProg n p)).map (shrIter {} n)

theorem m4Prog_eq (n : Nat) (p : GlobalDeclarations × LBTerm) :
    M4.m4Prog n p = m4ProgK natKeep n p := rfl

/-- `m5Check` for a realizer with a check and the keep set `K`. -/
def m5CheckR (R : Realizer) [RealizerCheck R] (K : Keep) (n : Nat)
    (p : GlobalDeclarations × LBTerm) : Bool :=
  pgCheckR R n p && shrinkCheck (PG.pgProg n p) &&
    match dpProgK K (PG.pgProg n p) with
    | some q => shrinkCheck q && noLimbsStages {} n q
    | none => false

theorem m5Check_eq (n : Nat) (p : GlobalDeclarations × LBTerm) :
    m5Check n p = m5CheckR RNatS natKeep n p := rfl

/-- `natKeep` keeps the result blocks of `RNatS`. -/
theorem keepsRes_natKeep : KeepsRes RNatS natKeep := fun i h => by
  change (natRInd i || false) = true at h
  rw [Bool.or_false] at h
  exact h

/-- **The removal of parameters on an argument value**, for a well-formed realizer whose result
and argument blocks `K` keeps, and a value whose blocks `K` keeps. -/
theorem dpProgK_encV {R : Realizer} [RealizerWF R] {K : Keep} (hK : KeepsRes R K)
    {I : InductiveId → Bool} (hKI : ∀ i, I i = true → K i.mutualBlockName = true)
    {p q : GlobalDeclarations × LBTerm} {w : LBTerm} (hw : RArg I w)
    (hc : shrinkCheck p = true) (hq : dpProgK K p = some q)
    (h : LBEvalS R defaultFlags p.1 p.2 w) :
    LBEvalS R defaultFlags q.1 q.2 w := by
  simp only [shrinkCheck, Bool.and_eq_true] at hc
  obtain ⟨w', ew, sw, -⟩ := dpK_evalR hK (NaturalModel.LBEvalFuel.bodiesClosed_of_B hc.2)
    (dpProgK_env hq) (dpProgK_axSame hq) h hc.1 (dpProgK_rel hq)
  rw [hw.dpk_eq hKI sw] at ew
  exact ew

/-- **The removal of parameters on the encoding of a number**, for a well-formed realizer whose
result blocks `K` keeps. -/
theorem dpProgK_encR {R : Realizer} [RealizerWF R] {K : Keep} (hK : KeepsRes R K)
    {p q : GlobalDeclarations × LBTerm} {v : Nat}
    (hc : shrinkCheck p = true) (hq : dpProgK K p = some q)
    (h : LBEvalS R defaultFlags p.1 p.2 (enc v)) :
    LBEvalS R defaultFlags q.1 q.2 (enc v) :=
  dpProgK_encV hK (I := fun _ => false) (fun _ h => by cases h) (rarg_enc v) hc hq h

/-- **The λ□ passes of the route on an argument value, for a realizer with a check**: under
`m5CheckR R K`, with `K` keeping the result and argument blocks of `R` and the blocks `I` of the
value, if the input of `m4ProgK K n` evaluates strictly to an argument value `w`, so does its
output. -/
theorem m4ProgK_evalV {R : Realizer} [RealizerCheck R] {K : Keep} (hK : KeepsRes R K)
    {I : InductiveId → Bool} (hKI : ∀ i, I i = true → K i.mutualBlockName = true) {n : Nat}
    {p pq' : GlobalDeclarations × LBTerm} {w : LBTerm} (hw : RArg I w)
    (hm : m4ProgK K n p = some pq') (hc : m5CheckR R K n p = true)
    (h : LBEvalS R defaultFlags p.1 p.2 w) : LBEvalS R defaultFlags pq'.1 pq'.2 w := by
  unfold m4ProgK at hm
  unfold m5CheckR at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
  have h1 := pgProg_evalV hc0 _ hw h
  cases hdp : dpProgK K (PG.pgProg n p) with
  | none => rw [hdp] at hm; cases hm
  | some q₁ =>
    rw [hdp] at hm hc2
    simp only [Option.map_some, Option.some.injEq] at hm
    simp only [Bool.and_eq_true] at hc2
    obtain ⟨hc3, hc4⟩ := hc2
    have h2 := dpProgK_encV hK hKI hw hc1 hdp h1
    simp only [shrinkCheck, Bool.and_eq_true] at hc3
    have h3 := shrIter_evalV {} n hw (NaturalModel.LBEvalFuel.bodiesClosed_of_B hc3.2) hc3.1
      (noLimbsStages_spec hc4) h2
    rw [hm] at h3
    exact h3

/-- **The λ□ passes of the route on the encoding of a number, for a realizer with a check**:
under `m5CheckR R K`, with `K` keeping the result and argument blocks of `R`, if the input of
`m4ProgK K n` evaluates strictly to `enc v`, so does its output. -/
theorem m4ProgK_evalR {R : Realizer} [RealizerCheck R] {K : Keep} (hK : KeepsRes R K) {n : Nat}
    {p pq' : GlobalDeclarations × LBTerm} {v : Nat}
    (hm : m4ProgK K n p = some pq') (hc : m5CheckR R K n p = true) (h : EvR R p v) :
    EvR R pq' v :=
  m4ProgK_evalV hK (I := fun _ => false) (fun _ h => by cases h) (rarg_enc v) hm hc h

/-! ## `RNatS` -/

/-- **The removal of parameters on the encoding of a number**: if the input of `dpProgK natKeep`
(closed, with closed bodies) evaluates to `enc v`, so does its output. -/
theorem dpProgK_enc {p q : GlobalDeclarations × LBTerm} {v : Nat}
    (hc : shrinkCheck p = true) (hq : dpProgK natKeep p = some q)
    (h : LBEvalS RNatS defaultFlags p.1 p.2 (enc v)) :
    LBEvalS RNatS defaultFlags q.1 q.2 (enc v) :=
  dpProgK_encR keepsRes_natKeep hc hq h

/-- **The λ□ passes of the route on the encoding of a number**: under `m5Check`, if the input of
`m4Prog n` evaluates strictly to `enc v`, so does its output. -/
theorem m4Prog_evalS {n : Nat} {p pq' : GlobalDeclarations × LBTerm} {v : Nat}
    (hm : M4.m4Prog n p = some pq') (hc : m5Check n p = true) (h : EvS p v) : EvS pq' v :=
  m4ProgK_evalR keepsRes_natKeep hm hc h

/-- **The open step `LBoxHyp` for the programs of the front's fragment** that satisfy the
check `m5Check`: the front's program evaluates strictly to `enc v` (`M4.front_eval`), its only
strict value by determinism, and the λ□ passes preserve that evaluation (`m4Prog_evalS`). -/
theorem lboxHyp_m5 (n : Nat) {p : NatProg} (H : NatHyp p) {lenv : GlobalDeclarations}
    {tb : LBTerm} {pq' : GlobalDeclarations × LBTerm} {v : Nat}
    (hf : frontNCompile p = .ok (lenv, tb)) (hev : SrcNatM List.nil p.k.toExpr v)
    (hm : M4.m4Prog n (lenv, tb) = some pq') (hc : m5Check n (lenv, tb) = true) :
    M4.LBoxHyp (lenv, tb) pq' where
  lbox w hw := by
    have h0 := M4.front_eval H hf hev
    have e := AsmNat.LBEvalD.deterministic hw.toD h0.toD
    subst e
    exact m4Prog_evalS hm hc h0

/-- **Lean with binary `Nat` to VeIR through the merged middle end, the λ□ passes proved.** For a
Lean program `p` of the fragment under `NatHyp` whose source value is `v`, compiled by the
`.machine` front to `(lenv, tb)`, by the λ□ passes `m4Prog n` (the ports,
`dpProgK natKeep`, shrinking) to `pq'`, with the check `m5Check`, by pass B with `Nat` builtins to
`out` (with `natChecks`), by the λpure passes of the middle end to `m4Ds out.decls`, and by the
wrapper translation, the emitter and VeIR's parser to `q` (with the emitter's checks):
VeIR's interpretation of the module with the runtime `rt` returns a word that realises `v`, or
the run-time model fails at every fuel. It is `M4.lean_veir_m4_correct` with the open step
`LBoxHyp` given by `lboxHyp_m5`. -/
theorem lean_veir_m5_correct (rt : LeanRt) (l n : Nat) {p : NatProg} (H : NatHyp p)
    {lenv : GlobalDeclarations} {tb : LBTerm} {pq' : GlobalDeclarations × LBTerm}
    {out : LcnfProof.PassB.PassBOut} {q : VProgN} {v : Nat}
    (hf : frontNCompile p = .ok (lenv, tb))
    (hm : M4.m4Prog n (lenv, tb) = some pq')
    (hc : m5Check n (lenv, tb) = true)
    (hk : LcnfProof.PassB.N.natChecks pq'.1 pq'.2 = true)
    (hout : LcnfProof.PassB.N.passBOut pq'.1 pq'.2 = .ok out)
    (hq : emitCompileN (M4.m4Ds out.decls) = .ok q) (he : emitCheckN l (M4.m4Ds out.decls) = true)
    (hev : SrcNatM List.nil p.k.toExpr v) :
    M4.VeirNum rt l (M4.m4Ds out.decls) q v :=
  M4.lean_veir_m4_correct rt l n H hf hm (lboxHyp_m5 n H hf hev hm hc) hk hout hq he hev

/-! ## Instances -/

namespace Inst

open AsmNat.Machine.Inst AsmNat.NonVacuity

end Inst

end Middle.LBoxNat
