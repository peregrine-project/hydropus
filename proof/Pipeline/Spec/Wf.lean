import Middle.LBoxNat.Preserve
import LcnfProof.PassBN.EndToEnd
import E2E.EmitterNat

/-!
# The invariants of the λ□ and λpure programs

The invariants that the passes of the kernel front carry:

* `WfLB p`: the well-formedness of a λ□ program `p = (lenv, t)`, the postcondition of the front
  K1 and the pre- and postcondition of the λ□ passes M1–M9, the precondition of pass B. It collects, as
  a `Prop`, the conditions that the checks `frontCheckS` (`Pipeline/Spec/WfChecks.lean`, on the
  front's output) and `natChecks` (`LcnfProof.PassB.N`, before pass B) test: closed main term and
  closed stored bodies, guarded fixpoints (`wfix`, `LenvWfix`), saturation (`satT`, `SatL`),
  axioms without body and with the result types they need (`AxNoBody`, `AxResOK`, `RGoodS`), no
  binder `limbs` (`noLimbsProg`), and pass B's input condition (`inputCheck`).
* `WfPure ds`: the program-side conditions of the emitter (`progBN` at the widths the emitter
  chooses), the postcondition of pass B and the pre- and postcondition of the λpure passes P1–P5;
  `wfPure_iff`.
* `EmitRes l q`: the resource condition of the emitter: VeIR's start memory of the module `q`
  with heap limit `l` lies below `2 ^ 64`.

Counterparts: CertiRocq's invariants of λ□ and λANF programs, `wf_glob`, `closed`,
`isLambda`-guardedness of fixpoints (`LambdaBoxMut/toplevel.v`, `LambdaANF/toplevel_theorems.v`,
`correct_cps_fv`); MetaRocq's `wellformed` of λ□ programs (`MR E/EWellformed.v`) as the `pre` of
the erasure pipeline's transformations.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open Middle.LBoxNat
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof E2E.NatW E2E.NatE2E

namespace Pipeline.Spec

/-! ## λ□ -/

/-- **The well-formedness of a λ□ program** at `nat := .machine`, as a `Prop`: the conditions
that `frontCheckS` and `natChecks` test. Counterpart: MetaRocq's `wellformed`
(`E/EWellformed.v`); CertiRocq's `wf_glob` and closedness of λ□ programs. -/
structure WfLB (p : GlobalDeclarations × LBTerm) : Prop where
  /-- The main term is closed. -/
  closed : closedn 0 p.2 = true
  /-- The stored bodies are closed. -/
  bodies : NaturalModel.LBEvalFuel.BodiesClosed p.1
  /-- The fixpoints of the main term are guarded (`principalArgIdx + 1` leading λs). -/
  wfix : G0.wfix p.2 = true
  /-- The fixpoints of the stored bodies are guarded. -/
  lenvWfix : G0.LenvWfix p.1
  /-- The main term is saturated. -/
  sat : satT p.2 = true
  /-- The stored bodies are saturated. -/
  satL : SatL p.1
  /-- The realised operations are axioms without body. -/
  axNoBody : G0.N.AxNoBody p.1
  /-- The result types of the realised operations are declared as the realizer needs. -/
  axRes : G0.N.AxResOK p.1
  /-- `Bool` and `Decidable` declared for the realised operations with those results. -/
  rgood : RGoodS p.1
  /-- No binder `limbs` (a `λ` with it may encode a number). -/
  noLimbs : noLimbsProg p = true
  /-- Pass B's input condition: the constants of the main term are reachable, the reachable
  bodies closed. -/
  input : LcnfProof.PassB.N.inputCheck p.1 p.2 = true

/-- **Soundness of the checks**: a program on which `frontCheckS` and `natChecks` return `true`
satisfies `WfLB`. -/
theorem wfLB_of_checks {p : GlobalDeclarations × LBTerm} (hf : frontCheckS p = true)
    (hk : natChecks p.1 p.2 = true) : WfLB p := by
  simp only [frontCheckS, Bool.and_eq_true] at hf
  obtain ⟨hi, hr⟩ := hf
  obtain ⟨-, hn⟩ := inv0_spec hi
  simp only [natChecks, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc, hw⟩, hs⟩, hb⟩, hwl⟩, hsl⟩, hax⟩, hres⟩, hin⟩ := hk
  exact ⟨hc, NaturalModel.LBEvalFuel.bodiesClosed_of_B hb, hw, G0.lenvWfix_of_B hwl, hs,
    satL_of_B hsl, axNoBody_of_B hax, axResOK_of_B hres, rgoodS_of_B hr, hn, hin⟩

/-! ## λpure -/

/-- **The well-formedness of a λpure program**: the program-side conditions of the emitter
(`progBN`) at the widths the emitter chooses (`EmitRelN.widthsN`). Counterpart: CertiRocq's
invariants of λANF programs before code generation (`LambdaANF/toplevel_theorems.v`,
`correct_cps_fv`, unique bindings). -/
structure WfPure (ds : Array (Decl .impure)) : Prop where
  /-- The width check of pass B's declarations. -/
  wcheck : wcheck ds = true
  /-- The emitter's fragment. -/
  frag : InFragment (rtOfP (wrapDs ds) (EmitRelN.widthsN ds)) (IProg.ofDeclsP (wrapDs ds))
    (wrapDs ds) = true
  /-- The source-program check of the translated declarations. -/
  src : srcProgB (wrapDs ds) = true
  /-- The names of the translated declarations. -/
  names : namesP2 (wrapDs ds) = true
  /-- The arities of the translated declarations. -/
  ar : arB (wrapDs ds) = true
  /-- The signature of the entry. -/
  sig : sigBP (wrapDs ds) = true

theorem wfPure_iff (ds : Array (Decl .impure)) :
    WfPure ds ↔ progBN ds (EmitRelN.widthsN ds) = true := by
  simp only [progBN, Bool.and_eq_true]
  constructor
  · rintro ⟨a, b, c, d, e, f⟩
    exact ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩
  · rintro ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩
    exact ⟨a, b, c, d, e, f⟩

/-! ## The emitter's resources -/

/-- **The resource condition of the emitter**: VeIR's start memory of the module `q` with heap
limit `l` lies below `2 ^ 64`. Counterpart: none (CertiRocq's code generation to Clight has no
heap bound in its statement). -/
def EmitRes (l : Nat) (q : VProgN) : Prop :=
  (MemoryState.ofModule (PureVeirTest.VeirCheck.moduleEnv q.ctx q.mop) l).nextBase < 2 ^ 64

end Pipeline.Spec
