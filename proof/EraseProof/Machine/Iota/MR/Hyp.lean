import Pipeline.Spec.RiskCasesNat
import Pipeline.Spec.Statements
import EraseProof.Machine.Hyp
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat

/-!
# The motive of the simulation for `ErasesMR`

`SimM E B lps σ lenv e v`: every erasure of the source term `e`, with erased dependencies, evaluates
in λ□ to an erasure of the source value `v`; if `v` is a literal, the λ□ value is its encoding. This
number form is what the kernel operations and `Nat.casesOn` need of their arguments.

The simulation is proved under `MachineEnv` (`Machine/Hyp.lean`), and it is false for arbitrary
environments. If `Nat.add` is a definition that is not axiomatized, for instance `Nat.add x y := x`,
the source evaluates `Nat.add 1 2` by the kernel operation to `3`, and λ□ evaluates the erased body
to `enc 1`. Each field of `MachineEnv` is a property of the
environments that the `.machine` front builds: the table constants are axiomatized
(`extern := .preferAxiom`) and plain, terms headed by a table constant are typed at `Nat`, `Bool`
or a function type between them and so not erasable, `natMachineDeps` puts `Nat.add`,
`Nat.shiftLeft`, `Nat.beq`, `Nat.sub` and `Bool` into `lenv`, and Lean's `Nat.casesOn` has no
parameter, no index and two constructors.

Counterpart: MetaRocq's `erases_correct` (`erasure/theories/ErasureCorrectness.v:51`), whose
environment hypotheses are MetaRocq's `wf_ext Σ` and `erases_deps`; MetaRocq has no primitive operations on
`nat`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF)

namespace EraseProof.MachineMR
open EraseProof.Machine






/-- **The motive of the simulation**: every erasure, with erased dependencies, of a typed
translation of `e` evaluates in λ□ to an erasure of `v`, which is the encoding of `v` when `v` is a
literal. -/
def SimM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) (e v : Lean.Expr) : Prop :=
  ∀ {t : Metalean.Expr ζ lps.length 0} {tb : LBTerm}, TrM E B lps .nil List.nil e t →
    (∃ T, E[.nil] ⊢ t : T) → ErasesMR E B lps σ .nil List.nil e tb →
    ErasesDepsMR E B σ lenv tb →
    ∃ vb, ErasesMR E B lps σ .nil List.nil v vb ∧ LBEvalS RNatS defaultFlags lenv tb vb ∧
      ∀ x, v = .lit (.natVal x) → vb = enc x



end EraseProof.MachineMR
