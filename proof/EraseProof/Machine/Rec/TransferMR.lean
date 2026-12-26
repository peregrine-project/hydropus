import EraseProof.Machine.Rec.NatMinors
import EraseProof.Machine.Rec.Statement9
import EraseProof.Machine.Iota.MR.Transfer7

/-!
# The block of the recursor of `Nat`

`natRec_all`: `NatBinds` says that `Nat` is bound to a Metalean inductive with one sort. Under this
hypothesis the block of the recursor `Nat.rec` is `[Nat]`: no other inductive type is mutual with
`Nat`.

Counterpart: none (MetaRocq has no recursors).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (EnvWF)

namespace EraseProof.Machine

open EraseProof.Machine.Rec

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **A block containing `Nat` is `[Nat]`**: `NatBinds` binds `Nat` to an inductive of one sort
(`natSig`), and the recursor's block is the Metalean block of its major inductive. -/
theorem natRec_all (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) (hNB : NatBinds B)
    {c : Name} {rv : RecursorVal} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hT : ``Nat ∈ rv.all)
    (hcT : c = mkRecName ``Nat) (hblk : σ.recBlock? rv = some (ivs, cvs)) :
    rv.all = [``Nat] := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, -, -, hTs, hBT, -, hall, -, -⟩ :=
    MutFrag.rec_block_mut henv hsub hcr hT hcT hblk
  obtain ⟨ηN, -, -, hN, -, -⟩ := hNB
  rw [hBT] at hN
  have hN' := Option.some.inj hN
  injection hN' with hι hη hs
  subst hι
  rw [hall, RecWhred.ofFn_single rfl s, ← hTs]

/-- **`OpenCasesMA9` without a recursor of `Nat`**: its fields at `Nat` are vacuous. -/
theorem openCasesMA9_of_noNatRec (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B)
    (hsub : SubEnv σ.decls P) (hN : NoNatRec σ) (hRS : RecFixSubstS E B σ lenv) :
    OpenCasesMA9 E B lps σ lenv where
  recFixSubst := hRS
  recIotaNat hcr hall hTN := by
    subst hTN
    exact (hN _ _ hcr hall).elim
  recIotaMutNat hcr hT hTN hcT hblk := by
    subst hTN
    exact (hN _ _ hcr (natRec_all henv hsub H.natBinds hcr hT hcT hblk)).elim

/-- **`OpenCasesMR7` from `RecFixSubstS` without a recursor of `Nat`**: the fields `recIota` and
`recIotaMut` of the open-case structure over `ErasesMR`. -/
theorem openCasesMR7_of_noNatRec (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B)
    (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ) (hbinj : BlockNamesInj σ.decls)
    (hN : NoNatRec σ) (hK : NoNatRecKn σ) (hRS : RecFixSubstS E B σ lenv) :
    MachineMR.OpenCasesMR7 E B lps σ lenv :=
  ((openCasesMA9_of_noNatRec H henv hsub hN hRS).to7 H henv hE hsub hB hbinj).toMR7 hN hK

end EraseProof.Machine
