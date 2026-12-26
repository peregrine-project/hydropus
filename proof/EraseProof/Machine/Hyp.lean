import Pipeline.Spec.RiskCasesNat
import Pipeline.Spec.Statements
import Pipeline.Spec.MachineA

/-!
# Erasure correctness at `nat := .machine`: the environment hypotheses

Let `σ` be the source environment and `lenv` the λ□ environment. Correctness of erasure at
`nat := .machine` does not hold for every `σ` and `lenv`:

* if `σ` declares `Nat.add` and `Nat.shiftLeft` as constructors of an inductive with two fields, the
  literal `2 ^ 62` erases by the rule `litBig` to the λ□ constructor value
  `Nat.add (Nat.shiftLeft 1 62) 0`, which is neither `□` nor the encoding `enc (2 ^ 62)`;
* if `Nat.add` is a definition that is not axiomatized (`σ.axiomatized ci = false`, for instance
  `Nat.add x y := x`), `ErasesDepsM` puts its erased body in `lenv`; the source evaluates
  `Nat.add 1 2` by `SrcEvalM.kernelOp` to `3`, the target by `LBEvalS.delta` through the body to
  `enc 1`, and `LBEvalS` is deterministic.

The structure `MachineEnv` collects the hypotheses on the environments. Each field is a property of
the environments that the `.machine` front builds: the table constants are axiomatized
(`extern := .preferAxiom`) and plain, terms headed by a table constant are typed at `Nat`, `Bool`
or a function type between them and so not erasable, `natMachineDeps` puts `Nat.add`,
`Nat.shiftLeft`, `Nat.beq`, `Nat.sub` and `Bool` into `lenv`, and Lean's `Nat.casesOn` has no
parameter, no index and two constructors.

Two statements are defined here as propositions: subject reduction of the source evaluation
`SrcEvalM` (`SubjRedM`), and that a λ□ value other than `□` which erases a number `n` is `enc n`
(`isNum_erasesM_statement'`).

Counterpart: MetaRocq's `erases_correct` (`erasure/theories/ErasureCorrectness.v:51`), whose
environment hypotheses are MetaRocq's `wf_ext Σ` and `erases_deps`; MetaRocq has no primitive
operations on `nat`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF)

namespace EraseProof.Machine

/-- The source environment declares `Nat` as Lean does: `Nat.zero` and `Nat.succ` are its
constructors `0` and `1`, without parameters, with zero and one field. -/
def NatDecl (σ : EvalEnv) : Prop :=
  (∃ cv, findDecl σ.decls ``Nat.zero = some (.ctorInfo cv) ∧ cv.cidx = 0 ∧ cv.induct = ``Nat ∧
      cv.numParams = 0 ∧ cv.numFields = 0) ∧
    (∃ cv, findDecl σ.decls ``Nat.succ = some (.ctorInfo cv) ∧ cv.cidx = 1 ∧ cv.induct = ``Nat ∧
      cv.numParams = 0 ∧ cv.numFields = 1)

/-- The results of the realised axioms of `lenv` have erased dependencies, and so has the body of
the λ□ constant `Nat.rec` (`natRecMachineBody`, over the axioms `Nat.beq`, `Nat.sub` and the
inductive `Bool`). -/
def ResDeps {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv)
    (lenv : GlobalDeclarations) : Prop :=
  (∀ c ar g vs r, lookupConst lenv c = some ⟨none⟩ → RNatS c = some (ar, g) → g vs = some r →
    ErasesDepsM E B σ lenv r) ∧
  ∀ b, lookupConst lenv (toKername ``Nat.rec) = some ⟨some b⟩ → ErasesDepsM E B σ lenv b

/-- The bindings of `Nat` and its constructors that `TrM.lit` reads: `B` maps `Nat`, `Nat.zero`,
`Nat.succ` to the Metalean inductive of signature `natSig` and its two constructors. -/
def NatBinds {ζ : Metalean.Sigs} (B : Binds ζ) : Prop :=
  ∃ (ηNat : Metalean.Head ζ (.inductive natSig)) (o₀ o₁ : List Nat), B ``Nat = some (.ind ηNat 0) ∧
    B ``Nat.zero = some (.ctor ηNat 0 0 o₀) ∧ B ``Nat.succ = some (.ctor ηNat 0 1 o₁)

/-- **The environment hypotheses of erasure correctness at `nat := .machine`**: the table constants
are plain and axiomatized in `σ` (`TablePlain`) and translate to Metalean constants, not to
saturating bindings; no term built from literals and table constants, and no partial spine of a
table constant, is erasable; `Nat` is declared
as in Lean (`NatDecl`); the table constants have no universe parameters and injective
kernames, and the declaration at the kername of `Nat.rec` is a recursor; the axioms of the limb split and of the
`Nat.casesOn` erasure are in `lenv` (`CasesEnvS`); Lean's `Nat.casesOn` (`NatCasesIV`); `Bool` is
not a proposition; the per-operation lemma of the kernel table in Metalean (`KernelOpsDefeq`), and
that of the comparisons (`DecOpsOK`);
the results of the realised axioms and the body of `Nat.rec` have erased dependencies (`ResDeps`),
and are values (`RGoodS`, a field of `WfLB`); `B` maps `Nat`, `Nat.zero`, `Nat.succ` to the
Metalean `Nat` that `TrM.lit` reads (`NatBinds`).
Counterpart: none (MetaRocq's `wf_ext Σ` gives the corresponding facts for its own inductives). -/
structure MachineEnv {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) : Prop where
  table : TablePlain σ
  natNE : NatNotErasable E B lps
  spineNE : ∀ (c : Name) (us : List Level) (as : List Lean.Expr) (op : NatOp),
    kernelOp? c = some op → as.length < op.ar →
    ¬ ErasableS E B lps .nil List.nil (mkAppN (.const c us) as.toArray)
  tableNS : ∀ c op (bb : MBinding ζ), kernelOp? c = some op → B c = some bb → bb.isSpecial = false
  natDecl : NatDecl σ
  tableKn : ∀ c op c', kernelOp? c = some op → toKername c' = toKername c → c' = c
  tableLvl : ∀ c op ci, kernelOp? c = some op → findDecl σ.decls c = some ci → ci.levelParams = []
  natRecKn : ∀ c ci, findDecl σ.decls c = some ci → toKername c = toKername ``Nat.rec →
    ∃ rv, ci = .recInfo rv
  add : lookupConst lenv (toKername ``Nat.add) = some ⟨none⟩
  shl : lookupConst lenv (toKername ``Nat.shiftLeft) = some ⟨none⟩
  cases : CasesEnvS defaultFlags lenv
  natCases : ∀ c iv, σ.casesOn? c = some iv → iv.name = ``Nat → NatCasesIV iv
  boolNP : ¬ PropInductive E B ``Bool
  defeq : KernelOpsDefeq E B lps
  dec : DecOpsOK E B lps σ
  resDeps : ResDeps E B σ lenv
  rgood : Middle.LBoxNat.RGoodS lenv
  natBinds : NatBinds B

/-- **Subject reduction of `SrcEvalM`**: a typed translation of an evaluated term is definitionally
equal, at its type, to a translation of the value. Reference: MetaRocq's `subject_reduction_eval`
(`MR P/PCUICWcbvEval.v`). -/
def SubjRedM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) : Prop :=
  ∀ {e v : Lean.Expr} {t T : Metalean.Expr ζ lps.length 0}, TrM E B lps .nil List.nil e t →
    E[.nil] ⊢ t : T → SrcEvalM σ (SrcConv E B lps) e v →
    ∃ t', TrM E B lps .nil List.nil v t' ∧ E[.nil] ⊢ t ≡ t' : T

/-- **The motive of the simulation**: every erasure, with erased dependencies, of a typed
translation of `e` evaluates in λ□ to an erasure of `v`, which is the encoding of `v` when `v` is a
literal. `EraseProof.ErasesSim` for the `.machine` relations, with the number form added. -/
def SimM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) (e v : Lean.Expr) : Prop :=
  ∀ {t : Metalean.Expr ζ lps.length 0} {tb : LBTerm}, TrM E B lps .nil List.nil e t →
    (∃ T, E[.nil] ⊢ t : T) → ErasesM E B lps σ .nil List.nil e tb →
    ErasesDepsM E B σ lenv tb →
    ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧ LBEvalS RNatS defaultFlags lenv tb vb ∧
      ∀ x, v = .lit (.natVal x) → vb = enc x

/-- **K1, the simulation, corrected** (`erases_correct_M_statement` with `MachineEnv`). Reference:
`erases_correct` (`MR E/ErasureCorrectness.v:51`). -/
def erases_correct_M_statement' : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
    {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations} {e : Lean.Expr} {tb : LBTerm}
    {v : Lean.Expr},
    ProgEnv P ζ E B → Metalean.EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
    BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
    MachineEnv E B lps σ lenv →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      ErasesM E B lps σ .nil List.nil e tb → ErasesDepsM E B σ lenv tb →
      SrcEvalM σ (SrcConv E B lps) e v →
      ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧
        LBEvalS RNatS defaultFlags lenv tb vb

/-- **The erasures of numbers**: if the source value `v` is the number `n` and erases to a λ□ value
other than `□`, that value is `enc n`. The hypotheses are those fields of `MachineEnv` that say
that the table constants are plain, that terms built from literals and table constants are not
erasable, and that the axioms of the limb split are in `lenv`. Reference: MetaRocq's
`erases_firstorder`. -/
def isNum_erasesM_statement' : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}
    {lenv : GlobalDeclarations} {v : Lean.Expr} {vb : LBTerm} {n : Nat},
    TablePlain σ → NatNotErasable E B lps →
    lookupConst lenv (toKername ``Nat.add) = some ⟨none⟩ →
    lookupConst lenv (toKername ``Nat.shiftLeft) = some ⟨none⟩ →
    IsNum σ v n → ErasesM E B lps σ .nil List.nil v vb →
    LBEvalS RNatS defaultFlags lenv vb vb → vb ≠ .box →
    vb = enc n

end EraseProof.Machine
