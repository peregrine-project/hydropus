import Pipeline.PassInv
import Pipeline.Front
import Pipeline.Spec.Machine
import Pipeline.Spec.MachineA
import Pipeline.Spec.Wf
import Middle.M4.Composite
import LcnfProof.Main

/-!
# The languages, the compilers and the statements of the λ□ passes

The languages of the kernel front have one semantics each, with numbers as the observation:

* `LeanMN`: a Lean program (`FrontProg`) evaluated by `SrcEvalMA` (`Pipeline/Spec/MachineA.lean`) to
  a value that is the number `n` (`IsNum`). `SrcEvalMA` evaluates `(id (Nat.add 1)) 2` to `3`, as
  Lean's kernel does; `SrcEvalM` evaluates it to the stuck value `Nat.add 1 2`;
* `LBoxN`: a λ□ program evaluated by `LBEvalS RNatS defaultFlags` to `enc n`;
* `PureN`: a λpure program (pass B's declarations) whose entry `mainName` returns `num n`.

The compilers are `frontM` (K1, the kernel front), `lboxCompile` (M1–M9, the λ□ passes),
`passBCompile` (B) and `pureCompile` (P1–P5, the λpure passes).

`LBoxStage_statement f` states that a λ□ pass `f` preserves the invariant `WfLB` and the evaluation
to number encodings, the two parts of CertiRocq's `correct_rel Pre Post Rel`
(`LambdaANF/toplevel_theorems.v:884`). `M1_statement`, …, `M9_statement` are its instances at the
nine λ□ passes; this file does not prove them.
-/

open Lean Lean.Compiler.LCNF Erasure Erasure.FromLCNF EraseProof AsmNat
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof E2E.NatW E2E.NatE2E
open Metalean (Defeq TypeEq IsType CtxWF)

namespace Pipeline.Spec

/-- λ□ programs: environment and main term. -/
abbrev LProg : Type := GlobalDeclarations × LBTerm

/-! ## The languages -/

/-- **Lean programs at `nat := .machine`, evaluated by `SrcEvalMA`, numbers as values**:
the source semantics of the proved simulation (`erases_correct_MR_statement`). Counterpart:
MetaRocq's `eval` (`P/PCUICWcbvEval.v`) at a first-order result; the source semantics of CertiRocq's
`correct_erase`. -/
def LeanMN : Lang where
  Prog := FrontProg
  Val := Nat
  Eval p n := ∃ v, EraseProof.Machine.SrcEvalMA p.σ (SrcConv p.E p.B p.lps) p.e v ∧ IsNum p.σ v n

/-- **Lean programs evaluated by `SrcEvalM`** (the older form of `LeanMN`): `SrcEvalM`
tests `KernelFull` on the unevaluated application in `appCong`, so `(id (Nat.add 1)) 2` evaluates
to the stuck value `Nat.add 1 2`. The statements over it stay as named results (`…P`).
Counterpart: none. -/
def LeanMNP : Lang where
  Prog := FrontProg
  Val := Nat
  Eval p n := ∃ v, SrcEvalM p.σ (SrcConv p.E p.B p.lps) p.e v ∧ IsNum p.σ v n

/-- λ□ programs evaluated by `LBEvalS RNatS defaultFlags`, numbers as values. -/
def LBoxN : Lang where
  Prog := LProg
  Val := Nat
  Eval p n := LcnfProof.PassB.N.LBEvalS LcnfProof.PassB.N.RNatS defaultFlags p.1 p.2 (enc n)

/-- λpure programs run at `mainName`, numbers as values. -/
def PureN : Lang where
  Prog := Array (Decl .impure)
  Val := Nat
  Eval ds n := ∃ k, LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) k
    LcnfProof.PassB.mainName = .ok (.num n)

/-! ## The compilers -/

/-- **K1, the kernel front at `nat := .machine`**: the `.machine` fragment test
`collectDepsMachine`, then the pure eraser with the `.machine` declarations (`erasePureD`: the
traversal from `Erasure.visitTop`, which declares the axioms of `natMachineDeps` and the inductive
`Bool` before the term); the environment and the main term of the untyped program. Counterpart:
MetaRocq's `erase_program` (`E/ErasureFunction.v`), which declares only what the term reaches. -/
def frontM (p : FrontProg) : Except EraseError LProg :=
  match collectDepsMachine p.view p.cfg p.e with
  | .error err => .error err
  | .ok decls => match erasePureD p.view p.cfg decls p.e with
    | .error err => .error err
    | .ok (.untyped lenv (some tb), _) => .ok (lenv, tb)
    | .ok (.untyped _ none, _) => .error (.failed "no main term")

/-- **K1 over `erasePure`** (the older form of `frontM`): the `.machine`
fragment test `collectDepsMachine`, then the pure eraser without the `.machine` declarations. Its
λ□ environment declares only what the term reaches, so at `Nat.ble 1 2` it declares the axiom
`Nat.ble` without `Bool` and is not `WfLB` (`EraseProof.Machine.NV.k1nv_ble_cex`). The statements
over it stay as named theorems (`K1_front_statementP''`, `K1_front_statement'`). Counterpart:
MetaRocq `erase_program` (`MR E/ErasureFunction.v`). -/
def frontMP (p : FrontProg) : Except EraseError LProg :=
  match collectDepsMachine p.view p.cfg p.e with
  | .error err => .error err
  | .ok decls => match erasePure p.view p.cfg decls p.e with
    | .error err => .error err
    | .ok (.untyped lenv (some tb), _) => .ok (lenv, tb)
    | .ok (.untyped _ none, _) => .error (.failed "no main term")

/-- **M1–M9**: the λ□ passes of `Middle.M4.m4Prog` (`none` when the removal of parameters
fails). -/
def lboxCompile (n : Nat) (p : LProg) : Except Unit LProg :=
  match Middle.M4.m4Prog n p with
  | some q => .ok q
  | none => .error ()

/-- **B**: pass B with `Nat` builtins, its declarations. -/
def passBCompile (p : LProg) : Except LcnfProof.PassB.PassBError (Array (Decl .impure)) :=
  (LcnfProof.PassB.N.passBOut p.1 p.2).map (·.decls)

/-- **P1–P5**: the λpure passes (`Middle.M4.m4Ds`). -/
def pureCompile (ds : Array (Decl .impure)) : Except Empty (Array (Decl .impure)) :=
  .ok (Middle.M4.m4Ds ds)

/-- **The kernel front's pipeline up to λpure**: `K1 ≫ M1–M9 ≫ B ≫ P1–P5`. The emitter `E`
(`emitCompileN`) follows. -/
def compileKD (n : Nat) (p : FrontProg) :
    Except (((EraseError ⊕ Unit) ⊕ LcnfProof.PassB.PassBError) ⊕ Empty) (Array (Decl .impure)) :=
  compileComp (compileComp (compileComp frontM (lboxCompile n)) passBCompile) pureCompile p

/-! ## K1: the kernel front -/

/-- The source environment declares `Bool` as Lean does: the λ□ inductive of its block is `boolInd`
and its constructors `false`, `true` are the constructors `0`, `1` (the results of `Nat.beq` and
`Nat.ble`, `SrcEvalM.kernelOp`, are `Bool` constructors, saturated without arguments). -/
def BoolDecl (σ : EvalEnv) : Prop :=
  IndIdOf σ ``Bool = some boolInd ∧
    (∃ cv, findDecl σ.decls ``Bool.false = some (.ctorInfo cv) ∧ cv.cidx = 0 ∧ cv.induct = ``Bool ∧
      cv.numParams = 0 ∧ cv.numFields = 0) ∧
    (∃ cv, findDecl σ.decls ``Bool.true = some (.ctorInfo cv) ∧ cv.cidx = 1 ∧ cv.induct = ``Bool ∧
      cv.numParams = 0 ∧ cv.numFields = 0)

/-- **K1, the simulation** (`erases_correct_M`): the statement of
`EraseProof.erases_correct_statement` for `SrcEvalM`, `ErasesM`, `ErasesDepsM` and the target
`LBEvalS RNatS defaultFlags`, with `Bool` declared (`BoolDecl`). Reference: `erases_correct`
(`MR E/ErasureCorrectness.v:51`). -/
def erases_correct_M_statement : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
    {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations} {e : Lean.Expr} {tb : LBTerm} {v : Lean.Expr},
    ProgEnv P ζ E B → Metalean.EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
    BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      ErasesM E B lps σ .nil List.nil e tb → ErasesDepsM E B σ lenv tb →
      SrcEvalM σ (SrcConv E B lps) e v →
      ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧
        LcnfProof.PassB.N.LBEvalS LcnfProof.PassB.N.RNatS defaultFlags lenv tb vb

/-- **K1, the erasure** (`erasePure_erasesM`): at `nat := .machine`, the output of the
pure traversal on the closure of the `.machine` fragment test is an erasure (`ErasesM`) of the
input with erased dependencies (`ErasesDepsM`) in a closed environment, and the program is
well formed (`WfLB`). Reference: `erase_correct`, its erasure part
(`MR E/ErasureFunctionProperties.v:172`). -/
def erasePure_erasesM_statement : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {lps : List Name} {e : Lean.Expr} {view : EnvView} {cfg : ErasureConfig} {p : Program}
    {inl : List Kername},
    ProgEnv P ζ E B → Metalean.EnvWF E → ViewAgrees view P → PreDefsOK E B view cfg P →
    cfg.nat = .machine →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      collectDepsMachine view cfg e = .ok decls → erasePure view cfg decls e = .ok (p, inl) →
      ∃ lenv tb, p = .untyped lenv (some tb) ∧
        ErasesM E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
        ErasesDepsM E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv ∧ WfLB (lenv, tb)

/-- **K1, the values of type `Nat`** (`isNum_erasesM`): an erasure of a number value
that is a λ□ value other than `□` is its encoding. The plan's form without the last two
hypotheses is false: `ErasesM.litBig` relates the literal `2 ^ 62` to the erasure of its limb
split, and `ErasesM.box` relates an erasable term to `□`. Reference: none (MetaRocq's
`erases_firstorder`, `MR E/ErasureCorrectness.v`, for the inductive `nat`). -/
def isNum_erasesM_statement : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}
    {lenv : GlobalDeclarations} {v : Lean.Expr} {vb : LBTerm} {n : Nat},
    IsNum σ v n → ErasesM E B lps σ .nil List.nil v vb →
    LcnfProof.PassB.N.LBEvalS LcnfProof.PassB.N.RNatS defaultFlags lenv vb vb → vb ≠ .box →
    vb = enc n

/-- **K1 as a pass** (`erase_correct_M`, from the three statements above as
`erase_correct` from `erases_correct`): for a program under `FrontHyp` at `nat := .machine` that
the front compiles, the output is well formed (`WfLB`) and a source value that is the number `n`
gives the λ□ value `enc n`. It is false: its second conjunct fails at `Nat.ble 1 2`, where
`erasePure` declares the axiom `Nat.ble` without `Bool` (`EraseProof.Machine.NV.not_K1_statement`);
the corrected form over `erasePureD` is `Pipeline.Spec.K1_statementD` (`Pipeline/Spec/StatementsD.lean`).
Reference: `erase_correct` (`MR E/ErasureFunctionProperties.v:657`);
CertiRocq `correct_erase` in `Compiler/pipeline_correctness.v`. -/
def K1_statement : Prop :=
  erases_correct_M_statement ∧ erasePure_erasesM_statement ∧ isNum_erasesM_statement ∧
    ∀ (p : FrontProg) (q : LProg), FrontHyp p → p.cfg.nat = .machine → frontM p = .ok q →
      WfLB q ∧ ∀ n, LeanMN.Eval p n → LBoxN.Eval q n

/-- `K1_statement` over the source language `LeanMNP` (`SrcEvalM`), the older form.
False as `K1_statement` (its second conjunct). Reference: as `K1_statement`. -/
def K1_statementP : Prop :=
  erases_correct_M_statement ∧ erasePure_erasesM_statement ∧ isNum_erasesM_statement ∧
    ∀ (p : FrontProg) (q : LProg), FrontHyp p → p.cfg.nat = .machine → frontM p = .ok q →
      WfLB q ∧ ∀ n, LeanMNP.Eval p n → LBoxN.Eval q n

/-! ## M1–M9: the λ□ passes -/

/-- **A λ□ stage** `f` preserves `WfLB` and the strict evaluation of its well-formed input, the
value relation the identity on encodings. Counterpart: CertiRocq's λ□ passes
(its directories `LambdaBoxMut`, `LambdaBoxLocal`: CertiRocq's `correct_rel` with `wf` preservation);
MetaRocq's `Transform.t` of the erasure pipeline's λ□ transformations (`E/ETransform.v`). -/
def LBoxStage_statement (f : LProg → Option LProg) : Prop :=
  (∀ p q, WfLB p → f p = some q → WfLB q) ∧
  (∀ p q w, WfLB p → f p = some q →
    LcnfProof.PassB.N.LBEvalS LcnfProof.PassB.N.RNatS defaultFlags p.1 p.2 w →
    ∃ w', LcnfProof.PassB.N.LBEvalS LcnfProof.PassB.N.RNatS defaultFlags q.1 q.2 w' ∧
      ∀ n, w = enc n → w' = enc n)

/-- M1, recursor inlining (`recProg`). -/
def M1_statement : Prop := LBoxStage_statement fun p => some (Middle.PG.recProg p)
/-- M2, shrinking (`shrIter {} n`, at every number of rounds). -/
def M2_statement : Prop := ∀ n, LBoxStage_statement fun p => some (Middle.shrIter {} n p)
/-- M3, applied lets (`alProg`). -/
def M3_statement : Prop := LBoxStage_statement fun p => some (Middle.PG.alProg p)
/-- M4, case/function permutation (`cfProg`). -/
def M4_statement : Prop := LBoxStage_statement fun p => some (Middle.PG.cfProg p)
/-- M5, CSE at arguments (`cseProg`). -/
def M5_statement : Prop := LBoxStage_statement fun p => some (Middle.PG.cseProg p)
/-- M6, dead arguments of constants (`deargProg`). -/
def M6_statement : Prop := LBoxStage_statement fun p => some (Middle.PG.deargProg p)
/-- M7, identity cases (`cidProg`). -/
def M7_statement : Prop := LBoxStage_statement fun p => some (Middle.PG.cidProg p)
/-- M8, constant lifting (`liftProg`). -/
def M8_statement : Prop := LBoxStage_statement fun p => some (Middle.PG.liftProg p)
/-- M9, constructor parameters outside `natKeep` (`dpProgK natKeep`). -/
def M9_statement : Prop := LBoxStage_statement (Middle.LBoxNat.dpProgK Middle.LBoxNat.natKeep)

/-- `WfLB` implies the checks of pass B (`natChecks`; completeness of the checks on `WfLB`). -/
def natChecks_of_wfLB_statement : Prop :=
  ∀ p : LProg, WfLB p → LcnfProof.PassB.N.natChecks p.1 p.2 = true

/-- **M1–M9**: the λ□ passes keep well-formedness. -/
def M_statement : Prop :=
  M1_statement ∧ M2_statement ∧ M3_statement ∧ M4_statement ∧ M5_statement ∧ M6_statement ∧
    M7_statement ∧ M8_statement ∧ M9_statement ∧ natChecks_of_wfLB_statement

/-! ## B: pass B -/

/-- **B**: pass B with `Nat` builtins on a well-formed λ□ program gives a
well-formed λpure program (`WfPure`), and the λpure program returns `num n` when the λ□ program
evaluates to `enc n`. Reference: CertiRocq's λ□ to λANF (`LambdaANF/toplevel_theorems.v`,
`correct_cps`), with the invariants of its output. -/
def B_statement : Prop :=
  (∀ (p : LProg) (out : LcnfProof.PassB.PassBOut), WfLB p →
    LcnfProof.PassB.N.passBOut p.1 p.2 = .ok out → WfPure out.decls) ∧
  (∀ (p : LProg) (out : LcnfProof.PassB.PassBOut) (n : Nat), WfLB p →
    LcnfProof.PassB.N.passBOut p.1 p.2 = .ok out → LBoxN.Eval p n → PureN.Eval out.decls n)

/-! ## P1–P5: the λpure passes -/

/-- P1, known calls (`knownDs`). -/
def P1_statement : Prop := ∀ ds, WfPure ds → WfPure (Middle.Known.knownDs ds)
/-- P2, uncurrying (`uncurryDsP PB false`). -/
def P2_statement : Prop := ∀ ds, WfPure ds → WfPure (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB false ds)
/-- P3, fixpoint lifting (`uncurryDsP PB true`). -/
def P3_statement : Prop := ∀ ds, WfPure ds → WfPure (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB true ds)
/-- P4, dead lets (`deadDs`). -/
def P4_statement : Prop := ∀ ds, WfPure ds → WfPure (Middle.Dead.deadDs ds)
/-- P5, constants as shared values (`globDsP PB`). -/
def P5_statement : Prop := ∀ ds, WfPure ds → WfPure (Middle.M4.Glob.globDsP Middle.M4.PB ds)

/-- **P1–P5**: each λpure pass preserves `WfPure` (their correctness is
`Middle.M4.pureM4`, without check). Counterpart: CertiRocq's λANF passes
(`LambdaANF/toplevel_theorems.v`, `correct_rel` with `Pre = Post`). -/
def P_statement : Prop :=
  P1_statement ∧ P2_statement ∧ P3_statement ∧ P4_statement ∧ P5_statement

/-! ## E: the emitter -/

/-- **E**: on a well-formed λpure program whose emitted module satisfies the
resource condition, the emitter's checks hold (`progBN` from `WfPure`; `moduleBN`, the shapes of
the emitted functions, as a property of pure-veir's `compileProg`). Counterpart: CertiRocq's code
generation (`Compiler/pipeline_correctness.v`, the Clight back end). -/
def E_statement : Prop :=
  ∀ (l : Nat) (ds : Array (Decl .impure)) (q : VProgN), WfPure ds → emitCompileN ds = .ok q →
    EmitRes l q → emitCheckN l ds = true

/-! ## The composed theorem, kernel front -/

/-- **Lean to VeIR, kernel front** (plan §3): for a program under `FrontHyp` at `nat := .machine`
that the pipeline `K1 ≫ M1–M9 ≫ B ≫ P1–P5` compiles to `ds` and the emitter to `q`, under the
resource condition `EmitRes`, a source value that is the number `n` is realised by VeIR's result
with every runtime `rt`, or the run-time model fails at every fuel. Counterpart:
`CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`). -/
def lean_veir_correct_statement : Prop :=
  ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine →
    ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileKD n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q →
      ∀ n, LeanMN.Eval p n → ∀ rt, Middle.M4.VeirNum rt l ds q n

/-- `lean_veir_correct_statement` over the source language `LeanMNP` (`SrcEvalM`), the pinned form
before `Iface3`. Counterpart: `CertiRocq_pipeline_correct`
(`Compiler/pipeline_correctness.v:417`). -/
def lean_veir_correct_statementP : Prop :=
  ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine →
    ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileKD n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q →
      ∀ n, LeanMNP.Eval p n → ∀ rt, Middle.M4.VeirNum rt l ds q n

/-! ## L2 and the composed theorem, LCNF front -/

/-- An LCNF program: the context of `#erase_lcnf`, the components and the declaration `f`. -/
structure LcnfSrc where
  pc : PureCtx
  comps : List Component
  f : Name

/-- The LCNF program of `p` (`LcnfProof.progOfComps`). -/
abbrev LcnfSrc.prog (p : LcnfSrc) : LcnfProof.Prog :=
  LcnfProof.progOfComps (findConst p.pc.decls) p.comps

/-- LCNF programs, numbers as values (`LcnfProof.evalDecl`; Lean's compiler up to LCNF is
trusted, decision 2). -/
def LcnfN : Lang where
  Prog := LcnfSrc
  Val := Nat
  Eval p n := ∃ fuel, LcnfProof.evalDecl p.prog fuel p.f = .ok (.nat n)

/-- **The precondition of L2**: the hypotheses of `LcnfProof.erase_lcnf_correct` on the program
(type checking `Typed.typeCheck`, the fragment, the context `Γ`), without those on the value and
the run. -/
def LcnfPre (p : LcnfSrc) : Prop :=
  LcnfProof.InFragment p.comps ∧ ∃ Γ : LcnfProof.Sim.Ctx, Γ.F = findConst p.pc.decls ∧
    LcnfProof.Sim.Adequacy.EnvWf p.pc ∧ LcnfProof.Sim.Adequacy.HeadsRec Γ p.comps ∧
    LcnfProof.Sim.Adequacy.indIdOf (findConst p.pc.decls) ``Bool = some Γ.boolInd ∧
    (∀ c, Γ.D c = (LcnfProof.progOfComps Γ.F p.comps).decl? c) ∧
    (∀ c, Γ.Ar c = ((LcnfProof.progOfComps Γ.F p.comps).prim? c).map (·.1)) ∧
    (∀ c, Γ.C c ↔ LcnfProof.Sim.Adequacy.CtorMet (findConst p.pc.decls) p.comps c) ∧
    (∃ ind cidx, LcnfProof.ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2)) ∧
    LcnfProof.Sim.Adequacy.CompsOk p.pc p.comps ∧ LcnfProof.Sim.Adequacy.NoPure p.comps ∧
    (∃ pre d0, p.comps = pre ++ List.cons (List.cons (p.f, some d0) List.nil) List.nil) ∧
    (∀ ci, findConst p.pc.decls p.f ≠ some (.ctorInfo ci)) ∧
    (∀ n m, LcnfProof.Sim.Adequacy.KAll p.pc p.comps n → LcnfProof.Sim.Adequacy.KAll p.pc p.comps m →
      toKername n = toKername m → n = m) ∧
    (∀ n iv, findConst p.pc.decls n = some (.inductInfo iv) →
      ∀ m, LcnfProof.Sim.Adequacy.KAll p.pc p.comps m → mutualBlockKername iv.all ≠ toKername m) ∧
    (∀ c ∈ p.comps.flatten.map (·.1), c ∈ LcnfProof.Sim.boolBuiltins →
      LcnfProof.Sim.Adequacy.CtorMet (findConst p.pc.decls) p.comps ``Bool.false ∧
      LcnfProof.Sim.Adequacy.CtorMet (findConst p.pc.decls) p.comps ``Bool.true ∧
      (c ∈ LcnfProof.Sim.decBuiltins →
        LcnfProof.Sim.Adequacy.CtorMet (findConst p.pc.decls) p.comps ``Decidable.intro)) ∧
    (∀ m n iv, LcnfProof.Sim.Adequacy.CompMet (findConst p.pc.decls) p.comps m n →
      findConst p.pc.decls n = some (.inductInfo iv) →
      Erasure.Pure.isPropFormerType ⟨p.pc.decls⟩ Erasure.oracleFuel List.nil iv.type = .ok false) ∧
    LcnfProof.Typed.typeCheck Γ.F p.comps = true

/-- **L2, the LCNF front** (`#erase_lcnf`, pure route): the translation. -/
def lcnfCompileM (p : LcnfSrc) : Except EraseError LProg :=
  match eraseLcnfPure p.pc {} .base p.comps p.f with
  | .ok (.untyped lenv (some main), _) => .ok (lenv, main)
  | .ok (.untyped _ none, _) => .error (.failed "no main term")
  | .error err => .error err

/-- **L2**: the LCNF front from LCNF semantics into `LBEvalS RNatS`, with
`WfLB` as its postcondition. Reference: `LcnfProof.erase_lcnf_correct` (`proof/LcnfProof/Main.lean`),
restated as a pass; CertiRocq's front `correct_erase`. -/
def L2_statement : Prop :=
  ∀ (p : LcnfSrc) (q : LProg), LcnfPre p → lcnfCompileM p = .ok q →
    WfLB q ∧ ∀ n, LcnfN.Eval p n → LBoxN.Eval q n

/-- The LCNF front's pipeline up to λpure: `L2 ≫ M1–M9 ≫ B ≫ P1–P5`. -/
def compileLD (n : Nat) (p : LcnfSrc) :
    Except (((EraseError ⊕ Unit) ⊕ LcnfProof.PassB.PassBError) ⊕ Empty) (Array (Decl .impure)) :=
  compileComp (compileComp (compileComp lcnfCompileM (lboxCompile n)) passBCompile) pureCompile p

/-- **LCNF to VeIR** (plan §3, LCNF front). -/
def lcnf_veir_correct_statement : Prop :=
  ∀ (p : LcnfSrc), LcnfPre p →
    ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileLD n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q →
      ∀ n, LcnfN.Eval p n → ∀ rt, Middle.M4.VeirNum rt l ds q n

end Pipeline.Spec
