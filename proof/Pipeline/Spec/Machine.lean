import EraseProof.FixBlock
import Asm.Nat.Enc

/-!
# The kernel front at `nat := .machine`: source semantics and erasure relation

For the kernel front at `nat := .machine`, the route the compiler runs:

* `SrcEvalM σ C`: the source semantics. It is a weak call-by-value evaluation, as MetaRocq's
  `eval` (`P/PCUICWcbvEval.v:231`), with Lean's kernel rules for the `Nat` operations it
  reduces on literals (`kernelOps`: the table operations whose result is a number or a `Bool`):
  a table constant has no δ and is a value (`kernelConst`); a saturated application to arguments
  that evaluate to literals evaluates to the result (`kernelOp`); `Nat.zero` is the literal `0`
  and `Nat.succ` of a literal the next literal (`natZero`, `natSucc`), so that the values of type
  `Nat` are literals. Constructor values of `Nat` are excluded from `ctor`, and a saturated table
  application is not a congruence value (`appCong`), so that each table application has the
  value of its operation only.
* `IsNum σ v n`: the source value `v` is the number `n`.
* `ErasesM`, `ErasesAltM`, `ErasesDeclM`, `ErasesDepsM`: the erasure relation of the `.machine`
  configuration, on terms, `casesOn` alternatives, declarations and dependencies. They follow
  MetaRocq's `erases` (`E/Extract.v:88`) and MetaRocq's `erases_deps` (`:306`), with the `.machine`
  cases of `Erasure.visitLiteral`, `visitConstructor`, `visitCasesOn` and `visitRec` for `Nat`:
  a literal erases to its `primInt` (`litSmall`), above `machineMaxLiteral` to the erasure of
  its limb split (`litBig`), and, as a value, to its encoding `enc` (`litVal`); `Nat.zero` to `0`,
  `Nat.succ a` to `Nat.add a 1`; `Nat.casesOn` to `let n := d in case Bool (Nat.beq n 0) [s (Nat.sub
  n 1), z]` (`casesNat`); `Nat.rec` stays the λ□
  constant `Nat.rec` with body `Erasure.natRecMachineBody` (`natRec`). The rules `ctor`, `cases`,
  `recLet` and `recFix` exclude `Nat`. The table operations erase by the rules `const` and `app`
  to axioms that the realizer `RNatS` implements.
* `KernelOpsDefeq E B lps`: the per-operation lemma that ties `SrcEvalM` to Metalean, `E ⊢ op (lit
  x) (lit y) ≡ lit (o.f x y)`, stated as a property of the Metalean environment.

Counterparts: `SrcEvalM`: MetaRocq's `eval` (`P/PCUICWcbvEval.v:231`) with primitive operations
on literals as in MetaRocq's `eval_prim` for primitive integers (`P/PCUICWcbvEval.v:322`);
`ErasesM`: MetaRocq's `erases` (`E/Extract.v:88`) with the `.machine` representation of `Nat`,
none in MetaRocq (MetaRocq erases `nat` to the λ□ inductive; CertiRocq's primitive integers are
`Prim`, `CertiRocq Compiler/pipeline.v`).
-/

open Lean Erasure EraseProof AsmNat
open Metalean (Defeq TypeEq IsType CtxWF)

namespace Pipeline.Spec

/-! ## The kernel table -/

/-- The operations of the builtin table that Lean's kernel reduces on literals
(`src/kernel/type_checker.cpp`, `reduce_nat`: `Nat.add`, `sub`, `mul`, `div`, `mod`, `gcd`, `beq`,
`ble`, `land`, `lor`, `xor`, `shiftLeft`, `shiftRight`, `pow`, `log2`), and the three comparisons
`Nat.decEq`, `Nat.decLt`, `Nat.decLe`, whose definitions the kernel unfolds to
`Decidable.intro` of a `Nat.beq` or `Nat.ble` and a proof: their value on literals is given by
`SrcEvalMA` (`resExprA`, `Pipeline/Spec/MachineA.lean`); `SrcEvalM` gives them none (`resExpr`).
The other operations of `natOpsN` (`Nat.succ`, `Nat.pred`, `Nat.blt`) are not in the table;
`Nat.succ` has its own rule (`SrcEvalM.natSucc`).

The table also has the linked primitives `natOpsK`, of any arity. Lean's kernel has no literal rule for
them: it unfolds their definitions. Their equation on literals (`OpEqAt`,
`EraseProof/MachineEnv/Defeq.lean`) is a premise on each program that declares one, as it is for the
other operations. -/
def kernelOps : List NatOp :=
  [opAdd, opSub, opMul, opDiv, opMod, opPow, opGcd, opLand, opLor, opXor, opShiftLeft,
   opShiftRight, opLog2, opBeq, opBle, opDecEq, opDecLt, opDecLe] ++ natOpsK

/-- The operation of the kernel table named `c`. -/
def kernelOp? (c : Name) : Option NatOp := kernelOps.find? (·.name == c)

/-- The source value of a result: a literal or a `Bool` constructor (`none` for a `Decidable`
result, whose value depends on the arguments: `resExprA`). -/
def resExpr : NatRes → Option Expr
  | .nat n => some (.lit (.natVal n))
  | .bool b => some (.const (if b then ``Bool.true else ``Bool.false) List.nil)
  | .dec _ => none

/-- A saturated application of a constant of the kernel table. -/
def KernelFull (e : Expr) : Prop :=
  ∃ (c : Name) (us : List Level) (as : List Expr) (op : NatOp),
    e = mkAppN (.const c us) as.toArray ∧ kernelOp? c = some op ∧ as.length = op.ar

/-! ## The source semantics -/

/-- **The source evaluation of the kernel front at `nat := .machine`**: weak
call-by-value evaluation with Lean's kernel rules on literals for the operations of `kernelOps`
(`kernelConst`, `kernelOp`, `natZero`, `natSucc`); no δ for those constants (`delta`, `deltaRec`),
no constructor value of `Nat` (`ctor`), no congruence value of a saturated table application
(`appCong`). Reference: MetaRocq's `eval` (`P/PCUICWcbvEval.v:231`), with the primitive
operations as MetaRocq's `eval_prim`. The names `eval_…` in the comments of the rules are MetaRocq's,
and the line numbers without a file name are those of `P/PCUICWcbvEval.v`. -/
inductive SrcEvalM (σ : EvalEnv) (C : Expr → Expr → Prop) : Expr → Expr → Prop
  /-- `eval_beta` (`MR P/PCUICWcbvEval.v:234`). -/
  | beta : ¬ ShortSpine σ (.app f a) → SrcEvalM σ C f (.lam n A b bi) → SrcEvalM σ C a a' →
      SrcEvalM σ C (b.instantiate1' a') v → SrcEvalM σ C (.app f a) v
  /-- `eval_zeta` (`:241`). -/
  | zeta : SrcEvalM σ C val val' → SrcEvalM σ C (b.instantiate1' val') v →
      SrcEvalM σ C (.letE n T val b nd) v
  /-- `eval_delta` (`:247`). -/
  | delta : kernelOp? c = none → σ.unfold? c = some (ci, body) →
      SrcEvalM σ C (Pure.instLevels ci.levelParams us body) v → SrcEvalM σ C (.const c us) v
  /-- A recursive definition, not a recognized `casesOn`, that the configuration
  erases through its compiled pre-definition `pre` (`EvalEnv.recPre?`), applied to as many
  arguments as `pre` has leading λs
  (at least one): the arguments evaluate to `vs`, the application of the constant to `vs` is
  convertible to that of `pre` (`C`; `SrcConv` in the statements), and the latter evaluates to
  `v`. Lean's code generator runs the definition so (`addAndCompilePartialRec`,
  `Lean/Elab/PreDefinition/Basic.lean:280`), and λ□ unfolds the emitted fixpoint at the first
  argument (`eval_fix`, `MR P/PCUICWcbvEval.v:273`). -/
  | deltaRec {as vs : List Expr} : kernelOp? c = none → findDecl σ.decls c = some ci →
      ci.isDefinition = true →
      σ.casesOn? c = none → σ.isAtom c = false → σ.axiomatized ci = false →
      σ.recPre? ci = some pre → 0 < lamArity pre → as.length = lamArity pre →
      as.length = vs.length →
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEvalM σ C a v) →
      C (mkAppN (.const c us) vs.toArray)
        (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) →
      SrcEvalM σ C (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v →
      SrcEvalM σ C (mkAppN (.const c us) as.toArray) v
  /-- `eval_atom` on inductive types (MetaRocq's `tInd`) and propositional constants (`:331`). -/
  | constAtom : σ.isAtom c = true → SrcEvalM σ C (.const c us) (.const c us)
  /-- A spine with an arity (`specialArity`) and missing arguments is its η-expansion, a
  λ. -/
  | eta {as : List Expr} : σ.etaSpine? c us as = some e' →
      SrcEvalM σ C (mkAppN (.const c us) as.toArray) e'
  /-- `eval_construct` (`:303`): a saturated constructor spine evaluates its arguments. -/
  | ctor {as vs : List Expr} : findDecl σ.decls c = some (.ctorInfo cv) → cv.induct ≠ ``Nat →
      as.length = cv.numParams + cv.numFields → as.length = vs.length →
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEvalM σ C a v) →
      SrcEvalM σ C (mkAppN (.const c us) as.toArray) (mkAppN (.const c us) vs.toArray)
  /-- `eval_iota` (`:253`): a saturated recognized `casesOn`; the major evaluates to a constructor
  value; the alternative of its constructor is applied to its fields. -/
  | casesIota {as : List Expr} : σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalM σ C m mv → CtorValue σ iv.name mv i fs →
      as[casesMajor iv + 1 + i]? = some alt → SrcEvalM σ C (mkAppN alt fs.toArray) v →
      SrcEvalM σ C (mkAppN (.const c us) as.toArray) v
  /-- `eval_iota` on a Nat literal major: `0` and `k+1`. -/
  | casesLitZero {as : List Expr} : σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalM σ C m (.lit (.natVal 0)) → as[casesMajor iv + 1]? = some alt → SrcEvalM σ C alt v →
      SrcEvalM σ C (mkAppN (.const c us) as.toArray) v
  | casesLitSucc {as : List Expr} : σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalM σ C m (.lit (.natVal (k + 1))) → as[casesMajor iv + 2]? = some alt →
      SrcEvalM σ C (.app alt (.lit (.natVal k))) v → SrcEvalM σ C (mkAppN (.const c us) as.toArray) v
  /-- `eval_iota` on a proof that is not a constructor (as λ□ `eval_iota_sing`,
  `MR E/EWcbvEval.v:162`, which the eraser applies at erasure time, `ErasesM.casesReduced`): a
  saturated recognized `casesOn` whose discriminant's sort is zero at its levels and whose inductive's
  only constructor `cn` has no field, on a major that evaluates to an atom spine (a theorem, an
  axiom, an opaque proof) whose declared statement is the type of `cn` at some parameters, continues
  with the alternative. Metalean: proof irrelevance at the statement makes the major `cn ps`, then
  ι. -/
  | casesProof {as ps : List Expr} : σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalM σ C m mv → AtomSpine σ mv →
      casesSortLevel iv us = some l → EvidentZero l = true → iv.ctors = [cn] → findDecl σ.decls cn = some (.ctorInfo cv) → cv.numFields = 0 →
      σ.spineType? mv = some st → ps.length = cv.numParams →
      piInst ps (Pure.instLevels cv.levelParams vs cv.type) = some st →
      as[casesMajor iv + 1]? = some alt → SrcEvalM σ C alt v →
      SrcEvalM σ C (mkAppN (.const c us) as.toArray) v
  /-- `Quot.mk α r a` evaluates its element, the type and the relation unevaluated (as
  `eval_construct` on the quotient's constructor). -/
  | quotMk : findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor → SrcEvalM σ C a a' →
      SrcEvalM σ C (mkAppN (.const c us) ([α, r, a] : List Expr).toArray) (mkAppN (.const c us) ([α, r, a'] : List Expr).toArray)
  /-- The quotient ι (Metalean's `quotIota`, `Syntax/Reduction.lean:74`: `Quot.lift f h (Quot.mk r a) ⤳ f
  a`) as `eval_beta`: `f` evaluates to a λ and `q` to `Quot.mk α' r' a`; the λ's body continues at
  the element `a`. The type, the relation, the result type and the compatibility proof are not
  evaluated. -/
  | quotLift : findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift →
      SrcEvalM σ C f (.lam x A b bi) → SrcEvalM σ C q (mkAppN (.const c' us') ([α', r', a] : List Expr).toArray) →
      findDecl σ.decls c' = some (.quotInfo qv') → qv'.kind = .ctor →
      SrcEvalM σ C (b.instantiate1' a) v →
      SrcEvalM σ C (mkAppN (.const c us) ([α, r, β, f, h, q] : List Expr).toArray) v
  /-- The recursor ι (Metalean's `WHRed.iota`, `Syntax/Reduction.lean:60`) under call by value, as the
  eraser's fixpoint computes it: a saturated recursor `T.rec` of a single inductive `T` without
  indices, whose induction hypotheses take no arguments (`recShape` of the recursor's type; a
  recursive field may precede other fields of its constructor), evaluates its minor premises and its
  major premise. The minor of a constructor whose induction hypotheses are not about its last
  fields is an atom (`SrcAtom`: Metalean permutes that constructor's fields and wraps its minor,
  Metalean's `Frontend.wrapCase`, so the minor itself is simulated without its typing). The major is a
  constructor value of `T`, a Nat literal read as its constructor form
(`natLitCtor`), and the value of its constructor's minor is
  applied to the fields and to the values `ihvs` of one induction hypothesis `T.rec ps ms mvs f` per
  recursive field `f` (`rfs`, in the order of the minor's induction hypotheses), at the values `mvs`
  of the minors. The induction hypotheses are evaluated before the minor is applied, as λ□
  evaluates the arguments of an application; the parameters and the motive are not
  evaluated. -/
  | recIota {ps ms mins mvs fs rfs ihvs : List Expr} : findDecl σ.decls c = some (.recInfo rv) →
      rv.all = [T] → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) → rv.numIndices = 0 →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalM σ C m mv) →
      (∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
        mi.ihs.map (fun h => (h.field, h.binders)) ≠
          (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
        SrcAtom m) →
      SrcEvalM σ C maj mj → CtorValue σ T (natLitCtor mj) k fs → minors[k]? = some mi →
      mvs[k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalM σ C (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalM σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalM σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  /-- The recursor ι of a block: `T.rec` of a member `T` of a block of inductive types
  without indices (`T` at position `j` of `rv.all`), whose induction hypotheses take no arguments
  and are about the last fields, applied to parameters, motives, minors and a major premise that
  evaluates to a constructor value of `T` (its `k`-th constructor, whose minor premise follows those
  of the members before `T`). The induction hypothesis of a recursive field `f` into the member
  `m` is `T_m.rec ps ms mvs f`. The recursors of the block's members are declarations, of the same
  block, that read the same minor premises and motives, and the block's members have the same
  sort, as Lean's kernel generates them. For a block of one type it is `recIota`. -/
  | recIotaMut {ps ms mins mvs fs rfs ihvs : List Expr} {ivs : List InductiveVal} {j : Nat} :
      findDecl σ.decls c = some (.recInfo rv) → T ∈ rv.all → c = mkRecName T →
      σ.recBlock? rv = some (ivs, cvs) → rv.numIndices = 0 → (∀ iv ∈ ivs, iv.numIndices = 0) →
      rv.all.idxOf? T = some j →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.all.length) →
      (∀ T' ∈ rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧
        rv'.all = rv.all ∧
        recShape rv'.numParams rv'.numMotives rv'.type (cvs.map (·.numFields)) =
          some (motives, minors)) →
      (∀ iv ∈ ivs, ∀ iv' ∈ ivs,
        (arityShape iv.type).map Prod.snd = (arityShape iv'.type).map Prod.snd) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalM σ C m mv) →
      SrcEvalM σ C maj mj → CtorValue σ T (natLitCtor mj) k fs →
      minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi →
      mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalM σ C (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalM σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalM σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  /-- The recursor ι of a nested block: a recursor `c` of the `j`-th motive of a block
  whose first type `T₀` has auxiliary types (`numNested ≠ 0`; `c` is `T.rec` of a type `T` of the
  block or the recursor `T₀.rec_i` of an auxiliary type, `blockRecName`). The recursors of the
  block's motives (`blockRecs?`) have the same types of the block, counts and shape (`recShape`
  at the field counts of their rules, in order), no indices, and induction hypotheses without
  arguments about the last fields. Applied to parameters, motives, minors and a major premise,
  it evaluates the minors and the major; the major is a value of the constructor of the `k`-th
  rule of `c` (`RuleValue`, a constructor of the container for an auxiliary type), whose minor
  follows those of the rules of the recursors before `c`; the value of that minor is applied to
  the fields and to the values of the induction hypotheses, the hypothesis of a field into the
  motive `m` being the recursor of `m` applied to `ps ms mvs f`. As `recIotaMut`, with the
  constructors and field counts read from the recursors' rules (`RecursorRule`). -/
  | recIotaNested {ps ms mins mvs fs rfs ihvs : List Expr} {rvs : List RecursorVal}
      {Ts : List Name} {j k : Nat} :
      findDecl σ.decls c = some (.recInfo rv) → rv.all = T₀ :: Ts → σ.indOf? T₀ = some iv₀ →
      iv₀.numNested ≠ 0 → rv.numMotives = rv.all.length + iv₀.numNested →
      σ.blockRecs? rv = some rvs → rvs[j]? = some rv →
      c = blockRecName rv.all j → rv.numIndices = 0 →
      (∀ r ∈ rvs, r.all = rv.all ∧ r.numParams = rv.numParams ∧ r.numMotives = rv.numMotives ∧
        r.numMinors = rv.numMinors ∧ r.numIndices = 0 ∧
        recShape r.numParams r.numMotives r.type ((rvs.flatMap (·.rules)).map (·.nfields)) =
          some (motives, minors)) →
      (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.numMotives) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalM σ C m mv) →
      SrcEvalM σ C maj mj → rv.rules[k]? = some rl → RuleValue σ rl mj fs →
      minors[((rvs.take j).map (·.rules.length)).sum + k]? = some mi →
      mvs[((rvs.take j).map (·.rules.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalM σ C (mkAppN (.const (blockRecName rv.all h.member) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalM σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEvalM σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  /-- `eval_proj` (`:264`). -/
  | proj : SrcEvalM σ C e m → CtorValue σ S m 0 fs → fs[i]? = some a → SrcEvalM σ C (.proj S i e) a
  /-- `eval_proj` on a proof that is not a constructor (λ□ `eval_proj_prop`, `MR E/EWcbvEval.v:238`):
  the projection of a `Prop` inductive out of a neutral proof is a neutral proof (`PropProj`). -/
  | projProp : σ.propInd S = true → SrcEvalM σ C e m → (AtomSpine σ m ∨ PropProj σ m) →
      SrcEvalM σ C (.proj S i e) (.proj S i m)
  /-- Nat literals are values (`eval_atom` on primitive values). -/
  | lit : SrcEvalM σ C (.lit (.natVal k)) (.lit (.natVal k))
  /-- `eval_app_cong` (`:311`). -/
  | appCong : ¬ ShortSpine σ (.app f a) → ¬ KernelFull (.app f a) → SrcEvalM σ C f f' → ¬ BlocksCong σ f' → SrcEvalM σ C a a' →
      SrcEvalM σ C (.app f a) (.app f' a')
  /-- Metadata is transparent. -/
  | mdata : SrcEvalM σ C e v → SrcEvalM σ C (.mdata d e) v
  /-- `eval_atom` (`:331`) on λ, sort, Π. -/
  | atom : SrcAtom e → SrcEvalM σ C e e

  /-- A constant of the kernel table (`kernelOp?`) is a value, as an axiom of the realizer in λ□
  (`LBEvalS.axConst`); it has no δ. -/
  | kernelConst : kernelOp? c = some op → SrcEvalM σ C (.const c us) (.const c us)
  /-- **The kernel's literal rule** (Lean's kernel reduces the operations of `kernelOps` on
  literals, `Nat` acceleration in `src/kernel/type_checker.cpp`, `reduce_nat`): a saturated
  application of a table constant whose arguments evaluate to literals evaluates to the result of
  the operation (`resExpr`: a literal or a `Bool` constructor). -/
  | kernelOp {as : List Expr} {xs : List Nat} : kernelOp? c = some op → as.length = op.ar →
      as.length = xs.length →
      (∀ (i : Nat) a x, as[i]? = some a → xs[i]? = some x → SrcEvalM σ C a (.lit (.natVal x))) →
      resExpr (op.f xs) = some v → SrcEvalM σ C (mkAppN (.const c us) as.toArray) v
  /-- `Nat.zero` is the literal `0` (the kernel's `Nat.zero ≡ 0`). -/
  | natZero : SrcEvalM σ C (.const ``Nat.zero us) (.lit (.natVal 0))
  /-- `Nat.succ` on a literal is the next literal (the kernel's literal rule for `Nat.succ`). -/
  | natSucc : SrcEvalM σ C a (.lit (.natVal k)) →
      SrcEvalM σ C (.app (.const ``Nat.succ us) a) (.lit (.natVal (k + 1)))

/-- **The source value `v` is the number `n`**: a literal (the values of type `Nat` under
`SrcEvalM` are literals: `natZero`, `natSucc`, `kernelOp`). The environment is an argument so that
a later representation of numbers (a structure of limbs) can be added without changing the
statements. Counterpart: none (CertiRocq and MetaRocq observe first-order values, MetaRocq's
`firstorder_value`, `E/ErasureCorrectness.v`). -/
def IsNum (_σ : EvalEnv) (v : Expr) (n : Nat) : Prop := v = .lit (.natVal n)

/-! ## The per-operation lemma -/

/-- **The per-operation lemma** of the kernel table in the Metalean environment `E`: a saturated
application of a table constant to literals is definitionally equal, at each of its types, to the
result of the operation (`E ⊢ op (lit x) (lit y) ≡ lit (o.f x y)`). It extends the
subject-reduction conjunct of `erase_correct` to the rule `SrcEvalM.kernelOp`. It is a property
of `E`: it holds when the table constants of `E` are the translations of Lean's definitions, and
fails when `E` declares a table name as an axiom (no δ in Metalean, no literal rule). -/
def KernelOpsDefeq {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) :
    Prop :=
  ∀ {c : Name} {us : List Level} {op : NatOp} {xs : List Nat} {v : Expr}
    {t : Metalean.Expr ζ lps.length 0} {T : Metalean.Expr ζ lps.length 0},
    kernelOp? c = some op → xs.length = op.ar → resExpr (op.f xs) = some v →
    TrM E B lps .nil [] (mkAppN (.const c us) (xs.map fun x => Expr.lit (.natVal x)).toArray) t →
    E[.nil] ⊢ t : T → ∃ t', TrM E B lps .nil [] v t' ∧ E[.nil] ⊢ t ≡ t' : T

/-! ## The erasure relation at `nat := .machine` -/

/-- `c a b` for the axiom `c` (`AsmNat.app2`, by `rfl`). -/
def app2K (c : Name) (a b : LBTerm) : LBTerm := .app (.app (.const (toKername c)) a) b

/-- The `.machine` erasure of `Nat.casesOn`: `let n := d in case Bool (Nat.beq n 0)
[s (Nat.sub n 1), z]`, with the branches `z`, `s` as they stand under the `let`
(`visitCasesOn`, `LeanToLambdaBox/Erasure.lean:1338`). -/
def casesNatT (nn : BinderName) (d z s : LBTerm) : LBTerm :=
  .letIn nn d (.case (boolInd, 0) (app2K ``Nat.beq (.bvar 0) (primN 0))
    [([], .app s (app2K ``Nat.sub (.bvar 0) (primN 1))), ([], z)])

mutual
/-- The erasure relation. `σ` gives the atoms (erased only to `□`), the constructors and the
recognized `casesOn` constants. Constructor and `casesOn` spines are erased as a whole (λ□
`construct` applied to parameters, fields and extra arguments; λ□ `case` on the major with one
alternative per constructor, applied to the extra arguments); spines with fewer arguments than
the arity erase as their η-expansion; a `casesOn` on a one-constructor inductive with
erasable fields may erase as its reduced form (`casesReduced`, as the eraser emits it when the
discriminant's sort may be zero). `Quot.mk α r a` erases as its element and `Quot.lift α r β f h q`
as `f` applied to `q`. A recursor spine erases as the fixpoint of its block over its
let-bound minors, as the eraser emits it, or with closed minors substituted (`recLet`,
`recFix`). A constant erased through its compiled pre-definition erases as a λ□ constant (`const`) or
as its fixpoint (`constFix`), and a recursive call inside the fixpoint body as the fix variable
(`fixVar`). Constructors of `Prop` inductives and eliminations of
inductives that are not subsingletons have no rule but `box`, as in MetaRocq. Reference: MetaRocq's
`erases` (`E/Extract.v:88`). The names `erases_…` in the comments of the rules are MetaRocq's, and
the line numbers without a file name are those of `E/Extract.v`. -/
inductive ErasesM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) : {n : Nat} → Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n → Expr →
    LBTerm → Prop
  /-- `erases_tRel` (`MR E/Extract.v:89`). -/
  | bvar : ErasesM E B lps σ Γ Δ (.bvar i) (.bvar i)
  /-- `erases_tVar` (`:90`), the traversal's free variables. -/
  | fvar : ErasesM E B lps σ Γ Δ (.fvar x) (.fvar x)
  /-- `erases_tLambda` (`:93`); the binder's translation is a type (lean4lean's `TrExprS.lam`
  requires `IsType` likewise). -/
  | lam : TrM E B lps Γ Δ A A' → E[Γ] ⊢ A' typ → ErasesM E B lps σ (Γ.snoc A') (Δ.pushLam none) b b' →
      ErasesM E B lps σ Γ Δ (.lam x A b bi) (.lambda (binderNameOf x) b')
  /-- `erases_tLetIn` (`:96`); the value's translation is typed (lean4lean's `TrExprS.letE`
  requires `HasType` likewise). -/
  | letE : TrM E B lps Γ Δ v v₀ → (∃ T, E[Γ] ⊢ v₀ : T) → ErasesM E B lps σ Γ Δ v v' →
      ErasesM E B lps σ Γ ((none, .vlet v₀) :: Δ) b b' →
      ErasesM E B lps σ Γ Δ (.letE x T v b nd) (.letIn (binderNameOf x) v' b')
  /-- `erases_tApp` (`:101`), heads other than constructors and `casesOn`. -/
  | app : ¬ SpecialSpine σ f → ErasesM E B lps σ Γ Δ f f' → ErasesM E B lps σ Γ Δ a a' →
      ErasesM E B lps σ Γ Δ (.app f a) (.app f' a')
  /-- `erases_tConst` (`:104`), for constants that are neither atoms nor special nor recursors. -/
  | const : σ.isAtom c = false → specialArity σ c = none →
      (∀ rv, findDecl σ.decls c ≠ some (.recInfo rv)) →
      ErasesM E B lps σ Γ Δ (.const c us) (.const (toKername c))
  /-- Inside the fixpoint body of a constant erased through its compiled pre-definition, a
  recursive call: the constant erases to the fix variable `x` (`visitConst`,
  `LeanToLambdaBox/Erasure.lean:940`), a fix-variable local of `Δ` (`MLDecl.vfix`) that stands
  for the constant's translation at the call's levels; `mkDef` abstracts it. -/
  | fixVar {t : Metalean.Expr ζ lps.length n} :
      σ.isAtom c = false → TrM E B lps Γ Δ (.const c us) t → Δ.findFix x = some t →
      ErasesM E B lps σ Γ Δ (.const c us) (.fvar x)
  /-- A definition, not a recognized `casesOn`, erased through its compiled pre-definition `pre`,
  as its λ□ fixpoint (the form the unfolding of MetaRocq's `tFix` substitutes for the recursive calls): one
  definition for each member of the block `ms` of `c` (`FixBlock`; one member for a definition that is
  alone in its block), named after it, recursive-argument index 0, whose body abstracts the fix
  variables of the block from an erasure of the member's pre-definition at the constant's levels `us`,
  in which the fix variable of a member stands for the member's translation (`fixCtx`); the fixpoint is
  closed, without free variables. Reference: `erases_tFix` (`MR E/Extract.v:122`). -/
  | constFix {ms : List (FixMember ζ lps.length)} {i : Nat} {m : FixMember ζ lps.length} :
      findDecl σ.decls c = some ci → ci.isDefinition = true → σ.casesOn? c = none →
      σ.isAtom c = false → σ.axiomatized ci = false → σ.recPre? ci = some pre →
      FixBlock E B lps σ ci.levelParams us ms → ms[i]? = some m → m.name = c →
      (∀ m' ∈ ms, ErasesM E B lps σ .nil (fixCtx ms) (Pure.instLevels ci.levelParams us m'.pre) m'.b) →
      closedn 0 (.fix (fixDefs ms) i) = true → (∀ y, hasFVar y (.fix (fixDefs ms) i) = false) →
      ErasesM E B lps σ Γ Δ (.const c us) (.fix (fixDefs ms) i)
  /-- `erases_tConstruct` (`:106`, `~~ isPropositional`) under applications, with the
  parameters. -/
  | ctor {as : List Expr} {as' : List LBTerm} :
      findDecl σ.decls c = some (.ctorInfo cv) → cv.induct ≠ ``Nat → ¬ PropInductive E B cv.induct →
      IndIdOf σ cv.induct = some iid →
      cv.numParams + cv.numFields ≤ as.length → as.length = as'.length →
      (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → ErasesM E B lps σ Γ Δ a a') →
      ErasesM E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) (mkApps (.construct iid cv.cidx []) as')
  /-- `erases_tCase` (`:111`, `Subsingleton`): `casesOn` with at least its arity, not reduced at
  erasure time (`CasesReduced`); parameters, motive and indices are dropped; alternatives under their
  fields' binders. -/
  | cases {pre alts extra : List Expr} {brs : List (List BinderName × LBTerm)} {extra' : List LBTerm} :
      σ.casesOn? c = some iv → iv.name ≠ ``Nat → ¬ CasesReduced iv us → Subsingleton E B iv.name →
      IndIdOf σ iv.name = some iid →
      pre.length = casesMajor iv → alts.length = iv.ctors.length →
      ErasesM E B lps σ Γ Δ maj maj' →
      brs.length = alts.length → (∀ (i : Nat) cn, iv.ctors[i]? = some cn → (ctorFields σ cn).isSome) →
      (∀ (i : Nat) cn alt br k, iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields σ cn = some k → ErasesAltM E B lps σ Γ Δ k alt br) →
      extra.length = extra'.length →
      (∀ (i : Nat) a a', extra[i]? = some a → extra'[i]? = some a' → ErasesM E B lps σ Γ Δ a a') →
      ErasesM E B lps σ Γ Δ (mkAppN (.const c us) (pre ++ [maj] ++ alts ++ extra).toArray)
        (mkApps (.case (iid, iv.numParams) maj' brs) extra')
  /-- The reduced form of a `casesOn` on a one-constructor inductive whose fields are erasable
  (`FieldsErasable`): the erased alternative applied to `□` for each field and to the extra
  arguments; the discriminant is not erased (`visitCases`, `LeanToLambdaBox/Erasure.lean:870`;
  `eval_iota_sing`, `MR E/EWcbvEval.v:162`, at erasure time). The eraser emits it exactly when
  `CasesReduced` (the discriminant's sort may be zero); the rule does not read the `casesOn`'s
  levels, so it is stable under universe instantiation. Constructors with
  index fields are not modelled (excluded from the fragment by `Erasure.collectDeps`). -/
  | casesReduced {pre extra : List Expr} {extra' : List LBTerm} :
      σ.casesOn? c = some iv → FieldsErasable E B iv.name →
      iv.ctors = [cn] → findDecl σ.decls cn = some (.ctorInfo cv) →
      (indexFields cv.numParams cv.type).all (·.isNone) = true →
      pre.length = casesMajor iv → ErasesM E B lps σ Γ Δ alt alt' →
      extra.length = extra'.length →
      (∀ (i : Nat) a a', extra[i]? = some a → extra'[i]? = some a' → ErasesM E B lps σ Γ Δ a a') →
      ErasesM E B lps σ Γ Δ (mkAppN (.const c us) (pre ++ [maj] ++ [alt] ++ extra).toArray)
        (mkApps alt' (List.replicate cv.numFields .box ++ extra'))
  /-- A spine with an arity (`specialArity`) and missing arguments erases as its η-expansion
  (`EvalEnv.etaSpine?`; `withAppEtaToMinArity`). -/
  | eta {as : List Expr} : σ.etaSpine? c us as = some e' → ErasesM E B lps σ Γ Δ e' t →
      ErasesM E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) t
  /-- `erases_tProj` (`:118`, `Subsingleton`), on a structure whose block is in `Prop` or whose
  declared sort is never zero: a block whose level may be both `0` and not `0` (sort `Sort u`) is
  not propositional in λ□, while its projection out of a proof erased to `□` would need λ□'s
  `projProp` (the `casesOn` counterpart is `¬ CasesReduced`). -/
  | proj : Subsingleton E B S → IndIdOf σ S = some iid → findDecl σ.decls S = some (.inductInfo iv) →
      (PropInductive E B S ∨ ∃ n u, arityShape iv.type = some (n, u) ∧ u.isNeverZero = true) →
      ErasesM E B lps σ Γ Δ e e' →
      ErasesM E B lps σ Γ Δ (.proj S i e) (.proj ⟨iid, iv.numParams, i⟩ e')
  /-- A `Nat` literal at most `machineMaxLiteral` under `nat := .machine` (`visitLiteral`,
  `LeanToLambdaBox/Erasure.lean:1039`): the `primInt` of the literal. -/
  | litSmall : k ≤ Erasure.machineMaxLiteral → ErasesM E B lps σ Γ Δ (.lit (.natVal k)) (primN k)
  /-- A `Nat` literal above `machineMaxLiteral`: the erasure of its limb split
  (`Erasure.natLimbSplit`, `Nat.add (Nat.shiftLeft hi 62) lo`), which λ□ evaluates through the
  realised axioms (`visitLiteral`, `LeanToLambdaBox/Erasure.lean:1042`). -/
  | litBig : Erasure.machineMaxLiteral < k → ErasesM E B lps σ Γ Δ (Erasure.natLimbSplit k) t →
      ErasesM E B lps σ Γ Δ (.lit (.natVal k)) t
  /-- A `Nat` literal erases to its λ□ value `enc k` (a `primInt` up to `smallMax`, a λ over the
  limbs above): the erasure of a literal value. It coincides with `litSmall` up to `smallMax`;
  above, the eraser emits the limb split (`litBig`), whose λ□ value is `enc k`. -/
  | litVal : ErasesM E B lps σ Γ Δ (.lit (.natVal k)) (enc k)
  /-- `Nat.zero` erases as the literal `0` (`visitConstructor`,
  `LeanToLambdaBox/Erasure.lean:1205`). -/
  | natZero : ErasesM E B lps σ Γ Δ (.const ``Nat.zero us) (primN 0)
  /-- `Nat.succ a` erases as `Nat.add a 1` (`visitConstructor`,
  `LeanToLambdaBox/Erasure.lean:1209`). -/
  | natSucc : ErasesM E B lps σ Γ Δ a a' →
      ErasesM E B lps σ Γ Δ (.app (.const ``Nat.succ us) a) (app2K ``Nat.add a' (primN 1))
  /-- `Nat.casesOn motive d z s` (with extra arguments) erases as
  `let n := d in case Bool (Nat.beq n 0) [s (Nat.sub n 1), z]`, the alternatives under the `let`
  (`visitCasesOn`, `LeanToLambdaBox/Erasure.lean:1338`). -/
  | casesNat {extra : List Expr} {extra' : List LBTerm} :
      σ.casesOn? c = some iv → iv.name = ``Nat → ErasesM E B lps σ Γ Δ d d' →
      ErasesM E B lps σ Γ Δ z z' → ErasesM E B lps σ Γ Δ s s' → extra.length = extra'.length →
      (∀ (i : Nat) a a', extra[i]? = some a → extra'[i]? = some a' →
        ErasesM E B lps σ Γ Δ a a') →
      ErasesM E B lps σ Γ Δ (mkAppN (.const c us) ([mot, d, z, s] ++ extra).toArray)
        (mkApps (casesNatT nn d' (lbLift 1 0 z') (lbLift 1 0 s')) extra')
  /-- `Nat.rec` stays a λ□ constant (`recStaysConstant`, `ensureNatRecMachine`,
  `LeanToLambdaBox/Erasure.lean:682`), applied to the erased arguments. -/
  | natRec {as : List Expr} {as' : List LBTerm} :
      findDecl σ.decls c = some (.recInfo rv) → rv.all = [``Nat] → as.length = as'.length →
      (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → ErasesM E B lps σ Γ Δ a a') →
      ErasesM E B lps σ Γ Δ (mkAppN (.const c us) as.toArray)
        (mkApps (.const (toKername ``Nat.rec)) as')
  /-- `Quot.mk α r a` with at least its three arguments: the erasure of the element applied to the
  extra arguments; a quotient is represented by its elements, as in Lean's code generator
  (`visitConstApp`, `LeanToLambdaBox/Erasure.lean:949`). -/
  | quotMk {extra : List Expr} {extra' : List LBTerm} :
      findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor → ErasesM E B lps σ Γ Δ a a' →
      extra.length = extra'.length →
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' → ErasesM E B lps σ Γ Δ x x') →
      ErasesM E B lps σ Γ Δ (mkAppN (.const c us) ([α, r, a] ++ extra).toArray) (mkApps a' extra')
  /-- `Quot.lift α r β f h q` with at least its six arguments: the erasure of `f` applied to that of
  `q` and to the extra arguments (`visitConstApp`, `LeanToLambdaBox/Erasure.lean:953`). -/
  | quotLift {extra : List Expr} {extra' : List LBTerm} :
      findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift → ErasesM E B lps σ Γ Δ f f' →
      ErasesM E B lps σ Γ Δ q q' → extra.length = extra'.length →
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' → ErasesM E B lps σ Γ Δ x x') →
      ErasesM E B lps σ Γ Δ (mkAppN (.const c us) ([α, r, β, f, h, q] ++ extra).toArray)
        (mkApps f' (q' :: extra'))
  /-- A recursor applied to its parameters, motives, minor premises, indices and major premise and
  to extra arguments, as `visitRec` erases it (`LeanToLambdaBox/Erasure.lean:971`): the erased
  minors let-bound in order (`recLets`) around the block's fixpoint (`RecFixOf`) applied to the erased
  indices and major premise, the whole applied to the erased extra arguments; the parameters and
  motives are dropped. -/
  | recLet {ps ms mins is extra : List Expr} {mins' is' extra' : List LBTerm} :
      findDecl σ.decls c = some (.recInfo rv) → rv.all ≠ [``Nat] → RecFixOf E B σ rv us minors F →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      is.length = rv.numIndices → mins.length = mins'.length →
      (∀ (i : Nat) x x', mins[i]? = some x → mins'[i]? = some x' → ErasesM E B lps σ Γ Δ x x') →
      is.length = is'.length →
      (∀ (i : Nat) x x', is[i]? = some x → is'[i]? = some x' → ErasesM E B lps σ Γ Δ x x') →
      ErasesM E B lps σ Γ Δ maj maj' → extra.length = extra'.length →
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' → ErasesM E B lps σ Γ Δ x x') →
      ErasesM E B lps σ Γ Δ (mkAppN (.const c us) (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).toArray)
        (mkApps (recLets 0 (mins'.zip minors)
          (mkApps F ((is' ++ [maj']).map (lbLift rv.numMinors 0)))) extra')
  /-- A recursor application whose minor premises are erased to closed λ□ values, which the λ□
  evaluation of `recLet`'s bindings substitutes into the fixpoint: the fixpoint with the erased
  minors substituted, applied to the erased indices, major premise and extra arguments. It is the
  form of the induction hypotheses in the λ□ unfolding of the fixpoint. -/
  | recFix {ps ms mins is extra : List Expr} {ws is' extra' : List LBTerm} :
      findDecl σ.decls c = some (.recInfo rv) → rv.all ≠ [``Nat] → RecFixOf E B σ rv us minors F →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      is.length = rv.numIndices → mins.length = ws.length →
      (∀ (i : Nat) x x', mins[i]? = some x → ws[i]? = some x' → ErasesM E B lps σ Γ Δ x x') →
      (∀ w ∈ ws, closedn 0 w = true ∧ (∀ x, hasFVar x w = false) ∧ LBFixed w) →
      is.length = is'.length →
      (∀ (i : Nat) x x', is[i]? = some x → is'[i]? = some x' → ErasesM E B lps σ Γ Δ x x') →
      ErasesM E B lps σ Γ Δ maj maj' → extra.length = extra'.length →
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' → ErasesM E B lps σ Γ Δ x x') →
      ErasesM E B lps σ Γ Δ (mkAppN (.const c us) (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).toArray)
        (mkApps (substl ws.reverse F) (is' ++ [maj'] ++ extra'))
  /-- Metadata is transparent. -/
  | mdata : ErasesM E B lps σ Γ Δ e e' → ErasesM E B lps σ Γ Δ (.mdata d e) e'
  /-- `erases_box` (`:140`). -/
  | box : ErasableS E B lps Γ Δ e → ErasesM E B lps σ Γ Δ e .box

/-- A `casesOn` alternative erased under its `k` field binders: leading λs are peeled, missing
ones η-introduced (`lambdaOrIntroToArity`, `LeanToLambdaBox/Erasure.lean:592`). A λ may also be
η-introduced (`intro` has no shape premise): its branch is then a λ□ β-redex of the peeled one, and
the relation is closed under substituting a λ for an alternative that is a variable. Reference: the
branches of MetaRocq's `erases_tCase` (`E/Extract.v:111`). -/
inductive ErasesAltM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) : {n : Nat} → Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n → Nat →
    Expr → List BinderName × LBTerm → Prop
  | done : ErasesM E B lps σ Γ Δ e t → ErasesAltM E B lps σ Γ Δ 0 e ([], t)
  | lam : TrM E B lps Γ Δ A A' → E[Γ] ⊢ A' typ →
      ErasesAltM E B lps σ (Γ.snoc A') (Δ.pushLam none) k b (ns, t) →
      ErasesAltM E B lps σ Γ Δ (k + 1) (.lam x A b bi) (binderNameOf x :: ns, t)
  | intro : TrM E B lps Γ Δ e e' →
      E[Γ] ⊢ e' : .forallE A' B'' →
      ErasesAltM E B lps σ (Γ.snoc A') (Δ.pushLam none) k (.app (e.liftLooseBVars' 0 1) (.bvar 0))
        (ns, t) →
      ErasesAltM E B lps σ Γ Δ (k + 1) e (nm :: ns, t)
end

/-- A constant's λ□ body erases its Lean value: none for declarations without value and for
remapped externs; for a definition erased through its compiled pre-definition `pre`
(`EvalEnv.recPre?`), the λ□ fixpoint of its block `ms` (`FixBlock`), with one definition for each
member, recursive-argument index 0, whose body abstracts the fix variables of the block from an
erasure of the member's pre-definition, in which the fix variable of a member is a local
(`MLDecl.vfix`) standing for the member's translation at the block's level parameters, closed and
without free variables (`visitMutual`, `LeanToLambdaBox/Erasure.lean:1269`); an erasure of the value
otherwise. Reference: MetaRocq's
`erases_constant_body` (`E/Extract.v:264`). -/
def ErasesDeclM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv)
    (ci : ConstantInfo) (cb : ConstantBody) : Prop :=
  match ci.value? (allowOpaque := true) with
  | none => cb.cst_body = none
  | some v => (σ.axiomatized ci = true ∧ cb.cst_body = none) ∨
    (σ.axiomatized ci = false ∧ σ.recPre? ci = none ∧ ∃ b', cb.cst_body = some b' ∧
      ErasesM E B ci.levelParams σ .nil [] v b') ∨
    (σ.axiomatized ci = false ∧ ∃ (pre : Expr) (ms : List (FixMember ζ ci.levelParams.length)) (i : Nat)
      (m : FixMember ζ ci.levelParams.length), σ.recPre? ci = some pre ∧
      cb.cst_body = some (.fix (fixDefs ms) i) ∧
      FixBlock E B ci.levelParams σ ci.levelParams (ci.levelParams.map .param) ms ∧
      ms[i]? = some m ∧ m.name = ci.name ∧
      (∀ m' ∈ ms, ErasesM E B ci.levelParams σ .nil (fixCtx ms) m'.pre m'.b) ∧
      closedn 0 (.fix (fixDefs ms) i) = true ∧ ∀ y, hasFVar y (.fix (fixDefs ms) i) = false)

/-- The λ□ environment contains erasures of the erased term's dependencies, transitively, incl.
the inductive blocks of its constructors, cases and projections. Reference: MetaRocq's
`erases_deps` (`E/Extract.v:306`). The names `erases_deps_…` in the comments of the rules are
MetaRocq's, with their lines in that file. -/
inductive ErasesDepsM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv)
    (lenv : GlobalDeclarations) : LBTerm → Prop
  | box : ErasesDepsM E B σ lenv .box
  | bvar : ErasesDepsM E B σ lenv (.bvar i)
  | fvar : ErasesDepsM E B σ lenv (.fvar x)
  | lambda : ErasesDepsM E B σ lenv b → ErasesDepsM E B σ lenv (.lambda na b)
  | letIn : ErasesDepsM E B σ lenv v → ErasesDepsM E B σ lenv b →
      ErasesDepsM E B σ lenv (.letIn na v b)
  | app : ErasesDepsM E B σ lenv f → ErasesDepsM E B σ lenv a → ErasesDepsM E B σ lenv (.app f a)
  /-- `erases_deps_tConst` (`:324`), indexed by the source constant. -/
  | const : findDecl σ.decls c = some ci → lookupConst lenv (toKername c) = some cb →
      ErasesDeclM E B σ ci cb → (∀ b, cb.cst_body = some b → ErasesDepsM E B σ lenv b) →
      ErasesDepsM E B σ lenv (.const (toKername c))
  /-- `erases_deps_tConstruct` (`:329`). -/
  | construct : IndIdOf σ T = some iid → ErasesInd E B σ lenv T →
      (∀ a ∈ args, ErasesDepsM E B σ lenv a) → ErasesDepsM E B σ lenv (.construct iid c args)
  /-- `erases_deps_tCase` (`:334`). -/
  | case : IndIdOf σ T = some iid → ErasesInd E B σ lenv T → ErasesDepsM E B σ lenv d →
      (∀ br ∈ brs, ErasesDepsM E B σ lenv br.2) → ErasesDepsM E B σ lenv (.case (iid, np) d brs)
  /-- `erases_deps_tProj` (`:343`). -/
  | proj : IndIdOf σ T = some p.indType → ErasesInd E B σ lenv T → ErasesDepsM E B σ lenv d →
      ErasesDepsM E B σ lenv (.proj p d)
  /-- `erases_deps_tFix` (`:352`). -/
  | fix : (∀ d ∈ defs, ErasesDepsM E B σ lenv d.body) → ErasesDepsM E B σ lenv (.fix defs i)
  /-- A primitive value (the `primInt`s of `enc`). -/
  | prim : ErasesDepsM E B σ lenv (.prim p)
  /-- The λ□ constant `Nat.rec` of the `.machine` erasure, with body `natRecMachineBody` over the
  axioms `Nat.beq` and `Nat.sub` and the inductive `Bool` (`addNatRecMachine`,
  `LeanToLambdaBox/Erasure.lean:670`). -/
  | natRec : lookupConst lenv (toKername ``Nat.rec) =
        some ⟨some (Erasure.natRecMachineBody (toKername ``Nat.beq) (toKername ``Nat.sub) bid)⟩ →
      IndIdOf σ ``Bool = some bid → ErasesInd E B σ lenv ``Bool →
      lookupConst lenv (toKername ``Nat.beq) = some ⟨none⟩ →
      lookupConst lenv (toKername ``Nat.sub) = some ⟨none⟩ →
      ErasesDepsM E B σ lenv (.const (toKername ``Nat.rec))


end Pipeline.Spec
