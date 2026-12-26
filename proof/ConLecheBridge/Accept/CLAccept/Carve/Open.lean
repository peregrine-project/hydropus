import CLAccept.Carve.Rules.Certs
import CLAccept.Carve.G3.Lit
import CLAccept.Carve.G3.ProofFast
import CLAccept.Carve.MathlibBase

/-!
# The open steps (`Open`)

The rules of `ConLeche.RulesG` (con-leche's `ConLeche.Rules` with the η rescue's guard,
`Install/RulesG/Rel.lean`) that the translation takes as hypotheses, one field each. Each
field is the rule read as an implication between instances of the motives: the rule's side
conditions verbatim, for each recursive premise the con-leche relation *and* its motive, and the
conclusion's motive. Each field is about one rule. They fall into these kinds:

* ι and its major-premise rescues (`red_iota`, `red_rescueK`, `red_rescueEta`, `red_rescueAnd`),
  the η of structures (`defeq_structEta`) and the unit-like structures (`unitLike_struct`):
  inductive types;
* the literal rule `red_natOp`; the four rules `Red.natLit`, `Red.natSucc`, `DefEq.natZero`,
  `DefEq.natSucc` are admissible under the binding invariant `natLits` (`NatLitB`: literals read
  as unary numerals), and so is `Red.strLit` (`NatLitB.str`: a bound `String` literal reads as its
  constructor form; `red_strLit_ml`);
* con-leche's syntactic proof test `DefEq.proofFast`: admissible under `proofHeads`
  (`ProofHeads`: constant and `fvar` heads whose datum is `Prop` translate to proofs;
  `G3/ProofFast.lean`).

The projection clause of `TrX` (`TrX.proj`) reads a projection through the bound
structure heads; `projB` (`ProjB`: their blocks are the environment's) gives `DefEq.refl`,
`Red.projArg` and `DefEq.proj` (`Proj/PEq.lean`, `Rules/Red.lean`, `Rules/DefEq.lean`), and the
two projection rules that compare con-leche's projection table with the bound structure,
`infer_proj` and `red_proj`, are fields. `red_rescueAnd`, `red_rescueEta` (whose reducts contain
`.proj`) and `defeq_structEta` (whose field premises compare with `.proj`) stay fields.
-/

namespace CLAccept

open ConLeche ConLeche.RulesG

variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : CBinds ζ) (lps : LvCtx) (env : Env)

structure Open : Prop where
  red_natOp : ∀ {d : Nat} {c : Name} {a wa b wb r : Expr} {n₁ n₂ : Nat},
      c ∈ natBinOpNames →
      Red env d a wa → RedML E B lps d a wa → rawNatLit? wa = some n₁ →
      Red env d b wb → RedML E B lps d b wb → rawNatLit? wb = some n₂ →
      natOpResult c n₁ n₂ = some r →
      RedML E B lps d (.app (.app (.const c []) a) b) r
  red_iota : ∀ {d : Nat} {e : Expr} {c : Name} {us : List Level} {cv : ConstantVal}
      {mI rP : Nat} {isK : Bool} {rules : List RecRule} {major : Expr} {cj : Name}
      {usj : List Level} {cvj : ConstantVal} {cnP cnF : Nat} {induct : Name} {rl : RecRule}
      {residual : Expr} {c3 : Bool},
      e.getAppFn = .const c us →
      env.find? c = some (.recInfo cv mI rP isK rules) →
      e.getAppArgs.length = mI + 1 →
      us.length = cv.levelParams.length →
      Red env d (e.getAppArgs.getD mI (.bvar 0)) major →
      RedML E B lps d (e.getAppArgs.getD mI (.bvar 0)) major →
      major.getAppFn = .const cj usj →
      env.find? cj = some (.ctorInfo cvj cnP cnF induct) →
      rules.find? (fun r' => r'.ctor == cj) = some rl →
      major.getAppArgs.length = cnP + rl.nfields →
      IotaCaseS env isK induct (recFireComparands rl cnP cv.levelParams us cvj.levelParams
        e.getAppArgs rP).1 c3 →
      (c3 = true →
        Level.isEquivList usj
          (recFireComparands rl cnP cv.levelParams us cvj.levelParams
            e.getAppArgs rP).1 = some true) →
      (c3 = true →
        DefEqList env d (major.getAppArgs.take cnP)
          (recFireComparands rl cnP cv.levelParams us cvj.levelParams
            e.getAppArgs rP).2 ∧
        DefEqListML E B lps d (major.getAppArgs.take cnP)
          (recFireComparands rl cnP cv.levelParams us cvj.levelParams
            e.getAppArgs rP).2) →
      (Expr.peelPis e.getAppArgs.length
        (cv.type.instantiateLevelParams cv.levelParams us)).isSome = true →
      (c3 = true →
        CertsF env d (cvj.type.instantiateLevelParams cvj.levelParams usj)
          major.getAppArgs ∧
        CertsFML E B lps d (cvj.type.instantiateLevelParams cvj.levelParams usj)
          major.getAppArgs) →
      (c3 = true → mI ≠ rP →
        piResidual (cvj.type.instantiateLevelParams cvj.levelParams usj)
          major.getAppArgs = some residual) →
      (c3 = true → mI ≠ rP →
        DefEqList env d (residual.getAppArgs.drop cnP) ((e.getAppArgs.take mI).drop rP) ∧
        DefEqListML E B lps d (residual.getAppArgs.drop cnP) ((e.getAppArgs.take mI).drop rP)) →
      RedML E B lps d e
        (rl.iotaReduct cv.levelParams us rP (e.getAppArgs.take rP ++ major.getAppArgs.drop cnP))
  red_rescueK : ∀ {d : Nat} {major tm tmaj fab tf tp ttp : Expr} {v : Level} {recName : Name}
      {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rl : RecRule} {cvj : ConstantVal}
      {cnP cnF : Nat} {T : Name} {ust : List Level} {cvT : ConstantVal} {caps : IndCaps},
      env.find? recName = some (.recInfo cv mI rP isK [rl]) →
      isK = true →
      env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T) →
      env.find? T = some (.indInfo cvT caps) →
      Infer env .io d major tm → InferML E B lps .io d major tm →
      Red env d tm tmaj → RedML E B lps d tm tmaj →
      tmaj.getAppFn = .const T ust →
      cvj.levelParams.length = ust.length →
      cnP ≤ tmaj.getAppArgs.length →
      fab = Expr.mkAppN (.const rl.ctor ust) (tmaj.getAppArgs.take cnP) →
      fab.wscopedB d = true → fab.looseBVarsBounded 0 = true →
      fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true →
      Infer env .io d fab tf → InferML E B lps .io d fab tf →
      DefEq env d tmaj tf → DefEqML E B lps d tmaj tf →
      Infer env .io d major tp → InferML E B lps .io d major tp →
      Infer env .io d tp ttp → InferML E B lps .io d tp ttp →
      Red env d ttp (.sort v) → RedML E B lps d ttp (.sort v) →
      Level.isEquiv v .zero = some true →
      RedML E B lps d major fab
  red_rescueEta : ∀ {d : Nat} {major tm tmaj fab : Expr} {recName : Name}
      {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rl : RecRule} {cvj : ConstantVal}
      {cnP cnF : Nat} {T : Name} {ust : List Level} {cvT : ConstantVal}
      {caps : IndCaps} {tbl : ProjTable},
      env.find? recName = some (.recInfo cv mI rP isK [rl]) →
      env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T) →
      env.find? T = some (.indInfo cvT caps) →
      etaRescueTable? (env.findTable? T) rl.ctor cvj cvT caps = some tbl →
      Infer env .io d major tm → InferML E B lps .io d major tm →
      Red env d tm tmaj → RedML E B lps d tm tmaj →
      tmaj.getAppFn = .const T ust →
      tmaj.getAppArgs.length = tbl.numParams →
      ust.length = cvT.levelParams.length →
      fab = Expr.mkAppN (.const tbl.ctor ust)
        (etaFabArgsE T tmaj.getAppArgs major tbl.numFields) →
      fab.wscopedB d = true → fab.looseBVarsBounded 0 = true →
      fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true →
      EtaGuard env cvT caps ust →
      RedML E B lps d major fab
  red_rescueAnd : ∀ {d : Nat} {major tm tmaj fab tf tp ttp : Expr} {v : Level} {recName : Name}
      {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rl : RecRule} {cvj : ConstantVal}
      {cnP cnF : Nat} {ust : List Level} {cvT : ConstantVal} {caps : IndCaps},
      env.find? recName = some (.recInfo cv mI rP isK [rl]) →
      env.find? rl.ctor = some (.ctorInfo cvj cnP cnF andName) →
      env.find? andName = some (.indInfo cvT caps) →
      Infer env .io d major tm → InferML E B lps .io d major tm →
      Red env d tm tmaj → RedML E B lps d tm tmaj →
      tmaj.getAppFn = .const andName ust →
      tmaj.getAppArgs.length = cnP →
      cvj.levelParams.length = ust.length →
      andRescueSlots env rl.ctor cnP = true →
      fab = Expr.mkAppN (.const rl.ctor ust)
        (tmaj.getAppArgs ++ [.proj andName 0 major, .proj andName 1 major]) →
      fab.wscopedB d = true → fab.looseBVarsBounded 0 = true →
      fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true →
      Infer env .io d fab tf → InferML E B lps .io d fab tf →
      DefEq env d tmaj tf → DefEqML E B lps d tmaj tf →
      Infer env .io d major tp → InferML E B lps .io d major tp →
      Infer env .io d tp ttp → InferML E B lps .io d tp ttp →
      Red env d ttp (.sort v) → RedML E B lps d ttp (.sort v) →
      Level.isEquiv v .zero = some true →
      RedML E B lps d major fab
  /-- The binding reads `Nat` literals as unary numerals (`G3/Lit.lean`); gives `Red.natLit`,
  `Red.natSucc`, `DefEq.natZero`, `DefEq.natSucc`. -/
  natLits : NatLitB E B env
  /-- The bound structure heads are the environment's blocks (`Proj/PEq.lean`);
  gives `DefEq.refl`, `Red.projArg`, `DefEq.proj` with the projection clause of `TrX`. -/
  projB : ProjB E B
  /-- The heads of con-leche's proof test (`G3/ProofFast.lean`); gives `DefEq.proofFast`. -/
  proofHeads : ProofHeads E B lps env
  defeq_structEta : ∀ {d : Nat} {a b tb wtb : Expr} {c : Name} {us : List Level}
      {cvc : ConstantVal} {cnP cnF : Nat} {cT T : Name} {us' : List Level}
      {cvT : ConstantVal} {caps : IndCaps} {tbl : ProjTable},
      Infer env .io d b tb → InferML E B lps .io d b tb →
      Red env d tb wtb → RedML E B lps d tb wtb →
      a.getAppFn = .const c us →
      env.find? c = some (.ctorInfo cvc cnP cnF cT) →
      a.getAppArgs.length = cnP + cnF →
      wtb.getAppFn = .const T us' →
      env.find? T = some (.indInfo cvT caps) →
      env.findTable? T = some tbl →
      caps.eta = true → tbl.ctor = c →
      wtb.getAppArgs.length = tbl.numParams →
      us'.length = cvT.levelParams.length →
      cvc.levelParams = cvT.levelParams →
      Level.isEquivList us us' = some true →
      DefEqList env d (a.getAppArgs.take tbl.numParams) wtb.getAppArgs →
      DefEqListML E B lps d (a.getAppArgs.take tbl.numParams) wtb.getAppArgs →
      DefEqList env d (a.getAppArgs.drop tbl.numParams) (etaProjs T b tbl.numFields) →
      DefEqListML E B lps d (a.getAppArgs.drop tbl.numParams) (etaProjs T b tbl.numFields) →
      DefEqML E B lps d a b
  /-- **`Infer.proj`**: the projection table's result type `entry.typeAt` against
  the structure's `projType`. -/
  infer_proj : ∀ {g : Grade} {d : Nat} {sn : Name} {i : Nat} {pe tpe te : Expr}
      {us : List Level} {entry : ProjEntry},
      Infer env g d pe tpe → InferML E B lps g d pe tpe →
      Red env d tpe te → RedML E B lps d tpe te →
      te.getAppFn = .const sn us →
      env.findProj? sn i = some entry →
      te.getAppArgs.length = entry.numParams →
      us.length = entry.levelParams.length →
      ProjGuard env entry us →
      InferML E B lps g d (.proj sn i pe) (entry.typeAt us te.getAppArgs pe)
  /-- **`Red.proj`**: `proj_i (ctor p⃗ x⃗) ↦ x_i`, against Metalean's ι for
  projections (`IsStructure.projTerm_ctor`). -/
  red_proj : ∀ {d : Nat} {sn : Name} {i : Nat} {e : Expr} {entry : ProjEntry}
      {us : List Level} {cvC : ConstantVal} {nP nF : Nat} {induct : Name},
      env.findProj? sn i = some entry →
      e.getAppFn = .const entry.ctor us →
      i < entry.numFields →
      e.getAppArgs.length = entry.numParams + entry.numFields →
      us.length = entry.levelParams.length →
      env.find? entry.ctor = some (.ctorInfo cvC nP nF induct) →
      (Expr.peelPis e.getAppArgs.length
        (cvC.type.instantiateLevelParams cvC.levelParams us)).isSome = true →
      RedML E B lps d (.proj sn i e) (e.getAppArgs.getD (entry.numParams + i) (.bvar 0))
  unitLike_struct : ∀ {d n : Nat} {T w tele : Expr},
      Red env d T w → RedML E B lps d T w → unitLikeShape env w = some (tele, n) →
      UnitFields env d tele n → UnitFieldsML E B lps d tele n → UnitLikeML E B lps d T

end CLAccept
