import Front.Lcnf.CheckSweep
import LcnfProof.Checked

/-!
# The kernel declarations of an instance, quoted from the environment

The instances of the checked front (`Front/Lcnf/Instance*.lean`) evaluate a program in an
environment `decls := f.lcnf_decls ++ kdecls`: `f.lcnf_decls` are the inductives and constructors
that `#erase_lcnf_certify` quotes (`declsOf`), `kdecls` the other kernel declarations that the
semantics reads (definitions, matchers, recursors, the compiled pre-definitions `g._unsafe_rec`).

`#total_kdecls k f` defines `k : List ConstantInfo` as the declarations of `recClosure env #[f]`
(the constants reached from `f`'s type and value, closed under the pre-definitions,
`Front/Lcnf/CheckSweep.lean`) that are not among `declsOf`, in the order of the closure, each
quoted from the environment (`qCI`). The definition is a closed term of constructors, as the
printed lists of the LCNF front instances; the kernel evaluates the checks on it.
-/

open Lean Meta Elab Command Erasure Erasure.FromLCNF LcnfProof.Checked Front.Lcnf.Check

namespace LcnfProof.Total

def qHints : ReducibilityHints → Expr
  | .opaque => mkConst ``ReducibilityHints.opaque
  | .abbrev => mkConst ``ReducibilityHints.abbrev
  | .regular h => mkApp (mkConst ``ReducibilityHints.regular) (toExpr h)

def qSafety : DefinitionSafety → Expr
  | .unsafe => mkConst ``DefinitionSafety.unsafe
  | .safe => mkConst ``DefinitionSafety.safe
  | .partial => mkConst ``DefinitionSafety.partial

def qQuotKind : QuotKind → Expr
  | .type => mkConst ``QuotKind.type
  | .ctor => mkConst ``QuotKind.ctor
  | .lift => mkConst ``QuotKind.lift
  | .ind => mkConst ``QuotKind.ind

/-- Quote a declaration of any kind (`qConstInfo` quotes inductives and constructors). -/
def qCI : ConstantInfo → MetaM Expr
  | ci@(.inductInfo _) | ci@(.ctorInfo _) => qConstInfo ci
  | .defnInfo d => do
    let v := mkAppN (mkConst ``DefinitionVal.mk) #[← qCVal d.toConstantVal, ← qExpr d.value,
      qHints d.hints, qSafety d.safety, toExpr d.all]
    return mkApp (mkConst ``ConstantInfo.defnInfo) v
  | .thmInfo d => do
    let v := mkAppN (mkConst ``TheoremVal.mk) #[← qCVal d.toConstantVal, ← qExpr d.value,
      toExpr d.all]
    return mkApp (mkConst ``ConstantInfo.thmInfo) v
  | .opaqueInfo d => do
    let v := mkAppN (mkConst ``OpaqueVal.mk) #[← qCVal d.toConstantVal, ← qExpr d.value,
      toExpr d.isUnsafe, toExpr d.all]
    return mkApp (mkConst ``ConstantInfo.opaqueInfo) v
  | .axiomInfo d => do
    let v := mkAppN (mkConst ``AxiomVal.mk) #[← qCVal d.toConstantVal, toExpr d.isUnsafe]
    return mkApp (mkConst ``ConstantInfo.axiomInfo) v
  | .quotInfo d => do
    let v := mkAppN (mkConst ``QuotVal.mk) #[← qCVal d.toConstantVal, qQuotKind d.kind]
    return mkApp (mkConst ``ConstantInfo.quotInfo) v
  | .recInfo r => do
    let rules ← r.rules.mapM fun rl => do
      return mkApp3 (mkConst ``RecursorRule.mk) (toExpr rl.ctor) (toExpr rl.nfields)
        (← qExpr rl.rhs)
    let v := mkAppN (mkConst ``RecursorVal.mk) #[← qCVal r.toConstantVal, toExpr r.all,
      toExpr r.numParams, toExpr r.numIndices, toExpr r.numMotives, toExpr r.numMinors,
      qList (mkConst ``RecursorRule) rules, toExpr r.k, toExpr r.isUnsafe]
    return mkApp (mkConst ``ConstantInfo.recInfo) v

/-- The kernel declarations of `f` beyond `declsOf` (see the module documentation). -/
def kdeclsOf (f : Name) : CoreM (List ConstantInfo) := do
  let env ← getEnv
  let comps ← componentsOf .base {} f
  let base := (declsOf env comps).map (·.name)
  return (recClosure env #[f]).toList.filter fun ci => !base.contains ci.name

elab "#total_kdecls " k:ident f:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload f
  let ks ← kdeclsOf f
  let qs ← ks.mapM fun ci => (qCI ci : MetaM Expr)
  let n := (← getCurrNamespace) ++ k.getId
  addDef n (mkApp (mkConst ``List [0]) (mkConst ``ConstantInfo)) (qList (mkConst ``ConstantInfo) qs)
  logInfo m!"{n}: {ks.length} declarations: {ks.map (·.name)}"

end LcnfProof.Total
