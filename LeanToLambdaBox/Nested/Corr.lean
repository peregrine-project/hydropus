import LeanToLambdaBox.Nested.Elim
import Metalean.Frontend.Slow.Loader

/-!
# Nested inductive elimination: the block correspondence and its decision procedure

`BlockCorr env main out` relates the nested block of `main` in `env` (its types, constructors and
recursors as Lean's kernel stores them, i.e. after `restore_nested`) to the output `out` of
`elimBlock`: the translated block is a mutual block without nesting whose first types are the
original ones, and `restore` maps the translated constructor types, recursor types and recursor
rules back to the stored ones (`inductive.cpp:1263-1306`). Each component is a `Prop` with a
`Decidable` instance, so a concrete block is checked by `decide`.

`toMetalean` renders the translated block as Metalean's `Export.Decl.inductive`, the input of
Metalean's checker (`Metalean.Frontend.Slow.step`, which calls `Frontend.analyzeBlock`).
-/

namespace LeanToLambdaBox.Nested

open Lean (Name)

variable (env : XEnv) (main : Name) (out : NestOut)

/-- The original block's type names. -/
def origNames : List Name := ((env.findInd main).map (·.all)).getD []

/-- The restored name of a recursor of the translated block. -/
def NestMap.restoreRecName (ρ : NestMap) (n : Name) : Name :=
  ((ρ.recMap.find? fun p => decide (p.1 = n)).map (·.2)).getD n

/-- The translated block is a mutual block without nested occurrences, whose `all` lists its
types, all with the block's parameter count and level parameters. -/
def CorrInd : Prop :=
  ∀ t ∈ out.types, t.numNested = 0 ∧ t.all = out.types.map (·.name) ∧
    t.numParams = out.rho.nparams ∧
    t.levelParams = ((env.findInd main).map (·.levelParams)).getD []

/-- The original types come first and are unchanged (`inductive.cpp:1287-1294`: they are added to
the environment as they are, with the `all` field fixed). -/
def CorrOrig : Prop :=
  (out.types.take (origNames env main).length).map (·.name) = origNames env main ∧
  ∀ t ∈ out.types, ∀ v ∈ env.inds, v.name = t.name →
    v.type = t.type ∧ v.ctors = t.ctors ∧ v.numIndices = t.numIndices

/-- The constructors of the original types: `restore` gives the stored type back
(`inductive.cpp:1295-1302`). -/
def CorrCtor : Prop :=
  ∀ c ∈ env.ctors, c.induct ∈ origNames env main →
    ∃ c' ∈ out.ctors, c'.name = c.name ∧ out.rho.restore c'.type = c.type

/-- The constructors of the original types are σ of the stored ones. -/
def CorrCtorSigma : Prop :=
  ∀ c ∈ env.ctors, c.induct ∈ origNames env main →
    ∃ c' ∈ out.ctors, c'.name = c.name ∧ c'.type = out.rho.sigma c.type

/-- The expected restored type of an auxiliary constructor: the copied constructor of the
container, instantiated at the occurrence's levels and parameters, under the block's parameters
(`inductive.cpp:1115-1125`). -/
def auxCtorExpected (c' : XCtor) : Option X := do
  let key ← out.rho.keyOf c'.induct
  let cn ← out.rho.restoreCtorName c'.name
  let cv ← env.findCtor cn
  let (doms, _) ← splitPis out.rho.nparams c'.type
  match getAppFn key with
  | .const _ us =>
    (instPi (getAppArgs key).length (getAppArgs key) (instL cv.levelParams us cv.type)).map
      (mkPis doms)
  | _ => none

/-- The constructors of the auxiliary types restore to the copied constructors. -/
def CorrAuxCtor : Prop :=
  ∀ c' ∈ out.ctors, c'.induct ∈ out.rho.auxNames →
    auxCtorExpected env out c' = some (out.rho.restore c'.type)

/-- Recursors: every stored recursor of the block has a translated one whose restored name, type
and rules are the stored ones (`inductive.cpp:1263-1283`). -/
def CorrRec : Prop :=
  env.recs.length = out.recs.length ∧
  ∀ r ∈ env.recs, ∃ r' ∈ out.recs, out.rho.restoreRecName r'.name = r.name ∧
    out.rho.restore r'.type = r.type ∧ r'.rules.length = r.rules.length ∧
    ∀ p ∈ r'.rules.zip r.rules, out.rho.restore p.1.rhs = p.2.rhs ∧
      (if r'.name = r.name then p.1.ctor = p.2.ctor
       else out.rho.restoreCtorName p.1.ctor = some p.2.ctor)

/-- The block correspondence. -/
structure BlockCorr : Prop where
  ind : CorrInd env main out
  orig : CorrOrig env main out
  ctor : CorrCtor env main out
  ctorSigma : CorrCtorSigma env main out
  auxCtor : CorrAuxCtor env out
  recs : CorrRec env out

instance : Decidable (CorrInd env main out) := by unfold CorrInd; infer_instance
instance : Decidable (CorrOrig env main out) := by unfold CorrOrig; infer_instance
instance : Decidable (CorrCtor env main out) := by unfold CorrCtor; infer_instance
instance : Decidable (CorrCtorSigma env main out) := by unfold CorrCtorSigma; infer_instance
instance : Decidable (CorrRec env out) := by unfold CorrRec; infer_instance
instance : Decidable (CorrAuxCtor env out) := by unfold CorrAuxCtor; infer_instance

instance : Decidable (BlockCorr env main out) :=
  decidable_of_iff (CorrInd env main out ∧ CorrOrig env main out ∧ CorrCtor env main out ∧
      CorrCtorSigma env main out ∧ CorrAuxCtor env out ∧ CorrRec env out)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

/-! ## Metalean's verdict -/

/-- The translated block as Metalean's export declaration. -/
def toMetalean : Metalean.Export.Decl :=
  .inductive
    (out.types.map fun t =>
      { name := t.name, levelParams := t.levelParams, type := t.type, numParams := t.numParams,
        numIndices := t.numIndices, ctors := t.ctors, numNested := t.numNested, isUnsafe := false })
    (out.ctors.map fun c => { name := c.name, levelParams := c.levelParams, type := c.type })
    (out.types.map fun t => Name.str t.name "rec")

/-- Metalean's checker on the translated block, after the declarations `pre` (with Lean's
eliminator rules, upstream's only mode): `none` if accepted, else the failure. -/
def metaleanVerdict (pre : List Metalean.Export.Decl) : Option Metalean.Failure :=
  let st0 := Metalean.Frontend.Slow.State.initial
  match pre.foldlM Metalean.Frontend.Slow.step st0 with
  | .error f => some f
  | .ok st => match Metalean.Frontend.Slow.step st (toMetalean out) with
    | .ok _ => none
    | .error f => some f

end LeanToLambdaBox.Nested
