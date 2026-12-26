import Middle.FrontProg.Front
import Middle.MachineFrag.ArrayInt

/-!
# The `.machine` fragment test extended to `Array` and `Int`

The fragment test `collectDepsMachine` (`LeanToLambdaBox/Erasure/Entry.lean`) excludes
every `@[extern]` constructor under `extern := .preferAxiom`, among them `Array.mk`, `Int.ofNat`
and `Int.negSucc`, and the constructors `Int.ofNat`, `Int.negSucc` in the program term. These
exclusions are the only ones of the benchmark programs `unionfind` and `unionfind_noinline`, and
one of four families of `deriv` and of the three `qsort` programs.

`collectDepsMachineX` is `collectDepsMachine` with these constructors admitted (the eraser emits
them as axioms, `register_inductive`/`visitConstructor`, which `RAI` realises:
`Middle.MachineFrag.ArrayInt`) and with the `Int` eliminations excluded instead (`intElimsOf`):
the recursor `Int.rec`, and a recognized `Int.casesOn` unless `ErasureConfig.intCtors` holds
(under `nat := .machine` the eraser compiles a case on `Int` to a test `Nat.ble 0 n` on a machine
integer, `visitCasesOn`, which does not read the constructor encoding of `RAI`; with `intCtors`
it compiles it to a `case` on the constructors). The `@[extern]` operations of `Array` and `Int` are leaves already
(`externLeaf`). Everything else is `collectDepsMachine`'s, by the same functions
(`closureStep`, `dropKnown`, `eliminatedUndecided`, `findCollision`, `findBlockCollision`).

The test also admits the constructors `ofBitVec` of `UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize`
(`uctors`): the closure of every program that uses a fixed-width type holds the type's
constructor, which `collectDepsMachine` excludes. Under `viewXC` the constructor is not
`@[extern]`, so both programs build it as a constructor; the type's `@[extern]` operations are
leaves (`externLeaf`), axioms of the binary program that `RNatS` realises on numbers
(`AsmNat.uintOps`), and logical definitions in the unary program (`extern := .preferLogical`).

`frontGCX` is the binary front `frontGC` with this test, at `intCtors := true`.

Reference: none (the fragment test is the source-side closure of MetaRocq's `erase_global_deps`); the extension follows the eraser's own treatment of `@[extern]` constructors.
-/

open Lean Erasure

namespace Middle.MachineFrag

/-- The constructors `ofBitVec` of the fixed-width types, `@[extern]` in Lean's
prelude. -/
def uctors : List Name :=
  ``UInt8.ofBitVec :: ``UInt16.ofBitVec :: ``UInt32.ofBitVec :: ``UInt64.ofBitVec ::
    ``USize.ofBitVec :: List.nil

/-- The `@[extern]` constructors that the extended test admits: those of `Array` and `Int`
 and the constructors `ofBitVec` of the fixed-width types (`uctors`). -/
def xctors : List Name := ``Array.mk :: ``Int.ofNat :: ``Int.negSucc :: uctors

/-- The `Int` eliminations that the extended test excludes: `Int.rec`, and `Int.casesOn` unless
the eraser erases a case on `Int` by its constructors (`ErasureConfig.intCtors`). -/
def intElimsOf (cfg : ErasureConfig) : List Name :=
  if cfg.intCtors then ``Int.rec :: List.nil else ``Int.casesOn :: ``Int.rec :: List.nil

/-- `closureStep` with the constructors of `xctors` admitted and the `Int` eliminations
excluded. -/
def closureStepX (view : EnvView) (cfg : ErasureConfig) (ci : ConstantInfo) :
    Except EraseError (List Name × Option ConstantInfo) := do
  if (intElimsOf cfg).contains ci.name then
    throw (.outOfFragment s!"{ci.name} under nat := .machine (the constructor encoding of Int)")
  match ci with
  | .ctorInfo cv =>
    if xctors.contains cv.name && !cv.isUnsafe then
      return ((← exprConsts cfg ci.type) ++ (cv.induct :: List.nil), none)
    else closureStep view cfg ci
  | _ => closureStep view cfg ci

/-- `closureM` with `closureStepX`. -/
def closureMX (view : EnvView) (cfg : ErasureConfig) : Nat → List Name → List ConstantInfo →
    List Name → Except EraseError (List ConstantInfo × List Name)
  | 0, todo, acc, cases => do
    match ← dropKnown view cfg acc todo with
    | List.nil => pure (acc, cases)
    | _ => throw (.fuel "collectDepsMachineX")
  | f+1, todo, acc, cases => do
    match ← dropKnown view cfg acc todo with
    | List.nil => pure (acc, cases)
    | n :: todo => match view.find? n with
      | none => throw (.outOfFragment s!"unknown constant {n}")
      | some ci =>
        if ci.name != n then throw (.failed "view returned a declaration of another name")
        if externLeaf view cfg ci then
          closureMX view cfg f ((← exprConsts cfg ci.type) ++ todo) (ci :: acc) cases
        else
        match ← closureStepX view cfg ci with
        | (ns, none) => closureMX view cfg f (ns ++ todo) (ci :: acc) cases
        | (ns, some r) =>
          let cases := if ci matches .defnInfo _ then n :: cases else cases
          if (findConst acc r.name).isSome then
            closureMX view cfg f (ns ++ todo) (ci :: acc) cases
          else
            closureMX view cfg f (ns ++ (← exprConsts cfg r.type) ++ companionSiblings view cfg r ++ todo)
              (r :: ci :: acc) cases

/-- **The extended `.machine` fragment test.** -/
def collectDepsMachineX (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) :
    Except EraseError (List ConstantInfo) := do
  unless cfg.nat.isMachine do throw (.outOfFragment "collectDepsMachineX: nat is not .machine")
  let cfgP := { cfg with nat := .peano }
  let cs ← exprConsts cfgP e
  if let some c := cs.find? ((intElimsOf cfg).contains ·) then
    throw (.outOfFragment s!"{c} under nat := .machine")
  let (decls, cases) ← closureMX view cfgP collectFuel (cs ++ natMachineDeps) List.nil List.nil
  if let some n := eliminatedUndecided decls cases then
    throw (.outOfFragment s!"cases or projection on {n}, whose sort may be Prop or not")
  if cfg.remove_irrel_constr_args then
    if let some (.inductInfo iv) := decls.find? (· matches .inductInfo _) then
      throw (.outOfFragment s!"inductive {iv.name} under remove_irrel_constr_args")
  match findCollision decls with
  | some (a, b) => throw (.nameCollision a b)
  | none => match findBlockCollision decls with
    | some (a, b) => throw (.nameCollision a b)
    | none => pure decls

/-- The view in which the constructors of `xctors` are not `@[extern]`: the eraser emits them as
constructors (`visitConstructor`), as it does under `extern := .preferLogical`, so that the binary
program builds arrays and integers with the constructors of `Array` and `Int` and the unary program
(`.preferLogical`) is related to it constructor by constructor. -/
def viewXC (view : EnvView) : EnvView :=
  { view with isExtern := fun n => view.isExtern n && !(xctors.contains n) }

/-- **The binary front with the extended test** (`frontGC` with
`collectDepsMachineX`, over `viewXC`). -/
def frontGCX (view : EnvView) (cfg : ErasureConfig) (c : Name) (N : Nat) :
    Except EraseError (GlobalDeclarations × LBTerm) :=
  let e : Lean.Expr := .app (.const c List.nil) (.lit (.natVal N))
  let cfgM : ErasureConfig := { cfg with nat := .machine, intCtors := true }
  match collectDepsMachineX (viewXC view) cfgM e with
  | .error err => .error err
  | .ok decls => match erasePure (viewXC view) cfgM decls e with
    | .error err => .error err
    | .ok (.untyped lenv (some tb), _) => .ok (lenv, tb)
    | .ok (.untyped _ none, _) => .error (.failed "no main term")

/-- The binary front with the extended test and the environment extended by the inductives of
the encodings (`withEnc`): the realizer's results are constructor spines of `Array`, `List`,
`Int`, which the program need not declare. -/
def frontGCXE (view : EnvView) (cfg : ErasureConfig) (c : Name) (N : Nat) :
    Except EraseError (GlobalDeclarations × LBTerm) :=
  (frontGCX view cfg c N).map fun (lenv, tb) => (withEnc lenv, tb)

/-- The signature of a λ□ environment: every constructor of its inductives, with its number of
arguments (parameters and fields). The realizer `RAI (sigOf lenv)` reads and returns the
first-order values of the program's own inductives (array elements) and, in `withEnc lenv`, of
the encodings. -/
def sigOf (lenv : GlobalDeclarations) : Sig :=
  lenv.flatMap fun
    | (kn, .inductiveDecl mib) => (mib.bodies.zipIdx).flatMap fun (ob, j) =>
        (ob.ctors.zipIdx).map fun (cb, c) =>
          (({ mutualBlockName := kn, idx := j } : InductiveId), c, mib.npars + cb.nargs)
    | _ => List.nil

end Middle.MachineFrag
