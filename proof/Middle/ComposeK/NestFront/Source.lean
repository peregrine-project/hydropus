import Middle.ComposeK.NestFront.Gen
import Middle.ComposeK.NestFront.Test
import Middle.ComposeK.NestErase.Check
import Middle.Inline.Hyd.DriverFront

/-!
# The source of the translated program, and the data of the translation

`translate` runs the generator (`Gen.lean`) on a closed term and gives the source of the new program, as `RCBDriver.sourceOf` makes it, with the
data `NData` that `nestB` reads. Nothing here is trusted: `nestB` and `corrB` judge the data.
-/

open Lean Meta Erasure
open Middle.FrontProg.Closed (FrontSrc)
open Middle.NestErase

namespace Middle.NestFront

/-- The view in which the copies of recursive functions have the generated bodies. -/
def Generated.view (g : Generated) (v : EnvView) : EnvView :=
  { v with find? := fun n =>
      match g.bodies.find? n with
      | some u => some (.defnInfo u)
      | none => match v.find? n, g.bodies.find? (Compiler.mkUnsafeRecName n) with
        | some (.defnInfo d), some u => some (.defnInfo { d with all := u.all.map fun m => (Compiler.isUnsafeRecName? m).getD m })
        | ci, _ => ci }

/-- The body of a container under the parameters of the block. -/
def underLams : Lean.Expr → Lean.Expr
  | .lam _ _ b _ => underLams b
  | e => e

/-- The first arguments of the constructors in a λ□ term that are no variable and not erased, by the number `np` of the parameters. -/
partial def ctorParams (np : InductiveId → Nat) (t : LBTerm) (r : List LBTerm) : List LBTerm := match t with
  | .app .. =>
    let (f, as) := NaturalModel.LBEvalFuel.decompApps t
    let r := match f with
      | .construct i _ _ => (as.take (np i)).filter (fun a => !(a matches .box | .bvar _)) ++ r
      | _ => r
    as.foldl (fun r a => ctorParams np a r) (ctorParams np f r)
  | .lambda _ b => ctorParams np b r
  | .letIn _ a b => ctorParams np b (ctorParams np a r)
  | .construct _ _ as => as.foldl (fun r a => ctorParams np a r) r
  | .case _ d brs => brs.foldl (fun r b => ctorParams np b.2 r) (ctorParams np d r)
  | .proj _ d => ctorParams np d r
  | .fix ds _ => ds.foldl (fun r d => ctorParams np d.body r) r
  | _ => r

/-- The closed parameters of the containers in the source that have a value. -/
def closedParams (np : InductiveId → Nat) (L : GlobalDeclarations) : List LBTerm :=
  let all := L.flatMap fun
    | (_, .constantDecl ⟨some b⟩) => ctorParams np b .nil
    | _ => .nil
  let once := all.foldl (init := .nil) fun r t => if r.any (LcnfProof.KlSim.teq t) then r else t :: r
  once.filter fun t => EraseProof.closedn 0 t && (LcnfProof.PassB.N.evalS LcnfProof.PassB.N.RNatS 1000 L t).isSome

/-- The data for the λ□ programs: a copy is its container, with the parameters of the block on the one side and those of the container on the
other; every other inductive type, and every constant that is no copy, is itself. -/
def Generated.data (g : Generated) (env : Environment) (L L' : GlobalDeclarations) : NData :=
  let blockOf (l : List Name) : Kername := mutualBlockKername l
  let old (T : Name) : InductiveId := match env.find? T with
    | some (.inductInfo iv) => ⟨blockOf iv.all, iv.all.idxOf T⟩
    | _ => ⟨blockOf [T], 0⟩
  let copies : List (InductiveId × NEntry) := g.blocks.toList.flatMap fun b =>
    let k := blockOf (b.new ++ b.auxs.toList)
    let types := b.old.zipIdx.map fun (T, i) => (⟨k, i⟩, ⟨old T, b.nparams, b.nparams, 0⟩)
    let conts := b.keys.toList.zipIdx.map fun (e, i) =>
      let J := (underLams e).getAppFn.constName?.getD .anonymous
      let np := match env.find? J with
        | some (.inductInfo iv) => iv.numParams
        | _ => 0
      (⟨k, b.new.length + i⟩, ⟨old J, b.nparams, np, 0⟩)
    types ++ conts
  let copied := g.consts.map fun (n, c) => (toKername n, toKername c)
  { inds := copies ++ L'.flatMap fun
      | (k, .inductiveDecl m) => if copies.any (·.1.mutualBlockName == k) then [] else
        (List.range m.bodies.length).map fun j => (⟨k, j⟩, ⟨⟨k, j⟩, 0, 0, m.npars⟩)
      | _ => []
    cons := copied ++ L'.filterMap fun
      | (k, .constantDecl ⟨some _⟩) => if copied.any (·.1 == k) || !L.any (·.1 == k) then none else some (k, k)
      | _ => none
    maps := []
    vals := copies.map (·.1)
    ters := closedParams (fun i => ((copies.find? fun c => Middle.FrontProg.indEqB c.2.src i).map (·.2.nb)).getD 0) L }

/-- The pairs of an old constant and a new one, for `dataOf`: the copies of functions, the copies of types and of containers with their constructors
and `casesOn`, and each name of the new program with itself. -/
def Generated.pairs (g : Generated) (env : Environment) (names : List Name) : List (Name × Name) :=
  let ofType (T n : Name) : List (Name × Name) := match env.find? T with
    | some (.inductInfo iv) => (T, n) :: (.str T "casesOn", .str n "casesOn") :: iv.ctors.map fun c => (c, n ++ c.replacePrefix T .anonymous)
    | _ => []
  g.consts.map (fun (n, c) => (c, n)) ++ names.map (fun n => (n, n)) ++ g.blocks.toList.flatMap fun b =>
    (b.old.zip b.new).flatMap (fun (T, n) => ofType T n) ++
      (b.keys.toList.zip b.auxs.toList).flatMap fun (e, n) => ofType ((underLams e).getAppFn.constName?.getD .anonymous) n

/-- **The source in which each call of a recursive function has all its arguments** (`etaRec`). `RCBDriver.sourceAt` gives a function that is used
with too few arguments no compiled body (`Source.under`); here it has one, and the uses are η-expanded. The kernel accepts each new value as equal
to the old one, as for a panic that becomes `default`; otherwise this is an error. -/
def saturate (o : RCBDriver.Source) : MetaM FrontSrc := do
  let mut bodies : NameMap DefinitionVal := {}
  for f in o.under do
    if let .body u ← FrontProg.EqDef.ruleBody f then bodies := bodies.insert u.name u
  if bodies.isEmpty then return o.src
  let slot (f : Name) : Option DefinitionVal := bodies.find? (Compiler.mkUnsafeRecName f)
  let v := o.src.view
  let find₁ (n : Name) : Option ConstantInfo := match bodies.find? n with
    | some u => some (.defnInfo u)
    | none => match v.find? n, slot n with
      | some (.defnInfo d), some u => some (.defnInfo { d with all := u.all.map fun m => (Compiler.isUnsafeRecName? m).getD m })
      | ci, _ => ci
  let v₁ : EnvView := { v with find? := find₁ }
  let v₂ : EnvView := { v with find? := fun n => match find₁ n with
    | some (.defnInfo d) => some (.defnInfo { d with value := etaRec slot d.value })
    | ci => ci }
  let e := etaRec slot o.src.e
  unless ← kernelDefEq List.nil List.nil o.src.e e `main do throwError "the kernel does not accept the η-expansion of the main term"
  let names := RCBDriver.srcNames v₂ e
  for n in names do
    for m in [n, Compiler.mkUnsafeRecName n] do
      let (some (.defnInfo d), some (.defnInfo d')) := (v₁.find? m, v₂.find? m) | continue
      unless d.value == d'.value || (← RCBDriver.checkVal v₁ m d'.value) do throwError "the kernel does not accept the η-expansion of `{m}`"
  return { o.src with names, view := v₂, e }

/-- The translated program: its source and what the generator says. The new declarations are in the environment afterwards. -/
def translate (e : Lean.Expr) (viewOf : EnvView → EnvView) : MetaM (FrontSrc × Generated) := do
  let g ← generate e
  let o ← RCBDriver.sourceOf g.main fun v => g.view (viewOf v)
  return (← saturate o, g)

end Middle.NestFront
