import Middle.FrontProg.Closed.InstData

/-!
# The order of the source

`visitSrc` lists the constants below a constant in the order that the typed environment reads (`buildEnvD`): depth first, the oldest first,
and whole blocks. Both fronts use it (`srcNames` in `DriverFront.lean`, `lcnfInput` in `LcnfMode.lean`). The order is not trusted: the checks
of the typed environment refuse a wrong one.
-/

open Lean Erasure

namespace Middle.Inline.Hyd.SourceOrder

/-- The inductive types that were declared together with `iv`, in the order of the declaration. -/
def blockInds (view : EnvView) (iv : InductiveVal) : List InductiveVal :=
  iv.all.filterMap fun t => match view.find? t with
    | some (.inductInfo i) => some i
    | _ => none

/-- The functions among `names` that have a compiled body. -/
def withBody (view : EnvView) (names : List Name) : List Name :=
  names.filter fun n => (view.find? (Compiler.mkUnsafeRecName n)).isSome && (view.find? n).isSome

/-- The functions of the mutual block of `ci` that have a compiled body, if there are several. Those whose value mentions no other come first. -/
def blockFuns (view : EnvView) (ci : ConstantInfo) : List Name := match ci with
  | .defnInfo d =>
    let ms := withBody view d.all
    if ms.length ≤ 1 || !ms.contains d.name then List.nil else
      let (dep, free) := ms.partition fun m => match (view.find? m).bind (·.value?) with
        | some v => v.getUsedConstants.any fun c => c != m && ms.contains c
        | none => false
      free ++ dep
  | _ => List.nil

/-- `Middle.FrontProg.Closed.Inst.visit` with blocks of several inductive types: depth first, the oldest declaration first. A block is one entry,
under the name of its first type: the types, their constructors and their recursors, each from the last to the first (`IndBlock.decls`). So is a
mutual block of recursive functions: what one of them needs is older than all of them (`preDefsCheckB`). The
constants of the value of a recursive function come before those of its compiled body, so the functions of a block follow what they use. -/
partial def visitSrc (view : EnvView) (n : Name) : StateM (NameSet × Array Name) Unit := do
  -- a name that came before, as itself or as a part of its block: no lookup, since the view computes the declaration again
  if (← get).1.contains n then return
  modify fun (s, a) => (s.insert n, a)
  let n₀ := n
  let n := (Middle.FrontProg.Closed.Inst.blockOf view n).getD n
  let n := match view.find? n with
    | some (.inductInfo iv) => iv.all.headD n
    | _ => n
  if n != n₀ && (← get).1.contains n then return
  modify fun (s, a) => (s.insert n, a)
  match view.find? n with
  | some (.inductInfo iv) =>
    let ivs := blockInds view iv
    let types := ivs.map (·.name)
    let ctors := ivs.flatMap (·.ctors)
    let recs := types.map mkRecName
    let members := types ++ ctors ++ recs
    for m in members do
      if let some ci := view.find? m then
        for d in Middle.FrontProg.Closed.Inst.depsOf view ci do
          if !members.contains d then visitSrc view d
    modify fun (s, a) => (s, a ++ types.reverse ++ ctors.reverse ++ recs.reverse)
  | some (.quotInfo _) =>
    visitSrc view ``Eq
    modify fun (s, a) => (s, a ++ #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind])
  | some ci =>
    let block := match blockFuns view ci with
      | [] => List.cons n List.nil
      | ms => ms
    modify fun (s, a) => (block.foldl (·.insert ·) s, a)
    for m in block do
      if let some ci := view.find? m then
        for d in Middle.FrontProg.Closed.Inst.depsOf view ci do visitSrc view d
    modify fun (s, a) => (s, a ++ block.toArray)
  | none => pure ()

end Middle.Inline.Hyd.SourceOrder
