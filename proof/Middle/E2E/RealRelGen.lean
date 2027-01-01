import Middle.E2E.RealRelRules
import Middle.E2E.RealRelEval
import Hydropus.IO.CodeWordData

/-!
# Proofs that the source of a function computes it, made by a program

`#real_fun ns := c` proves `ns.c : Ev (.const c []) A c`: the source of the Lean constant `c` in the declarations `ns.P` evaluates to a value that
represents `c`. The program (`RealRelEval.lean`) runs the source symbolically and builds a proof; the kernel checks it. The meaning of a source term
is the Lean term itself.

* `#real_decls ns := c`: the declarations of the program `c` as the data `ns.P`, and the premises `ns.natD : NatDecls ns.P` and
  `ns.listD : ListDecls ns.P`. They are found by their names, and so are the functions proved before.
* `#real_type ns := T`: the representation `ns.Rep.T` of an inductive type without parameters and indices.
-/

set_option autoImplicit false

namespace KleeneReal.Gen
open Lean Meta Elab Command

open NaturalModel.E4.Gen.Mach GenMachTest in
/-- `#real_decls ns := c`: the declarations of the model for the constant `c`, as `#io_class` takes them, are `ns.P`. -/
elab "#real_decls " ns:ident " := " c:ident : command => do
  let ns := (← getCurrNamespace) ++ ns.getId
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  discard <| liftTermElabM <| progM cn cfgM
  let s := (← liftCoreM <| (Hydropus.sourceOf {} (mkConst cn)).run').toUserSource.src
  let v := Hydropus.classView (Erasure.EnvView.ofEnvironment (← getEnv)) s
  let ds := classP v (classNames v s.cfg s.e)
  let ty := mkApp (mkConst ``List (Level.zero :: .nil)) (mkConst ``ConstantInfo)
  liftCoreM <| addDecl <| .defnDecl { name := ns ++ `P, levelParams := .nil, type := ty, value := toExpr ds, hints := .abbrev, safety := .safe }
  let P := mkIdent (ns ++ `P)
  let pairD := mkIdent (ns ++ `pairD)
  let pairN := mkIdent (`_root_ ++ ns ++ `pairD)
  let natN := mkIdent (`_root_ ++ ns ++ `natD)
  let listN := mkIdent (`_root_ ++ ns ++ `listD)
  elabCommand (← `(theorem $pairN : PairOK $P where
    pair := by krfl
    view _ _ _ _ _ := by krfl
    ty _ _ _ := ⟨by krfl, by krfl, by krfl, by krfl⟩
    atom := ⟨by krfl, by krfl⟩
    unit := by krfl))
  elabCommand (← `(theorem $natN : NatDecls $P where
    toPairOK := $pairD
    recB := by krfl
    ctors := by krfl
    below _ := by unfold DefIs; krfl
    go _ := by unfold DefIs; krfl
    brec _ := by unfold DefIs; krfl
    ar := ⟨by krfl, by krfl, by krfl⟩))
  if ds.any (·.name == ``List.brecOn) then
    elabCommand (← `(theorem $listN : ListDecls $P where
      toPairOK := $pairD
      nil := by krfl
      cons := by krfl
      view0 _ _ := by krfl
      view1 _ _ _ _ := by krfl
      sh := by krfl
      below _ _ := by unfold DefIs; krfl
      go _ _ := by unfold DefIs; krfl
      brec _ _ := by unfold DefIs; krfl
      ar := ⟨by krfl, by krfl, by krfl⟩))

/-- `#real_fun ns := c₁ … cₙ`: the theorems `ns.cᵢ`. -/
elab "#real_fun " ns:ident " := " cs:ident+ : command => liftTermElabM do
  let ns := (← getCurrNamespace) ++ ns.getId
  let env ← getEnv
  let decls := fun n => (env.find? n).map NaturalModel.E4.Gen.modelDecl
  for c in cs do addFun ns (mkConst (ns ++ `P)) decls (← realizeGlobalConstNoOverloadWithInfo c)

/-- `#real_type ns := T₁ … Tₙ`: the representations of inductive types without parameters and indices, together if they are mutual. A field is a number,
a value of such a type, or a list of these. -/
elab "#real_type " ns:ident " := " cs:ident+ : command => do
  let nsF := (← getCurrNamespace) ++ ns.getId
  let P := mkIdent (nsF ++ `P)
  let names ← cs.mapM fun c => liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let R := fun (T : Name) => mkIdent (nsF ++ `RepR ++ T)
  let inds ← names.mapM fun T => do
    let some (.inductInfo iv) := (← getEnv).find? T | throwError "{T}"
    let ctors ← iv.ctors.toArray.mapM fun cn => do
      let some (.ctorInfo cv) := (← getEnv).find? cn | throwError "{cn}"
      liftTermElabM <| forallTelescope cv.type fun xs _ => do
        let ws := (Array.range xs.size).map fun i => mkIdent (.mkSimple s!"w{i}")
        let ys := (Array.range xs.size).map fun i => mkIdent (.mkSimple s!"y{i}")
        let cq : Term := Lean.quote cn
        let c0 ← `(Lean.Expr.const $cq List.nil)
        let w ← ws.foldlM (fun f w => `(Lean.Expr.app $f $w)) c0
        let xc := mkIdent (`_root_ ++ cn)
        let x ← ys.foldlM (fun (f : Term) y => `($f $y)) xc
        let r := R T
        let mut t ← `(Val $P $w → $r $w $x)
        for i in (List.range xs.size).reverse do
          let ty ← inferType xs[i]!
          let wi := ws[i]!
          let yi := ys[i]!
          -- a list of elements of an earlier type, or a value of a type
          let c := (if ty.isAppOf ``List then ty.appArg! else ty).getAppFn.constName!
          let rp := mkIdent (nsF ++ `Rep ++ c)
          let q : Term ← if names.contains c then pure ⟨(R c).raw⟩ else if c == ``Nat then `(IsNum) else `((Rep.R $rp))
          let h ← if ty.isAppOf ``List then `(ListR $P $q $wi $yi) else `($q $wi $yi)
          t ← `($h → $t)
        let n := mkIdent (.mkSimple cn.getString!)
        if xs.isEmpty then `(Parser.Command.ctor| | $n:ident : $t) else `(Parser.Command.ctor| | $n:ident {$ws* : Lean.Expr} {$ys*} : $t)
    let rn := mkIdent (`_root_ ++ nsF ++ `RepR ++ T)
    let tn := mkIdent (`_root_ ++ T)
    `(command| inductive $rn:ident : Lean.Expr → $tn → Prop where $ctors*)
  if inds.size = 1 then elabCommand inds[0]! else elabCommand (← `(mutual $inds* end))
  for T in names do
    let n := mkIdent (`_root_ ++ nsF ++ `Rep ++ T)
    let tn := mkIdent (`_root_ ++ T)
    let r := R T
    elabCommand (← `(noncomputable def $n : Rep $P $tn := ⟨$r, fun h => by cases h <;> assumption⟩))

end KleeneReal.Gen
