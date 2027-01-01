import NaturalModel.Er.Gen.KernelData
import NaturalModel.Er.Gen.ClassAt

/-!
# A program with mutual recursion, its declarations and the intermediate data as Lean terms

The program is `progL := ev 2`, with `ev` and `od` by mutual recursion, in the default setting of `structural`. Lean generates
the equations `ev.eq_def` and `od.eq_def` with long proofs; the environment with them needs more than 12 GB in the kernel. `ev_eq`
and `od_eq` are the same statements with short proofs, and the entries of the table use them.

`#lib_data x := c with t₁ t₂ …` defines the declarations of the program `c` and of the theorems `tᵢ` as literals, with the
data of the view (`x_decls`, `x_pre`, `x_ext`, `x_inl`, as `#accept_data`). `#lit x : T := t` defines `x` as the value of `t`.
Nothing is trusted here: `KernelLib.lean` proves each datum by the kernel.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.KernelRun

open Lean Elab Command Erasure EraseProof NaturalModel.E4.Gen NaturalModel.LBEvalFuel

deriving instance ToExpr for WfM
deriving instance ToExpr for SelfM
deriving instance ToExpr for RecCert

unsafe def evalLitU (t : Term) : TermElabM Lean.Expr := Term.evalTerm Lean.Expr (toTypeExpr Lean.Expr) t
@[implemented_by evalLitU] opaque evalLit (t : Term) : TermElabM Lean.Expr

def addLit (x : Name) (ty val : Lean.Expr) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  liftCoreM <| addAndCompile <| .defnDecl
    { name := ns ++ x, levelParams := List.nil, type := ty, value := val, hints := .abbrev, safety := .safe }

elab "#lit " x:ident " : " ty:term " := " t:term : command => do
  let (tyE, v) ← liftTermElabM do
    let tyE ← Term.elabType ty
    Term.synthesizeSyntheticMVarsNoPostponing
    return (← instantiateMVars tyE, ← evalLit (← `(Lean.toExpr ($t : $ty))))
  addLit x.getId tyE v

elab "#lib_data " x:ident " := " c:ident " with " ts:ident* : command => do
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  let tns ← ts.mapM fun t => liftCoreM <| realizeGlobalConstNoOverload t
  let env ← getEnv
  let view := EnvView.ofEnvironment env
  let .ok decls := collectDeps view cfgU (.const cn .nil) | throwError "{cn}: outside"
  let roots := (``Eq :: ``Quot :: ``Iff :: ``Nonempty :: ``Quot.sound :: ``propext :: ``Classical.choice :: .nil) ++
    decls.map (·.name) ++ cn :: tns.toList
  let ((), (_, order)) := (roots.forM (GenWalkBuildTest.visit view)).run ({}, #[])
  let D₀ := order.toList.reverse.filterMap view.find?
  let pre := D₀.filterMap fun ci => if ci matches .defnInfo _ then env.find? (Compiler.mkUnsafeRecName ci.name) else none
  let names := (D₀ ++ pre).map (·.name)
  if let some n := names.find? fun n => (Compiler.getImplementedBy? env n).isSome then throwError "{n} has implemented_by"
  let mk (suffix : String) (ty val : Lean.Expr) := addLit (x.getId.appendAfter suffix) ty val
  mk "_decls" (toTypeExpr (List ConstantInfo)) (toExpr D₀)
  mk "_pre" (toTypeExpr (List ConstantInfo)) (toExpr pre)
  mk "_ext" (toTypeExpr (List Name)) (toExpr (names.filter (Lean.isExtern env)))
  mk "_inl" (toTypeExpr (List (Name × Compiler.InlineAttributeKind)))
    (toExpr (names.filterMap fun m => (Compiler.getInlineAttribute? env m).map (m, ·)))

mutual
def ev : Nat → Nat | 0 => 1 | n + 1 => od n
def od : Nat → Nat | 0 => 0 | n + 1 => (ev n).succ
end

/-- The program. -/
def progL : Nat := ev 2

theorem ev_eq : type_of% @ev.eq_def := fun x => by
  refine Nat.rec ?_ ?_ x
  · exact Eq.refl _
  · exact fun _ _ => Eq.refl _

theorem od_eq : type_of% @od.eq_def := fun x => by
  refine Nat.rec ?_ ?_ x
  · exact Eq.refl _
  · exact fun _ _ => Eq.refl _

#lib_data progL := progL with ev_eq od_eq

/-- The program of the model. -/
def PL : List ConstantInfo := progL_decls.map modelDecl

/-- The view of the eraser: the declarations as Lean has them, and the compiled pre-definitions. -/
def viewL : EnvView := viewOf (progL_decls ++ progL_pre) progL_ext progL_inl

/-- The entry for `c`, with the equations of the theorems `thms` and the proposal `sw`. -/
def certWith (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (c : Name) (thms : List Name) (sw : SelfW) : RecCert :=
  match collectDeps view cfg (.const c .nil) with
  | .error _ => ⟨(c, .nil), .nil, .nil, .nil, sw⟩
  | .ok decls =>
    let S := match srcClose (valOf view cfg) (blockOf view cfg) decls (2 ^ 20) ((c, .nil) :: .nil) .nil with
      | .ok S => S
      | .error _ => .nil
    ⟨(c, .nil), decls, S, declsIn P (decls ++ withMissing view decls (thms.filterMap view.find?)), sw⟩

/-- The proposal: `ev` and `od` recurse on their only argument. -/
def swL : SelfW := ⟨``ev, ``ev_eq, 1, 0, 0, none⟩ :: ⟨``od, ``od_eq, 1, 0, 0, none⟩ :: .nil

#lit certEv : RecCert := (certWith PL viewL cfgU ``ev (``ev_eq :: ``od_eq :: .nil) swL)
#lit certOd : RecCert := (certWith PL viewL cfgU ``od (``ev_eq :: ``od_eq :: .nil) swL)
#lit declsL : List ConstantInfo := (match collectDeps viewL cfgU (.const ``progL .nil) with | .ok d => d | _ => .nil)
#lit depsL : List (Name × List Name) := (defDeps viewL cfgU declsL)
#lit tabL : List (Name × Nat) := (rankL (depsL.length + 1) depsL .nil)
#lit entriesL : List At := (match srcSV viewL cfgU declsL (.const ``progL .nil) with | .ok d => d | _ => .nil)
#lit outL : GlobalDeclarations × LBTerm × List Kername × InductiveId :=
  (match erasePure viewL cfgU declsL (.const ``progL .nil) with
    | .ok (.untyped l (some t), inl) => (l, t, inl, (natId? declsL l).getD ⟨default, 0⟩)
    | _ => (.nil, .box, .nil, ⟨default, 0⟩))

run_cmd do
  let c₁ := certEv.check viewL cfgU
  let c₂ := certOd.check viewL cfgU
  let c₃ := (classAt (certEv :: certOd :: .nil) PL viewL cfgU (.const ``progL .nil) declsL entriesL tabL (depsL.length + 1)).toBool
  unless c₁ && c₂ && c₃ do throwError "the data are not accepted: {c₁} {c₂} {c₃}"

end NaturalModel.E4.Gen.KernelRun
