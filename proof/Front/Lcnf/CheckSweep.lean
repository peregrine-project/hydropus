import Front.Lcnf.Check
import LcnfProof.Keq.Run

/-!
# The decision procedure on the declarations of a module

`#chk_sweep M` runs `chk` (compiled) on every declaration of module `M` for which the code
generator emits code, with the base-phase LCNF code of the declaration, the program of its
components (with the unbounded successor), and the evaluation environment of the declarations its
kernel value and pre-definition reach (`Run.closure`, unmodified, closed under the
pre-definitions of the declarations reached, `recClosure`) with the pre-definitions
`f._unsafe_rec` (`Erasure.renameUnsafeRec`). A declaration without parameters is checked as in
`codeHypB`; one with parameters as the callee of `app` (its unfolding at its parameters) or of
`appRec` (its pre-definition at its parameters, some parameter decreasing), the parameters of
LCNF type `Nat` holding numbers. Accepted declarations have a `VCode` derivation (`chk_sound`);
the command is a measurement, not a proof.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF
open LcnfProof LcnfProof.Keq LcnfProof.Sim

namespace Front.Lcnf.Check

/-- The compiled pre-definitions of `decls`. -/
def recPreOf (decls : List ConstantInfo) (ci : ConstantInfo) : Option Expr :=
  match findDecl decls (Compiler.mkUnsafeRecName ci.name) with
  | some (.defnInfo d) => some (renameUnsafeRec d.value)
  | _ => none

/-- `Run.closure` with the pre-definitions `g._unsafe_rec` of the declarations reached and the
`casesOn` of every inductive whose recursor is reached (`T.casesOn` for `T.rec`, the target of
`LcnfProof.Keq.recCasesStep`), to a fixpoint (at most five rounds). -/
def recClosure (env : Environment) (roots : Array Name) : Array ConstantInfo := Id.run do
  let mut rs := roots
  let mut out := Run.closure env rs
  for _ in [0:5] do
    let names : NameSet := out.foldl (fun s ci => s.insert ci.name) {}
    let extra := out.filterMap fun ci =>
      let u := match ci with
        | .recInfo rv => match rv.all with
          | [T] => Lean.mkCasesOnName T
          | _ => Compiler.mkUnsafeRecName ci.name
        | _ => Compiler.mkUnsafeRecName ci.name
      if (env.find? u).isSome && !rs.contains u && !names.contains u then some u else none
    if extra.isEmpty then break
    rs := rs ++ extra
    out := Run.closure env rs
  return out

register_option chk.fuel : Nat := { defValue := 60, descr := "#chk_sweep: the fuel of chk" }


/-- Features of LCNF code outside `chk`'s fragment, for the measurement of rejections. -/
partial def codeFeatures (P : Prog) : Code .pure → List String
  | .let d k =>
    (match d.value with
      | .const c _ _ _ =>
        if (P.decl? c).isNone && (P.ctor? c).isNone then ["builtin"] else []
      | .proj .. => ["projection"]
      | .lit (.str _) => ["string"]
      | .fvar .. => ["closure application"]
      | _ => []) ++ codeFeatures P k
  | .cases cs => cs.alts.toList.flatMap fun
      | .alt _ _ c _ => codeFeatures P c
      | .default c => codeFeatures P c
      | _ => []
  | .jp d k => "join point" :: (codeFeatures P d.value ++ codeFeatures P k)
  | .fun d k _ => "local function" :: (codeFeatures P d.value ++ codeFeatures P k)
  | .jmp .. => ["join point"]
  | _ => []

/-- Features of a kernel term outside the fragment. -/
partial def exprFeatures : Expr → List String
  | .mdata _ e => "mdata" :: exprFeatures e
  | .letE _ t v b _ => "kernel let" :: (exprFeatures t ++ exprFeatures v ++ exprFeatures b)
  | .proj _ _ e => "kernel projection" :: exprFeatures e
  | .lit (.strVal _) => ["string"]
  | .app f a => exprFeatures f ++ exprFeatures a
  | .lam _ t b _ | .forallE _ t b _ => exprFeatures t ++ exprFeatures b
  | _ => []

/-- The verdict of `chk` on one declaration. -/
def chkDecl (f : Name) : CoreM String := do
  let env ← getEnv
  let fuel := chk.fuel.get (← getOptions)
  let comps ← componentsOf .base {} f
  let some e := (env.find? f).bind (·.value? (allowOpaque := true)) | return "no kernel value"
  let decls := (recClosure env (#[f, Compiler.mkUnsafeRecName f, ``Nat] ++ e.getUsedConstants)).toList
  let σ : EvalEnv := ⟨decls, fun _ => false, recPreOf decls⟩
  let P := (progOfComps (findConst decls) comps).withSucc
  let names := comps.flatten.map (·.1)
  let S := sigOf P freshFuel names (names.length + 1)
  unless sigOKB S P freshFuel do return "invalid signature"
  let some d := P.decl? f | return "no LCNF code"
  let .code body := d.value | return "extern"
  let feats := (codeFeatures P body ++ exprFeatures e).eraseDups
  let rej (s : String) : String :=
    if feats.isEmpty then s else s ++ " [" ++ ", ".intercalate feats ++ "]"
  let ps := declParams d
  if ps.isEmpty then
    match σ.unfold? f with
    | some (ci, e) =>
      if chk σ P S [] [] fuel (.code [] RCtx.none [] (Pure.instLevels ci.levelParams [] e) body) then
        return "accepted"
      else return rej "rejected"
    | none => return "no unfolding"
  let Ng := (d.params.toList.filter fun p => exprEqB p.type (.const ``Nat [])).map (·.fvarId)
  -- type parameters: checked at `Nat` (a monomorphic call site, `appF`/`appRecF`)
  let tps : List (Nat × Expr) := (List.range ps.length).filterMap fun j =>
    match d.params[j]? with
    | some p => if p.type.isSort then some (j, .const ``Nat []) else none
    | none => none
  let tag := if tps.isEmpty then "" else ", type parameters at Nat"
  match recHead? σ f with
  | some (ci, pre) =>
    let usI := ci.levelParams.map Level.param
    let E := Pure.instLevels ci.levelParams usI pre
    let good := (List.range ps.length).any fun i => match ps[i]? with
      | some p => chk σ P S [] [] fuel (.code Ng ⟨some ⟨f, usI, E, ps, Ng, i, tps, []⟩, [p], [], [], []⟩ []
          (betaN E (mixArgs ps tps)) body)
      | none => false
    return if good then s!"accepted (appRec{tag})" else rej s!"rejected (appRec{tag})"
  | none =>
    match σ.unfold? f with
    | some (ci, eg) =>
      let E := Pure.instLevels ci.levelParams (ci.levelParams.map Level.param) eg
      return if chk σ P S [] [] fuel (.code Ng RCtx.none [] (betaN E (mixArgs ps tps)) body) then
        s!"accepted (app{tag})" else rej s!"rejected (app{tag})"
    | none => return "no unfolding"

elab "#chk_sweep " m:ident : command => liftTermElabM do
  let ns ← Run.moduleDecls m.getId
  let mut nAcc : Nat := 0
  let mut lines : Array String := #[]
  for n in ns do
    let r ← try chkDecl n catch ex => pure s!"error: {← ex.toMessageData.toString}"
    if r.startsWith "accepted" then nAcc := nAcc + 1
    lines := lines.push s!"{n}: {r}"
  logInfo m!"{m.getId}: {ns.size} declarations, {nAcc} accepted by chk\n{String.intercalate "\n" lines.toList}"

end Front.Lcnf.Check
