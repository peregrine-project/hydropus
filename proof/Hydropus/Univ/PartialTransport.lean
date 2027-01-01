import Hydropus.Univ.TowerTransport
import MetaleanExt.StructSemantics.Core

/-!
# Proofs about set models, for models with universes at some levels only

`Hydropus/Univ/PartialCore.lean` defines structural models in which only some levels have a universe. Most proofs about `StructModel` use a few
laws only, and these laws hold there too. The command `partial_transport c₁ c₂ …` adds, for each `cᵢ` and each declaration `d` below it that
mentions `ModelCore` or `StructModel`, the copy `Pm.d`, in which each such constant `c` is replaced by `Pm.c`. If `Pm.c` is already
declared, by hand, it is used. So the laws whose statement or proof has to change are written by hand first, and the rest is copied.

Two rewritings beside the replacement of names:
* the type of the data of a value, `Σ ℓ, Σ c : U ℓ, El c`, becomes `Pm.Pay`, and its pairs become `Pm.Pay.mk`;
* `Iff.mp c`, where `Pm.c.mp` is declared, becomes `Pm.c.mp`. This is for an equivalence of which one direction holds at each level.

Every copy is added through the kernel, so the command is not trusted. A declaration whose copy the kernel rejects is an error;
`partial_transport?` lists them, and counts the declarations that depend on them.
-/

open Lean Elab Command Meta

namespace SetUniverses.PartialTransport

open SetUniverses.TowerTransport (blockOf? exprsOf namesOf addSync)

def pmName (n : Name) : Name := `Pm ++ n

/-- For each module, whether it imports the module of `ModelCore`. -/
def aboveOf (env : Environment) : Array Bool := Id.run do
  let some ax := env.getModuleIdxFor? ``Metalean.StructSemantics.ModelCore | return #[]
  let names := env.header.moduleNames
  let mut above : Std.HashSet Name := ({} : Std.HashSet Name).insert names[ax.toNat]!
  let mut r := #[]
  for i in [0:names.size] do
    let b := above.contains names[i]! || env.header.moduleData[i]!.imports.any fun im => above.contains im.module
    if b then above := above.insert names[i]!
    r := r.push b
  return r

structure St where
  above : Array Bool
  /-- Whether a declaration mentions a model, directly or not. -/
  dep : Std.HashMap Name Bool := {}
  /-- The declarations whose copy is rejected, with the reason. -/
  bad : Array (Name × MessageData) := #[]
  /-- The declarations that have no copy: those, and all that depend on them. -/
  blocked : Std.HashSet Name := {}
  added : Nat := 0

abbrev PM := StateT St MetaM

partial def depends (n : Name) : PM Bool := do
  if let some b := (← get).dep[n]? then return b
  let env ← getEnv
  if n == ``Metalean.StructSemantics.ModelCore || env.contains (pmName n) then
    modify fun s => { s with dep := s.dep.insert n true }
    return true
  if let some i := env.getModuleIdxFor? n then
    if !(← get).above.getD i.toNat true then return false
  let block := (blockOf? env n).getD []
  modify fun s => { s with dep := s.dep.insert n false }
  let mut r := false
  for e in exprsOf env n do
    for c in namesOf e do
      if block.contains c || c == n then continue
      if ← depends c then r := true; break
    if r then break
  modify fun s => { s with dep := (n :: block).foldl (fun m i => m.insert i r) s.dep }
  return r

/-- The model `M` of the type `Σ ℓ, Σ c : M.U ℓ, M.El c`, given by its family. -/
def payOf? (f : Expr) : Option Expr :=
  match f with
  | .lam _ _ (.app (.app (.const ``Sigma _) _) (.lam _ _ b _)) _ =>
    if b.getAppFn.isConstOf ``Metalean.StructSemantics.ModelCore.El && b.getAppNumArgs == 3 && b.appArg! == .bvar 0 then
      let M := b.getAppArgs[0]!
      if M.hasLooseBVar 0 || M.hasLooseBVar 1 then none else some (M.lowerLooseBVars 2 2)
    else none
  | _ => none

partial def rewrite (env : Environment) (dep : Std.HashMap Name Bool) (e : Expr) : MetaM Expr :=
  Core.transform e (pre := fun e => do
    match e with
    | .const c ls => if dep.getD c false then return .done (.const (pmName c) ls) else return .continue
    | .proj s i b => if dep.getD s false then return .continue (some (.proj (pmName s) i b)) else return .continue
    | .app .. =>
      let as := e.getAppArgs
      match e.getAppFn with
      | .const ``Sigma ls =>
        if as.size == 2 then
          if let some M := payOf? as[1]! then
            return .done (mkApp (.const `Pm.Pay [ls.getLast!]) (← rewrite env dep M))
        return .continue
      | .const ``Sigma.mk ls =>
        if as.size == 4 then
          if let some M := payOf? as[1]! then
            return .done (mkApp3 (.const `Pm.Pay.mk [ls.getLast!]) (← rewrite env dep M) (← rewrite env dep as[2]!) (← rewrite env dep as[3]!))
        return .continue
      | .const ``Iff.mp _ =>
        if h : 3 ≤ as.size then
          if let .const c ls := as[2].getAppFn then
            let c' := pmName c ++ `mp
            if env.contains c' then
              let args ← (as[2].getAppArgs ++ as.extract 3 as.size).mapM (rewrite env dep)
              return .done (mkAppN (.const c' ls) args)
        return .continue
      | _ => return .continue
    | _ => return .continue)

def reject (n : Name) (m : MessageData) : PM Unit :=
  modify fun s => { s with bad := s.bad.push (n, m), blocked := s.blocked.insert n }

partial def transport (n : Name) : PM Unit := do
  let env ← getEnv
  if env.contains (pmName n) || (← get).blocked.contains n then return
  unless ← depends n do return
  if let some (i :: _) := blockOf? env n then
    if i != n then
      transport i
      if (← get).blocked.contains i then modify fun s => { s with blocked := s.blocked.insert n }
      return
  let block := (blockOf? env n).getD []
  let mut dep : Std.HashMap Name Bool := {}
  let mut ok := true
  for e in exprsOf env n do
    for c in namesOf e do
      if dep.contains c then continue
      let b := block.contains c || (← depends c)
      dep := dep.insert c b
      if b && !block.contains c && c != n then
        -- an equivalence with a copy of one direction has no copy itself
        unless env.contains (pmName c ++ `mp) do transport c
        if (← get).blocked.contains c then ok := false
  unless ok do
    modify fun s => { s with blocked := s.blocked.insert n }
    return
  let some ci := env.find? n | throwError "partial_transport: unknown constant {n}"
  let env ← getEnv
  withCurrHeartbeats do
    let r (e : Expr) : MetaM Expr := rewrite env dep e
    let n' := pmName n
    let decl : Declaration ← match ci with
      | .thmInfo v => pure (.thmDecl { v with name := n', type := ← r v.type, value := ← r v.value, all := [n'] })
      | .defnInfo v => pure (.defnDecl { v with name := n', type := ← r v.type, value := ← r v.value, all := [n'] })
      | .opaqueInfo v => pure (.opaqueDecl { v with name := n', type := ← r v.type, value := ← r v.value, all := [n'] })
      | .inductInfo iv =>
        let tys ← iv.all.mapM fun i => do
          let some (.inductInfo jv) := env.find? i | throwError "partial_transport: {i}"
          let cs ← jv.ctors.mapM fun c => do
            let some cc := env.find? c | throwError "partial_transport: {c}"
            return ({ name := pmName c, type := ← r cc.type } : Constructor)
          return ({ name := pmName i, type := ← r jv.type, ctors := cs } : InductiveType)
        pure (.inductDecl iv.levelParams iv.numParams tys iv.isUnsafe)
      | _ => throwError "partial_transport: {n} is not a theorem, a definition or an inductive type"
    try
      addSync decl
      modify fun s => { s with added := s.added + 1 }
      if ci matches .defnInfo _ then
        setReducibilityStatus n' (← getReducibilityStatus n)
      if ci matches .defnInfo _ | .inductInfo _ | .opaqueInfo _ then enableRealizationsForConst n'
    catch e =>
      -- a rejected declaration must not leave its name behind
      let m ← addMessageContextFull e.toMessageData
      setEnv env
      reject n m

def run (list : Bool) (ids : Array Ident) : CommandElabM Unit := do
  let ns ← liftCoreM <| ids.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
  let (_, s) ← liftTermElabM <| (ns.forM transport).run { above := aboveOf (← getEnv) }
  if list then
    for (n, m) in s.bad do logInfo m!"rejected: {n}\n{m}"
    logInfo m!"partial_transport: {s.added} added, {s.bad.size} rejected, {s.blocked.size - s.bad.size} depend on a rejected one:\n{
      (s.blocked.toList.filter fun n => !s.bad.any (·.1 == n)).map toString |>.mergeSort}"
  else
    if let some (n, m) := s.bad[0]? then throwError "partial_transport: the kernel rejects the copy of {n}: {m}"
    for n in ns do unless (← getEnv).contains (pmName n) do throwError "partial_transport: {n} mentions no model"

elab "partial_transport" ids:(ppSpace ident)* : command => run false ids

elab "partial_transport?" ids:(ppSpace ident)* : command => run true ids

end SetUniverses.PartialTransport
