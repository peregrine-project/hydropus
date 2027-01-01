import Metalean.SetTheory.Cardinal.Inaccessible

/-!
# The tower of inaccessible cardinals as an argument

Metalean's axiom `Cardinal.exists_inaccessibles` gives one tower of inaccessible cardinals for all
declarations that rest on it. The command `tower_transport c₁ c₂ …` adds, for each `cᵢ` and each
declaration `d` between `cᵢ` and the axiom, a copy `SetUniverses.Tw.d` with the arguments

`(κ : ℕ → Cardinal.{u}) (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)`

in front, one such triple for each universe `u` at which `d` uses the axiom. In the copies

* `Cardinal.inaccessible` is `κ`, `Cardinal.inaccessible_strictMono` is `hm` and
  `Cardinal.inaccessible_isInaccessible` is `hi`;
* a direct use of the axiom is `⟨κ, hm, hi⟩`.

Every copy is added through the kernel, so the command is not trusted. Metalean and the original
declarations are not changed.

`tower_transport_mono` is the variant with `Monotone κ` for `hm`: the copies are `SetUniverses.TwM.d`. It
stops on a declaration that needs strictness. A constant sequence is monotone, so one inaccessible cardinal suffices for these copies.

`copy_with c' := c, a => b` adds a copy `c'` of the theorem `c`, whose proof uses `b` in place of `a`.
-/

open Lean Elab Command Meta

namespace SetUniverses.TowerTransport

/-- The copied declarations, with the universes at which they use the axiom. -/
initialize twExt : SimplePersistentEnvExtension (Name × Array Level) (Std.HashMap Name (Array Level)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (a, b) => m.insert a b
    addImportedFn := fun ass => ass.foldl (fun m as => as.foldl (fun m (a, b) => m.insert a b) m) {}
  }

/-- The name of a copy; `bd` for the variant with a monotone sequence. -/
def twName (bd : Bool) (n : Name) : Name := (if bd then `SetUniverses.TwM else `SetUniverses.Tw) ++ n

def isSeed (n : Name) : Bool :=
  n == ``Cardinal.exists_inaccessibles || n == ``Cardinal.inaccessible ||
    n == ``Cardinal.inaccessible_strictMono || n == ``Cardinal.inaccessible_isInaccessible

def addLevel (ls : Array Level) (l : Level) : Array Level :=
  let l := l.normalize
  if ls.any fun l' => l'.isEquiv l then ls else ls.push l

/-- The inductive types of the block of `n`, when `n` belongs to one. -/
def blockOf? (env : Environment) (n : Name) : Option (List Name) :=
  match env.find? n with
  | some (.inductInfo iv) => some iv.all
  | some (.ctorInfo cv) => match env.find? cv.induct with
    | some (.inductInfo iv) => some iv.all
    | _ => none
  | some (.recInfo rv) => some rv.all
  | _ => none

/-- The expressions of a declaration, or of the whole block. -/
def exprsOf (env : Environment) (n : Name) : Array Expr := Id.run do
  match blockOf? env n with
  | some is =>
    let mut es := #[]
    for i in is do
      if let some (.inductInfo iv) := env.find? i then
        es := es.push iv.type
        for c in iv.ctors do
          if let some ci := env.find? c then es := es.push ci.type
    return es
  | none => match env.find? n with
    | some ci => match ci.value? (allowOpaque := true) with
      | some v => return #[ci.type, v]
      | none => return #[ci.type]
    | none => return #[]

/-- The constants of an expression and the structures of its projections. -/
partial def namesOf (e : Expr) : Array Name :=
  ((go e).run ({}, #[])).2.2 ++ e.getUsedConstants
where
  go (e : Expr) : StateM (Std.HashSet Expr × Array Name) Unit := do
    if (← get).1.contains e then return
    modify fun s => (s.1.insert e, s.2)
    match e with
    | .app f a => go f; go a
    | .lam _ d b _ | .forallE _ d b _ => go d; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b => go b
    | .proj s _ b =>
      modify fun st => if st.2.contains s then st else (st.1, st.2.push s)
      go b
    | _ => return

/-- For each module, whether it imports the module of the axiom. The declarations of the others are not walked. A mistake here leaves the
axiom in a copy, which `#print axioms` shows. -/
def aboveOf (env : Environment) : Array Bool := Id.run do
  let some ax := env.getModuleIdxFor? ``Cardinal.exists_inaccessibles | return #[]
  let names := env.header.moduleNames
  let mut above : Std.HashSet Name := ({} : Std.HashSet Name).insert names[ax.toNat]!
  let mut r := #[]
  for i in [0:names.size] do
    let b := above.contains names[i]! || env.header.moduleData[i]!.imports.any fun im => above.contains im.module
    if b then above := above.insert names[i]!
    r := r.push b
  return r

/-- A declaration of a module that does not import the module of the axiom. -/
def below (ab : Array Bool) (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => !ab.getD i.toNat true
  | none => false

/-- The constants of an expression, with their levels. -/
partial def constsOf (e : Expr) :
    StateM (Std.HashSet Expr × Std.HashSet (Name × List Level)) Unit := do
  if (← get).1.contains e then return
  modify fun s => (s.1.insert e, s.2)
  match e with
  | .const d ls => modify fun s => (s.1, s.2.insert (d, ls))
  | .app f a => constsOf f; constsOf a
  | .lam _ d b _ | .forallE _ d b _ => constsOf d; constsOf b
  | .letE _ t v b _ => constsOf t; constsOf v; constsOf b
  | .mdata _ b => constsOf b
  | .proj _ _ b => constsOf b
  | _ => return

/-- The universes at which `n` uses the axiom; empty when `n` does not depend on it. -/
partial def levelsOf (ab : Array Bool) (env : Environment) (n : Name) : StateM (Std.HashMap Name (Array Level)) (Array Level) := do
  if let some r := (← get)[n]? then return r
  if let some r := (twExt.getState env)[n]? then return r
  if below ab env n then return #[]
  if isSeed n then
    let r := (env.find? n).elim #[] fun ci => (ci.levelParams.map Level.param).toArray
    modify (·.insert n r)
    return r
  let block := blockOf? env n
  -- the elements of a block have the same levels
  if let some (i :: _) := block then
    if i != n then
      let r ← levelsOf ab env i
      modify (·.insert n r)
      return r
  modify (·.insert n #[])
  let mut r : Array Level := #[]
  for e in exprsOf env n do
    let mut cs : Std.HashMap Name (Array Level) := {}
    for c in namesOf e do
      if (block.getD []).contains c then continue
      let rc ← levelsOf ab env c
      unless rc.isEmpty do cs := cs.insert c rc
    if cs.isEmpty then continue
    for (c, ls) in ((constsOf e).run ({}, {})).2.2 do
      let some rc := cs[c]? | continue
      let some ci := env.find? c | continue
      for l in rc do
        r := addLevel r (l.instantiateParams ci.levelParams ls)
  modify (·.insert n r)
  if let some is := block then for i in is do modify (·.insert i r)
  return r

structure St where
  /-- The variant with a monotone sequence. -/
  bd : Bool
  /-- `aboveOf` of the environment. -/
  above : Array Bool
  levels : Std.HashMap Name (Array Level) := {}
  added : Nat := 0

abbrev TM := StateT St MetaM

def getLevels (n : Name) : TM (Array Level) := do
  let env ← getEnv
  let s ← get
  let (r, m) := (levelsOf s.above env n).run s.levels
  set { s with levels := m }
  return r

/-- The fresh variables `κ, hm, hi`, for each level. -/
def withTowers {α : Type} (ls : List Level) (acc : Array (Level × Expr × Expr × Expr))
    (k : Array (Level × Expr × Expr × Expr) → TM α) : TM α := do
  match ls with
  | [] => k acc
  | l :: ls =>
    let s ← get
    -- the types are those of Metalean, with `κ` for its tower
    let typeOf (c : Name) (κ : Expr) : MetaM Expr := do
      let t ← inferType (mkConst c [l])
      return t.replace fun e => if e.isConstOf ``Cardinal.inaccessible then some κ else none
    let (a, s) ← withLocalDeclD `κ (← inferType (mkConst ``Cardinal.inaccessible [l])) fun κ => do
      let hmTy ← if s.bd then mkAppM ``Monotone #[κ]
        else typeOf ``Cardinal.inaccessible_strictMono κ
      withLocalDeclD `hm hmTy fun hm => do
        withLocalDeclD `hi (← typeOf ``Cardinal.inaccessible_isInaccessible κ) fun hi =>
          (withTowers ls (acc.push (l, κ, hm, hi)) k).run s
    set s
    return a

/-- The copy of an expression. `self` are the inductive types of the block that is copied, whose own
occurrences are applied to the same towers. -/
partial def rewrite (bd : Bool) (env : Environment) (lv : Std.HashMap Name (Array Level))
    (tw : Array (Level × Expr × Expr × Expr)) (e : Expr) : MetaM Expr := do
  let find (l : Level) : MetaM (Expr × Expr × Expr) := do
    match tw.find? fun t => t.1.isEquiv l.normalize with
    | some (_, t) => return t
    | none => throwError "tower_transport: no tower at level {l}"
  Core.transform e
    (pre := fun e => do
      match e with
      | .const c ls =>
        if bd && (c == ``Cardinal.inaccessible_strictMono || c == ``Cardinal.exists_inaccessibles) then
          throwError "tower_transport_mono: a use of {c}"
        if c == ``Cardinal.inaccessible then return .done (← find ls.head!).1
        if c == ``Cardinal.inaccessible_strictMono then return .done (← find ls.head!).2.1
        if c == ``Cardinal.inaccessible_isInaccessible then return .done (← find ls.head!).2.2
        if c == ``Cardinal.exists_inaccessibles then
          let (κ, hm, hi) ← find ls.head!
          let ty := (← inferType e)
          let p := ty.appArg!
          let pκ := (p.beta #[κ])
          let a := pκ.appFn!.appArg!
          let b := pκ.appArg!
          return .done (mkApp4 (mkConst ``Exists.intro ty.getAppFn.constLevels!) ty.appFn!.appArg! p κ
            (mkApp4 (mkConst ``And.intro) a b hm hi))
        let some r := lv[c]? | return .continue
        if r.isEmpty then return .continue
        let some ci := env.find? c | return .continue
        let mut args := #[]
        for l in r do
          let (κ, hm, hi) ← find (l.instantiateParams ci.levelParams ls)
          args := args ++ #[κ, hm, hi]
        return .done (mkAppN (.const (twName bd c) ls) args)
      | .proj s i b =>
        if (lv.getD s #[]).isEmpty then return .continue
        return .continue (some (.proj (twName bd s) i b))
      | _ => return .continue)

def addSync (d : Declaration) : MetaM Unit :=
  withOptions (fun o => o.setBool `Elab.async false) <| addDecl d

/-- Adds the copy of `n` and of what it needs. -/
partial def transport (n : Name) : TM Unit := do
  let env ← getEnv
  if isSeed n || env.contains (twName (← get).bd n) then return
  let r ← getLevels n
  if r.isEmpty then return
  if let some is := blockOf? env n then
    if let i :: _ := is then if i != n then return ← transport i
  let block := (blockOf? env n).getD []
  let mut all : Std.HashMap Name (Array Level) := {}
  for e in exprsOf env n do
    for c in namesOf e do
      if all.contains c then continue
      let rc ← getLevels c
      all := all.insert c rc
      unless rc.isEmpty || block.contains c do transport c
  -- the limit on heartbeats is for one declaration, as in a source file
  withCurrHeartbeats <| copyDecl n r all
where
 copyDecl (n : Name) (r : Array Level) (all : Std.HashMap Name (Array Level)) : TM Unit := do
  let env ← getEnv
  let some ci := env.find? n | throwError "tower_transport: unknown constant {n}"
  let bd := (← get).bd
  let n' := twName bd n
  let decl : Declaration ← withTowers r.toList #[] fun tw => do
    let fv := tw.foldl (init := #[]) fun a (_, κ, hm, hi) => a ++ #[κ, hm, hi]
    let close (lam : Bool) (e : Expr) : MetaM Expr := do
      let e ← try rewrite bd env all tw e catch e => throwError "{n}: {e.toMessageData}"
      if lam then mkLambdaFVars fv e else mkForallFVars fv e
    match ci with
    | .thmInfo tv => return .thmDecl { tv with
        name := n', type := ← close false tv.type, value := ← close true tv.value, all := [n'] }
    | .defnInfo dv => return .defnDecl { dv with
        name := n', type := ← close false dv.type, value := ← close true dv.value, all := [n'] }
    | .opaqueInfo ov => return .opaqueDecl { ov with
        name := n', type := ← close false ov.type, value := ← close true ov.value, all := [n'] }
    | .inductInfo iv =>
      let mut tys : List InductiveType := []
      for i in iv.all do
        let some (.inductInfo jv) := env.find? i | throwError "tower_transport: {i}"
        let mut cs : List Constructor := []
        for c in jv.ctors do
          let some cc := env.find? c | throwError "tower_transport: {c}"
          cs := cs ++ [{ name := twName bd c, type := ← close false cc.type }]
        tys := tys ++ [{ name := twName bd i, type := ← close false jv.type, ctors := cs }]
      return .inductDecl iv.levelParams (iv.numParams + fv.size) tys iv.isUnsafe
    | _ => throwError "tower_transport: {n} is not a theorem, a definition or an inductive type"
  try addSync decl
  catch e => throwError "tower_transport: the kernel rejects the copy of {n}: {e.toMessageData}"
  modifyEnv fun env => twExt.addEntry env (n, r)
  modify fun s => { s with added := s.added + 1 }
  if ci matches .defnInfo _ then setReducibilityStatus n' (← getReducibilityStatus n)
  if let .inductInfo iv := ci then
    -- a later structure can have a field of this type only when the type is compiled
    compileDecls (iv.all.map (twName bd)).toArray
    for i in iv.all do
      let ns := i :: match env.find? i with
        | some (.inductInfo jv) => mkRecName i :: jv.ctors
        | _ => []
      for c in ns do modifyEnv fun env => twExt.addEntry env (c, r)

def run (bd : Bool) (ids : Array Ident) : CommandElabM Unit := do
  let ns ← liftCoreM <| ids.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
  let (_, s) ← liftTermElabM <| (ns.forM transport).run { bd, above := aboveOf (← getEnv) }
  let env ← getEnv
  for n in ns do
    unless env.contains (twName bd n) do
      throwError "tower_transport: {n} does not depend on the axiom"
  logInfo m!"tower_transport: {s.added} declarations added"

elab "tower_transport" ids:(ppSpace ident)* : command => run false ids

elab "tower_transport_mono" ids:(ppSpace ident)* : command => run true ids

elab "copy_with" new:ident ":=" old:ident "," a:ident "=>" b:ident : command => liftTermElabM do
  let old ← realizeGlobalConstNoOverloadWithInfo old
  let a ← realizeGlobalConstNoOverloadWithInfo a
  let b ← realizeGlobalConstNoOverloadWithInfo b
  let some (.thmInfo t) := (← getEnv).find? old | throwError "{old} is not a theorem"
  let name := (← getCurrNamespace) ++ new.getId
  let value := t.value.replace fun
    | .const c ls => if c == a then some (.const b ls) else none
    | _ => none
  addSync (.thmDecl { t with name, value, all := [name] })
  addDeclarationRangesFromSyntax name (← getRef) new

end SetUniverses.TowerTransport
