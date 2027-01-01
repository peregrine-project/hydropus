import Middle.Inline.Arr.RunsK

/-!
# Generated programs over the table of the operations

`prim_gen seed count` makes programs at random and checks each one as `prim_ok` does; `primk_gen` does it for the front `.kernel`. The functions of the
programs are those of the records: the Lean functions that a record replaces (`swaps`) and those with an equation `_hydropus_eq`. A program is a term of
the wanted type: a function of the table with arguments made in the same way, a variable, a value from a number (`Seed`), or a `let` whose variable the
rest uses any number of times, so that objects are shared, borrowed and unique. A proof that a function wants is the hypothesis of an `if`. The value of a
result is a number (`Dig`). The element types are those of `elts`.

These are evaluations, not proofs.
-/

open Lean Meta

namespace Middle.Inline.Arr.Runs

/-! ## Values from numbers and numbers from values -/

class Seed (α : Type) where
  seed : Nat → α
class Dig (α : Type) where
  dig : α → Nat

instance : Seed Nat := ⟨fun n => n % 5⟩
instance : Seed UInt8 := ⟨fun n => .ofNat (n * 77)⟩
instance : Seed UInt32 := ⟨fun n => .ofNat (n * 70001)⟩
instance : Seed USize := ⟨fun n => .ofNat (n % 4)⟩
instance : Seed Char := ⟨fun n => .ofNat (n + 97)⟩
instance : Seed Bool := ⟨fun n => n % 2 == 0⟩
instance : Seed String := ⟨fun n => if n % 2 = 0 then "ab" else "ß"⟩
instance : Seed ByteArray := ⟨fun n => (ByteArray.empty.push (.ofNat n)).push 9⟩
instance {α} [Seed α] : Seed (Array α) := ⟨fun n => #[Seed.seed n, Seed.seed (n + 1), Seed.seed (n + 2)]⟩
instance {α} [Seed α] : Seed (List α) := ⟨fun n => [Seed.seed n, Seed.seed (n + 3)]⟩
instance {α} [Seed α] : Seed (Option α) := ⟨fun n => if n % 3 = 0 then none else some (Seed.seed n)⟩
instance {α β} [Seed α] [Seed β] : Seed (α × β) := ⟨fun n => (Seed.seed n, Seed.seed (n + 1))⟩

instance : Dig Nat := ⟨fun n => n % 1009⟩
instance : Dig UInt8 := ⟨UInt8.toNat⟩
instance : Dig UInt32 := ⟨fun n => n.toNat % 1009⟩
instance : Dig Char := ⟨fun c => c.toNat % 1009⟩
instance : Dig Bool := ⟨fun b => if b then 1 else 2⟩
instance : Dig String := ⟨fun s => s.utf8ByteSize⟩
instance : Dig ByteArray := ⟨fun a => a.size * 7 + (a.get! 0).toNat + (a.get! 2).toNat * 3⟩
def digL {α} [Dig α] : List α → Nat
  | [] => 5
  | a :: l => (Dig.dig a + 3 * digL l) % 1009
instance {α} [Dig α] : Dig (List α) := ⟨digL⟩
instance {α} [Dig α] : Dig (Array α) := ⟨fun a => a.size * 11 + digL a.toList⟩
instance {α} [Dig α] : Dig (Option α) := ⟨fun | none => 3 | some a => Dig.dig a + 1⟩
instance {α β} [Dig α] [Dig β] : Dig (α × β) := ⟨fun p => Dig.dig p.1 * 5 + Dig.dig p.2⟩

/-! ## The functions of the table -/

/-- The functions of Lean that the interface replaces. Constructors, fields and matches are not taken: a match has a motive, and `Seed` and `Dig` use
the other ones. -/
def tableFns (env : Environment) : List Name :=
  let own := prims.flatMap fun p => p.swaps.map (·.1)
  let eqs := env.constants.fold (init := []) fun l n _ => match n with
    | .str f "_hydropus_eq" => if prims.any (·.type.isPrefixOf f) then f :: l else l
    | _ => l
  ((own ++ eqs.filter fun f => !own.contains f).filter fun f => !primOpens.contains f).mergeSort (·.toString ≤ ·.toString)

abbrev Tm := Lean.Expr
def natE : Tm := mkConst ``Nat
def arrE (t : Tm) : Tm := Lean.mkApp (mkConst ``Array (List.cons 0 List.nil)) t

/-- The element types. -/
def elts : List Tm :=
  [natE, mkConst ``UInt8, mkConst ``UInt32, mkConst ``Char, mkConst ``Bool, mkConst ``String, mkConst ``ByteArray, arrE natE,
    arrE (mkConst ``ByteArray), Lean.mkApp (mkConst ``Option (List.cons 0 List.nil)) natE,
    mkApp2 (mkConst ``Prod (List.cons 0 (List.cons 0 List.nil))) natE (arrE natE)]

/-! ## Terms -/

structure Gen where
  rng : StdGen
  /-- how often each function was taken -/
  used : NameMap Nat := {}

abbrev GenM := StateRefT Gen MetaM

def rand (n : Nat) : GenM Nat := do
  let (k, g) := randNat (← get).rng 0 (n - 1)
  modify fun s => { s with rng := g }
  return k

def pick {α} [Inhabited α] (l : List α) : GenM α := return l[← rand l.length]!

/-- The value of the type `t` for the number `n + k`. -/
def seedE (n t : Tm) : GenM Tm := do
  mkAppOptM ``Seed.seed #[t, none, ← mkAppM ``HAdd.hAdd #[n, mkNatLit (← rand 7)]]

/-- The variables of type `t`. -/
def varsOf (t : Tm) (vs : List Tm) : MetaM (List Tm) := vs.filterM fun v => do isDefEq (← inferType v) t

mutual
/-- A term of type `t`, with the number `n` and the variables `vs`. -/
partial def genT (fs : List Name) (n : Tm) : Nat → List Tm → Tm → GenM Tm
  | 0, vs, t => do
    let l ← varsOf t vs
    if l.isEmpty || (← rand 4) == 0 then seedE n t else pick l
  | d + 1, vs, t => do
    match ← rand 12 with
    | 0 => genT fs n 0 vs t
    | 1 | 2 | 3 =>
      let u ← pick [arrE (← pick elts), mkConst ``ByteArray]
      let e ← genT fs n d vs u
      withLetDecl `x u e fun x => do mkLetFVars #[x] (← genT fs n d (x :: vs) t)
    | _ =>
      for _ in [0:30] do
        -- a function with an argument of a type that has no `Seed` is left out: its number of uses is 0
        let f ← pick fs
        if let some e ← (try genF fs n d vs t f catch _ => pure none) then return e
      genT fs n 0 vs t

/-- A call of `f` with the result type `t`, if there is one. -/
partial def genF (fs : List Name) (n : Tm) (d : Nat) (vs : List Tm) (t : Tm) (f : Name) : GenM (Option Tm) := do
  let c ← mkConstWithFreshMVarLevels f
  let (ms, bs, r) ← forallMetaTelescope (← inferType c)
  unless ← isDefEq r t do return none
  let mut hyp : Option (Tm × Tm) := none
  for m in ms, b in bs do
    if ← m.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← inferType m)
    if ty.isSort then
      unless ← isDefEq m (← pick elts) do return none
    else if b.isInstImplicit then
      let some i ← synthInstance? ty | return none
      unless ← isDefEq m i do return none
    else if ← isProp ty then
      if hyp.isSome then return none
      hyp := some (ty, m)
    else if ty.isForall then return none
    else m.mvarId!.assign (← genT fs n d vs ty)
  modify fun s => { s with used := s.used.insert f ((s.used.find? f).getD 0 + 1) }
  let e := mkAppN c ms
  match hyp with
  | none => return some (← instantiateMVars e)
  | some (p, m) =>
    let p ← instantiateMVars p
    let e ← instantiateMVars e
    let other ← genT fs n 0 vs t
    let thn ← withLocalDeclD `h p fun h => do mkLambdaFVars #[h] (e.replace fun x => if x == m then some h else none)
    let els ← withLocalDeclD `h (mkNot p) fun h => mkLambdaFVars #[h] other
    return some (← mkAppOptM ``dite #[t, p, none, thn, els])
end

/-- The body of a program: a value of a random type of the table, as a number. -/
def genBody (fs : List Name) (d : Nat) (n : Tm) : GenM Tm := do
  let ty ← pick [arrE (← pick elts), mkConst ``ByteArray, natE]
  let val ← genT fs n d List.nil ty
  let u ← instantiateMVars (← mkAppM ``Dig.dig (Array.singleton val))
  if u.hasExprMVar then throwError "the generated term has a hole: {u}"
  return u

/-- Two declarations: `f n`, which is not inlined, so that Lean does not compute the program, and `f 3`. -/
def addGen (f : Name) (body : Tm) : MetaM Name := do
  let nat := mkConst ``Nat
  let one (g : Name) (ty v : Tm) (no : Bool) : MetaM Unit := do
    let v ← instantiateMVars v
    let ls := (collectLevelMVars {} v).result
    for l in ls do discard <| isLevelDefEq (.mvar l) 0
    let v ← instantiateMVars v
    addDecl <| .defnDecl { name := g, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }
    if no then setInlineAttribute g .noinline
    compileDecl (← getConstInfo g).toDeclaration!
  one (f ++ `fn) (← mkArrow nat nat) body true
  one f nat (Lean.mkApp (mkConst (f ++ `fn)) (mkNatLit 3)) false
  return f

/-- The programs of a seed. -/
def genProgs (seed count depth : Nat) : MetaM (List (Name × Tm) × NameMap Nat) := do
  let fs := tableFns (← getEnv)
  let go : GenM (List (Name × Tm)) := (List.range count).mapM fun i => do
    let v ← withLocalDeclD `n (mkConst ``Nat) fun n => do mkLambdaFVars #[n] (← genBody fs depth n)
    return (← addGen (.num (.num `gen seed) i) v, v)
  let (l, s) ← go.run { rng := mkStdGen seed }
  return (l, s.used)

/-- The checks of one program; the result is the number of the objects that it allocates. -/
def genOne (kernel : Bool) (f : Name) (k : Nat) : MetaM Nat := do
  unless kernel do if let .error e ← premises f k then throwError "{e}"
  let p ← if kernel then pure (kernelProg (← sourceP (.const f .nil))) else arrFront f
  let p ← ofExcept p
  okRun f k p
  return (← ofExcept (arrayRun p .br true true)).2.allocated

/-- All programs of a seed. With `log` it writes a line for each program to this file when it is done. -/
def genRun (kernel : Bool) (seed count depth : Nat) (log : Option String) : MetaM MessageData := do
  let (ps, used) ← genProgs seed count depth
  let mut bad : List MessageData := []
  let mut objs := 0
  for (f, v) in ps do
    let t0 ← IO.monoMsNow
    let k ← unsafe evalConst Nat f
    let r : Except String Nat ← try pure (Except.ok (← withCurrHeartbeats (genOne kernel f k)))
      catch e => pure (Except.error (← e.toMessageData.toString))
    if let some file := log then
      let h ← IO.FS.Handle.mk file .append
      h.putStrLn s!"{f} = {k}: {(← IO.monoMsNow) - t0} ms, {match r with | .ok n => s!"{n} objects" | .error e => (e.take 300).toString}"
    match r with
    | .ok n => objs := objs + n
    | .error e => bad := m!"{f} = {k}: {(e.take 600).toString}\n{v}" :: bad
  let use := (tableFns (← getEnv)).map fun f => s!"{f} {(used.find? f).getD 0}"
  let head := m!"{count - bad.length} of {count} right, {objs} objects\n{", ".intercalate use}"
  if bad.isEmpty then return head else throwError "{head}\n{MessageData.joinSep bad.reverse "\n"}"

/-- `prim_gen seed count depth`, and a file for the log if wanted -/
elab "prim_gen " s:num c:num d:num l:(str)? : command => Elab.Command.liftTermElabM do
  logInfo (← genRun false s.getNat c.getNat d.getNat (l.map (·.getString)))
/-- `primk_gen seed count depth`, and a file for the log if wanted -/
elab "primk_gen " s:num c:num d:num l:(str)? : command => Elab.Command.liftTermElabM do
  logInfo (← genRun true s.getNat c.getNat d.getNat (l.map (·.getString)))

end Middle.Inline.Arr.Runs
