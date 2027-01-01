import Middle.Inline.Checks.Fast

/-!
# Tests of the output checks on small modules

200 modules from a generator with a fixed start, of 2 to 6 functions with calls, addresses, memory, and one to three blocks. For each one:

* it builds, and so does its part from `f0`;
* the part passes pure-veir's comparison `usedB`, which `part_same` replaces;
* the total reader with the builder, and VeIR's parser, give the built module back from the text (`text_reads`, `veirReads`).

**Controls**: after a change of one constant in `f0`, `usedB` is false, and VeIR's parser does not read the old module from the new text. A module that
defines a linked function, or an own name, is refused by `linkedL` or `ownFreeB`. A module in which a used value has no definition does not build. One in which a
definition does not dominate its use builds, and VeIR's parser refuses its text: so a writer of files needs `veirReads` beside the theorems. The real
programs are in `Hydropus/IO/TestChecks.lean`.
-/

open PureVeir.Compiler PureVeir.Proof
open Middle.RouteRR.RcM Middle.Inline.Big

namespace Middle.Inline.Checks.Test

/-- A step of the generator: a number below `n`. -/
def rnd (n : Nat) : StateM Nat Nat := fun s =>
  let s := (s * 1103515245 + 12345) % 2 ^ 31
  ((s / 65536) % n, s)

def i64 : MTy := .i 64

/-- An operation, and the name of its result if this is an `i64`. `vs` are the names in scope, and `n` is the number of functions. -/
def genOp (n : Nat) (vs : List String) (r : String) : StateM Nat (List MOp × List String) := do
  let a := vs.getD (← rnd vs.length) "c"
  let b := vs.getD (← rnd vs.length) "c"
  let f := s!"f{← rnd n}"
  match ← rnd 6 with
  | 0 => return ([.const r i64 (Int.ofNat (← rnd 100) - 50)], [r])
  | 1 => return ([.binop r "add" i64 a b], [r])
  | 2 => return ([.binop r "mul" i64 a b], [r])
  | 3 => return ([.call r i64 f ([(a, i64)])], [r])
  | 4 => return ([.addressof (r ++ "p") f, .cast r "ptrtoint" .ptr i64 (r ++ "p")], [r])
  | _ => return ([.alloca (r ++ "p") a, .store b i64 (r ++ "p"), .load r i64 (r ++ "p")], [r])

def genOps (n : Nat) (b : String) : Nat → List String → StateM Nat (List MOp × List String)
  | 0, vs => return ([], vs)
  | k + 1, vs => do
    let (o, r) ← genOp n vs s!"{b}v{k}"
    let (os, vs) ← genOps n b k (r ++ vs)
    return (o ++ os, vs)

/-- The function `f{i}` of `n` functions. Each fifth one but `f0` has no body. -/
def genFun (n i : Nat) : StateM Nat MFunc := do
  if (← rnd 5) = 0 && i ≠ 0 then return ⟨s!"f{i}", [i64], i64, []⟩
  let (o1, vs) ← genOps n "a" (← rnd 5) (["c", "x"])
  let entry (t : MTerm) : MBlock := ⟨"entry", [("x", i64)], (.const "c" i64 7 :: o1).toArray, t⟩
  let last := vs.headD "c"
  match ← rnd 3 with
  | 0 => return ⟨s!"f{i}", [i64], i64, [entry (.ret (last, i64))]⟩
  | 1 =>
    let (o2, ws) ← genOps n "b" (← rnd 4) ("y" :: vs)
    return ⟨s!"f{i}", [i64], i64, [entry (.br "one" ([(last, i64)])), ⟨"one", [("y", i64)], o2.toArray, .ret (ws.headD "c", i64)⟩]⟩
  | _ =>
    let (o2, _) ← genOps n "b" (← rnd 4) vs
    return ⟨s!"f{i}", [i64], i64, [entry (.switch last i64 "two" ([(3, "one")])), ⟨"one", [], o2.toArray, .br "two" ([])⟩,
      ⟨"two", [], #[], .ret (last, i64)⟩]⟩

def genModule : StateM Nat MModule := do
  let n := 2 + (← rnd 5)
  return ⟨← (List.range n).mapM (genFun n)⟩

/-- The module with 8 for the constant 7 at the start of `f0`. -/
def change (m : MModule) : MModule := ⟨m.funcs.map fun f => if f.name != "f0" then f else
  { f with blocks := f.blocks.map fun b => { b with ops := b.ops.map fun
    | .const "c" t _ => .const "c" t 8
    | o => o } }⟩

def comp (m : MModule) : Compiled := ⟨m, [], [], []⟩

def build (m : MModule) : Except String VBuilt :=
  match buildC (comp m) with
  | some q => .ok q
  | none => .error "does not build"

/-- One module; the answer says whether the part is smaller. -/
def one (m : MModule) : Except String Bool := do
  let q ← build m
  let m' := pruneMod (["f0"]) m
  let q' ← build m'
  let K := (usedNames (["f0"]) m).map sym
  let same := fun q₁ q₂ : VBuilt => PureVeir.Proof.Used.usedB K 1000 (bare q₁) (bare q₂)
  unless same q q' do throw "the part differs"
  for p in [q, q'] do
    unless Hydropus.Print.printableB p.C.module do throw "not printable"
    let some b := (Hydropus.Print.readMlir p.C.module.print).bind buildModule | throw "the total reader fails"
    unless (moduleDiff b.ctx b.mop p.b.ctx p.b.mop).isNone do throw "the total reader gives another module"
    unless veirReads p.C do throw "VeIR's parser gives another module"
  let c ← build (change m')
  if same q c then throw "the changed part passes"
  if readsB c.C.module.print q'.b then throw "the text of the changed part passes"
  return m'.funcs.length < m.funcs.length

def many : Nat → StateT Nat (Except String) Nat
  | 0 => return 0
  | k + 1 => do
    let s ← get
    let (m, s') := genModule.run s
    set s'
    match one m with
    | .ok b => return (← many k) + if b then 1 else 0
    | .error e => throw s!"{e}:\n{m.print}"

#eval show Lean.CoreM Unit from do
  match (many 200).run' 1 with
  | .error e => throwError e
  | .ok k => unless 50 ≤ k do throwError "only {k} of 200 parts are smaller"

/-! ## Controls of the gate -/

def body (n : String) : MFunc := ⟨n, [i64], i64, [⟨"entry", [("x", i64)], #[], .ret ("x", i64)⟩]⟩

#guard linkedL (comp ⟨[body "f0", ⟨"pg_alloc", [i64], .ptr, []⟩]⟩)
#guard !linkedL (comp ⟨[body "f0", body "pg_alloc"]⟩)
#guard ownFreeB (comp ⟨[body "f0"]⟩)
#guard NumAlloc.ownFns.all fun f => !ownFreeB (comp ⟨[body "f0", body f.name]⟩)
#guard !NumAlloc.ownFns.isEmpty
-- a value without a definition, two functions of one name, and a name that the printer cannot write
#guard (buildModule ⟨[⟨"f0", [i64], i64, [⟨"entry", [("x", i64)], #[], .ret ("y", i64)⟩]⟩]⟩).isNone
#guard (buildModule ⟨[body "f0", body "f0"]⟩).isNone
#guard !Hydropus.Print.printableB ⟨[body "f\"0"]⟩

/-- `two` returns the value `v`. If this is `a`, the run may come from `entry`, where `a` has no value yet. -/
def skip (v : String) : Compiled := comp ⟨[⟨"f0", [i64], i64, [⟨"entry", [("x", i64)], #[], .switch "x" i64 "two" ([(3, "one")])⟩,
  ⟨"one", [], #[.const "a" i64 1], .br "two" ([])⟩, ⟨"two", [], #[], .ret (v, i64)⟩]⟩]⟩

-- The builder does not ask that a definition dominates its uses, and VeIR's parser does: `veirReads` is not implied by the other checks.
#guard (buildC (skip "x")).isSome && Hydropus.Print.printableB (skip "x").module && veirReads (skip "x")
#guard (buildC (skip "a")).isSome && Hydropus.Print.printableB (skip "a").module && !veirReads (skip "a")

end Middle.Inline.Checks.Test
