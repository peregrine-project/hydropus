import Hydropus.Tools
import DecNative
import Middle.E2E.DecStd
import Middle.E2E.RealRelType

/-!
# A decision by a run of the compiled term

`compiled_decide ht` proves a closed goal by one run of a compiled program: `theorem t : sorted 40000 < 65537 := by compiled_decide ht`. `ht : Tower` is the
assumption on cardinals, an axiom or a hypothesis of the theorem.

## When to use it

The time of a use hardly depends on the size of the data, but without a certificate it is some seconds. So `decide +kernel` is better for a computation of up to
about 4 s, such as an insertion sort of 400 numbers, and the tactic is better above. `native_decide` is faster for all these goals but the largest sorts, and trusts more: Lean's
compiler and interpreter with all `@[extern]` and `@[implemented_by]` functions, none of which has a proof.

**`@[compiled]`** on a function `f` of one to four numbers, with a value in `ℕ` or `Bool`, makes a certificate: the checks and the proof about the source are made once, for
all inputs, in the time of one goal. A goal about `f 400`, in this file or a later one, then only runs the stored module. The arguments are literals, below `2^63` for one argument,
`2^31 - 1` for two, `2^21 - 3` for three and `2^15 - 5` for four. For another shape define such a function first: `@[compiled] def fillSize (n : ℕ) : ℕ := (fill n .leaf).size`.

Milliseconds, with the kernel's checks in one thread, one or two runs each, on a machine with 20 cores and other work (its load was not measured; the same goal took up to twice as long
in another run, and the first goal of a file up to 5 s more):

| goal | with a certificate | `compiled_decide` | `decide +kernel` | `native_decide` |
|---|---|---|---|---|
| insertion sort of 400 numbers | 390 to 690 | 4300 | 4600 | 18 |
| of 1000 numbers | 330 to 400 | 4300 | 28000 | 42 |
| of 10000 numbers | 420 to 440 | 4900 | not run | 2600 |
| of 40000 numbers | 2100 to 2500 | 7000 | not run | not run |
| 500 insertions into a search tree | 260 to 270 | 7900 to 8700 | 320 | 3 |
| 5000 insertions | 290 to 360 | 8900 | 9500 | 10 |
| 50000 insertions | 290 to 420 | 9400 | not run | 76 |

Two later runs, when the machine was about 1.8 times as slow (`compiled_decide` took 7900 to 9400 ms for the sort of 400 numbers):

| goal | with a certificate | `compiled_decide` | `decide +kernel` | `native_decide` |
|---|---|---|---|---|
| 500 insertions into the search tree above | 560 to 580 | 14400 to 16300 | 470 to 770 | not run |
| 500 insertions into a `Tree α` at `ℕ` | 860 | 11400 to 13600 | 280 to 1000 | 5 |
| 5000 insertions into this one | 480 | 15600 | 11200 | 22 |
| 50000 insertions into this one | 610 | 13600 | not run | 160 |

With a certificate nearly all of the time is `clang`. Without one, the parts of a goal about the sort are 0.6 s for the source as data, 0.8 to 1.2 s for the checks by compiled code, 3 s for the
kernel, and 0.3 s for `clang` and the run; for the tree the check of the class takes 5 s, and the relation for the type 0.4 s. A further goal of a conjunction without a certificate takes 0.4 to
0.6 s; up to 32 share one run. Build `DecNative:shared` first, else the checks are interpreted, which takes much longer; `lake build Middle.E2E.DecTac` does it.

## What a goal may use

Numbers, `Bool`, lists, pairs, `Option`, `Sum`, structures, and the user's types without indices, if they are not mutual or nested; `=`, `<`, `≤`, `≠`, `¬`, `∧`, `∨` and
`if` on numbers; functions that are not polymorphic, by structural recursion or by recursion on a measure in `ℕ` (`termination_by n - i`). The measure
is a part of the program, so `l.length` is refused as polymorphic, and a function `len : List ℕ → ℕ` of the user is accepted. Proofs in a program may use `funext`.
Other goals are refused with the reason. Refused are also string literals, and recursion on a measure that is mutual, or whose result type depends on the arguments or has no value
of at most three nested constructors.

The parameters of a type are types, at any level, and a function is about one instance, such as `Tree ℕ → ℕ`. The fields of a constructor are in any order: for
`node (l : Tree α) (x : α) (r : Tree α)` the source has a recursive function in place of `Tree.rec` (`hasMidField`).

## What a use trusts

Lean's kernel, `ht`, and five axioms for each run, below the name of the theorem (`#print axioms`). With a certificate the first three are below `f._compiled`, once for
all goals. The text of the module is stored beside the certificate, and the name of `axOut` ends with the hash of the text that was checked. Before the text runs, `checkCert`
asks that the axiom with the hash of this text is there, that the certificate is proved from it, and that the certificate has the statement for `f`. This check is against mistakes,
not against an attacker: a program in the file can add axioms in any case, and the hash has only 64 bits.

* `axSource`, `axClass`, `axOut`: three checks of the source and the module return `true`. They were computed by compiled code. So Lean's compiler, the C compiler and the
  loaded library are trusted here. The library is used only if the hash of the present functions is in the name of its function.
* **`axRun`** (`Returned`): the module, run once at 0, returned 1; with a certificate: run at the number `x` of the goal, it returned `v`. This trusts
  - the step to LLVM IR: `Returned` speaks of the module in its own syntax and of the semantics `interpretSym`, and `clang` gets `llvmText (llvmModule own m)`. The two modules
    have the same runs but for their symbols (`Hydropus.Rename.llvmModule_alike`, whose start has the same addresses under the new names), but no theorem says that LLVM gives this text the
    meaning of `interpretSym`. Checked is only that the reader `readLlvm` takes the text back (`printableB`, 9 to 16 ms) and that VeIR builds the module (`checkPrintable_llvm`);
  - `clang`, the run-time system in C, the operating system and the processor. The environment variable `HYDROPUS_CLANG` may name any program as `clang`;
  - the file `hydropus_rt_<hash>.o` beside the compiled modules: an object of the run-time system that is there is used again. The hash is that of its sources, the options and the
    path of `clang`. Neither the content of the file nor the version of `clang` is checked, so delete the file after an upgrade of `clang` at the same path.
* **`axFits`** (`Fits`): the model of this run returns too. This is an assumption without a proof, and nothing checks it.

The kernel checks the rest: that the goal follows from the test, that the source computes the test, and that the module computes what the source does.

## How it works

`closedTests` turns the goals into tests `q : Bool`, and `decideRun` proves `q = true` by one run of the module of the
program `fun x => ofBool (test (n + x) ..) * ..` at 0, where `test` is `q` as a function of its numbers `n`.

1. The source of the program is stored as data, and so are the declarations of the model (`dataOf`).
2. Compiled code (`runChecks`) runs the checks `checksB`, `inClassFun` and `outWordB` on these data. Each adds **one axiom, which says that this check is true**.
3. The kernel checks that the source computes the program (`RunsAt`), with the proofs of `#real_fun` and those of `DecStd.lean`.
4. The module is compiled and run at 0. If it returns 1, **the axiom `axRun`** says exactly this (`Returned`, for addresses of 64 bits). **The axiom `axFits`** says
   that the model of the run returns too (`Fits`). Nothing checks it: see there why it should follow. `value_of_word` gives `q = true`.

For a certificate (`certify`) the program is `f` itself, and the theorem `f._compiled` is `value_of_word` for all `x` and `v`. `runCalls` replaces the calls in a goal by their values.
With two to four arguments the program is `fun x => f (x % p₀) (x % p₁) ..` for the numbers `moduli`, which have no common factors. The tactic computes `x` from the arguments, and
the kernel checks the remainders.
-/

set_option autoImplicit false

namespace Hydropus.IO.Word
open Middle.Inline.Hyd.Prep (UserSource)
open Lean Meta Elab Hydropus.IO.Fold Hydropus.IO.Instance

initialize registerTraceClass `compiled_decide

/-- The time of a step, for `set_option trace.compiled_decide true`. -/
def timed {α : Type} (what : String) (x : TermElabM α) : TermElabM α := do
  let t ← IO.monoMsNow
  let r ← x
  trace[compiled_decide] "{what}: {(← IO.monoMsNow) - t} ms"
  return r

/-- The shared library of `DecNative.lean`, if it is there and has the machine code with the name `sym`. The name has a hash of the code. -/
def nativeLib (sym : String) : IO (Option System.FilePath) := do
  let lib := (← findOLean `DecNative).withFileName "../libmiddle_DecNative.so"
  unless ← lib.pathExists do return none
  return if ((← Dynlib.load lib).get? sym).isSome then some lib else none

/-- `DecNative.Source` stands for `UserSource`. -/
unsafe def nativeChecksImpl (u : UserSource) (D : List ConstantInfo) : List Bool × Option String := DecNative.checks (unsafeCast u) D
/-- `runChecks` as machine code. Only after `loadDynlib`. -/
@[implemented_by nativeChecksImpl] opaque nativeChecks (u : UserSource) (D : List ConstantInfo) : List Bool × Option String

/-- `runChecks`: as machine code if there is a library of the present code, else by the interpreter. -/
def checksOf (u : UserSource) (D : List ConstantInfo) : MetaM (List Bool × Option String) := do
  let some sym := getExternNameFor (← getEnv) `c ``DecNative.checks | throwError "compiled_decide: no name of the machine code"
  if let some lib ← nativeLib sym then
    loadDynlib lib
    return nativeChecks u D
  trace[compiled_decide] "the checks are interpreted: `lake build DecNative:shared` makes their machine code"
  return runChecks u D

/-- **The only place that makes axioms**: `type` is known by compiled code only. -/
def assume (name : Name) (type : Lean.Expr) : MetaM Unit := do
  addDecl <| .axiomDecl { name, levelParams := .nil, type := ← instantiateMVars type, isUnsafe := false }

/-- `b = true`. -/
def isTrue (b : Lean.Expr) : Lean.Expr := mkApp3 (mkConst ``Eq (.cons (.succ .zero) .nil)) (mkConst ``Bool) b (mkConst ``true)

/-- The names of the constants below `ns`, for the quotations. `model` is a term. -/
structure Ids where
  (source new main checked real : Lean.Ident) (model : Term)
def idsOf (ns : Name) : MetaM Ids := do
  let i := fun (s : Name) => mkIdent (`_root_ ++ ns ++ s)
  let pre := i `pre
  return ⟨i `source, i `new, i `main, i `checked, i (ns ++ `prog), ← `($pre ++ Std.model)⟩

/-- Runs a command outside of all namespaces. -/
def cmd (c : Command.CommandElabM Unit) : MetaM Unit :=
  liftCommandElabM <| Command.withScope (fun s => { s with currNamespace := .anonymous }) c

/-- The source `ns.source` with its data. -/
def userAt (ns : Name) : MetaM Term := do
  let ⟨source, new, main, _, _, _⟩ ← idsOf ns
  `(userOf $source $new $main)
/-- The statement of the axiom `axOut` for the source below `ns`. -/
def outType (ns : Name) : TermElabM Lean.Expr := do
  let user ← userAt ns
  instantiateMVars (isTrue (← Term.withSynthesize <| Term.elabTermEnsuringType (← `(outWordB (UserSource.src $user))) (mkConst ``Bool)))

/-- The functions with a theorem in `DecStd.lean`, and the theorem that takes it to the program. -/
def stdOps : List (Name × Name) := [(``Nat.add, ``op_nat), (``Nat.sub, ``op_nat), (``Nat.mul, ``op_nat), (``KleeneReal.RelTest.modN, ``op_nat), (``Nat.beq, ``op_bool),
  (``Nat.ble, ``op_bool), (``ofBool, ``op_ofBool)]

/-- The declarations `D` of a program as `pre ++ Std.model`: the first part, and all. -/
def splitStd (u : UserSource) (D : List ConstantInfo) : MetaM (List ConstantInfo × List ConstantInfo) := do
  let v := declView (← getEnv) u.src
  let S := Std.names.filterMap fun n => (D.find? (·.name == n)).orElse fun _ => v.find? n
  unless (← getConstInfoDefn ``Std.model).value == toExpr S do throwError "compiled_decide: the declarations of the number functions are not those of the library"
  let known := NameSet.ofList Std.names
  let pre := D.filter (!known.contains ·.name)
  return (pre, pre ++ S)

/-- The functions for a theorem `ns.c`, each after those that it calls, without `stdOps`; `true` if it is needed. Without one `c` is unfolded at each use. -/
def functions (D : List ConstantInfo) (root : Name) : List (Name × Bool) := Id.run do
  let defs : NameMap DefinitionVal := D.foldl (fun m c => match c with | .defnInfo d => m.insert d.name d | _ => m) {}
  let own := fun (n : Name) => match n with
    | .str p s => s == "brecOn" || p matches .str _ "brecOn" || s == "below" || s == "casesOn" || s == "recOn" || s == "ctorIdx" || s == "noConfusionType" ||
      (stdOps.lookup n).isSome
    | _ => false
  let mut seen : NameSet := {}
  let mut out : Array (Name × Bool) := #[]
  let mut todo : List (Name × Bool) := .cons (root, false) .nil
  repeat
    let .cons (n, done) rest := todo | break
    todo := rest
    let some d := defs.find? n | continue
    let cs := d.value.getUsedConstants
    if done then
      let needed := n.getPrefix == root.getPrefix || cs.any (· matches .str _ "brecOn")
      let copied := n.components.any (·.toString.startsWith "_test") -- a function of the goal, by `closedTests`
      if needed || copied && !(n.getString!.startsWith "_f" || n.getString!.startsWith "match_") then out := out.push (n, needed)
    else if !seen.contains n && !own n then
      seen := seen.insert n
      todo := cs.toList.map (·, false) ++ (n, true) :: todo
  return out.toList

/-- The name of the axiom `axOut` on the module, with the hash of the text `code` that the same run of the checks printed. -/
def outName (ns : Name) (code : String) : Name := ns ++ .mkSimple s!"axOut_{hash code}"

/-- Adds the proof of `RunsAt` and of `Checked` for the program `ns.prog`, from the data and the axioms below `ns`. -/
def addChecked (ns : Name) (D : List ConstantInfo) (code : String) : TermElabM Unit := do
  let ⟨source, new, main, checked, real, model⟩ ← idsOf ns
  let ax := mkConst (ns ++ `axClass)
  let define := fun (s : Name) (value : Lean.Expr) => do
    addDecl <| .defnDecl { name := ns ++ s, levelParams := .nil, type := ← inferType value, value, hints := .abbrev, safety := .safe }
  let prove := fun (s : Name) (value : Lean.Expr) => do addDecl <| .thmDecl { name := ns ++ s, levelParams := .nil, type := ← inferType value, value }
  let D' ← Term.withSynthesize <| Term.elabTermEnsuringType model (toTypeExpr (List ConstantInfo))
  timed "kernel: facts on Nat, List and their functions" do
    define `P (.app (mkConst ``declsP) (← instantiateMVars D'))
    let P := mkConst (ns ++ `P)
    addDecl <| .thmDecl { name := ns ++ `sub, levelParams := .nil, type := mkApp2 (mkConst ``EraseProof.SubEnv) (mkConst ``Std.P) P,
                          value := ← mkAppOptM ``sub_of_class #[none, mkConst (ns ++ `pre), none, ax] }
    let sub := mkConst (ns ++ `sub)
    prove `natD (mkApp2 (mkConst ``natP) P sub)
    prove `listD (mkApp2 (mkConst ``listP) P sub)
    define (`Rep ++ ``Bool) (.app (mkConst ``boolRep) P)
    for (c, t) in stdOps do prove c (mkApp5 (mkConst t) P sub (toExpr c) (mkConst c) (mkConst (`Hydropus.IO.Word.Std ++ c)))
  let env ← getEnv
  let types := D.reverse.filterMap fun c => match c with
    | .inductInfo iv => if KleeneReal.Gen.isDataType iv && !isClass env iv.name && !(``Nat :: ``Bool :: ``List :: .nil).contains iv.name then some iv.name else none
    | _ => none
  for T in types do
    timed s!"kernel: the type {T}" do
      try cmd (KleeneReal.Gen.addType ns T) catch e => throwError "compiled_decide: the type `{T}`: {e.toMessageData}"
  let decls := fun n => (D.find? (·.name == n)).map NaturalModel.E4.Gen.modelDecl
  for (c, needed) in functions D (ns ++ `prog) do
    timed s!"kernel: the source of {c}" do
      try KleeneReal.Gen.addFun ns (mkConst (ns ++ `P)) decls c
      catch e => if needed then throwError "compiled_decide: no proof about the source of `{c}`: {e.toMessageData}"
  let root := `_root_ ++ ns
  let (P, prog, a1, a2, a3) := (mkIdent (root ++ `P), mkIdent (root ++ `prog), mkIdent (root ++ `axSource), mkIdent (root ++ `axClass), mkIdent (outName root code))
  let q : Term := quote (ns ++ `prog)
  timed "kernel: the premises" do cmd <| do Command.elabCommand (← `(theorem $checked : Checked (userOf $source $new $main) $P $prog where
    cfg := rfl
    source := $a1
    cls := ⟨300, modelNames ($model), modelView ($model), (decls_of_class $a2).1, $a2⟩
    out := $a3
    runs := by
      rw [show (userOf $source $new $main).src.e = Lean.Expr.const $q .nil by krfl]
      exact .of_runsTo (.of_ev (by krfl) (fun _ => by krfl) $real)))

/-- A constructor of the recursive type `iv` with a field after a recursive one that is not recursive. -/
def midField (iv : InductiveVal) : MetaM Bool := iv.ctors.anyM fun c => do
  let recs ← forallTelescope (← getConstInfo c).type fun xs _ => (xs.toList.drop iv.numParams).mapM fun x => return (← inferType x).isAppOf iv.name
  return (recs.dropWhile (!·)).contains false

/-- The program `root` has a type `T α` with such a constructor. The check of the source has no case for a bare `T.rec` of it, since a field `x : α` can have an
empty type. So the front has to put the function `T.rec._hydropus_rec := T.rec` in its place (`RecBody.lean`). -/
def hasMidField (root : Name) : MetaM Bool := do
  let env ← getEnv
  let mut (seen, todo) := (({} : NameSet), root :: .nil)
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n || (env.getModuleIdxFor? n).any fun i => env.header.moduleNames[i]!.getRoot == `Init then continue
    seen := seen.insert n
    match env.find? n with
    | some (.defnInfo d) => todo := d.value.getUsedConstants.toList ++ todo
    | some (.inductInfo iv) =>
      if iv.numParams > 0 && iv.isRec && (← midField iv) then return true
    | _ => pure ()
  return false

/-- Compiles the program `ns.prog`, checks it, and adds `ns.checked`. The result is the LLVM IR of the module. -/
def prepare (ns : Name) : TermElabM String := do
  let env ← getEnv
  match ← timed "front" do return Erasure.collectDepsMachine (Erasure.EnvView.ofEnvironment env) GenMachTest.cfgM (mkConst (ns ++ `prog)) with
  | .error (.outOfFragment m) | .error (.fuel m) | .error (.failed m) => throwError "compiled_decide: outside the class: {m}"
  | .error (.nameCollision a b) => throwError "compiled_decide: outside the class: `{a}` and `{b}` have one name in the program"
  | .ok _ => pure ()
  -- in the environment of a theorem the front cannot declare or check a new function; the result is data and needs none of its declarations
  let data := (dataOf (ns ++ `prog)).run'
  let (u, D) ← timed "source" (if ← hasMidField (ns ++ `prog) then withoutModifyingEnv data else data)
  let (pre, D) ← timed "split" (splitStd u D)
  let more := modelNames D
  let w ← timed "stored source" (return storedOf (← getEnv) u more)
  let s := w.src
  let ([source, cls, out], code) ← timed "checks" (checksOf w D) | throwError "compiled_decide: three checks expected"
  unless source do
    let why := match Middle.Inline.Hyd.sourceEnv none w with | .error m => m | .ok _ => "the front"
    throwError "compiled_decide: the check of the source fails: {why}"
  unless cls do
    if let .error m := NaturalModel.E4.Gen.Mach.acceptFunM (NaturalModel.E4.Gen.Mach.opsChk (opsKB 300)) 300
        (NaturalModel.E4.Gen.Mach.classP (modelView D) (modelNames D)) s.view s.cfg s.e then throwError "compiled_decide: outside the class: {m}"
    throwError "compiled_decide: outside the class"
  let (true, some code) := (out, code) |
    let why := match kernelPure foldCfg.route.box s >>= emit foldCfg with | .error e => toString e | .ok o => o.why.getD (if out then "the verified reader does not take its LLVM IR back (`printableB`)" else "it is not of the form of the theorem")
    throwError "compiled_decide: the check of the module fails: {why}"
  timed "data" do
    addSourceWith ns u more
    discard <| Steps.addData (ns ++ `pre) (toTypeExpr (List ConstantInfo)) (toExpr pre)
  let model := (← idsOf ns).model
  let user ← userAt ns
  let prop := fun (t : Term) => Term.elabTermEnsuringType t (mkConst ``Bool)
  assume (ns ++ `axSource) (isTrue (← prop (← `(checksB none $user))))
  assume (ns ++ `axClass) (isTrue (← prop (← `(inClassFun 300 (modelNames ($model)) (modelView ($model)) (UserSource.src $user)))))
  assume (outName ns code) (← outType ns)
  addChecked ns D code
  return code

/-- Compiles the LLVM IR of a module with its own functions for large numbers (`Output.big`) and runs it at `x`, as `writeExe` does. The object of the run-time
system is made at the first use and stored beside the present module; its name has a hash of its sources and options. -/
def runWord (code : String) (x : ℕ) : TermElabM (Option ℕ) := do
  let names := "clang-21" :: "clang-20" :: "clang-19" :: "clang-18" :: "clang" :: .nil -- the files first: a search by name takes up to a second each
  let files ← (names.map ("/usr/bin/" ++ ·)).filterM fun (f : String) => System.FilePath.pathExists f
  let some clang ← findTool "HYDROPUS_CLANG" (files ++ names) | throwError "no `clang`"
  let tool := fun (args : Array String) => do
    if let .error e ← (call clang args).run then throwError "compiled_decide: {toString e}"
  let flags := #["-O2", "-DHYDROPUS_OWN_NUMBERS=1", "-DHYDROPUS_KERNELS=1"] ++ Kind.number.flags ++ foldCfg.io.flags
  let rt := (← findOLean `DecNative).withFileName s!"hydropus_rt_{hash (runtimeSource ++ ioSource ++ toString (clang, flags))}.o"
  IO.FS.withTempDir fun dir => do
    let (f, exe) := (fun (n : String) => (dir / n).toString, (dir / "prog").toString)
    unless ← rt.pathExists do
      IO.FS.writeFile (f "rt.c") runtimeSource
      IO.FS.writeFile (f "hydropus_io.c") ioSource
      let part := rt.addExtension (toString (← IO.monoNanosNow))
      tool (flags ++ #["-c", f "rt.c", "-o", part.toString])
      IO.FS.rename part rt
    timed "clang" do
      IO.FS.writeFile (f "prog.ll") code
      tool #["-O1", "-Wno-override-module", "-fverify-intermediate-code", "-o", exe, f "prog.ll", rt.toString, "-lpthread"]
    let r ← timed "run" do IO.Process.output { cmd := exe, args := #[toString x] }
    unless r.exitCode == 0 do throwError "compiled_decide: the program stops with the exit code {r.exitCode}: {r.stderr}"
    return r.stdout.trimAscii.toString.toNat?

/-- The numbers in `q`, and `q` as a function of them. -/
def openNumbers (q : Lean.Expr) : MetaM (Array Lean.Expr × Lean.Expr) := do
  let r ← IO.mkRef #[]
  discard <| Meta.transform q (pre := fun e => do
    if e.isAppOfArity ``OfNat.ofNat 3 && e.nat?.isSome then
      unless (← r.get).contains e do r.modify (·.push e)
      return .done e
    return .continue)
  let ls ← r.get
  let f ← withLocalDeclsDND (ls.mapIdx fun i _ => ((`n).appendIndexAfter i, mkConst ``Nat)) fun xs => do
    mkLambdaFVars xs (q.replace fun e => (ls.idxOf? e).map (xs[·]!))
  return if (← isTypeCorrect f) then (ls, f) else (#[], q)

theorem mul_left {a b : ℕ} (h : a * b = 1) : a = 1 := Nat.eq_one_of_mul_eq_one_right h
theorem mul_right {a b : ℕ} (h : a * b = 1) : b = 1 := Nat.eq_one_of_mul_eq_one_left h

/-- The product of the factors `ws`, as a balanced tree: the time of the checks doubles with each level. -/
partial def product (ws : List Lean.Expr) : Lean.Expr := match ws with
  | .nil => mkNatLit 1
  | .cons w .nil => w
  | _ => let (a, b) := ws.splitAt (ws.length / 2); mkNatMul (product a) (product b)
/-- The proofs of `w = 1` for all factors `w`, from the proof `h` of `product ws = 1`. -/
partial def factors (h : Lean.Expr) (ws : List Lean.Expr) : List Lean.Expr := match ws with
  | .nil => .nil
  | .cons _ .nil => .cons h .nil
  | _ =>
    let (a, b) := ws.splitAt (ws.length / 2)
    let part := fun (c : Name) => mkApp3 (mkConst c) (product a) (product b) h
    factors (part ``mul_left) a ++ factors (part ``mul_right) b

/-- **Proofs of `q = true`** for the closed terms `q` of `qs`. Each is a test `ns.test_i` at the numbers `l` of `q`. The program is the product of
`ofBool (ns.test_i (l + x) ..)` for all `i`, as a function of `x`, and it runs at 0. So the proof about it has no closed test: the kernel would evaluate one
when it compares two terms, 23 s for a sort of 1000 numbers. Each test has a theorem of its own about its source. -/
def decideRun (ns : Name) (ht : Lean.Expr) (qs : List Lean.Expr) : TermElabM (List Lean.Expr) := do
  let nat := mkConst ``Nat
  let tests ← qs.zipIdx.mapM fun (q, i) => do
    let c := ns ++ (`test).appendIndexAfter i
    let (ls, f) ← openNumbers q
    addDecl <| .defnDecl { name := c, levelParams := .nil, type := ← inferType f, value := f, hints := .abbrev, safety := .safe }
    return (c, ls, f)
  let test := fun ((c, ls, _) : Name × Array Lean.Expr × Lean.Expr) x => mkAppN (mkConst c) (ls.map (mkNatAdd · x))
  let word := fun t x => Lean.Expr.app (mkConst ``ofBool) (test t x)
  let type := mkForall `x BinderInfo.default nat nat
  let value := mkLambda `x BinderInfo.default nat (product (tests.map (word · (.bvar 0))))
  addDecl <| .defnDecl { name := ns ++ `prog, levelParams := .nil, type, value, hints := .abbrev, safety := .safe }
  let code ← timed "prepare" (prepare ns)
  match ← timed "clang, run and files" (runWord code 0) with
  | some 1 => pure ()
  | some 0 => throwError "compiled_decide: the goal is false"
  | _ => throwError "compiled_decide: the program gives no truth value"
  let ⟨source, new, main, checked, _, _⟩ ← idsOf ns
  let (run, fits) := (mkIdent (ns ++ `axRun), mkIdent (ns ++ `axFits))
  let out ← `(outOf (UserSource.src (userOf $source $new $main)))
  let prop := fun (t : Term) => Term.withSynthesize <| Term.elabTermEnsuringType t (mkSort .zero)
  assume (ns ++ `axRun) (← prop (← `(Returned $out 0 1 allAddrs)))
  assume (ns ++ `axFits) (← prop (← `(Fits $out 0 allAddrs)))
  let tower := ht
  let ht ← Term.exprToSyntax ht
  let e ← Term.withSynthesize <| Term.elabTerm (← `(value_of_word $checked $ht (x := 0) (v := 1) (l := allAddrs) rfl rfl $run $fits)) none
  let x := mkNatLit 0
  let eq := mkConst ``Eq (.cons (.succ .zero) .nil)
  let prog := mkConst (ns ++ `prog)
  let type₀ := mkApp3 eq nat (.app prog x) (mkNatLit 1)
  addDecl <| .thmDecl { name := ns ++ `runs, levelParams := .nil, type := .forallE `ht (← inferType tower) type₀ .default
                        value := ← mkLambdaFVars #[tower] (← instantiateMVars e) }
  -- `prog` is unfolded as a function: at 0 the kernel would evaluate the factors of the product
  let unfold := mkApp6 (mkConst ``congrFun (.cons (.succ .zero) (.cons (.succ .zero) .nil))) nat (mkLambda `x .default nat nat) prog value
    (mkExpectedPropHint (mkApp2 (mkConst ``Eq.refl (.cons (.succ .zero) .nil)) type prog) (mkApp3 eq type prog value)) x
  let words := tests.map (word · x)
  let run := mkApp6 (mkConst ``Eq.trans (.cons (.succ .zero) .nil)) nat (product words) (.app prog x) (mkNatLit 1)
    (mkApp4 (mkConst ``Eq.symm (.cons (.succ .zero) .nil)) nat (.app prog x) (product words) unfold) (.app (mkConst (ns ++ `runs)) tower)
  (tests.zip (factors run words)).mapM fun (t, h) => do
    let (c, ls, f) := t
    let zero ← ls.foldlM (fun h l => mkCongr h (.app (mkConst ``Nat.add_zero) l)) (← mkEqRefl (mkConst c))
    let same ← lambdaTelescope f fun xs b => do
      withLocalDeclD `h (isTrue (mkAppN (mkConst c) xs)) fun h => mkLambdaFVars (xs.push h) (mkExpectedPropHint h (isTrue b))
    return mkAppN same (ls.push (← mkEqTrans (← mkEqSymm zero) (mkApp2 (mkConst ``ofBool_eq) (test t x) h)))

/-- The parts of a conjunction. -/
partial def conjuncts (p : Lean.Expr) : List Lean.Expr := match p.and? with
  | some (a, b) => conjuncts a ++ conjuncts b
  | none => .cons p .nil
/-- The proof of `p` from the proofs of its parts, and the rest of the proofs. -/
partial def conjoin (p : Lean.Expr) (hs : List Lean.Expr) : Lean.Expr × List Lean.Expr := match p.and? with
  | some (a, b) =>
    let (ha, hs) := conjoin a hs
    let (hb, hs) := conjoin b hs
    (mkApp4 (mkConst ``And.intro) a b ha hb, hs)
  | none => (hs.head!, hs.tail)

/-- Adds the theorem `name` with the type and the proof that `act` gives. As Lean does for a theorem in a thread of its own, it is proved in an environment for the
names below `name` only. So the front does the same in a definition or with `Elab.async false`: else it adds a definition for `T.rec`, and the evaluator has no rule
for its value. -/
def addOwn (name : Name) (act : TermElabM (Lean.Expr × Lean.Expr)) : TermElabM Unit := do
  let env ← getEnv
  let r ← env.addConstAsync name .thm
  let after ← IO.mkRef env
  try
    setEnv r.asyncEnv
    withDeclNameForAuxNaming name do
      let (type, value) ← act
      addDecl <| .thmDecl { name, levelParams := .nil, type := ← instantiateMVars type, value := ← instantiateMVars value }
    r.commitConst (← getEnv)
    r.commitCheckEnv (← getEnv)
    after.set r.mainEnv
  finally setEnv (← after.get) -- also after an error that `catch` does not see, such as the limit of the recursion

/-! ## Certificates for all inputs -/

/-- The functions with the attribute `compiled`, each with the LLVM IR of its module. -/
initialize compiledExt : SimplePersistentEnvExtension (Name × String) (NameMap String) ← registerSimplePersistentEnvExtension {
  addEntryFn := fun m (f, code) => m.insert f code
  addImportedFn := fun es => es.foldl (fun m es => es.foldl (fun m (f, code) => m.insert f code) m) {} }

/-- The module of a function with `k` arguments takes one number `x`, and the argument `i` is `x` modulo the number `i` here. No two of these have a common factor, and
their product is below `2^63`: so there is an `x` for all arguments below them (`packed`). None for one argument, which is `x` itself. -/
def moduli (k : ℕ) : List ℕ := if k ≤ 1 then .nil else ((0 :: 1 :: 3 :: 5 :: .nil).take k).map (2 ^ (63 / k) - ·)
/-- The number `x` with `x % p = a` for all `(a, p)`. The kernel checks these equations at each use. -/
def packed (aps : List (ℕ × ℕ)) : ℕ := (aps.foldl (fun (x, m) (a, p) => (x + m * (((a - x : ℤ) * Nat.gcdA m p) % p).toNat, m * p)) (0, 1)).1

/-- The number of arguments and the type of the value, for a function that can have a certificate. -/
def shapeOf : Lean.Expr → Option (ℕ × Name)
  | .forallE _ (.const ``Nat _) b _ => (shapeOf b).map fun (k, T) => (k + 1, T)
  | .const T _ => if T == ``Nat || T == ``Bool then some (0, T) else none
  | _ => none

/-- The statement of a certificate, for the module `o` and the function `g` of its input. -/
def Certificate (o : Output) (g : ℕ → ℕ) : Prop := ∀ (_ : Tower.{0}) (x v : ℕ), Nat.blt x (2 ^ 63) = true → Nat.blt v (2 ^ 63) = true →
  Returned o x v allAddrs → Fits o x allAddrs → g x = v

/-- For a function `f` that can have a certificate: `f` as a function of one number, and whether its value is in `ℕ`. -/
def certFun (f : Name) : MetaM (Lean.Expr × Bool) := do
  let some (k, T) := (shapeOf (← getConstInfoDefn f).type).filter fun (k, _) => 0 < k && k ≤ 4 |
    throwError "compiled: `{f}` is not a function of one to four numbers with a value in `ℕ` or `Bool`"
  return (if k == 1 then mkConst f else mkLambda `x .default (mkConst ``Nat) (mkAppN (mkConst f) ((moduli k).map fun p => mkNatMod (.bvar 0) (mkNatLit p)).toArray), T == ``Nat)

/-- The statement of `f._compiled`, for the data below this name. -/
def certType (f : Name) : TermElabM Lean.Expr := do
  let (f₁, isNat) ← certFun f
  let user ← userAt (f ++ `_compiled)
  let out ← Term.withSynthesize <| Term.elabTerm (← `(outOf (UserSource.src $user))) none
  let left := (Lean.Expr.app f₁ (.bvar 0)).headBeta
  let g := mkLambda `x .default (mkConst ``Nat) (if isNat then left else .app (mkConst ``ofBool) left)
  Core.betaReduce ((← getConstInfoDefn ``Certificate).value.beta #[← instantiateMVars out, g])

/-- **Before a use**: the text `code` is the one that the checks of the certificate of `f` saw. `axOut` with the hash of `code` is an axiom about the source below `f._compiled`,
the theorem `checked` is proved from it, and `f._compiled`, a theorem with the statement for `f`, from `checked`. -/
def checkCert (f : Name) (code : String) : TermElabM Unit := do
  let env ← getEnv
  let ns := f ++ `_compiled
  let (ax, checked) := (outName ns code, ns ++ `checked)
  let uses := fun (thm c : Name) => match env.find? thm with
    | some (.thmInfo t) => t.value.getUsedConstants.contains c
    | _ => false
  let isAxiom ← match env.find? ax with
    | some (.axiomInfo a) => pure (a.type == (← outType ns))
    | _ => pure false
  unless isAxiom && uses checked ax do throwError "compiled_decide: the stored module of `{f}` is not the one of its certificate"
  unless uses ns checked do throwError "compiled_decide: `{ns}` is not proved from the checks of `{f}`"
  unless (← getConstInfo ns).type == (← certType f) do throwError "compiled_decide: `{ns}` has not the statement of a certificate of `{f}`"

/-- **The certificate of `f`**, a function of one to four numbers with a value in `ℕ` or `Bool`: the theorem `f._compiled`, for all `x` and `v` below `2^63`. If the
module of `f` returned `v` at `x` (`Returned`, `Fits`), then `f x = v`, or `ofBool (f x) = v`; with more arguments, `f (x % p₀) (x % p₁) .. = v` for the `moduli`.
The checks and the proof about the source are made once, with the axioms `axSource`, `axClass`, `axOut`. -/
def certify (f : Name) : TermElabM Unit := do
  let ns := f ++ `_compiled
  let nat := mkConst ``Nat
  let (f₁, isNat) ← certFun f
  let text ← IO.mkRef ""
  addOwn ns do
    let r ← timed "translation" do (Trans.term (ns ++ `_test) none f₁).run' {}
    let call := (Lean.Expr.app r.expr (.bvar 0)).headBeta
    let value := mkLambda `x .default nat (if isNat then call else .app (mkConst ``ofBool) call)
    addDecl <| .defnDecl { name := ns ++ `prog, levelParams := .nil, type := mkForall `x .default nat nat, value, hints := .abbrev, safety := .safe }
    text.set (← timed "prepare" (prepare ns))
    let (checked, type) := ((← idsOf ns).checked, ← certType f)
    let same ← Term.exprToSyntax (← r.getProof)
    let eq ← if isNat then `(fun x : ℕ => congrFun $same x) else `(fun x : ℕ => congrArg ofBool (congrFun $same x))
    return (type, ← Term.withSynthesize <| Term.elabTermEnsuringType
      (← `(fun ht x _ hx hv r s => ($eq x).trans (value_of_word $checked ht hx hv r s))) type)
  modifyEnv (compiledExt.addEntry · (f, ← text.get))

initialize registerBuiltinAttribute {
  name := `compiled
  descr := "The function of one to four numbers, with a value in `ℕ` or `Bool`, is compiled and checked once, for all inputs, and `compiled_decide` only runs it."
  applicationTime := .afterCompilation
  add := fun f _ kind => do
    unless kind == .global && ((← getEnv).getModuleIdxFor? f).isNone do throwError "compiled: the attribute is global, and in the module of `{f}`"
    discard <| (certify f).run.run }

theorem ofBool_ne {b : Bool} (h : ofBool b = 0) : b = false := by
  cases b with
  | false => rfl
  | true => cases h

/-- Runs the module of `f` for the call `t` at literals: the value, and the proof of `t = value`. The two axioms are below `ns`. -/
def runCall (ns : Name) (ht : Lean.Expr) (f : Name) (code : String) (t : Lean.Expr) : TermElabM (Lean.Expr × Lean.Expr) := do
  let args := t.getAppArgs.toList.map (·.nat?.getD 0)
  let ps := moduli args.length
  let x := if ps.isEmpty then args.headD 0 else packed (args.zip ps)
  -- else the axiom would be about a module that did not run
  checkCert f code
  unless args.all (· < ps.foldl min (2 ^ 63)) do
    throwError "compiled_decide: `{f}` has a certificate for numbers below `{if ps.isEmpty then "2^63" else toString (ps.foldl min (2 ^ 63))}` only"
  let some k ← timed "clang, run and files" (runWord code x) | throwError "compiled_decide: `{t}` gives no number"
  unless k < 2 ^ 63 do throwError "compiled_decide: the value of `{t}` is not below `2^63`"
  let (n, v) := (mkNatLit x, mkNatLit k)
  let thm := mkConst (f ++ `_compiled)
  let .forallE _ _ (.forallE _ _ (.forallE _ run (.forallE _ fits eq _) _) _) _ ← instantiateForall (← inferType thm) #[ht, n, v] |
    throwError "compiled_decide: `{thm}` is no certificate"
  assume (ns ++ `axRun) run
  assume (ns ++ `axFits) fits
  let yes := mkApp2 (mkConst ``Eq.refl (.cons (.succ .zero) .nil)) (mkConst ``Bool) (mkConst ``true)
  let h := mkAppN thm #[ht, n, v, yes, yes, mkConst (ns ++ `axRun), mkConst (ns ++ `axFits)]
  -- the statement at `t` itself: its arguments are the remainders of `x`, by evaluation
  let isBool := eq.appFn!.appArg!.isAppOf ``ofBool
  let l := if isBool then .app (mkConst ``ofBool) t else t
  let h := mkExpectedPropHint h (mkApp3 (mkConst ``Eq (.cons (.succ .zero) .nil)) (mkConst ``Nat) l v)
  if !isBool then return (v, h)
  return if k == 0 then (mkConst ``false, mkApp2 (mkConst ``ofBool_ne) t h) else (mkConst ``true, mkApp2 (mkConst ``ofBool_eq) t h)

/-- `p` with their values for the calls `f n` of functions with the attribute `compiled`, and the proof of `p` from one of the result. `seen` are the calls that ran. -/
partial def runCalls (ns : Name) (ht : Lean.Expr) (seen : IO.Ref (Array (Lean.Expr × Lean.Expr × Lean.Expr))) (p : Lean.Expr) :
    TermElabM (Lean.Expr × (Lean.Expr → Lean.Expr)) := do
  let env ← getEnv
  let fs := compiledExt.getState env
  -- all arguments are literals, with the usual instance: the run is at these numbers
  let some t := p.find? fun e => e.isApp && e.getAppFn.isConst && fs.contains e.getAppFn.constName! &&
    e.getAppArgs.all (fun a => a.nat?.any (mkNatLit · == a)) &&
    ((env.find? e.getAppFn.constName!).bind (shapeOf ·.type)).any (·.1 == e.getAppNumArgs) | return (p, id)
  let (f, done) := (t.getAppFn.constName!, ← seen.get)
  let (v, h) ← match done.find? (·.1 == t) with
    | some (_, r) => pure r
    | none => do
      let r ← runCall (ns ++ (`_run).appendIndexAfter done.size) ht f ((fs.find? f).getD "") t
      seen.modify (·.push (t, r))
      pure r
  -- not `kabstract`: it would evaluate a call to compare it with another one of the same function
  let m ← withLocalDeclD `y (← inferType t) fun y => mkLambdaFVars #[y] (p.replace fun e => if e == t then some y else none)
  let p' := m.beta #[v]
  let eq ← mkCongrArg m h
  let (q, back) ← runCalls ns ht seen p'
  return (q, fun hq => mkApp4 (mkConst ``Eq.mpr (.cons .zero .nil)) p p' eq (back hq))

/-- The proof of `p` by Lean's kernel, if all functions in it are of Lean's `Init`. -/
def decideInit (p : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let env ← getEnv
  unless p.getUsedConstants.all fun c => (env.getModuleIdxFor? c).any fun i => env.header.moduleNames[i]!.getRoot == `Init do return none
  let d ← mkDecide p
  let r ← ofExceptKernelException (Kernel.whnf env {} d)
  if r.isConstOf ``false then throwError "compiled_decide: the goal is false"
  unless r.isConstOf ``true do throwError "compiled_decide: the decision of the goal does not reduce to `true` or `false`"
  return mkApp3 (mkConst ``of_decide_eq_true) p d.appArg! (mkApp2 (mkConst ``Eq.refl (.cons (.succ .zero) .nil)) (mkConst ``Bool) (mkConst ``true))

/-- The theorem `name : Tower → type`. A part of the conjunction with calls of functions that have a certificate is decided from their values, if nothing else is to
compute. The other parts share programs of their own. -/
def addDecided (name : Name) (type : Lean.Expr) : TermElabM Unit := addOwn name do
  let tower := mkConst ``Tower (.cons .zero .nil)
  let value ← timed "all but the last check" <| withLocalDeclD `ht tower fun ht => do
    let seen ← IO.mkRef #[]
    let parts ← (conjuncts type).mapM fun p => do
      let (q, back) ← runCalls name ht seen p
      return (q, back, ← if q == p then pure none else decideInit q)
    let ps := parts.filterMap fun (q, _, h) => if h.isNone then some q else none
    let qs ← timed "translation" do (Trans.closedTests (← mkAuxDeclName `_test) ps).run'
    -- the limit keeps the proofs about one program small
    let hs ← ((qs.map (·.1)).toChunks 32).zipIdx.mapM fun (qs, i) => decideRun (name ++ (`_compiled).appendIndexAfter i) ht qs
    let mut rest := (ps.zip (qs.zip hs.flatten)).map fun (p, (q, pf), h) => mkApp4 (mkConst ``Eq.mpr (.cons .zero .nil)) p (isTrue q) pf h
    let mut proofs := #[]
    for (_, back, h) in parts do
      proofs := proofs.push (back (h.getD (rest.headD default)))
      if h.isNone then rest := rest.tail
    mkLambdaFVars #[ht] (conjoin type proofs.toList).1
  return (mkForall `ht .default tower type, value)

/-- `compiled_decide ht` proves a closed goal, or a conjunction of them, by one run of a compiled program, for `ht : Tower`. It pays for large computations. Each use adds
five axioms, one of which (`axFits`) is an assumption that nothing checks: see the documentation of the module `Middle.E2E.DecTac`. -/
elab "compiled_decide " h:term : tactic => Tactic.closeMainGoalUsing `compiled_decide fun type _ => do
  let type ← instantiateMVars type
  if type.hasFVar || type.hasExprMVar || type.hasLevelParam then throwError "compiled_decide: the goal is not closed"
  let ht ← Tactic.elabTermEnsuringType h (mkConst ``Tower (.cons .zero .nil))
  let name ← mkAuxDeclName `_decided
  addDecided name type
  return .app (mkConst name) ht

end Hydropus.IO.Word
