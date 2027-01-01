import Hydropus.Backend

/-!
# Test of the pass `kernels`: the values of compiled programs with `Prim.subShift` and `Prim.subMulAddShift`

Run from `proof/Middle` after `lake build Hydropus.Backend`: `lake env lean ../../tests/usage/KernelsPass.lean`. Each program is compiled by the functions of the command to
an executable, whose output is compared with Lean's value of the same term; it has to free all that it allocates.

* With the default options, where the pass `kernels` is in the list: the module for numbers of any size, whose text names no C function of the two builtins.
* With `without := ["kernels"]` and with `optimize := false`: a program that still calls a builtin gets the module that calls Lean's number functions. Its value is right too, since
  `runtime/hydropus_rt.c` has the two functions, but no theorem speaks about it, and `modelOK`, the check of `validate`, says so.
-/

open Lean Hydropus

namespace KernelsPass

/-- The differences are above 2^63 in the first steps, and the subtraction stops at 0 for the last ones. -/
def loop3 : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => loop3 n (Prim.subShift a (n * 1000) 3 + n)

def shift : Nat := loop3 40 (3 ^ 100)
def shiftSmall : Nat := loop3 5 123456789
def shiftZero : Nat := Prim.subShift 5 9 2 + Prim.subShift (2 ^ 64) 1 0 + Prim.subShift (2 ^ 63) 0 63

def loop5 : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => loop5 n (Prim.subMulAddShift a n 12345678901234567891 (a + n) 61)

def mulAdd : Nat := loop5 40 (7 ^ 60)
def mulAddSmall : Nat := Prim.subMulAddShift 20 7 5 3 2 + Prim.subMulAddShift 7 20 5 3 1

/-- As values: closures with some of the arguments. -/
def app2 (f : Nat → Nat → Nat) (x y : Nat) : Nat := f x y
def closures : Nat := app2 (Prim.subShift (2 ^ 70)) 4 3 + app2 (Prim.subMulAddShift 20 7 5) 3 2 +
  ([1, 2, 3].map (Prim.subShift 100 4)).foldl (· + ·) 0

/-- Lean's value of the constant, by the kernel: the interpreter has no code for the two functions. -/
def value (n : Name) : CoreM Nat := do
  match Kernel.whnf (← getEnv) {} (mkNatAdd (mkConst n) (mkRawNatLit 0)) with
  | .ok (.lit (.natVal v)) => return v
  | .ok e => throwError "the kernel gives {e}"
  | .error _ => throwError "the kernel refuses {n}"

/-- The text has the C name of one of the two functions. -/
def names (text : String) : Bool := (text.splitOn "prim_sub").length > 1

/-- What is wrong with the output for the options, or nothing. `pass`: they have the pass `kernels`. Without it the front can still compute a call with literals, and then
there is no builtin left. -/
def wrong (pass : Bool) (o : Output) : Option String :=
  if o.big then
    if names o.text then some "a module that calls a builtin is accepted as the one for numbers of any size" else none
  else if pass then some s!"not the module for numbers of any size: {o.why}"
  else if !names o.text then some s!"no builtin, and not the module for numbers of any size: {o.why}"
  else if !(o.why.getD "").contains "prim_sub" then some s!"the reason names no builtin: {o.why}"
  else match modelOK o with
    | .ok _ => some "`validate` accepts a program that calls a builtin"
    | .error e => if (toString e).contains "which the model of the correctness theorem does not have" then none else some s!"`validate` gives another reason: {e}"

/-- What is wrong with the program, or nothing, and whether a builtin was left. -/
def check (c : Config) (pass : Bool) (n : Name) (v : Nat) : CoreM (Except String Bool) := do
  let s ← (sourceOf {} (mkConst n)).run'
  let o ← match kernelPure c.route.box s.src >>= emit c with
    | .ok o => pure o
    | .error e => return .error s!"refused: {e}"
  if let some w := wrong pass o then return .error w
  IO.FS.withTempDir fun dir => do
    let exe := dir / "prog"
    match ← (do writeExe c (← acceptOutput c .exe o) exe : M Unit).run with
    | .error f => return .error s!"no executable: {f.answer.error?.map (·.1)}"
    | .ok _ =>
      let r ← IO.Process.output { cmd := exe.toString, env := #[("HYDROPUS_STATS", some "1")] }
      if r.exitCode != 0 then return .error s!"exit code {r.exitCode}: {r.stderr}"
      if r.stdout.trimAscii.toString != toString v then return .error s!"the output is {r.stdout} and not {v}"
      match ((r.stderr.splitOn "\n").headD "").splitToList (fun (c : Char) => !c.isDigit) |>.filterMap (·.toNat?) with
      | a :: f :: _ => return if a == f then .ok !o.big else .error s!"{a} objects allocated and {f} freed"
      | _ => return .error s!"no counts: {r.stderr}"

run_cmd
  for (o, c, pass) in ([("the default", {}, true), ("without kernels", { without := ["kernels"] }, false), ("optimize := false", { optimize := false }, false)] :
      List (String × Config × Bool)) do
    let mut left : Nat := 0
    for n in [``shift, ``shiftSmall, ``shiftZero, ``mulAdd, ``mulAddSmall, ``closures] do
      let v ← Elab.Command.liftCoreM (value n)
      match ← Elab.Command.liftCoreM (check c pass n v) with
      | .ok b => logInfo m!"{n} ({o}): right, {v}{if b then ", with a builtin" else ""}"; if b then left := left + 1
      | .error m => logError m!"{n} ({o}): {m}"
    -- the options without the pass are a test only if some program keeps its builtin
    if !pass && left < 3 then logError m!"{o}: only {left} programs with a builtin"

end KernelsPass
