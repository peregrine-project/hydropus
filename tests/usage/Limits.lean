import Hydropus.Backend

/-!
# Test: the limits on sizes that `validate` prints for files and for refused programs, and the last attempt for files

Run from `proof/Middle` after `lake build Hydropus.Backend`: `lake env lean ../../tests/usage/Limits.lean`. The section "Limits on sizes" of the guide has the limits.
-/

open Lean Lean.Compiler.LCNF Hydropus
open LcnfProof.PassB (mkDecl letV mainName)

namespace LimitsTest

def v (n : Nat) : FVarId := ⟨.num `v n⟩
def ci (c n : Nat) : CtorInfo := { name := `T.c, cidx := c, size := n, usize := 0, ssize := 0 }

/-! ## The two lines of `classBounds`, and the tag 250, against the class -/

def lit (n : Nat) : Array (Decl .impure) := #[mkDecl mainName List.nil (letV (v 0) (.lit (.nat n)) (.return (v 0)))]
/-- An object with `n` fields. -/
def fields (n : Nat) : Array (Decl .impure) := #[mkDecl mainName List.nil (letV (v 0) (.lit (.nat 7))
  (letV (v 1) (.ctor (ci 0 n) (Array.replicate n (.fvar (v 0)))) (letV (v 2) (.oproj 0 (v 1)) (.return (v 2)))))]
/-- A match with the tags 0 and `k`. -/
def tag (k : Nat) : Array (Decl .impure) := #[mkDecl mainName List.nil (letV (v 0) (.lit (.nat 7))
  (letV (v 1) (.ctor (ci 0 1) #[.fvar (v 0)]) (.cases ⟨`T, LcnfProof.PassB.tobjTy, v 1, #[.ctorAlt (ci 0 1) (.return (v 0)), .ctorAlt (ci k 1) (.return (v 0))]⟩)))]

open Middle.Inline.Accept (classBounds tagTaken Bound.ok)
def within (ds : Array (Decl .impure)) : Bool := (classBounds ds).all Bound.ok && !tagTaken ds
def ofClass (ds : Array (Decl .impure)) : Bool := Middle.Inline.Big.classB true ds

#guard within (lit (2 ^ 63 - 1)) && ofClass (lit (2 ^ 63 - 1)) && !within (lit (2 ^ 63)) && !ofClass (lit (2 ^ 63))
#guard within (fields 255) && ofClass (fields 255) && !within (fields 256) && !ofClass (fields 256)
#guard [249, 251, 300].all fun k => within (tag k) && ofClass (tag k)
#guard [250, 2 ^ 63].all fun k => !within (tag k) && !ofClass (tag k)

/-! ## What `validate` prints -/

def has (s w : String) : Bool := (s.splitOn w).length > 1

/-- The answer of `validate` for a λpure file that returns the literal `n`: refused or not, and the text. -/
def validateLit (n : Nat) : CoreM (Bool × String) := IO.FS.withTempDir fun dir => do
  let f := (dir / "Lit.sexp").toString
  IO.FS.writeFile f s!"(impure_program \"start\" (decls (decl \"start\" () tobj (let 1 tobj (lit_nat {n}) (ret 1)))) (externs) (inductives) (expected erased))"
  let a ← answer {} (.file f) .validate
  return match a.error? with
    | some (m, _) => (true, m)
    | none => (false, a.out)

def expect (what : String) (r : Bool × String) (refused : Bool) (parts : List String) : CoreM Unit := do
  unless r.1 == refused do throwError "{what}: refused is {r.1}: {r.2}"
  for w in parts do unless has r.2 w do throwError "{what}: no `{w}` in: {r.2}"

run_meta do
  expect "a λpure file" (← validateLit 5) false (["a literal of the λpure program: 5, the bound is 9223372036854775807", "Hydropus.file_correct"])
  -- no stage splits the literal of a λpure file
  expect "a refused λpure file" (← validateLit (2 ^ 63)) true (["a literal of the λpure program: 9223372036854775808, the bound is 9223372036854775807: TOO LARGE"])
  let a ← answer {} (.file "../../tests/usage/NestSum.ast") .validate
  expect "a λ□ file" (a.error?.isSome, a.out) false (["The bounds on sizes, with the numbers of the program:", "Hydropus.file_correct"])
  let a ← answer {} (.file "../../tests/usage/MutEven.ast") .validate
  expect "a refused λ□ file" (a.error?.isSome, (a.error?.map (·.1)).getD "") true (["The bounds on sizes, with the numbers of the program:"])

/-! A type with 250 constructors, and the last one is built: 249 is above 244. The type is written by a command, since the text would be long. -/

run_cmd
  let names := " ".intercalate ((List.range 250).map fun i => s!"| c{i}")
  match Parser.runParserCategory (← getEnv) `command s!"inductive Wide where {names}" with
  | .ok stx => Elab.Command.elabCommand stx
  | .error e => throwError e

def isLast : Wide → Nat
  | Wide.c249 => 1
  | _ => 0
def wide : Nat := isLast Wide.c249

/-- What `validate` says of the constant `n` with the front `f`. -/
def validateTerm (f : Front) (n : Name) : CoreM (Bool × String) := do
  let a ← answer { front := f, optimize := false } (.term (mkConst n)) .validate
  return match a.error? with
    | some (m, _) => (true, m)
    | none => (false, a.out)

run_meta
  expect "a refused program, front `.compiler`" (← validateTerm .compiler ``wide) true
    (["the number of a constructor that the program builds: 249, the bound is 244: TOO LARGE"])

/-- A large literal of a Lean program is split. The theorem of the front `.compiler` covers a program with one (`Literals.lean`), that of the front `.kernel` does not, and
the lines are there for the refused program too. -/
def large : Nat := 12345678901234567891234567890

run_meta
  expect "a large literal, front `.compiler`" (← validateTerm .compiler ``large) false (["a literal of the λpure program: 486047574809360082",
    "The correctness theorem applies (Hydropus.compiler_correct", "holds  SrcEval, IsNatVal: the program has the value 12345678901234567891234567890"])
run_meta
  expect "a large literal, front `.kernel`" (← validateTerm .kernel ``large) true (["a literal of the λpure program: 486047574809360082"])

/-! The lines are there for programs with arrays, and where the stronger theorem was asked for. -/

def wideArray : Nat := #[wide, 1].size + isLast Wide.c249
def array : Nat := (#[1, 2, 3].push 4).size
def small : Nat := (List.cons 1 (List.cons 2 List.nil)).length

def validateWith (c : Config) (n : Name) : CoreM (Bool × String) := do
  let a ← answer c (.term (mkConst n)) .validate
  return match a.error? with
    | some (m, _) => (true, m)
    | none => (false, a.out)

def linesOf : String := "The bounds on sizes, with the numbers of the program:"

run_meta
  expect "a program with arrays" (← validateWith {} ``array) false ([linesOf])
-- The front `.compiler` refuses this program before there is a λpure program (`Array.push` has no definition on its first way), so it has no numbers to print.
run_meta
  expect "a refused program with arrays" (← validateWith { front := .kernel, optimize := false } ``wideArray) true
    ([linesOf, "the number of a constructor that the program builds: 249, the bound is 244: TOO LARGE"])
run_meta
  expect "the stronger theorem" (← validateWith { guarantee := true } ``small) false ([linesOf, "Hydropus.class_correct"])
run_meta
  expect "the stronger theorem, refused" (← validateWith { guarantee := true } ``large) true ([linesOf, "a literal of the λpure program: 486047574809360082"])

/-! ## The last attempt for files keeps the pass `kernels` -/

/-- A call of `Prim.subShift`. -/
def kern : Array (Decl .impure) := #[mkDecl mainName List.nil (letV (v 0) (.lit (.nat 100)) (letV (v 1) (.lit (.nat 4)) (letV (v 2) (.lit (.nat 3))
  (letV (v 3) (.fap `Prim.subShift #[.fvar (v 0), .fvar (v 1), .fvar (v 2)]) (.return (v 3))))))]

def passesOf (c : Config) : List String := (Middle.Inline.Passes.itemsPasses c.route.items).map (·.name)

#guard passesOf ({} : Config).onlyKernels == ["copyprop", "kernels"] && passesOf ({} : Config).onlyCopies == ["copyprop"]
#guard passesOf ({ joinCall := false, without := ["copyprop", "sink"] } : Config).onlyKernels == ["copyprop", "kernels"]
#guard ({} : Config).needsKernels kern && !({} : Config).needsKernels (lit 1)
#guard !({ optimize := false } : Config).needsKernels kern && !({ without := ["kernels"] } : Config).needsKernels kern && !({ inline := false } : Config).needsKernels kern

/-- The module is the one for numbers of any size, and `modelOK` accepts the text. -/
def good (c : Config) (ds : Array (Decl .impure)) : Bool := match emit c ds with
  | .ok o => o.big && (modelOK o).toBool
  | .error _ => false

#guard good ({} : Config).onlyKernels kern && !good ({} : Config).onlyCopies kern

end LimitsTest
