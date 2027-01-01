import Hydropus.Command

/-!
# Test: executables and libraries for programs with first-order types

Run from `proof/Middle` after `lake build Hydropus.Command`: `lake env lean ../../tests/usage/EntryTest.lean`.

Each program is compiled by the function behind the command. The executable runs with `HYDROPUS_STATS=1`; its output is the text that is written here, and at the
end no object of the program is live. The programs go through the ways to declare a type, not through a list of applications.
-/

open Lean Elab Command Meta

namespace EntryTest

structure Point where
  x : Nat
  y : Nat
structure Pos where
  val : Nat
  pos : 0 < val
inductive Colour where
  | red | green | blue
inductive Tree (α : Type) where
  | leaf
  | node (a : α) (l r : Tree α)
mutual
inductive Even where
  | zero
  | succ (o : Odd)
inductive Odd where
  | succ (e : Even)
end

def flip (p : Point) : Point := ⟨p.y, p.x⟩
def closed : Point := ⟨3, 2 ^ 200⟩
def next : Colour → Colour
  | .red => .green
  | .green => .blue
  | .blue => .red
def half (p : Pos) : Option Pos := if h : 0 < p.val / 2 then some ⟨p.val / 2, h⟩ else none
def mirror {α : Type} : Tree α → Tree α
  | .leaf => .leaf
  | .node a l r => .node a (mirror r) (mirror l)
def mirrorNat : Tree Nat → Tree Nat := mirror
def rev : List Nat → List Nat := List.reverse
def add (a b : Nat) : Nat := a + b
def word (x y : UInt8) : UInt8 := x + y
def up (e : Even) : Odd := .succ e
def both (a b : Bool) : Bool × Bool := (a && b, a || b)
def shift (i : Int) (n : Nat) : Int := i + n
def apply (f : Nat → Nat) : Nat := f 0

structure Run where
  args : List String := []
  out : String := ""
  code : UInt32 := 0
  /-- A text in the messages. -/
  has : String := ""

def contains (s t : String) : Bool := (s.splitOn t).length > 1

/-- The numbers in a text. -/
def numbersIn (s : String) : List Nat := (s.split (!·.isDigit)).toList.filterMap (·.toString.toNat?)

/-- Every object is freed, and every block of a number. -/
def allFreed (err : String) : Bool :=
  let line (t : String) := ((err.splitOn "\n").find? (contains · t)).map numbersIn
  match line "objects allocated", line "for large numbers" with
  | some (a :: f :: _), some [na, nf] => a == f && na == nf
  | _, _ => false

def check (name exe : String) (r : Run) : CommandElabM Unit := do
  let o ← IO.Process.output { cmd := exe, args := r.args.toArray, env := #[("HYDROPUS_STATS", some "1")] }
  let shown := s!"{name} {r.args.map fun (a : String) => (a.take 60).toString}"
  let out := if r.code == 0 then r.out ++ "\n" else ""
  unless o.exitCode == r.code do logError m!"{shown}: exit code {o.exitCode} and not {r.code}: {o.stderr}"
  unless o.stdout == out do logError m!"{shown}: the output is {(o.stdout.take 300).toString} and not {(out.take 300).toString}"
  unless r.has.isEmpty || contains o.stderr r.has do logError m!"{shown}: no `{r.has}` in {o.stderr}"
  if r.code == 0 && !allFreed o.stderr then logError m!"{shown}: live objects: {o.stderr}"
  logInfo m!"ok {shown} => {o.exitCode} {(o.stdout.trimAscii.toString.take 100).toString}"

def compile (n : Name) (act : Hydropus.Action) (c : Hydropus.Config := {}) : CommandElabM Hydropus.Answer := liftTermElabM <| withoutModifyingEnv do
  let b ← Hydropus.backend
  let i ← Hydropus.inputOf c (← mkConstWithFreshMVarLevels n)
  b c i act

/-- One executable, and its runs. -/
def test (dir : System.FilePath) (n : Name) (rs : List Run) (c : Hydropus.Config := {}) : CommandElabM Unit := do
  let exe := (dir / n.getString!).toString
  let a ← compile n (.exe exe) c
  if let some (m, _) := a.error? then
    logError m!"{n}: {m}"
    return
  -- with `checked` the theorem is the one that asks for no evaluation of the source
  let thm := if c.checked then "Hydropus.class_correct: input and output" else "Hydropus.kernel_correct: driver"
  unless a.warnings.any (contains · s!"for this executable (`{thm}`)") do logError m!"{n}: the theorem is not named: {a.warnings}"
  for r in rs do check n.getString! exe r

/-- `List.cons 1 (List.cons 2 List.nil)`, with the names `c` and `n`. -/
def listText (c n : String) : List Nat → String
  | [] => n
  | x :: xs => s!"{c} {x} " ++ (if xs.isEmpty then n else s!"({listText c n xs})")

run_cmd IO.FS.withTempDir (m := CommandElabM) fun dir => do
  let big := 2 ^ 63
  test dir ``flip [{ args := ["Point.mk 3 4"], out := "EntryTest.Point.mk 4 3" },
    { args := [s!"( mk {big} ({2 ^ 300 + 7}) )"], out := s!"EntryTest.Point.mk {2 ^ 300 + 7} {big}" },
    { args := ["mk 3"], code := 7, has := "a number is expected" }, { args := ["mk 3 4 5"], code := 7, has := "ends before" },
    { args := ["Pos.mk 3 4"], code := 7, has := "expected is a constructor of the type EntryTest.Point: EntryTest.Point.mk" },
    { args := [], code := 7, has := "takes 1 argument: p : EntryTest.Point" }]
  test dir ``closed [{ out := s!"EntryTest.Point.mk 3 {2 ^ 200}" }]
  test dir ``add [{ args := ["1", "2"], out := "3" }] -- `Nat → Nat → Nat`
  test dir ``add ([0, 1, 2 ^ 60 - 1, 2 ^ 60, 2 ^ 62, big - 1, big, 2 ^ 64, 10 ^ 9, 10 ^ 200, 2 ^ 1000 - 1].map fun n =>
    { args := [toString n, toString (n + 1)], out := toString (2 * n + 1) })

run_cmd IO.FS.withTempDir (m := CommandElabM) fun dir => do
  test dir ``next [{ args := ["red"], out := "EntryTest.Colour.green" }, { args := [".blue"], code := 7 }, { args := ["Colour.blue"], out := "EntryTest.Colour.red" }]
  -- the proof in an argument is decided, and in a result it is `_`
  test dir ``half [{ args := ["mk 9 _"], out := "Option.some (EntryTest.Pos.mk 4 _)" }, { args := ["mk 1 _"], out := "Option.none" },
    { args := ["mk 0 _"], code := 7, has := "a proof in a constructor does not hold" }]
  let mirrored := "EntryTest.Tree.node 1 (EntryTest.Tree.node 2 EntryTest.Tree.leaf EntryTest.Tree.leaf) EntryTest.Tree.leaf"
  test dir ``mirrorNat [{ args := ["node 1 leaf (node 2 leaf leaf)"], out := mirrored }]
  let l := List.range 9000 -- Linux allows 128 KB for one argument
  test dir ``rev [{ args := ["cons 1 (cons 2 nil)"], out := "List.cons 2 (List.cons 1 List.nil)" }, { args := ["nil"], out := "List.nil" },
    { args := ["cons 1 cons 2 nil"], code := 7, has := "needs parentheses" },
    { args := [listText "cons" "nil" l], out := listText "List.cons" "List.nil" l.reverse }]

run_cmd IO.FS.withTempDir (m := CommandElabM) fun dir => do
  test dir ``word [{ args := ["ofBitVec (ofFin (mk 200 _))", "ofBitVec (ofFin (mk 100 _))"], out := "UInt8.ofBitVec (BitVec.ofFin (Fin.mk 44 _))" },
    { args := ["ofBitVec (ofFin (mk 256 _))", "ofBitVec (ofFin (mk 100 _))"], code := 7 }]
  test dir ``up [{ args := ["succ (succ zero)"], out := "EntryTest.Odd.succ (EntryTest.Even.succ (EntryTest.Odd.succ EntryTest.Even.zero))" }]
  test dir ``both [{ args := ["true", "false"], out := "Prod.mk Bool.false Bool.true" }] { checked := true }
  test dir ``shift [{ args := ["negSucc 2", "5"], out := "Int.ofNat 2" }]

/-! ## Types that compile, outside the theorem or refused with `checked` -/

structure Rose where
  label : Nat
  kids : List Rose

def grow (r : Rose) : Rose := ⟨r.label + 1, r :: r.kids⟩
def pick (b : Bool) : Char := if b then 'a' else 'b'
def push (a : Array Nat) (n : Nat) : Array Nat := a.push n

/-- As `test`, without the demand that the theorem is named. -/
def testOutside (dir : System.FilePath) (n : Name) (rs : List Run) : CommandElabM Unit := do
  let exe := (dir / n.getString!).toString
  let a ← compile n (.exe exe)
  if let some (m, _) := a.error? then
    logError m!"{n}: {m}"
    return
  logInfo m!"{n}: {a.warnings}"
  for r in rs do check n.getString! exe r

run_cmd IO.FS.withTempDir (m := CommandElabM) fun dir => do
  testOutside dir ``grow [{ args := ["mk 1 (cons (mk 2 nil) nil)"], out := "EntryTest.Rose.mk 2 (List.cons (EntryTest.Rose.mk 1 (List.cons " ++
    "(EntryTest.Rose.mk 2 List.nil) List.nil)) (List.cons (EntryTest.Rose.mk 2 List.nil) List.nil))" }]
  testOutside dir ``pick [{ args := ["true"], out := "Char.mk (UInt32.ofBitVec (BitVec.ofFin (Fin.mk 97 _))) _" }]
  testOutside dir ``push [{ args := ["mk (cons 4 nil)", "5"], out := "Array.mk (List.cons 4 (List.cons 5 List.nil))" }]
  -- `pick` with `checked` takes minutes: `EntryCharTest.lean`
  let a ← compile ``grow (.exe (dir / "refused").toString) { checked := true }
  unless a.error?.isSome do logError m!"grow is not refused with `checked`"

/-! ## A library -/

def main_c : String := "#include <stdio.h>
#include <stdlib.h>
#include \"m.h\"
int main(void) {
  uint64_t *r, a[] = {HYDROPUS_NIL, HYDROPUS_NUMBER(4), HYDROPUS_CONS, HYDROPUS_NUMBER(3), HYDROPUS_CONS, HYDROPUS_CONSTRUCTOR(0)};
  uint64_t b[] = {HYDROPUS_NUMBER(20), HYDROPUS_NUMBER(22)}, bad[] = {HYDROPUS_NIL};
  size_t n;
  printf(\"%d:\", hydropus_EntryTest_flip(a, 6, &r, &n));
  for (size_t i = 0; i < n; i++) printf(\" %d\", (int)r[i]);
  free(r);
  printf(\"\\n%d:\", hydropus_EntryTest_add(b, 2, &r, &n));
  for (size_t i = 0; i < n; i++) printf(\" %d\", (int)r[i]);
  free(r);
  printf(\"\\n%d:\", hydropus_EntryTest_closed(NULL, 0, &r, &n));
  printf(\" %d words\\n\", (int)n);
  free(r);
  printf(\"%d %d\\n\", hydropus_EntryTest_flip(bad, 1, &r, &n), r == NULL);
  return 0;
}
"

run_cmd IO.FS.withTempDir (m := CommandElabM) fun dir => do
  let f (s : String) := (dir / s).toString
  let act := Hydropus.Action.lib (f "m")
  let a ← liftTermElabM <| withoutModifyingEnv do
    let c : Hydropus.Config := { checked := true }
    (← Hydropus.backend) c (← Hydropus.libraryInput c [``flip, ``add, ``closed]) act
  if let some (m, _) := a.error? then throwError m
  IO.FS.writeFile (f "main.c") main_c
  let o ← IO.Process.output { cmd := "/usr/bin/clang", args := #["-Wall", "-Werror", f "main.c", f "m.o", "-lpthread", "-o", f "main"] }
  unless o.exitCode == 0 do throwError o.stderr
  let o ← IO.Process.output { cmd := f "main", env := #[("HYDROPUS_STATS", some "1")] }
  -- the point (4, 3); 42; and an argument that is no point
  unless o.stdout == "0: 3 12 7 16 7 2\n0: 168\n0: 9 words\n7 1\n" do logError m!"{o.stdout}{o.stderr}"
  let live := ((o.stderr.splitOn "\n").filter (contains · "objects allocated")).map numbersIn
  unless live.length == 4 && live.all (fun l => l[0]? == l[1]?) do logError m!"live objects: {o.stderr}"
  logInfo m!"{← IO.FS.readFile (f "m.h")}"

/-! ## The shell tool -/

run_cmd IO.FS.withTempDir (m := CommandElabM) fun dir => do
  let f (s : String) := (dir / s).toString
  let source := "inductive Shape where\n  | dot\n  | box (w h : Nat)\n\
    def turn : Shape → Shape\n  | .dot => .dot\n  | .box w h => .box h w\n\
    def unit : Shape := .box 1 1\n"
  IO.FS.writeFile (f "S.lean") ("import Hydropus.Entry.Val\n" ++ source)
  IO.FS.writeFile (f "NoImport.lean") source
  let cli (args : List String) (code : UInt32) (has : String) : CommandElabM Unit := do
    let o ← IO.Process.output { cmd := ".lake/build/bin/hydropus", args := args.toArray }
    unless o.exitCode == code && contains (o.stdout ++ o.stderr) has do logError m!"{args}: exit code {o.exitCode}: {o.stdout}{o.stderr}"
    logInfo m!"ok hydropus {" ".intercalate args} => {o.exitCode}"
  cli ["exe", f "S.lean", "--entry", "turn", "-o", f "turn"] 0 "Hydropus.kernel_correct: driver"
  check "turn" (f "turn") { args := ["box 1 2"], out := "Shape.box 2 1" }
  cli ["run", f "S.lean", "--entry", "unit"] 0 "Shape.box 1 1"
  cli ["run", f "S.lean", "--entry", "turn"] 1 "the program is a function with 1 argument"
  cli ["validate", f "S.lean", "--entry", "turn"] 0 "The correctness theorem applies (Hydropus.kernel_correct: driver)"
  cli ["validate", f "S.lean", "--entry", "turn", "--checked"] 0 "The correctness theorem applies (Hydropus.class_correct: input and output)"
  cli ["run", f "NoImport.lean", "--entry", "unit"] 1 "needs `import Hydropus.Entry.Val`"
  cli ["lib", f "S.lean", "--entry", "turn, unit", "-o", f "m"] 0 "Hydropus.kernel_correct: driver"
  unless contains (← IO.FS.readFile (f "m.h")) "int hydropus_turn(" do logError "no function in the header"
  cli ["lib", f "S.lean", "--entry", "turn"] 2 "needs the option -o"

/-! ## The command, and what it refuses -/

/-- info: List.cons 1 (List.cons 2 List.nil) -/
#guard_msgs (info, drop warning) in #hydropus run (rev [2, 1])

/-- error: Hydropus refuses the program. run: the program is a function with 1 argument: apply it, or make an executable with `exe`, which takes the arguments -/
#guard_msgs (error, drop warning) in #hydropus run flip

/--
error: Hydropus compiles programs with arguments and a result of first-order types, and this term has the type
  (Nat → Nat) → Nat
the type of argument 1 (`f`) is not first order: it contains a function, of the type
  Nat → Nat
-/
#guard_msgs in #hydropus run apply

end EntryTest
