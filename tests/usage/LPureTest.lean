import Middle.LPure.Link.PrintRead

/-!
# Tests of the link from Peregrine's λpure, on the definitions of the theorems

Run from `proof/Middle` after `lake build Middle.LPure.Link.PrintRead`: `lake env lean ../../tests/usage/LPureTest.lean`. For each sample program: the value of the root in the source
semantics (`builtinsFirst`), the value of `passB.main` after `toHyd`, and whether the route writes a text. Then programs that `toHyd`
refuses or treats in a special way, and random programs, in which numbers, results of comparisons and objects are mixed without types.
-/

open Lean Lean.Compiler.LCNF
open Middle.LPure.Link LcnfProof.Impure

namespace LPureTest

def show' : LcnfProof.Res IVal → String
  | .ok (.num n) => s!"num {n}"
  | .ok (.ctor i os _) => s!"obj {i.cidx}/{os.length}"
  | .ok .erased => "erased"
  | .ok (.str s) => s!"str {s}"
  | .ok (.pap f as) => s!"pap {f}/{as.length}"
  | .ok (.jp ..) => "join point"
  | .stuck => "stuck"
  | .timeout => "timeout"

/-- Source value; target value; the route. -/
def report (r : Res) (s : String) (route : Bool := true) : String :=
  match readProg s with
  | .error e => s!"reader: {e}"
  | .ok p =>
    let src := match r with
      | .apply m => callDecl (builtinsFirst p.decls) 2000 applyName ([.num m])
      | _ => evalDecl (builtinsFirst p.decls) 2000 (p.root r)
    match toHyd p r with
    | .error e => s!"source {show' src}; refused: {e}"
    | .ok ds =>
      let tgt := evalDecl (LcnfProof.PassB.N.progOfDecls ds) 20000 LcnfProof.PassB.mainName
      let rt := if !route then "" else if !E2E.NatW.wcheck ds then "; wcheck refuses" else
        match ({} : Middle.Inline.Hyd.Route).text ds with
        | .ok _ => "; text"
        | .error e => s!"; route: {(e.take 100).toString}"
      s!"source {show' src}; target {show' tgt}{rt}"

def dir : String := "../../tests/usage/lpure/"

def file (r : Res) (f want : String) : IO Unit := do
  let got := report r (← IO.FS.readFile (dir ++ f ++ ".sexp"))
  unless got == want do throw <| IO.userError s!"{f}: {got}\nexpected: {want}"

#eval file .unary "Nat" "source obj 1/1; target num 3; text"
#eval file .unary "Closure" "source obj 1/1; target num 5; text"
#eval file .unary "CaseId" "source obj 1/1; target num 1; text"
#eval file .value "OddEven" "source obj 0/0; target obj 0/0; text"
#eval file .value "IntPrim2" "source num 2286; target num 2286; text"
#eval file .value "BoolNat" "source num 7; target num 7; text"
#eval file (.apply 12) "Fun" "source num 145; target num 145; text"

/-! ## Small programs -/

/-- A program with the entry `main` and further declarations. -/
def prog (body : String) (decls : String := "") : String :=
  s!"(impure_program \"main\" (decls {decls} (decl \"main\" () tobj {body})) (externs) (inductives) (expected erased))"

def is (s want : String) (r : Res := .value) : Bool := report r s (route := false) == want

-- the counterexample to S2 without its hypothesis on comparisons
#guard is (prog "(let 1 tobj (lit_nat 1) (let 2 tobj (fap \"Nat.beq\" ((var 1) (var 1))) (let 3 tobj (fap \"Nat.add\" ((var 2) (var 2))) (ret 3))))")
  "source num 2; target num 2"
-- a scalar other than 0 and 1, and one in an object
#guard is (prog "(let 1 u8 (lit_u8 5) (ret 1))") "source num 5; target num 5"
#guard is (prog "(let 1 u64 (lit_u64 9) (let 2 tobj (ctor (ctor_info \"c\" 0 1 0 0) ((var 1))) (let 3 tobj (oproj 0 2) (ret 3))))") "source num 9; target num 9"
-- a variable bound twice, and a comparison that rebinds its argument
#guard is (prog "(let 1 tobj (lit_nat 5) (let 1 tobj (fap \"Nat.beq\" ((var 1) (var 1))) (let 1 tobj (fap \"Nat.add\" ((var 1) (var 1))) (ret 1))))") "source num 2; target num 2"
-- a comparison read by a `cases` and by its branch
#guard is (prog "(let 1 tobj (lit_nat 5) (let 2 u8 (fap \"Nat.blt\" ((var 1) (var 1))) (cases 2 ((alt (ctor_info \"f\" 0 0 0 0) (ret 2)) (default (ret 1))))))") "source num 0; target num 0"
-- a comparison as a closure
#guard is (prog "(let 1 tobj (lit_nat 5) (let 2 obj (pap \"Nat.decLe\" ((var 1))) (let 3 tobj (ap 2 ((var 1))) (ret 3))))") "source num 1; target num 1"
-- a closure applied to all its arguments at once, to too few, and to its own variable
#guard is (prog "(let 1 tobj (lit_nat 5) (let 2 obj (pap \"Nat.add\" ()) (let 3 tobj (ap 2 ((var 1) (var 1))) (ret 3))))") "source num 10; target num 10"
#guard is (prog "(let 1 tobj (lit_nat 5) (let 2 obj (pap \"g\" ()) (let 2 tobj (ap 2 ((var 1) erased)) (ret 2))))"
  "(decl \"g\" ((1 tobj) (2 tobj) (3 tobj)) tobj (ret 1))") "source pap g/2; target pap g/2"
#guard is (prog "(let 1 obj (pap \"g\" ()) (let 3 tobj (ap 1 ((var 1) (var 1))) (ret 3)))"
  "(decl \"g\" ((1 tobj) (2 tobj)) tobj (ret 2))") "source pap g/0; target pap g/0"
-- a pair is not a unary number; `LP.toNat` reads its tag, and the theorem is silent
#guard is (prog "(let 1 tobj (lit_nat 7) (let 2 tobj (ctor (ctor_info \"pair\" 0 2 0 0) ((var 1) (var 1))) (ret 2)))")
  "source obj 0/2; target num 0" .unary
example (i : CtorInfo) (v : IVal) (n : Nat) : ¬ Unary (.ctor i (List.cons v (List.cons v .nil)) .nil) n := by intro h; cases h
-- a join point used as a value
#guard is (prog "(jp 1 ((2 tobj)) (ret 2) (ret 1))") "source join point; target join point"
-- refusals
#guard is (prog "(let 1 tobj (lit_nat 1) (ret 1))" "(decl \"Nat.add\" ((1 tobj) (2 tobj)) tobj (ret 1))")
  "source num 1; refused: a declaration has the reserved name Nat.add"
#guard is (prog "(let 1 tobj (lit_nat 1) (ret 1))" "(decl \"LP.toNat\" ((1 tobj)) tobj (ret 1))")
  "source num 1; refused: a declaration has the reserved name LP.toNat"
#guard is (prog "(ret 1)" "(decl \"main\" () tobj (ret 1))") "reader: two declarations of one name"

/-! ## Random programs

A step makes a value from the variables bound before it, without regard to types. The seed is fixed. -/

structure G where
  seed : Nat

abbrev Gen := StateM G

def rnd (n : Nat) : Gen Nat := do
  let s := ((← get).seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  set (⟨s⟩ : G)
  return (s / 2 ^ 32) % n

def var (k : Nat) : Gen String := do return s!"(var {← rnd k})"
def ty : Gen String := do return if (← rnd 3) == 0 then "u8" else "tobj"
def two : List String := ["Nat.add", "Nat.mul", "Nat.sub", "Nat.beq", "Nat.decLt", "Nat.ble", "Nat.decEq", "f", "g"]

def value (k : Nat) : Gen String := do
  match ← rnd 10 with
  | 8 => return s!"(ap {← rnd k} ({← var k} {← var k}))"
  | 9 => return s!"(ap {← rnd k} ({← var k} erased {← var k}))"
  | 0 => return s!"(lit_nat {← rnd 3})"
  | 1 => return s!"(lit_u8 {← rnd 3})"
  | 2 => return s!"(ctor (ctor_info \"c\" {← rnd 2} 2 0 0) ({← var k} {← var k}))"
  | 3 => return s!"(oproj {← rnd 2} {← rnd k})"
  | 4 => return s!"(pap \"{two[← rnd two.length]?.getD "f"}\" ({← var k}))"
  | 5 => return s!"(ap {← rnd k} ({← var k}))"
  | _ => return s!"(fap \"{two[← rnd two.length]?.getD "f"}\" ({← var k} {← var k}))"

/-- Code with `k` bound variables (`0` to `k - 1`); one time in eight a variable is bound again. -/
def code : Nat → Nat → Gen String
  | 0, k => do return s!"(ret {← rnd k})"
  | n + 1, k => do
    match ← rnd 6 with
    | 0 => return s!"(cases {← rnd k} ((alt (ctor_info \"a\" 0 0 0 0) {← code n k}) (default {← code n k})))"
    | 1 => return s!"(jp {k + 1} (({k} {← ty})) {← code n (k + 1)} (jmp {k + 1} ({← var k})))"
    | _ =>
      let v ← value k
      if (← rnd 8) == 0 then return s!"(let {← rnd k} {← ty} {v} {← code n k})"
      return s!"(let {k} {← ty} {v} {← code n (k + 1)})"

def randomProg (seed : Nat) : String :=
  let go : Gen String := do
    let f ← code 3 2
    let m ← code 6 1
    -- `g` calls a comparison and no other declaration, so that the runs end
    return prog s!"(let 0 tobj (lit_nat 1) {m})"
      s!"(decl \"g\" ((0 {← ty}) (1 tobj)) {← ty} (let 2 {← ty} (fap \"Nat.beq\" ((var 0) (var 1))) (ret 2))) (decl \"f\" ((0 {← ty}) (1 {← ty})) {← ty} {f})"
  (go.run ⟨seed⟩).1

/-- For the seeds `a` to `a + n - 1`: programs with a source value, and those whose target value differs. -/
def random (a n : Nat) : Nat × List Nat := Id.run do
  let mut runs := 0
  let mut badSeeds : List Nat := []
  for i in List.range n do
    match readProg (randomProg (a + i)) with
    | .error _ => badSeeds := (a + i) :: badSeeds
    | .ok p =>
      match evalDecl (builtinsFirst p.decls) 60 (p.root .value) with
      | .ok v =>
        runs := runs + 1
        let w := match toHyd p .value with
          | .ok ds => show' (evalDecl (LcnfProof.PassB.N.progOfDecls ds) 400 LcnfProof.PassB.mainName)
          | .error e => e
        unless w == show' (.ok v) do badSeeds := (a + i) :: badSeeds
      | _ => pure ()
  return (runs, badSeeds)

#eval do
  let (runs, badSeeds) := random 1 4000
  IO.println s!"random programs: 4000, with a source value: {runs}, different: {badSeeds.length}"
  unless badSeeds.isEmpty && runs > 400 do throw <| IO.userError s!"seeds {badSeeds.take 5}, {runs} with a value"

/-! ## The printer and the reader -/

/-- The sample, translated, printed, read, and run again. -/
def again (r : Res) (f : String) (n : Nat) : IO Unit := do
  let s ← IO.FS.readFile (dir ++ f ++ ".sexp")
  let go : E String := do
    let ds ← toHyd (← readProg s) r
    let t ← printProg ds (.raw "erased")
    let q ← readProg t
    return show' (evalDecl (builtinsFirst q.decls) 20000 q.entry)
  match go with
  | .ok v => unless v == s!"num {n}" do throw <| IO.userError s!"{f}: {v}"
  | .error e => throw <| IO.userError s!"{f}: {e}"

#eval again .unary "Nat" 3
#eval again .value "IntPrim2" 2286
#eval again .value "BoolNat" 7
#eval again (.apply 12) "Fun" 145

end LPureTest
