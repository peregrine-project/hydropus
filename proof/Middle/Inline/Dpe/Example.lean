import Middle.Inline.Dpe.Pass
import Middle.Inline.Spec.Example

/-!
# Dead parameters and equal functions: examples and tests

* `ex`: two functions that call each other and pass a parameter around that none uses. The kernel evaluates the program before and after the step.
* `two`: two groups of equal functions, which call each other within their group.
* What `okProg` refuses: a used parameter that goes, a partial application with too few arguments, a function that is not equal, the name of a builtin.
* `test`: programs of a small family, with **all** tables of a family, right and wrong ones: where the program has a value, `dpeWith` keeps it.

Nothing imports this file.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Dpe.Example

open LcnfProof.Impure
open Middle.M4 (progP)
open LcnfProof.PassB (mkDecl letV tobjTy mainName)
open Middle.Inline.Spec.Example (PB v cF isNum isNum_ok)

/-- `if n == 0 then a else b`, where `n` is the first parameter -/
def ifZero (a b : Cd) : Cd :=
  letV (v 10) (.lit (.nat 0)) (letV (v 11) (.fap `Nat.beq #[.fvar (v 0), .fvar (v 10)]) (.cases ⟨`Bool, tobjTy, v 11, #[.ctorAlt cF b, .default a]⟩))

/-- `let p := n - 1; k` -/
def pred (k : Cd) : Cd := letV (v 12) (.lit (.nat 1)) (letV (v 13) (.fap `Nat.sub #[.fvar (v 0), .fvar (v 12)]) k)

/-- `f n a b := if n = 0 then b else g (n - 1) (a + n) b`: `a` is used for the next `a` only. -/
def loopD (f g : Name) : Decl .impure :=
  mkDecl f ([v 0, v 1, v 2]) (ifZero (.return (v 2)) (pred (letV (v 14) (.fap `Nat.add #[.fvar (v 1), .fvar (v 0)])
    (letV (v 15) (.fap g #[.fvar (v 13), .fvar (v 14), .fvar (v 2)]) (.return (v 15))))))

/-- `main := f 3 5 7` -/
def mainD : Decl .impure :=
  mkDecl mainName ([]) (letV (v 0) (.lit (.nat 3)) (letV (v 1) (.lit (.nat 5)) (letV (v 2) (.lit (.nat 7))
    (letV (v 3) (.fap `f #[.fvar (v 0), .fvar (v 1), .fvar (v 2)]) (.return (v 3))))))

def ex : Array (Decl .impure) := #[mainD, loopD `f `g, loopD `g `f]

def exT : Table := List.cons { fn := `f, name := `f._dp, keep := [true, false], dead := [v 1, v 14] }
  (List.cons { fn := `g, name := `g._dp, keep := [true, false], dead := [v 1, v 14] } List.nil)
/-- `f` without its second parameter -/
def loopV (f g : Name) : Decl .impure :=
  mkDecl f ([v 0, v 2]) (ifZero (.return (v 2)) (pred (letV (v 15) (.fap g #[.fvar (v 13), .fvar (v 2)]) (.return (v 15)))))
def loopO (f g : Name) : Decl .impure :=
  mkDecl f ([v 0, v 1, v 2]) (ifZero (.return (v 2)) (pred (letV (v 15) (.fap g #[.fvar (v 13), .fvar (v 2)]) (.return (v 15)))))
def mainV : Decl .impure :=
  mkDecl mainName ([]) (letV (v 0) (.lit (.nat 3)) (letV (v 1) (.lit (.nat 5)) (letV (v 2) (.lit (.nat 7))
    (letV (v 3) (.fap `f._dp #[.fvar (v 0), .fvar (v 2)]) (.return (v 3))))))
def exV : Array (Decl .impure) := #[mainV, loopO `f `g._dp, loopO `g `f._dp, loopV `f._dp `g._dp, loopV `g._dp `f._dp]

/-- The premise of the main theorem. -/
theorem ex_value : ∃ k, evalDecl (progP PB ex) k mainName = .ok (.num 7) := ⟨60, isNum_ok (by decide +kernel)⟩
/-- The table and the target pass the check. -/
example : okProg exT (fun f => (PB f).isSome) (lookIn ex) (lookIn exV) ex exV = true := by decide +kernel
/-- The conclusion, by the theorem and by evaluation. -/
example : ∃ k, evalDecl (progP PB (dpeWith exT PB ex exV)) k mainName = .ok (.num 7) := dpeWith_num Middle.M4.natPrimsB_num exT ex exV ex_value
example : isNum 7 (evalDecl (progP PB exV) 60 mainName) = true := by decide +kernel

-- the pass finds this table and this target
#guard (dpeOf {} (fun f => (PB f).isSome) mainName ex).1.map (fun e => (e.fn, e.name, e.keep)) == exT.map fun e => (e.fn, e.name, e.keep)
#guard (dpeDs {} mainName PB ex).toList.map (fun d => (d.name, d.params.size)) == exV.toList.map fun d => (d.name, d.params.size)
-- a second step finds nothing
#guard (dpeOf {} (fun f => (PB f).isSome) mainName (dpeDs {} mainName PB ex)).1.isEmpty

/-! ## Equal functions -/

def ren (k : Nat) (i : Nat) : FVarId := v (i + k)
/-- `f n b := if n = 0 then b else g (n - 1) b`, with other names of the variables for each `k`. -/
def walkD (k : Nat) (f g : Name) : Decl .impure :=
  mkDecl f ([ren k 0, ren k 2]) (letV (ren k 10) (.lit (.nat 0)) (letV (ren k 11) (.fap `Nat.beq #[.fvar (ren k 0), .fvar (ren k 10)])
    (.cases ⟨`Bool, tobjTy, ren k 11, #[.ctorAlt cF (letV (ren k 12) (.lit (.nat 1)) (letV (ren k 13) (.fap `Nat.sub #[.fvar (ren k 0), .fvar (ren k 12)])
      (letV (ren k 15) (.fap g #[.fvar (ren k 13), .fvar (ren k 2)]) (.return (ren k 15))))), .default (.return (ren k 2))]⟩)))

/-- `main := f 3 (f' 2 7)` -/
def main2 : Decl .impure :=
  mkDecl mainName ([]) (letV (v 0) (.lit (.nat 2)) (letV (v 1) (.lit (.nat 7)) (letV (v 2) (.fap `f' #[.fvar (v 0), .fvar (v 1)])
    (letV (v 3) (.lit (.nat 3)) (letV (v 4) (.fap `f #[.fvar (v 3), .fvar (v 2)]) (.return (v 4)))))))
def two : Array (Decl .impure) := #[main2, walkD 0 `f `g, walkD 1 `g `f, walkD 2 `f' `g', walkD 3 `g' `f']
/-- The merging without a condition on the result -/
def merged (ds : Array (Decl .impure)) : Array (Decl .impure) := dupDs {} (fun _ => true) mainName PB ds

open Middle.Inline.Hyd in
#guard (Opt.prune mainName (merged two)).size == 2
#guard isNum 7 (evalDecl (progP PB two) 60 mainName)
#guard isNum 7 (evalDecl (progP PB (merged two)) 60 mainName)
-- a result that fails the test is not taken
#guard (dupDs {} (fun _ => false) mainName PB two) == two
-- functions with another literal or another builtin are not equal
def otherD (l : Nat) (op : Name) (f : Name) : Decl .impure :=
  mkDecl f ([v 0]) (letV (v 1) (.lit (.nat l)) (letV (v 2) (.fap op #[.fvar (v 0), .fvar (v 1)]) (.return (v 2))))
def main3 : Decl .impure :=
  mkDecl mainName ([]) (letV (v 0) (.lit (.nat 2)) (letV (v 1) (.fap `a #[.fvar (v 0)]) (letV (v 2) (.fap `b #[.fvar (v 1)]) (letV (v 3) (.fap `c #[.fvar (v 2)]) (.return (v 3))))))
#guard (dupOf mainName #[main3, otherD 1 `Nat.add `a, otherD 2 `Nat.add `b, otherD 1 `Nat.mul `c]).isEmpty
#guard (dupOf mainName #[main3, otherD 1 `Nat.add `a, otherD 1 `Nat.add `b, otherD 1 `Nat.mul `c]).length == 1

/-! ## All tables of a family -/

/-- What `f` returns, with the parameters `v 1` and `v 2`: each uses other parameters. -/
def leaf (i : Nat) : Cd := match i with
  | 0 => .return (v 1)
  | 1 => .return (v 2)
  | 2 => letV (v 5) (.fap `g #[.fvar (v 13), .fvar (v 2), .fvar (v 1)]) (.return (v 5))
  | 3 => letV (v 5) (.fap `f #[.fvar (v 13), .fvar (v 1), .fvar (v 10)]) (.return (v 5))
  | 4 => letV (v 4) (.pap `g #[.fvar (v 13)]) (letV (v 5) (.fvar (v 4) #[.fvar (v 1), .fvar (v 2)]) (.return (v 5)))
  | _ => letV (v 4) (.pap `f #[.fvar (v 13), .fvar (v 10)]) (letV (v 5) (.fvar (v 4) #[.fvar (v 2)]) (.return (v 5)))

def fam (f : Name) (z i : Nat) : Decl .impure := mkDecl f ([v 0, v 1, v 2]) (ifZero (.return (v (z + 1))) (pred (leaf i)))
def famDs (z i z' j : Nat) : Array (Decl .impure) := #[mainD, fam `f z i, fam `g z' j]

def bools : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bools n).flatMap fun l => [true :: l, false :: l]
/-- The versions for the places `k`, and the merge of the two functions. -/
def entries (f g : Name) : List Table :=
  List.cons List.nil ((bools 3).map (fun k => List.cons { fn := f, name := .str f "_dp", keep := k, dead := dropL k ([v 0, v 1, v 2]) } List.nil) ++
    [List.cons { fn := f, name := g } List.nil])

/-- The target that belongs to a table, right or wrong. -/
def target (T : Table) (ds : Ds) : Ds :=
  let M : Std.HashMap Name Entry := T.foldl (fun m e => m.insertIfNew e.fn e) {}
  let old := ds.map fun d => putD M (deadOf T d.name) d
  old ++ old.filterMap fun d => (entryOf T d.name).bind fun e =>
    if (lookIn ds e.name).isSome then none else some { d with name := e.name, params := (keepL e.keep d.params.toList).toArray }

def num? : LcnfProof.Res IVal → Option Nat
  | .ok (.num n) => some n
  | _ => none

/-- (tables that pass and keep the value, wrong tables that the check refuses, failures) -/
def test : Nat × Nat × Nat := Id.run do
  let mut good := 0
  let mut refused := 0
  let mut bad := 0
  for z in [0:2] do for i in [0:6] do for z' in [0:2] do for j in [0:6] do
    let ds := famDs z i z' j
    let some n := num? (evalDecl (progP PB ds) 80 mainName) | continue
    for T₁ in entries `f `g do for T₂ in entries `g `f do
      let T := T₁ ++ T₂
      if T.isEmpty then continue
      let ds' := target T ds
      let right := num? (evalDecl (progP PB ds') 160 mainName) == some n
      let accepted := okProg T (fun f => (PB f).isSome) (lookIn ds) (lookIn ds') ds ds'
      if accepted && right then good := good + 1
      if accepted && !right then bad := bad + 1
      if !accepted && !right then refused := refused + 1
  return (good, refused, bad)

#guard test.1 > 100 && test.2.1 > 1000 && test.2.2 == 0

/-- The two steps of the route on the family: the value stays, and no version keeps a dead parameter. -/
def testRoute : Nat × Nat := Id.run do
  let mut good := 0
  let mut bad := 0
  for z in [0:2] do for i in [0:6] do for z' in [0:2] do for j in [0:6] do
    let ds := famDs z i z' j
    let some n := num? (evalDecl (progP PB ds) 80 mainName) | continue
    let ds' := merged (dpeDs {} mainName PB ds)
    if num? (evalDecl (progP PB ds') 160 mainName) == some n then good := good + 1 else bad := bad + 1
  return (good, bad)
#guard testRoute.1 > 80 && testRoute.2 == 0

-- a new function with the name of a builtin is refused
#guard !okProg List.nil (fun f => (PB f).isSome) (lookIn ex) (lookIn (ex.push (loopD `Nat.add `f))) ex (ex.push (loopD `Nat.add `f))

end Middle.Inline.Dpe.Example
