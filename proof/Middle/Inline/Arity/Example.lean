import Middle.Inline.Spec.Example

/-!
# Functions that match first and then return a function: examples and tests

`ackF` is Ackermann's function as the kernel term gives it: the match is outside of the `λ`. The kernel evaluates the program before and after the step.
Then the step is tested on all programs of a small family, with tables that the pass would choose and with others.
Nothing imports this file.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Arity.Example

open LcnfProof.Impure
open Middle.M4 (progP)
open LcnfProof.PassB (mkDecl letV tobjTy mainName)
open Middle.Inline.Spec.Example (PB v cF itD addD isNum isNum_ok closOf)

/-- `if n == 0 then a else b`, where `n` is the first parameter -/
def ifZero (a b : Cd) : Cd :=
  letV (v 3) (.lit (.nat 0)) (letV (v 4) (.fap `Nat.beq #[.fvar (v 0), .fvar (v 3)]) (.cases ⟨`Bool, tobjTy, v 4, #[.ctorAlt cF b, .default a]⟩))

/-- `suc m := m + 1` -/
def sucD : Decl .impure :=
  mkDecl `suc ([v 0]) (letV (v 1) (.lit (.nat 1)) (letV (v 2) (.fap `Nat.add #[.fvar (v 0), .fvar (v 1)]) (.return (v 2))))

/-- `ackF n := match n with | 0 => suc | m + 1 => step m` -/
def ackD : Decl .impure :=
  mkDecl `ackF ([v 0]) (ifZero (letV (v 5) (.pap `suc #[]) (.return (v 5)))
    (letV (v 6) (.lit (.nat 1)) (letV (v 7) (.fap `Nat.sub #[.fvar (v 0), .fvar (v 6)]) (letV (v 5) (.pap `step #[.fvar (v 7)]) (.return (v 5))))))

/-- `step m k := it (ackF m) (k + 1) 1` -/
def stepD : Decl .impure :=
  mkDecl `step ([v 0, v 1]) (letV (v 2) (.fap `ackF #[.fvar (v 0)]) (letV (v 3) (.lit (.nat 1))
    (letV (v 4) (.fap `Nat.add #[.fvar (v 1), .fvar (v 3)]) (letV (v 5) (.fap `it #[.fvar (v 2), .fvar (v 4), .fvar (v 3)]) (.return (v 5))))))

/-- `main := ackF 2 1` -/
def mainD : Decl .impure :=
  mkDecl mainName ([]) (letV (v 0) (.lit (.nat 2)) (letV (v 1) (.fap `ackF #[.fvar (v 0)]) (letV (v 2) (.lit (.nat 1))
    (letV (v 3) (.fvar (v 1) #[.fvar (v 2)]) (.return (v 3))))))

def ex : Array (Decl .impure) := #[mainD, ackD, stepD, sucD, itD]
/-- The version `f._ar` of `f` with `m` more parameters. -/
def ent (f : Name) (m : Nat) : Entry := { fn := f, name := .str f "_ar", miss := m }
def exT : Table := List.cons (ent `ackF 1) List.nil

/-- The premise of the main theorem. -/
theorem ex_value : ∃ k, evalDecl (progP PB ex) k mainName = .ok (.num 5) := ⟨80, isNum_ok (by decide +kernel)⟩
/-- The table passes the check. -/
example : okTable (progP PB ex) exT = true := by decide +kernel
/-- The conclusion, by the theorem and by evaluation, and the version is there. -/
example : ∃ k, evalDecl (progP PB (arWith exT (progP PB ex) ex)) k mainName = .ok (.num 5) := arWith_num Middle.M4.natPrimsB_num exT ex ex_value
example : isNum 5 (evalDecl (progP PB (arWith exT (progP PB ex) ex)) 120 mainName) = true := by decide +kernel
example : (arWith exT (progP PB ex) ex).size = 6 := by decide +kernel

-- the table of the pass is this one
#guard (tableOf 64 mainName (progP PB ex) ex).map (fun e => (e.fn, e.name, e.miss)) == exT.map (fun e => (e.fn, e.name, e.miss))
#guard (arDs {} 64 mainName PB ex).size == 6
#guard (arDs {} 0 mainName PB ex).size == 5

-- the stage of the route leaves no closure in the functions that the main term reaches; without the step it leaves some
open Middle.Inline.Passes in
def left (out : List String) : Nat :=
  let ds := runPasses {} (itemsPasses (without out (List.cons (.rounds (copiesRounds 4)) (optItems {})))) ex
  ((Middle.Inline.Hyd.Opt.prune mainName ds).toList.map fun d => closOf ds d.name).sum
#guard left List.nil == 0
#guard left (List.cons "arity" List.nil) > 0

/-! ## What the table leaves out, and what the check refuses -/

/-- `work n := let k := n * n; if n == 0 then suc else addc k`: the product is shared by all applications of one `work n`. -/
def workD : Decl .impure :=
  mkDecl `work ([v 0]) (letV (v 6) (.fap `Nat.mul #[.fvar (v 0), .fvar (v 0)])
    (ifZero (letV (v 5) (.pap `suc #[]) (.return (v 5))) (letV (v 5) (.pap `addc #[.fvar (v 6)]) (.return (v 5)))))
/-- `main := let h := work 3; h 5 + h 7`, and `main := let h := work 3; h 5` -/
def workMain (two : Bool) : Decl .impure :=
  mkDecl mainName ([]) (letV (v 0) (.lit (.nat 3)) (letV (v 1) (.fap `work #[.fvar (v 0)]) (letV (v 2) (.lit (.nat 5)) (letV (v 3) (.fvar (v 1) #[.fvar (v 2)])
    (if two then letV (v 4) (.lit (.nat 7)) (letV (v 5) (.fvar (v 1) #[.fvar (v 4)]) (letV (v 6) (.fap `Nat.add #[.fvar (v 3), .fvar (v 5)]) (.return (v 6))))
      else .return (v 3))))))
/-- `main := it (work 3) 2 5`: the closure is passed on, so nobody knows how often it is applied. -/
def workPass : Decl .impure :=
  mkDecl mainName ([]) (letV (v 0) (.lit (.nat 3)) (letV (v 1) (.fap `work #[.fvar (v 0)]) (letV (v 2) (.lit (.nat 2)) (letV (v 3) (.lit (.nat 5))
    (letV (v 4) (.fap `it #[.fvar (v 1), .fvar (v 2), .fvar (v 3)]) (.return (v 4)))))))
def workT (d : Decl .impure) : List Name := (tableOf 64 mainName (progP PB #[d, workD, sucD, addD, itD]) #[d, workD, sucD, addD, itD]).map (·.fn)
-- two applications of one result, or a closure that is passed on: the version would compute the product again. One application: it does not
#guard workT (workMain true) == List.nil
#guard workT workPass == List.nil
#guard workT (workMain false) == List.cons `work List.nil
-- the check, which is about the value only, takes the entry in any case
#guard okEntry List.nil (progP PB #[workD, sucD, addD]) (ent `work 1)
-- a body with a call, whose value the proof does not know
#guard !okEntry List.nil (progP PB ex) (ent `step 1)
-- a wrong number of arguments, a name in use, a function twice
#guard okEntry exT (progP PB ex) (ent `ackF 1)
#guard !okEntry exT (progP PB ex) (ent `ackF 2)
#guard !okEntry exT (progP PB ex) { ent `ackF 1 with name := `suc }
#guard !okTable (progP PB ex) (exT ++ exT)

/-! ## All programs of a small family -/

/-- `add3 a b c := a + b + c` -/
def add3D : Decl .impure :=
  mkDecl `add3 ([v 0, v 1, v 2]) (letV (v 3) (.fap `Nat.add #[.fvar (v 0), .fvar (v 1)]) (letV (v 4) (.fap `Nat.add #[.fvar (v 3), .fvar (v 2)]) (.return (v 4))))

/-- What a branch returns: three partial applications, and the calls of the two functions, which can loop. -/
def leaf (i : Nat) : Cd :=
  letV (v 5) ([.pap `suc #[], .pap `addc #[.fvar (v 0)], .pap `add3 #[.fvar (v 0)], .fap `g #[.fvar (v 3)],.fap `f #[.fvar (v 3)]].getD i .erased) (.return (v 5))

/-- Two uses of `h := f k`: `h 5 + h 7`, and `h 5 7`. -/
def useD (k : Nat) (two : Bool) : Decl .impure :=
  mkDecl mainName ([]) (letV (v 0) (.lit (.nat k)) (letV (v 1) (.fap `f #[.fvar (v 0)]) (letV (v 2) (.lit (.nat 5)) (letV (v 3) (.lit (.nat 7))
    (if two then letV (v 4) (.fvar (v 1) #[.fvar (v 2)]) (letV (v 5) (.fvar (v 1) #[.fvar (v 3)]) (letV (v 6) (.fap `Nat.add #[.fvar (v 4), .fvar (v 5)]) (.return (v 6))))
      else letV (v 4) (.fvar (v 1) #[.fvar (v 2)]) (letV (v 5) (.fvar (v 4) #[.fvar (v 3)]) (.return (v 5))))))))

def ofFamily (i j i' j' k : Nat) (two : Bool) : Array (Decl .impure) :=
  #[useD k two, mkDecl `f ([v 0]) (ifZero (leaf i) (leaf j)), mkDecl `g ([v 0]) (ifZero (leaf i') (leaf j')), sucD, addD, add3D]

def tables : List Table :=
  let one (f : Name) (m : Nat) : Table := if m == 0 then List.nil else List.cons (ent f m) List.nil
  (List.range 3).flatMap fun m => (List.range 3).flatMap fun n => List.cons (one `f m ++ one `g n) (List.cons (one `g n ++ one `f m) List.nil)

def num? : LcnfProof.Res IVal → Option Nat
  | .ok (.num n) => some n
  | _ => none

/-- (cases with a value and a table that passes, failures) -/
def test : Nat × Nat := Id.run do
  let mut good := 0
  let mut bad := 0
  for i in [0:5] do for j in [0:5] do for i' in [0:5] do for j' in [0:5] do for k in [0:2] do for two in [true, false] do
    let ds := ofFamily i j i' j' k two
    let some n := num? (evalDecl (progP PB ds) 60 mainName) | continue
    for T in tables do
      if !T.isEmpty && okTable (progP PB ds) T then
        if num? (evalDecl (progP PB (arWith T (progP PB ds) ds)) 120 mainName) == some n then good := good + 1 else bad := bad + 1
  return (good, bad)

#guard test.1 > 500 && test.2 == 0

end Middle.Inline.Arity.Example
