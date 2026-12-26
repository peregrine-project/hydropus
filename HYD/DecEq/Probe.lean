import Init

/-! One-line programs, one construct each;
then four programs that use realised operations as values. `HYD/VeirTest.lean` elaborates this file with stock Lean (it imports nothing of the proof
tree) and runs each program in VeIR's interpreter. -/

namespace BenchNew.Probe

def fold {α : Type} (f : Nat → α → Nat) : Nat → List α → Nat
  | s, [] => s
  | s, a :: l => fold f (f s a) l

def upto : Nat → List Nat
  | 0 => []
  | n + 1 => n :: upto n

-- decidable equality and order
def p01_eq : Nat := fold (fun s a => if a = 1 then s + 10 else s) 0 (upto 3)
def p02_lt : Nat := fold (fun s a => if a < 2 then s + 10 else s) 0 (upto 3)
-- the same as Booleans
def p03_beq : Nat := fold (fun s a => if a == 1 then s + 10 else s) 0 (upto 3)
def p04_and : Nat := fold (fun s a => if a == 1 && s == 0 then s + 10 else s) 0 (upto 3)
def p05_or : Nat := fold (fun s a => if a == 1 || s == 0 then s + 10 else s) 0 (upto 3)
def p06_not : Nat := fold (fun s a => if !(a == 1) then s + 10 else s) 0 (upto 3)
-- `compare`
def p07_compare : Nat := fold (fun s a => match compare a 1 with | .lt => s + 1 | .eq => s + 10 | .gt => s + 100) 0 (upto 3)
def p08_then : Nat := fold (fun s a => match (compare a 1).then (compare s 1) with | .lt => s + 1 | .eq => s + 10 | .gt => s + 100) 0 (upto 3)
-- a function that returns a Boolean, given as an argument
def count (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | a :: l => if p a then count p l + 1 else count p l
def p09_closure : Nat := count (fun a => a == 1) (upto 3)
def p10_any : Nat := if (upto 3).any (fun a => a == 1) then 1 else 2
def p11_filter : Nat := fold (fun s a => s + a) 0 ((upto 4).filter fun a => a == 1)
-- constants
def table : List Nat := [3, 4]
def p12_constant : Nat := fold (fun s a => s + a) 0 table
def p13_eqTrue (b : Bool) : Nat := if b then 1 else 2
def p13_bool : Nat := p13_eqTrue (Nat.beq 2 3)
structure S where
  a : Nat
  b : Bool
  deriving BEq
def p14_deriving : Nat := if (S.mk 1 true) == (S.mk 1 false) then 1 else 2
def p15_isEmpty : Nat := if (upto 2).isEmpty then 1 else 2
def p16_ble : Nat := fold (fun s a => if Nat.ble a 1 then s + 10 else s) 0 (upto 3)

-- the two parts of `==` on `Nat`: a Boolean read from a `Decidable`, and an equality test that is passed as a value
def p17_decide : Nat := fold (fun s a => if decide (a = 1) then s + 10 else s) 0 (upto 3)
def test (d : (a b : Nat) → Decidable (a = b)) (a : Nat) : Nat := match d a 1 with
  | .isTrue _ => 10
  | .isFalse _ => 1
def p18_decEqValue : Nat := fold (fun s a => s + test Nat.decEq a) 0 (upto 3)
def p19_decideLt : Nat := fold (fun s a => if decide (a < 1) then s + 10 else s) 0 (upto 3)

-- The smallest program with the fault, and other realised operations as values
def p20_beqLit : Nat := if (3 : Nat) == 1 then 10 else 20
def p21_addValue : Nat := fold Nat.add 0 (upto 4)
def p22_bleValue : Nat := count (Nat.ble 2) (upto 5)
def p23_bneValue : Nat := count (fun a => a != 1) (upto 3)

-- is the second argument of `||` and `&&` evaluated when the first decides? The count of allocations shows it:
-- `upto 50` allocates 50 cells
def p24_orSecond : Nat := if true || (upto 50).isEmpty then 1 else 2
def p25_andSecond : Nat := if false && (upto 50).isEmpty then 1 else 2
def p26_iteBranch : Nat := if (3 : Nat) = 3 then 1 else (upto 50).length

-- the matcher of `regexk` (`bench/programs/RegexK.lean`) at one word of 3 letters: `k s || body s ..` goes on after a success
-- when the second argument of `||` is evaluated
inductive Regex where
  | char : Nat → Regex
  | seq : Regex → Regex → Regex
  | alt : Regex → Regex → Regex
  | star : Regex → Regex
def starK (body : List Nat → (List Nat → Bool) → Bool) : Nat → List Nat → (List Nat → Bool) → Bool
  | 0, s, k => k s
  | fuel + 1, s, k => k s || body s (fun rest => starK body fuel rest k)
def Regex.accept (bound : Nat) : Regex → List Nat → (List Nat → Bool) → Bool
  | .char _, [], _ => false
  | .char a, c :: s, k => a == c && k s
  | .seq r₁ r₂, s, k => r₁.accept bound s (fun rest => r₂.accept bound rest k)
  | .alt r₁ r₂, s, k => r₁.accept bound s k || r₂.accept bound s k
  | .star r, s, k => starK (r.accept bound) bound s k
def p27_regex : Nat :=
  let r := Regex.seq (.star (.alt (.char 0) (.seq (.char 0) (.char 1)))) (.star (.alt (.char 1) (.seq (.char 1) (.char 0))))
  if r.accept 4 [0, 1, 1] List.isEmpty then 1 else 2

-- what `frontGen` does not translate in the benchmark programs: a large literal? a fold over a list literal?
def p28_bigLit : Nat := (upto 2).length + 1000000
def p29_foldl : Nat := [1, 2, 3].foldl (fun acc r => acc * 1000 + r) 0

end BenchNew.Probe
