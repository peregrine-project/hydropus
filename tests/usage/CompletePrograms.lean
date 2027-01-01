/-!
# Programs at the border of `compileLean`

For each reason for which `compileLean` refuses a program that the compiler accepts, a program with this reason, and one near it that
is accepted. `proof/Hydropus/CompleteTest1.lean` has the verdicts.
-/
namespace Border

/-- Structural recursion: accepted. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n
def structural : Nat := fact 5

/-! ## Axioms -/

axiom bad : False
/-- **No value.** The program is a proof of `False` that is an axiom. The compiler without the class accepts it. -/
noncomputable def noValue : Nat := bad.elim

axiom choose : Nat → Nat
/-- An axiom that is data: the compiler refuses it by itself. -/
noncomputable def dataAxiom : Nat := choose 3

/-! ## Well-founded recursion: the recursor of `Acc` -/

def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)
def lexRec : Nat := ack 2 2

/-- `Acc` occurs in a proof only. -/
theorem lt_acc (n : Nat) : Acc (· < ·) n := Nat.lt_wfRel.wf.apply n
def withProof (n : Nat) (_ : Acc (· < ·) n) : Nat := n + 1
def accInProof : Nat := withProof 3 (lt_acc 3)

/-! ## Literals -/

def lit5000 : Nat := 5000 + 1
/-- Above `ClassInput.maxLit`, the largest literal that the class reads as a unary numeral: accepted, as a machine number. -/
def lit30000 : Nat := 30000 + 1

/-! ## Operations -/

def gcd : Nat := Nat.gcd 12 18
/-- Accepted since the class reads the operations from `opTable`. -/
def log2 : Nat := Nat.log2 1000

/-! ## The recursor of `Nat` -/

def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)
def go : Nat → Nat → Nat
  | 0, n => n
  | f + 1, n => twice (go f) (n + 1)
/-- `go f` has too few arguments: accepted too. -/
def partialRec : Nat := go 3 0
def go' : Nat → Nat → Nat
  | 0, n => n
  | f + 1, n => twice (fun m => go' f m) (n + 1)
/-- The same function with all its arguments: accepted. -/
def fullRec : Nat := go' 3 0
def goL : List Nat → Nat → Nat
  | [], n => n
  | _ :: l, n => twice (goL l) (n + 1)
/-- Too few arguments in a recursion on another type: accepted. -/
def listRec : Nat := goL [1, 2, 3] 0
def natRec : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun n r => n + r) 4

end Border
