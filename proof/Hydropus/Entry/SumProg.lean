import Hydropus.IO.RunEq

/-!
# A small program with a law for all inputs: the sum of the numbers that it reads

`prog` reads a number `n`, then `n` numbers, and ends with their sum. `law` is the equation `run F (F 0) x = O x` for its kit `F` and **every** list `x` of responses, also one
that is too short or too long. The typed environment of the program contains this theorem with its proof (`Hydropus.Entry.prove` with the option `laws`), so the proofs are
short terms.
-/

set_option autoImplicit false

namespace Hydropus.IO.Sum

/-- `n` rounds: reads a number and adds it to `s`. -/
def loop : (n s : Nat) → Prog Nat
  | .zero, s => fun k => k s
  | .succ n, s => fun k => .op (nat_lit 1) (nat_lit 0) fun r => loop n (Nat.add s r) k

/-- **The sum of the numbers that are read.** The first number says how many there are. -/
def prog : Prog Nat := fun k => .op (nat_lit 1) (nat_lit 0) fun n => loop n (nat_lit 0) k

/-- What the driver finds in `n` rounds with the sum `s` so far: one read for each round, then the end with the sum; without a response the read waits. -/
def rounds : (n : Nat) → List Nat → Nat → Out
  | .zero, _, s => outEnd s
  | .succ n, x, s => List.casesOn (motive := fun _ => Out) x (outWait (nat_lit 2) (nat_lit 0)) fun r x => outStep (nat_lit 2) (nat_lit 0) (rounds n x (Nat.add s r))

/-- What the driver finds for the responses `x`. -/
def O (x : Resp) : Out :=
  List.casesOn (motive := fun _ => Out) x (outWait (nat_lit 2) (nat_lit 0)) fun n x => outStep (nat_lit 2) (nat_lit 0) (rounds n x (nat_lit 0))

theorem loop_run (t : Tree) : ∀ (n : Nat) (x : List Nat) (s : Nat), runL (kit t) x (loop n s .ret) = rounds n x s
  | .zero, .nil, _ => rfl
  | .zero, .cons _ _, _ => rfl
  | .succ _, .nil, _ => rfl
  | .succ n, .cons r x, s => congrArg (outStep (nat_lit 2) (nat_lit 0)) (loop_run t n x (Nat.add s r))

/-- **The law of the program**: one equation for all responses. -/
theorem law (x : Resp) : run (kit (Prog.tree prog)) (kit (Prog.tree prog) (nat_lit 0)) x = O x :=
  match x with
  | .nil => rfl
  | .cons n x => congrArg (outStep (nat_lit 2) (nat_lit 0)) (loop_run (Prog.tree prog) n x (nat_lit 0))

theorem rounds_eq (y : List Nat) : ∀ (x : List Nat) (s : Nat), rounds x.length (x ++ y) s = (List.replicate x.length (2, 0), some (s + x.sum))
  | .nil, _ => rfl
  | .cons r x, s => by
    show outStep 2 0 (rounds x.length (x ++ y) (s + r)) = _
    rw [rounds_eq y x (s + r)]
    simp only [outStep, List.length_cons, List.replicate_succ, List.sum_cons, Nat.add_assoc]
    rfl

/-- **The specification is the sum**: for the numbers `x`, after their count, there are `x.length + 1` reads and the result `x.sum`. -/
theorem O_eq (x y : List Nat) : O (x.length :: (x ++ y)) = outOf (List.replicate (x.length + 1) (opGet, 0)) (some x.sum) := by
  show outStep 2 0 (rounds x.length (x ++ y) 0) = _
  rw [rounds_eq, Nat.zero_add]
  simp only [outStep, outOf, List.map_replicate]
  rfl

end Hydropus.IO.Sum
