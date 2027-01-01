import Hydropus.Command

/-!
# General rules of the theorem of the front `.compiler`

From `proof/Middle`: `lb env lean -j2 ../../tests/usage/CompilerRules.lean`; with one thread the time limit of the command is reached. Blocks of functions, functions on types with parameters, blocks of types,
types with indices, nested types, and numbers of any size; then code of a function that does not agree with its definition, which has no theorem.
-/

/-! ## Blocks of functions -/

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term) -/
#guard_msgs (substring := true) in #hydropus validate (if isEven 10 then 1 else 0) with { front := .compiler }

/-! ## Recursion on a type with parameters -/

inductive Tree (α : Type) where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α

def Tree.size {α : Type} : Tree α → Nat
  | .leaf => 0
  | .node l _ r => l.size + r.size + 1

/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term) -/
#guard_msgs (substring := true) in
#hydropus validate (Tree.node (.node .leaf 1 .leaf) 2 .leaf).size with { front := .compiler }

/-! ## Recursion on a type with an index -/

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons {n : Nat} : α → Vec α n → Vec α (n + 1)

def Vec.sum : {n : Nat} → Vec Nat n → Nat
  | _, .nil => 0
  | _, .cons x xs => x + xs.sum

/-! The match on such a type has a cast along an equation, and the semantics of the theorem for this front has no rule for it: the program has no value there, so the theorem would say
nothing. With the front `.kernel` another theorem applies, which does not use this semantics and has no open premise. -/

/-- FAILS  SrcEval: the program has no value in the semantics of the theorem: a cast along an equation (`Eq.rec`) -/
#guard_msgs (substring := true) in #hydropus validate (Vec.cons 3 (.cons 4 .nil)).sum with { front := .compiler }

/-- info: The correctness theorem applies (Hydropus.class_correct: a number) -/
#guard_msgs (substring := true) in #hydropus validate (Vec.cons 3 (.cons 4 .nil)).sum

/-! ## Recursion on a block of types -/

mutual
inductive EvenL where
  | nil : EvenL
  | cons : Nat → OddL → EvenL
inductive OddL where
  | cons : Nat → EvenL → OddL
end

mutual
def EvenL.sum : EvenL → Nat
  | .nil => 0
  | .cons n l => n + l.sum
def OddL.sum : OddL → Nat
  | .cons n l => n + l.sum
end

/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term) -/
#guard_msgs (substring := true) in #hydropus validate (EvenL.cons 7 (.cons 8 .nil)).sum with { front := .compiler }

/-! ## Recursion on a nested type -/

inductive Rose where
  | node : Nat → List Rose → Rose

mutual
def Rose.sum : Rose → Nat
  | .node a l => a + sumL l
def sumL : List Rose → Nat
  | [] => 0
  | r :: l => r.sum + sumL l
end

/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term with nested types) -/
#guard_msgs (substring := true) in
#hydropus validate (Rose.node 3 [.node 4 [], .node 5 [.node 6 []]]).sum with { front := .compiler }

/-! ## Numbers from `2 ^ 63` on -/

def big (n : Nat) : Nat := (2 ^ 100 + n) / 3

/-- info: The correctness theorem applies (Hydropus.compiler_correct, for the kernel term) -/
#guard_msgs (substring := true) in #hydropus validate (big 1) with { front := .compiler }

/-- info: 422550200076076467165567735125 -/
#guard_msgs (info, drop warning) in #hydropus run (big 1) with { translator := .builtin, front := .compiler }

/-! ## Code that does not agree with the definition -/

/-! Lean's compiler and the eraser read the code of `f` at `f._unsafe_rec`, if this is a `partial` definition, as the companion that Lean makes is. -/

open Lean Meta in
/-- For each `(f, f₀, b)` a function `f` with the value `f₀`, whose companion has the body of the unsafe definition `b`. In it calls of the second functions
are calls of the companions. `f` is compiled afterwards, so Lean's compiler sees the companion too. `f` has its true equation `f.eq_def`, that of `f₀`, so a
refusal is not for want of an equation. -/
def declare (l : List (Name × Name × Name)) : MetaM Unit := do
  let comps := l.map fun (f, _, b) => (b, Compiler.mkUnsafeRecName f)
  for (f, f₀, _) in l do
    let .defnInfo d ← getConstInfo f₀ | throwError "no definition"
    addDecl (.defnDecl { d with name := f, value := .const f₀ (d.levelParams.map .param), hints := .abbrev, all := [f] })
  let ds ← l.mapM fun (f, _, b) => do
    let .defnInfo d ← getConstInfo b | throwError "no definition"
    let value := d.value.replace fun
      | .const c us => (comps.lookup c).map (.const · us)
      | _ => none
    return { d with name := Compiler.mkUnsafeRecName f, value, hints := .opaque, safety := .partial, all := comps.map (·.2) }
  addDecl (.mutualDefnDecl ds)
  for (f, f₀, _) in l do
    let some eq ← getUnfoldEqnFor? f₀ (nonRec := true) | throwError "no equation"
    let ci ← getConstInfo eq
    let type := ci.type.replace fun
      | .const c us => (l.find? (·.2.1 == c)).map (.const ·.1 us)
      | _ => none
    addDecl (.thmDecl { name := f.str "eq_def", levelParams := ci.levelParams, type, value := .const eq (ci.levelParams.map .param) })
  compileDecls (l.map (·.1)).toArray

def g₀ (n : Nat) : Nat := n + 1
unsafe def gBad (n : Nat) : Nat := if n = 0 then 77 else gBad (n - 1)
run_meta declare [(`g, ``g₀, ``gBad)]

/-- FAILS  recClaim: the compiled code of `g` is that of `g._unsafe_rec` -/
#guard_msgs (substring := true) in #hydropus validate (g 5) with { front := .compiler }

-- a block in which one of the two functions has other code
mutual
def p₀ : Nat → Nat
  | 0 => 0
  | n + 1 => q₀ n + 1
def q₀ : Nat → Nat
  | 0 => 0
  | n + 1 => p₀ n + 1
end
mutual
unsafe def pBad : Nat → Nat
  | 0 => 0
  | n + 1 => qBad n + 1
unsafe def qBad : Nat → Nat
  | 0 => 5
  | n + 1 => pBad n + 1
end
run_meta declare [(`p, ``p₀, ``pBad), (`q, ``q₀, ``qBad)]

/-- FAILS  recClaim: the compiled code of `q` is that of `q._unsafe_rec` -/
#guard_msgs (substring := true) in #hydropus validate (p 3) with { front := .compiler }

-- a nested type: the function is 0 in Lean's logic, and its code counts
mutual
def Rose.zero : Rose → Nat
  | .node .. => 0
def zeroL : List Rose → Nat
  | _ => 0
end
mutual
unsafe def countBad : Rose → Nat
  | .node _ l => countLBad l + 1
unsafe def countLBad : List Rose → Nat
  | [] => 0
  | r :: l => countBad r + countLBad l
end
run_meta declare [(`Rose.count, ``Rose.zero, ``countBad), (`Rose.countL, ``zeroL, ``countLBad)]

/-- FAILS  recClaim: the compiled code of `Rose.count` is that of `Rose.count._unsafe_rec` -/
#guard_msgs (substring := true) in #hydropus validate (Rose.node 7 [.node 8 []]).count with { front := .compiler }

/-! With the option `checked` the command decides as `validate`, so it refuses the three programs. Without it they run, and the value is that of the other code. -/

/-- FAILS  recClaim: the compiled code of `g` is that of `g._unsafe_rec` -/
#guard_msgs (substring := true) in #hydropus run (g 5) with { front := .compiler, checked := true }
/-- FAILS  recClaim: the compiled code of `q` is that of `q._unsafe_rec` -/
#guard_msgs (substring := true) in #hydropus run (p 3) with { front := .compiler, checked := true }
/-- FAILS  recClaim: the compiled code of `Rose.count` is that of `Rose.count._unsafe_rec` -/
#guard_msgs (substring := true) in #hydropus run (Rose.node 7 [.node 8 []]).count with { front := .compiler, checked := true }

/-- info: 77 -/
#guard_msgs (info, drop warning) in #hydropus run (g 5) with { front := .compiler }

/-! The front `.kernel` does not read these companions: it makes the compiled body from the equation. So the theorem applies, with the number that the definitions have. -/

/-- holds  SrcEvalMA: the program has the value 0 -/
#guard_msgs (substring := true) in #hydropus validate (Rose.node 7 [.node 8 []]).count

/-- holds  LeanMN.Eval: the program has the value 6 -/
#guard_msgs (substring := true) in #hydropus validate (g 5)

/-- holds  LeanMN.Eval: the program has the value 3 -/
#guard_msgs (substring := true) in #hydropus validate (p 3)

/-! ## Well-founded recursion on a nested type

A run of the comparison has no case for the recursion, so `validate` computes the value: without it the premise on the run could have no instance. -/

def Rose.down (n : Nat) (r : Rose) : Nat := if n = 0 then r.sum else Rose.down (n - 1) r + 1
termination_by n

/-- unaryValue: the program has the value 5. -/
#guard_msgs (substring := true) in #hydropus validate (Rose.down 2 (.node 3 [])) with { front := .compiler }
