import LcnfProof.Semantics
import LeanToLambdaBox.FromLCNF.Pure
import EraseProof.Target

/-!
# The fragment covered by the correctness theorem of `#erase_lcnf`

What `#erase_lcnf` emits under the default `ErasureConfig` (`nat := .machine`,
`extern := .preferAxiom`, base phase), read from `LeanToLambdaBox/FromLCNF.lean`:

* A Nat literal `n` is the primitive integer `.prim ⟨.primInt, n⟩` (`primInt`) up to
  `machineMaxLiteral = 2 ^ 62 - 1`, and above it `Nat.add (Nat.shiftLeft hi 62) lo` (`natLitM`). `Nat.zero` is `primInt 0`; `Nat.succ x` is `Nat.add x 1`
  (`ctorTerm`).
* A `cases` on `Nat` is `case (Bool) (Nat.beq d 0) [succ, zero]`, where the successor branch binds
  its field to `Nat.sub d 1` (`casesTerm`, `withValue`).
* The Nat operations (`Nat.add`, `Nat.beq`, `Nat.decEq`, ...) have no LCNF code. `addComponent`
  sends such a constant to `get_constant_kername`, the fallback of `#erase`; under
  `extern := .preferAxiom` a constant tagged `@[extern]` becomes an **axiom** (`visitMutual`:
  "has a value but is tagged @[extern], emitting axiom"). So the λ□ program refers to them as
  `.const kn` with an environment entry `⟨none⟩`. λ□ evaluation (`EraseProof.LBEval`) has no rule
  for an axiom; the λ□ backends implement them as primitives. The correctness theorem is therefore
  stated for λ□ evaluation extended by a realizer of these axioms.
* A constructor application is `mkApps (.construct ind cidx []) args`, with all parameters and
  fields as arguments (`remove_irrel_constr_args := false`, so every field is kept).
* An erased value (`.erased`, a type argument) and a string literal are `□`.

This file gives the builtin table `natPrims` (the meaning of the Nat operations), `natPrimsS` with the successor used by the
theorem, the program `progOfComps` of a list of components, the fragment predicate `InFragment`,
and the readback `readback` of first-order values into λ□ terms.
-/

open Lean Lean.Compiler.LCNF Erasure Erasure.FromLCNF

namespace LcnfProof

/-! ## The builtins -/

def boolV (b : Bool) : Val := .ctor (if b then ``Bool.true else ``Bool.false) []

/-- A `Decidable` value. `Decidable` is a structure `Decidable.intro (decide : Bool) (h : _)` with
one parameter; `Decidable.isTrue` and `Decidable.isFalse` are abbreviations for it. -/
def decV (b : Bool) : Val := .ctor ``Decidable.intro [.erased, boolV b, .erased]

def nat2 (f : Nat → Nat → Val) : Nat × (List Val → Option Val) :=
  (2, fun | [.nat a, .nat b] => some (f a b) | _ => none)

def nat1 (f : Nat → Val) : Nat × (List Val → Option Val) :=
  (1, fun | [.nat a] => some (f a) | _ => none)

/-- The natively implemented Nat operations: arity and meaning. With `perturb`, `Nat.add` is wrong
by one (a negative control of the test harness). -/
def natPrims (perturb : Bool := false) : Name → Option (Nat × (List Val → Option Val))
  | ``Nat.add => some <| nat2 fun a b => .nat (a + b + if perturb then 1 else 0)
  | ``Nat.sub => some <| nat2 fun a b => .nat (a - b)
  | ``Nat.mul => some <| nat2 fun a b => .nat (a * b)
  | ``Nat.div => some <| nat2 fun a b => .nat (a / b)
  | ``Nat.mod => some <| nat2 fun a b => .nat (a % b)
  | ``Nat.pow => some <| nat2 fun a b => .nat (a ^ b)
  | ``Nat.gcd => some <| nat2 fun a b => .nat (Nat.gcd a b)
  | ``Nat.land => some <| nat2 fun a b => .nat (a &&& b)
  | ``Nat.lor => some <| nat2 fun a b => .nat (a ||| b)
  | ``Nat.xor => some <| nat2 fun a b => .nat (a ^^^ b)
  | ``Nat.shiftLeft => some <| nat2 fun a b => .nat (a <<< b)
  | ``Nat.shiftRight => some <| nat2 fun a b => .nat (a >>> b)
  | ``Nat.pred => some <| nat1 fun a => .nat (a - 1)
  | ``Nat.log2 => some <| nat1 fun a => .nat (Nat.log2 a)
  | ``Nat.beq => some <| nat2 fun a b => boolV (a == b)
  | ``Nat.ble => some <| nat2 fun a b => boolV (Nat.ble a b)
  | ``Nat.blt => some <| nat2 fun a b => boolV (Nat.blt a b)
  | ``Nat.decEq => some <| nat2 fun a b => decV (a == b)
  | ``Nat.decLt => some <| nat2 fun a b => decV (decide (a < b))
  | ``Nat.decLe => some <| nat2 fun a b => decV (decide (a ≤ b))
  | _ => none

/-- The bound of the 63-bit integers of λ□: `PrimModel .primInt = BitVec 63`. -/
def natBound : Nat := 2 ^ 63

/-- The successor of numbers. -/
def succInf : List Val → Option Val
  | [.nat a] => some (.nat (a + 1))
  | _ => none

/-- The builtins of the theorem: `natPrims`, and `Nat.succ` as a builtin. Under `nat := .machine` the translation emits
`Nat.succ x` as `Nat.add x 1`. There is no bound on the numbers: the λ□ value of a number that is no 63-bit integer is the second case of `natTerm`. -/
def natPrimsS (c : Name) : Option (Nat × (List Val → Option Val)) :=
  if c == ``Nat.succ then some (1, succInf) else natPrims false c

/-- The names of the builtins. -/
def builtinNames : List Name :=
  [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.pow, ``Nat.gcd, ``Nat.land,
   ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight, ``Nat.pred, ``Nat.log2, ``Nat.beq,
   ``Nat.ble, ``Nat.blt, ``Nat.decEq, ``Nat.decLt, ``Nat.decLe]

theorem natPrims_isSome_iff (c : Name) : (natPrims false c).isSome ↔ c ∈ builtinNames := by
  unfold natPrims builtinNames
  split <;> simp_all

/-! ## The program of a list of components -/

/-- The source program of the components `comps` (the input of `eraseLcnfPure`) over the
constants `find?` (`findConst pc.decls`): the LCNF declarations of the components, the
constructors of `find?` except `Nat.succ`, and the builtins `natPrimsS`. -/
def progOfComps (find? : Name → Option ConstantInfo) (comps : List Component) : Prog where
  decl? n := ((comps.flatten.find? (·.1 == n)).bind (·.2))
  ctor? n := if n == ``Nat.succ then none else
    match find? n with
    | some (.ctorInfo c) => some (c.numParams, c.numFields)
    | _ => none
  prim? := natPrimsS

/-! ## The fragment -/

/-- The let values of the fragment: Nat literals (the translation splits those above
`machineMaxLiteral`, `NatLitT`), string literals,
erased values, projections, constant and variable applications. -/
def letValueOk : LetValue .pure → Bool
  | .lit (.nat _) => true
  | .lit (.str _) => true
  | .lit _ => false
  | .erased | .proj .. | .const .. | .fvar .. => true

/-- The code of the fragment: the let values of `letValueOk`, and local functions with at least
one parameter (a local function without parameters would be translated to `λ _. b`, which is
only right for join points, entered by `jmp`). -/
def codeOk : Code .pure → Bool
  | .let d k => letValueOk d.value && codeOk k
  | .fun d k _ => !d.params.isEmpty && codeOk d.value && codeOk k
  | .jp d k => codeOk d.value && codeOk k
  | .cases c => c.alts.attach.all fun ⟨alt, _⟩ => codeOk (altParts alt).2
  | .jmp .. | .return _ | .unreach _ => true
termination_by c => sizeOf c
decreasing_by all_goals lcnf_decreasing

/-- The programs covered by the theorem: every constant of a component either has LCNF code in
the fragment and is not a builtin, or has no declaration and is a builtin. -/
def InFragment (comps : List Component) : Prop :=
  ∀ p ∈ comps.flatten,
    (p.1 ∉ builtinNames ∧ p.1 ≠ ``Nat.succ ∧
      ∃ d c, p.2 = some d ∧ d.value = .code c ∧ codeOk c = true) ∨
    (p.1 ∈ builtinNames ∧ p.2 = none)

/-! ## Readback of first-order values -/

/-- The λ□ inductive and constructor index of a constructor, with its numbers of parameters and
fields, as `register_inductive` assigns them: the block name is `mutualBlockKername` of the
inductive's mutual block, the index its position in the block. -/
def ctorTab (find? : Name → Option ConstantInfo) (c : Name) :
    Option (InductiveId × Nat × Nat × Nat) :=
  match find? c with
  | some (.ctorInfo ci) =>
    match find? ci.induct with
    | some (.inductInfo iv) =>
      some ({ mutualBlockName := mutualBlockKername iv.all, idx := iv.all.idxOf ci.induct },
        ci.cidx, ci.numParams, ci.numFields)
    | _ => none
  | _ => none

/-- The λ□ value of a Nat: the 63-bit integer, or, from `2 ^ 63` on, the fixpoint number `n` of an empty block. The second is a closed value to which
no rule applies (`cunfoldFix [] n = none`), so it stands for a number of any size, and no program of the front contains one. It occurs only in the
simulation: `encT` (`LcnfProof/Init/EncT.lean`) reads both as the number of the run-time system. -/
def natTerm (n : Nat) : LBTerm := if n < natBound then .prim ⟨.primInt, BitVec.ofNat 63 n⟩ else .fix [] n

theorem natTerm_lt {n : Nat} (h : n < natBound) : natTerm n = .prim ⟨.primInt, BitVec.ofNat 63 n⟩ := if_pos h

theorem natTerm_ge {n : Nat} (h : ¬ n < natBound) : natTerm n = .fix [] n := if_neg h

theorem natTerm_ne_box (n : Nat) : natTerm n ≠ .box := by
  unfold natTerm
  split <;> exact fun h => nomatch h

mutual
/-- The λ□ term of a first-order value in the representation of the translation: a Nat is its
`natTerm`, a constructor value is its constructor applied to all its arguments, an erased
value is `□`. Other values have no readback (`□`). -/
def readback (find? : Name → Option ConstantInfo) : Val → LBTerm
  | .erased => .box
  | .nat n => natTerm n
  | .str _ => .box
  | .ctor c args =>
    match ctorTab find? c with
    | some (ind, cidx, _, _) => EraseProof.mkApps (.construct ind cidx []) (readbackL find? args)
    | none => .box
  | .clo .. | .fn .. => .box
def readbackL (find? : Name → Option ConstantInfo) : List Val → List LBTerm
  | [] => []
  | v :: vs => readback find? v :: readbackL find? vs
end

end LcnfProof
