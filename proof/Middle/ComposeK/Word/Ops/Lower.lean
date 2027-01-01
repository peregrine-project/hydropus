import Middle.ComposeK.Word.Ops.Table

/-!
# The operations on words by their expressions over `Nat`

The output of Lean's compiler has a word as its number and calls `UInt64.add` as an external function. `lowerWords` gives each function of the
table that such a program declares without a body the body that computes the expression of its entry: the same equation as for `wordProg`,
read in the other direction. So a new entry of the table serves the front of the compiler too.

`Middle.Word.lowBody_eval` (`LowerOK.lean`): the body on numbers in the range of the types evaluates to the result of the realised operation.
There is no theorem about a whole program with these bodies.

Counterpart: none.
-/

open Lean EraseProof Pipeline.Spec
open LcnfProof.PassB.N (natOpOf)
open AsmNat (enc)

namespace Middle.Word

/-- The expression as a term under `n` `λ`s, one for each argument. -/
def SExp.code (n : Nat) : SExp → LBTerm
  | .arg i => .bvar (n - 1 - i)
  | .lit k => enc k
  | .op1 o a => .app (.const o) (a.code n)
  | .op2 o a b => .app (.app (.const o) (a.code n)) (b.code n)

/-- The expression with a numeral above the machine literals as `hi <<< 62 + lo`, as the front writes it: the code generator counts no
references to a larger literal. For numerals below `2 ^ 124` no large one remains. -/
def SExp.split : SExp → SExp
  | .arg i => .arg i
  | .lit k => if k ≤ Erasure.machineMaxLiteral then .lit k else
      nat2 ``Nat.add (nat2 ``Nat.shiftLeft (.lit (k >>> 62)) (.lit 62)) (.lit (k % 2 ^ 62))
  | .op1 o a => .op1 o a.split
  | .op2 o a b => .op2 o a.split b.split

/-- The operations in an expression. -/
def SExp.ops : SExp → List Kername
  | .arg _ => .nil
  | .lit _ => .nil
  | .op1 o a => o :: a.ops
  | .op2 o a b => o :: (a.ops ++ b.ops)

/-- The kind of the result of the last operation. -/
def SExp.kind : SExp → Option AsmNat.ResKind
  | .arg _ => some .nat
  | .lit _ => some .nat
  | .op1 o _ => (natOpOf o).map (·.k)
  | .op2 o _ _ => (natOpOf o).map (·.k)

/-- The code of an entry, without the `λ`s. A `Bool` becomes a `Decidable` where the function returns one. -/
def lowCode (E : WEntry) : Option LBTerm :=
  let c := E.e.split.code E.args.length
  match E.res, E.e.split.kind with
  | .word _, some .nat => some c
  | .nat, some .nat => some c
  | .dec, some .dec => some c
  | .dec, some .bool => some (mkApps (.construct AsmNat.decInd 0 .nil) (.box :: c :: .box :: .nil))
  | _, _ => none

/-- **The body of a function of the table by its expression.** -/
def lowBody (E : WEntry) : Option LBTerm := (lowCode E).map fun r => Nat.rec r (fun _ b => .lambda .anon b) E.args.length

/-- The program has the function as an axiom. -/
def isAx (L : GlobalDeclarations) (k : Kername) : Bool :=
  match lookupConst L k with
  | some ⟨none⟩ => true
  | _ => false

/-- **The program with the bodies of the expressions** for the functions of `Ts` that it has as axioms. -/
def lowerWords (Ts : List WEntry) (L : GlobalDeclarations) : GlobalDeclarations :=
  let Es := Ts.filterMap fun E => if isAx L (toKername E.fn) then (lowBody E).map fun b => (toKername E.fn, b, E.e.split.ops) else none
  let new := (Es.flatMap (·.2.2)).eraseDups.filter fun k => !L.any (·.1 == k)
  new.map (fun k => (k, .constantDecl ⟨none⟩)) ++ L.map fun (k, d) =>
    match Es.find? (·.1 == k) with
    | some e => (k, .constantDecl ⟨some e.2.1⟩)
    | none => (k, d)

end Middle.Word
