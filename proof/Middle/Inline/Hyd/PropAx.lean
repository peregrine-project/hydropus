import Middle.FrontProg.EqDef

/-!
# Declarations that the typed environment does not have

**Inductive propositions with a large recursor.** Lean 4.37 gives an inductive proposition whose constructor has only proofs and fields that the
result fixes a recursor into every sort, also if a field is recursive. In Lean's library this is `Acc`. The typed environment has no block for such a
type (`EraseProof.no_indBlock_of_ih`), so it refuses each program that mentions one, and with it each function by well-founded recursion, whose
value mentions `WellFounded` and so `Acc`. The driver can declare the type, its constructors and its recursor as axioms with Lean's types
(`Prep.hideDecls`, `Source.assumed`). The rule reads the declaration and not its name (`largeRecProp`).

The theorem speaks about the program with these axioms, and `UserSource.axioms` lists them. All declarations are typed over it, so nothing in the
program needs the reduction rule of the recursor. A function by well-founded recursion on a measure in `Nat` computes with its compiled body.

**Functions that do not reduce** (`noReduction`). For a recursion on another relation, or with `partial_fixpoint`, Lean's kernel does not reduce a call to
the body: the value rests on `Classical.choice`. So a call has no value in the semantics of the theorem. `Unfold.lean` replaces such functions, and
`hasValue?` (`HasValue.lean`) finds the calls that remain.

Nothing in this file is a theorem about a program.
-/

open Lean Erasure

namespace RCBDriver

/-- The type is `… → Prop`. -/
def endsInProp : Lean.Expr → Bool
  | .forallE _ _ b _ => endsInProp b
  | .mdata _ e => endsInProp e
  | .sort l => l.isZero
  | _ => false

/-- The inductive type of a constant of its block. -/
def inductOf (find? : Name → Option ConstantInfo) (ci : ConstantInfo) : Option InductiveVal :=
  let get (n : Name) : Option InductiveVal := match find? n with
    | some (.inductInfo iv) => some iv
    | _ => none
  match ci with
  | .inductInfo iv => some iv
  | .ctorInfo c => get c.induct
  | .recInfo r => r.all.head? >>= get
  | _ => none

/-- An inductive proposition with a recursive field whose recursor has a motive in every sort. -/
def largeRecProp (find? : Name → Option ConstantInfo) (iv : InductiveVal) : Bool :=
  iv.isRec && !iv.isUnsafe && endsInProp iv.type && match find? (mkRecName iv.name) with
    | some (.recInfo r) => r.levelParams.length > iv.levelParams.length
    | _ => false

/-- The definition computes with a fixpoint that does not reduce: its value, or that of a definition made for it (`f._unary`), mentions
`WellFounded.fix` or `Lean.Order.fix`, which Lean 4.37 defines with `Classical.choice`. A recursion on a measure in `Nat` has
`WellFounded.Nat.fix`, which reduces. -/
partial def noReduction (find? : Name → Option ConstantInfo) (f : Name) (n : Name := f) : Bool :=
  match find? n with
  | some (.defnInfo d) => d.value.getUsedConstants.any fun c =>
      c == ``WellFounded.fix || c == ``Lean.Order.fix || (c != n && c != f && f.isPrefixOf c && noReduction find? f c)
  | _ => false

end RCBDriver
