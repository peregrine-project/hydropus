import Middle.Inline.Hyd.Defs
import Middle.Inline.Hyd.Push
import Middle.Inline.Spec.Table
import Middle.Inline.Arity.Table

/-!
# Specialisation on function arguments: when the rounds begin and end

The rounds themselves are a list of passes (`Passes.copiesRounds`, `Pass/List.lean`). Here is what decides about them.

**The end**: at most `n` rounds, none after the round in which the last partial application goes (`hasPap`), and none after a round that makes no copy and leaves the
size of the program and the numbers of partial applications and closure calls in it as they were (`shape`).
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Spec

open LcnfProof.Impure
open Middle.Inline.Hyd (Opt.prune Opt.progSize Opt.altCode)

/-- The code builds a partial application. -/
partial def hasPap : Cd → Bool
  | .let d k => (match d.value with
      | .pap .. => true
      | _ => false) || hasPap k
  | .jp d k => hasPap d.value || hasPap k
  | .cases cs => cs.alts.any fun a => hasPap (Opt.altCode a)
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => hasPap k
  | _ => false

/-- The numbers of partial applications and of closure calls in the code, added to `n`. -/
partial def closures (n : Nat × Nat) : Cd → Nat × Nat
  | .let d k => closures (match d.value with
      | .pap .. => (n.1 + 1, n.2)
      | .fvar _ as => if as.isEmpty then n else (n.1, n.2 + 1)
      | _ => n) k
  | .jp d k => closures (closures n d.value) k
  | .cases cs => cs.alts.foldl (fun n a => closures n (Opt.altCode a)) n
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => closures n k
  | _ => n

/-- The size of the program, and the numbers of its partial applications and closure calls. -/
def shape (root : Name) (ds : Array (Decl .impure)) : Nat × Nat × Nat :=
  let ds := Opt.prune root ds
  (Opt.progSize ds, ds.foldl (fun n d => match d.value with
    | .code b => closures n b
    | _ => n) (0, 0))

end Middle.Inline.Spec
