import Middle.Shrink.One.Defs
import Middle.Shrink.Red.Box

/-!
# The pass for types with one kept field, with its guard

Superseded by `Middle/Shrink/Red/Box.lean`, where the pass is the entry `oneField` of the optional λ□ passes. Nothing imports this file but `One/Opt.lean`; both are to be
deleted.

* `oneStep K n q₀ q`: `ofProg K` on the reached declarations of `q`, then the reducer and M1–M9 again, since the pass leaves a `let` for each `match`.
  Without a type in the table nothing runs. The result is taken only if it is not larger than `q` and the guard `boxOK q₀` of the other optional λ□ passes
  accepts it (`q₀` is the program without optional passes).
* `optBox1K K one o n`: the optional λ□ passes with this one between `instStep` and `fcStep`; at `one := false` it is `optBoxK K o n`.
-/

open Lean EraseProof

namespace Middle.One

open Middle.LBoxNat (Keep frontCheckS natKeep m4ProgK)
open Middle.Red

/-- The program `r`, if it is not larger than `q` and the guard accepts it; otherwise `q`. -/
def orSmaller (q₀ q r : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  if boxSize r ≤ boxSize q then orElseOf q₀ q r else q

/-- **The pass with the reducer and M1–M9 after it.** Where the guard refuses that, the pass and the reducer alone; otherwise `q`. -/
def oneStep (K : Keep) (n : Nat) (q₀ q : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  let p := pruneC q
  if (table K p).isEmpty then q else
    let r := redRun (ofProg K p)
    if frontCheckS r then
      match m4ProgK K n r with
      | some q' => if boxSize q' ≤ boxSize q && boxOK q₀ q' then q' else orSmaller q₀ q r
      | none => orSmaller q₀ q r
    else q

/-- **The optional λ□ passes with the pass for one field.** -/
def optBox1K (K : Keep) (one : Bool) (o : BoxOpts) (n : Nat) (q₀ : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  let q := if o.inst then instStep K n q₀ else q₀
  let q := if one then oneStep K n q₀ q else q
  if o.fixConst then fcStep q₀ q else q

/-- Without the pass the function is `optBoxK`. -/
theorem optBox1K_off (K : Keep) (o : BoxOpts) (n : Nat) (q₀ : GlobalDeclarations × LBTerm) :
    optBox1K K false o n q₀ = optBoxK K { o with oneField := false } n q₀ := rfl

/-- `optBox1K` with the keep set of the two fronts. -/
abbrev optBox1 (one : Bool) (o : BoxOpts) (n : Nat) : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm :=
  optBox1K natKeep one o n

end Middle.One
