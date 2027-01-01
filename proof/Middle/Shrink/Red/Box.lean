import Middle.ComposeK.Guard
import Middle.Inline.Hyd.Defs
import Middle.Inline.KcDefs
import Middle.InstSpec.Prune
import Middle.LBoxNat.Composite
import Middle.M4.Composite
import Middle.Shrink.Div.FixConstFun
import Middle.Shrink.One.Defs
import Middle.Shrink.Red.Paths
import Middle.Shrink.Red.Shadow
import LcnfProof.PassBN.WPipe

/-!
# The optional λ□ passes, with their options and their guard

`optBox o n` runs after M1–M9 (`m4Prog n`) in both fronts, and `optBoxK K o n` after `m4ProgK K n` for λ□ files (`K` is `LBoxEntry.keepPar`):

* `instStep`: four passes of the local reducer (`Middle/Shrink/Red/Fun.lean`), then M1–M9 again;
* `oneStep`: a type with one kept field is represented by this field (`Middle/Shrink/One/Defs.lean`), then the reducer and M1–M9;
* `fcStep`: closed fixpoints become constants (`Middle/Shrink/Div/FixConstFun.lean`). It comes last, because the
  shrinking of M1–M9 would inline the new constants.

**The guard** `boxOK` accepts the result of a pass only if it has at most twice the size of the program without the passes and every
stage up to λpure accepts it: the checks before pass B, pass B itself, and the check after it (`chainChecksB`). Otherwise the pass is left out.
So a program that is compiled to λpure without the passes is also compiled with them (`Middle.ComposeK.tailK4_accepts`). The code generator
after λpure is not in the guard; its time is bounded only by a measure, the number of paths of a function (`pathsOK`).

`boxPasses`: the names of the passes for the option `without` of the command, with a sentence for each.
-/

open Lean EraseProof

namespace Middle.Red

open Middle.Div (fcProg)
open Middle.LBoxNat (frontCheckS inv0 Keep natKeep m4ProgK)
open Middle.InstSpec (pruneProgram)
open Middle.One (keepData ofProg pruneC table)
open LcnfProof.PassB.N (natChecks)
open LcnfProof.PassB.N.WfB (wfE3B)

/-- The optional λ□ passes. -/
structure BoxOpts where
  /-- The operation of a known instance of a type class is called directly: `(Mod.mk f).1 a b` becomes `f a b`. -/
  inst : Bool := true
  /-- A closed fixpoint is a constant and no closure. -/
  fixConst : Bool := true
  /-- A type with one constructor and one field that is kept at run time is represented by this field. -/
  oneField : Bool := true
  deriving Repr, BEq, DecidableEq, Inhabited

/-- No optional λ□ pass. -/
def BoxOpts.off : BoxOpts := ⟨false, false, false⟩

/-- **The optional λ□ passes by name**, in the order of the run: whether the options ask for the pass, and what it does, in one sentence. -/
def boxPasses : List (String × (BoxOpts → Bool) × String) :=
  .cons ("instances", (·.inst), "An operation of a type class whose instance is known is called directly.") <|
  .cons ("oneField", (·.oneField), "A value of a type with one constructor and exactly one field that is kept at run time is that field, and no object is made for it.") <|
  .cons ("closedFix", (·.fixConst), "A recursive function that uses no variable from outside is a constant, and no closure is made for it.") .nil

/-- The options without the passes of the names `out`. -/
def BoxOpts.without (o : BoxOpts) (out : List String) : BoxOpts where
  inst := o.inst && !out.contains "instances"
  oneField := o.oneField && !out.contains "oneField"
  fixConst := o.fixConst && !out.contains "closedFix"

/-- The size of the declarations that the program reaches. Pass B compiles only these. -/
def boxSize (p : GlobalDeclarations × LBTerm) : Nat := progSize (pruneProgram p)

/-- Pass B compiles the program, and its result passes the check before the λpure passes. -/
def backOK (q : GlobalDeclarations × LBTerm) : Bool :=
  match Pipeline.Spec.passBCompile q with
  | .ok ds => Middle.ComposeK.chainChecksB ds
  | .error _ => false

/-- The largest number of paths of a function (`Middle/Shrink/Red/Paths.lean`) after pass B, the λpure passes and the inliner with its default
options; 0 if pass B refuses the program. These stages can multiply the number: a closure call that becomes direct is inlined. -/
def backPaths (q : GlobalDeclarations × LBTerm) : Nat :=
  match Pipeline.Spec.passBCompile q with
  | .ok ds => maxPaths (Middle.Inline.Hyd.optRounds {} (Middle.Inline.shrinkDs (Middle.M4.m4Ds ds)))
  | .error _ => 0

/-- No function of `q` has many paths, unless a function of `q₀` has about as many. The bound 500 is chosen by the times of the code generator:
no program of the benchmarks loses a pass by it, and the programs that were found to have a slow code generator do (22 to 1042, 82 to
4354 paths). -/
def pathsOK (q₀ q : GlobalDeclarations × LBTerm) : Bool :=
  let n := backPaths q
  decide (n ≤ 500) || decide (n ≤ 2 * backPaths q₀)

/-- **The guard**: `q` has the static checks of the later stages, is at most twice as large as `q₀`, the stages up to λpure accept it, and its
functions have not many more paths. -/
def boxOK (q₀ q : GlobalDeclarations × LBTerm) : Bool :=
  decide (boxSize q ≤ 2 * boxSize q₀) && frontCheckS q && natChecks q.1 q.2 && wfE3B q && backOK q && pathsOK q₀ q

/-- Four passes of the reducer. None of them grows the program (`redRun_size` in `Middle/Shrink/Red/Opt.lean`). -/
def redRun (q₀ : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  if inv0 q₀ then redIter 4 q₀ else q₀

/-- The program `r` where the guard accepts it, otherwise `q`. -/
def orElseOf (q₀ q r : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm := if boxOK q₀ r then r else q

/-- The reduced program `r` where the guard accepts it, otherwise `q₀`. -/
def orElse (q₀ r : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm := orElseOf q₀ q₀ r

/-- **The first pass**: the reducer and M1–M9 again, with the keep set `K` for the parameters of constructors. Where the guard refuses this,
the reducer alone. -/
def instStep (K : Keep) (n : Nat) (q₀ : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  let r := redRun q₀
  if frontCheckS r then
    match m4ProgK K n r with
    | some q => if boxOK q₀ q then q else orElse q₀ r
    | none => orElse q₀ r
  else q₀

/-- The program `r`, if it is not larger than `q` and the guard accepts it; otherwise `q`. -/
def orSmaller (q₀ q r : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  if boxSize r ≤ boxSize q then orElseOf q₀ q r else q

/-- **The second pass**, for types with one kept field that are no types of data (`keepData`), on the reached declarations; then the reducer and M1–M9, since it leaves a `let` for each `match`.
Where the guard refuses that, the pass and the reducer alone; otherwise `q`. Without a type in the table nothing runs. -/
def oneStep (K : Keep) (n : Nat) (q₀ q : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  let p := pruneC q
  if (table (keepData K) p).isEmpty then q else
    let r := redRun (ofProg (keepData K) p)
    if frontCheckS r then
      match m4ProgK K n r with
      | some q' => if boxSize q' ≤ boxSize q && boxOK q₀ q' then q' else orSmaller q₀ q r
      | none => orSmaller q₀ q r
    else q

/-- **The third pass**: `fcProg` where the guard accepts it (`q₀`: the program without the optional passes). `fcProg` refuses a program with
two declarations of one name, which a second run of M1–M9 can make, so the shadowed ones are removed first. -/
def fcStep (q₀ q : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm := orElseOf q₀ q (fcProg (unshadowProg q))

/-- **The optional passes**, after M1–M9 with the keep set `K`. The route from λ□ files keeps the blocks without parameters (`LBoxEntry.keepPar`),
since the value of a file is a constructor tree of such a type. -/
def optBoxK (K : Keep) (o : BoxOpts) (n : Nat) (q₀ : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  let q := if o.inst then instStep K n q₀ else q₀
  let q := if o.oneField then oneStep K n q₀ q else q
  if o.fixConst then fcStep q₀ q else q

/-- `optBoxK` with the keep set of M1–M9 in the two fronts (`m4Prog n = m4ProgK natKeep n`). -/
abbrev optBox (o : BoxOpts) (n : Nat) : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm := optBoxK natKeep o n

/-- **M1–M9 and the optional passes.** -/
def boxRun (o : BoxOpts) (n : Nat) (p : GlobalDeclarations × LBTerm) : Option (GlobalDeclarations × LBTerm) :=
  (Middle.M4.m4Prog n p).map (optBox o n)

end Middle.Red
