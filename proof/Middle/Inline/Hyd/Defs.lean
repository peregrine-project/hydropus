import Middle.Inline.Hyd.Opt
import Middle.M4.Passes
import E2E.NatWrap

/-!
# The checked optimiser

* `accept P g prop d`: the proposed form of `d`, if the checker accepts it, else `d` itself.
* `acceptDs`: one round, for proposals from anywhere.
* `optStep o`: the walk of `Opt.lean` with the rules `o`, checked. The rules of the passes: `inlineOpts`, `joinsOpts`, `shrinkOpts`, `cseOpts`.
* `simplify1`, `simplifyN`, `shareN`, `optSteps`: the passes one after the other, for every function in the place of `optStep`. The list of the compiler (`Pass/List.lean`) has them as passes.
* `optDs o ds`: the checked optimiser; the output has the names, the order and the arities of `ds`. If it fails
  `wcheck` (the condition of the next stage), the result is `ds`.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd

open LcnfProof.Impure
open Middle.M4 (Prims progP)

/-- The part of the checker's fuel that does not depend on the declaration (`fuelOf`). -/
def fuelG : Nat := 1000

/-- **The fuel of the checker for `d`**: a bound on the length of a path through the source, with the bodies of the calls that the proposal
inlined. For one declaration the optimiser inlines code of the size `400 + 4 * size` at most (`Opt.simpDecl`), so a path has at most
`400 + 5 * size` instructions; the factor two is for the join points and returns, which `size` does not count. The fuel does not change what is
proved, only which proposals are accepted.

A larger fuel has no use and does harm: in a loop without a branch, as `f n := f (n + 1)`, the checker can unfold the call without coming nearer to
the end of the target. Then only the fuel ends it, and with a fuel of a million the stack is full before. -/
def fuelOf (g : Nat) (d : Decl .impure) : Nat :=
  g + 10 * (match d.value with
    | .code b => Opt.size b
    | .extern _ => 0)

/-- `d` with the parameters and the body of `d'`. -/
def withBody (d d' : Decl .impure) : Decl .impure := { d with params := d'.params, value := d'.value }

/-- **The proposal for `d`, if the checker accepts it.** -/
def accept (P : IProg) (g : Nat) (prop : Option (Decl .impure)) (d : Decl .impure) : Decl .impure :=
  match prop with
  | some d' => if chkDecl P g d (withBody d d') then withBody d d' else d
  | none => d

/-- **One checked round**, for any proposals, with the fuel `fuelOf g` for each declaration. -/
def acceptDs (pr : Prims) (g : Nat) (prop : Name → Option (Decl .impure)) (ds : Array (Decl .impure)) :
    Array (Decl .impure) :=
  ds.map fun d => accept (progP pr ds) (fuelOf g d) (prop d.name) d

/-! ## The walk with the rules of a pass -/

/-- The proposals of the walk with the rules `o`, by the names of the functions. -/
def optTab (o : Opt.Opts) (root : Name) (pr : Prims) (ds : Array (Decl .impure)) : Std.HashMap Name (Decl .impure) :=
  (Opt.round o root (progP pr ds) ds).foldl (fun m d => m.insert d.name d) {}

/-- **The walk with the rules `o`, checked.** -/
def optStep (pr : Prims) (root : Name) (o : Opt.Opts) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let T := optTab o root pr ds
  acceptDs pr fuelG (fun f => T[f]?) ds

/-- The rules of `inline`: small functions, functions with one occurrence, and with `clos` those that only build closures. Both kinds are in one pass, with one table of occurrences: when a pass
of its own takes the functions with one occurrence, before or after the small ones, more programs become larger. It shares nothing. **Sharing must not
change what is inlined**: it makes functions smaller, and then a function called at many places can come under the limit `Opts.small`, although a copy of it does the same work as before. -/
def inlineOpts (o : Opt.Opts) : Opt.Opts := { o with jp1 := false, jps := false, fold := false, cse := false }

/-- The rules of `joins`: join points with several jumps. -/
def joinsOpts (o : Opt.Opts) : Opt.Opts := { o with inl := false, clos := false, once := false, jp1 := false, fold := false, cse := false }

/-- The rules of `shrink`: join points with one jump, operations on literals. No code is copied, and no function goes into another one. -/
def shrinkOpts (o : Opt.Opts) : Opt.Opts := { o with inl := false, clos := false, once := false, jps := false, cse := false }

/-- The rules of `cse`: sharing, unused calls of functions that only build objects, join points with one jump, operations on literals. It inlines no call. -/
def cseOpts (o : Opt.Opts) : Opt.Opts := { o with inl := false, clos := false, once := false, jps := false, unused := true }

/-! ## The passes, one after the other -/

section
variable (step : Opt.Opts → Array (Decl .impure) → Array (Decl .impure)) (o : Opt.Opts)

/-- `inline`, `joins`, `shrink`. -/
def simplify1 (ds : Array (Decl .impure)) : Array (Decl .impure) := step (shrinkOpts o) (step (joinsOpts o) (step (inlineOpts o) ds))

/-- `n` rounds of `simplify1` at most; the last one is the first that changes nothing. -/
def simplifyN (root : Name) : Nat → Array (Decl .impure) → Array (Decl .impure)
  | 0, ds => ds
  | n + 1, ds =>
    let ds' := simplify1 step o ds
    if Opt.settled root ds ds' then ds' else simplifyN root n ds'

/-- `cse`, and once more after the join points that it has made small enough are copied. -/
def shareN (ds : Array (Decl .impure)) : Array (Decl .impure) := if o.cse then step (cseOpts o) (step (joinsOpts o) (step (cseOpts o) ds)) else ds

/-- The passes of the optimiser before `selftail`. -/
def optSteps (root : Name) (ds : Array (Decl .impure)) : Array (Decl .impure) := shareN step o (simplifyN step o root o.rounds ds)

end

/-- The functions with a self tail call return through a join point. -/
def tailProps (ds : Array (Decl .impure)) : Name → Option (Decl .impure) :=
  let m : Std.HashMap Name (Decl .impure) := ds.foldl (fun m d => match Opt.throughJp d with
    | some d' => m.insertIfNew d.name d'
    | none => m) {}
  fun f => m[f]?

/-- The step for self tail calls, checked (the pass `selftail`). -/
def tailStep (ds : Array (Decl .impure)) : Array (Decl .impure) := acceptDs LcnfProof.PassB.N.natPrimsB fuelG (tailProps ds) ds

/-- The passes of the optimiser on the program itself, and the step for self tail calls, checked. -/
def optRounds (o : Opt.Opts) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  tailStep (optSteps (optStep LcnfProof.PassB.N.natPrimsB LcnfProof.PassB.mainName) o LcnfProof.PassB.mainName ds)

/-- **The checked optimiser.** -/
def optDs (o : Opt.Opts) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let ds' := optRounds o ds
  if E2E.NatW.wcheck ds' then ds' else ds

end Middle.Inline.Hyd
