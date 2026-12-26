import Middle.Inline.Hyd.Opt
import Middle.M4.Passes
import E2E.NatWrap

/-!
# The checked optimiser

* `accept P g prop d`: the proposed form of `d`, if the checker accepts it, else `d` itself.
* `acceptDs`: one round, for proposals from anywhere.
* `optDs o ds`: the rounds of `Opt.lean`, each checked; the output has the names, the order and the arities of `ds`. If it fails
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

/-- The rounds: the proposals of round `i` come from `props i` of the program so far. -/
def rounds (pr : Prims) (g : Nat) {σ : Type} (prop : σ → Array (Decl .impure) → (Name → Option (Decl .impure)) × σ) :
    Nat → σ → Array (Decl .impure) → Array (Decl .impure)
  | 0, _, ds => ds
  | n + 1, s, ds => let r := prop s ds; rounds pr g prop n r.2 (acceptDs pr g r.1 ds)

/-- The proposals of the optimiser. -/
def proposals (o : Opt.Opts) (root : Name) (pr : Prims) (s : Opt.S) (ds : Array (Decl .impure)) :
    (Name → Option (Decl .impure)) × Opt.S :=
  let r := Opt.round o root (progP pr ds) ds s
  let m : Std.HashMap Name (Decl .impure) := r.1.foldl (fun m d => m.insert d.name d) {}
  (fun f => m[f]?, r.2)

/-- The functions with a self tail call return through a join point. -/
def tailProps (ds : Array (Decl .impure)) : Name → Option (Decl .impure) :=
  let m : Std.HashMap Name (Decl .impure) := ds.foldl (fun m d => match Opt.throughJp d with
    | some d' => m.insertIfNew d.name d'
    | none => m) {}
  fun f => m[f]?

/-- The rounds of the optimiser and the step for self tail calls, checked. -/
def optRounds (o : Opt.Opts) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let root := LcnfProof.PassB.mainName
  let ds' := rounds LcnfProof.PassB.N.natPrimsB fuelG (proposals o root LcnfProof.PassB.N.natPrimsB) o.rounds
    { grow := 100 + Opt.progSize (Opt.prune root ds) } ds
  acceptDs LcnfProof.PassB.N.natPrimsB fuelG (tailProps ds') ds'

/-- **The checked optimiser.** -/
def optDs (o : Opt.Opts) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let ds' := optRounds o ds
  if E2E.NatW.wcheck ds' then ds' else ds

end Middle.Inline.Hyd
