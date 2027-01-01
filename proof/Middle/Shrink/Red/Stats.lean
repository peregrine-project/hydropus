import Middle.Inline.Pass.Stats

/-!
# What each optional λ□ pass does to a program: counts and times

`boxStats K o n L` runs M1–M9 and the optional λ□ passes `o` once more on `L`, the λ□ program before M1–M9, and gives a line for each, in the form of the lines for the passes on λpure
(`Middle/Inline/Pass/Stats.lean`). So the counts are those of the λpure program that pass B makes from the λ□ program. The steps are those of `optBoxK`. Nothing is proved about the counts.
-/

open Lean EraseProof
open Middle.Inline.Passes (Counts countsOf)

namespace Middle.Red

/-- The counts of the λpure program of a λ□ program, or zeros if pass B refuses it. -/
def boxCounts (q : GlobalDeclarations × LBTerm) : Counts :=
  match Pipeline.Spec.passBCompile q with
  | .ok ds => countsOf (Middle.M4.m4Ds ds)
  | .error _ => {}

/-- **A line for each optional λ□ pass**, in the order of the run. -/
def boxStats (K : Middle.LBoxNat.Keep) (o : BoxOpts) (n : Nat) (L : GlobalDeclarations × LBTerm) : IO (Array String) := do
  let some q₀ := Middle.LBoxNat.m4ProgK K n L | return #[]
  let step (on : Bool) (name : String) (f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm) (q : GlobalDeclarations × LBTerm) :
      StateT (Array String) IO (GlobalDeclarations × LBTerm) := do
    if !on then return q
    let t ← IO.monoMsNow
    let r ← IO.lazyPure fun _ => f q
    let ms := (← IO.monoMsNow) - t
    modify (·.push (Counts.line name (boxCounts q) (boxCounts r) ms))
    return r
  let run : StateT (Array String) IO Unit := do
    let q ← step o.inst "instances" (fun q => instStep K n q) q₀
    let q ← step o.oneField "oneField" (oneStep K n q₀) q
    let _ ← step o.fixConst "closedFix" (fcStep q₀) q
  return (← run.run #[]).2

end Middle.Red
