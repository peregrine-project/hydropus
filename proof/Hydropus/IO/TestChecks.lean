import Hydropus.IO.Test
import Middle.Inline.Checks.Fast

/-!
# Tests of the output checks on real programs

For the programs of `Test.lean`, through the kernel front: the texts of `textTC` and `textWholeTC`, which compute no check on a built module, are those of
`Route.textBig` and `Route.textWhole`, and VeIR's parser reads the modules from them.

**Controls** on the same modules: the gate is false if the module defines a linked function, or if a function of the program has an own name.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler
open Middle.Inline.Hyd (Route)
open Middle.Inline.Checks

namespace Hydropus.IO.Test

def checkTexts (n : Name) : CoreM Unit := do
  let s ← (sourceOf {} (mkConst n)).run'
  let .ok ds := kernelPure ({} : Config).route.box s.src | throwError "{n}: refused"
  let r : Route := {}
  let p := Middle.Inline.Hyd.Fast.coresOf r ds
  let part ← match textTC r p with
    | .ok (t, b) => do
      unless b do throwError "{n}: VeIR's parser does not read the part"
      pure t
    | .error e => throwError "{n}: {e}"
  let whole ← match textWholeTC r p with
    | .ok (t, b) => do
      unless b do throwError "{n}: VeIR's parser does not read the module"
      pure t
    | .error e => throwError "{n}: {e}"
  match Middle.Inline.Hyd.Fast.textBigC r p, Middle.Inline.Hyd.Fast.textWholeC r p with
  | .ok t, .ok t' => unless t = part && t' = whole do throwError "{n}: another text"
  | _, _ => throwError "{n}: the old checks refuse the program"
  -- the controls
  let c := p.one.get
  let .ok C := c.out.get | throwError "{n}: the emitter"
  let extra (f : String) : PureVeir.Compiler.Compiled := { C with module := ⟨C.module.funcs ++ [⟨f, [], .i 64, [⟨"entry", [], #[], .unreachable⟩]⟩]⟩ }
  unless gateTX r c.X C do throwError "{n}: the gate"
  if gateTX r c.X (extra "pg_num_alloc") then throwError "{n}: a linked function is defined"
  if (PureVeir.Proof.NumAlloc.ownFns.take 3).any fun f => gateTX r c.X (extra f.name) then throwError "{n}: an own name is defined"
  IO.println s!"{n}: the texts of the part ({part.length} characters) and of the module ({whole.length}) are the same"

#eval checkTexts ``fTwo
#eval checkTexts ``fIter
#eval checkTexts ``fPair
#eval checkTexts ``progKit
#eval checkTexts ``sumKit

end Hydropus.IO.Test
