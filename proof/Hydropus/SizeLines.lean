import Hydropus.Compile
import Middle.Inline.Accept.BoundLines

/-!
# The bounds on sizes, for `validate`

`sizeLines box s ds`: each bound on a size that a program meets between the source and the code generator, with the number of the program `s`.
The numbers are those of the λ□ program that pass B gets, and of the λpure program `ds` that the code generator gets.
`boxBounds_ok` and `pureBounds_ok` (`Middle/Inline/Accept/BoundLines.lean`): the lines are the checks. The two lines of `classBounds` are tested against the class
(`tests/usage/Limits.lean`).
-/

open Lean Lean.Compiler.LCNF

namespace Hydropus

/-- The λ□ program that pass B gets, if the source reaches it. -/
def boxedOf (box : Middle.Red.BoxOpts) (s : Middle.FrontProg.Closed.FrontSrc) : Option (GlobalDeclarations × LBTerm) :=
  match EraseProof.Machine.NV.frontMDOf s.view s.cfg s.e with
  | .ok L => Middle.Red.boxRun box rounds (Middle.Unrec.unrecProg rounds ((Middle.Word.stageFor s).f (Middle.EtaOps.etaOps L)))
  | .error _ => none

/-- The lines for a list of bounds. -/
def boundLines (bs : List Middle.Inline.Accept.Bound) : List String :=
  if bs.isEmpty then .nil else .cons "The bounds on sizes, with the numbers of the program:" (bs.map fun b => s!"  {b.line}")

/-- The lines about sizes for the kernel front. -/
def sizeLines (box : Middle.Red.BoxOpts) (s : Middle.FrontProg.Closed.FrontSrc) (ds : Option (Array (Decl .impure))) : List String :=
  boundLines (((boxedOf box s).map fun q => Middle.Inline.Accept.boxBounds q.1 q.2).getD .nil ++ pureBoundsOf ds)
where
  pureBoundsOf (ds : Option (Array (Decl .impure))) :=
    (ds.map fun ds => Middle.Inline.Accept.pureBounds ds ++ Middle.Inline.Accept.classBounds ds).getD .nil

/-- The line for a `match` with the tag that the counted code uses itself. No program of the kernel front has one, since a type has at most 250 constructors. -/
def tagLine (ds : Array (Decl .impure)) : List String :=
  if Middle.Inline.Accept.tagTaken ds then
    .cons "  a `match` has the tag 250, or one of 2^63 or more: the module for numbers of any size does not take it, and no module takes one of 2^64 or more, unless the optimiser \
      removes the `match`" .nil
  else .nil

/-- The lines about sizes for the front `.compiler`, for λ□ files and for λpure files. These routes do not make the checks `sizeEB` and `fmtB` before pass B (they check
the output of pass B with `wcheck`), so only the bounds on the λpure program are bounds of these routes. -/
def sizeLinesC (ds : Option (Array (Decl .impure))) : List String := boundLines (sizeLines.pureBoundsOf ds) ++ (ds.map tagLine).getD .nil

end Hydropus
