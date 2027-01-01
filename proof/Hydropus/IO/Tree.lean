import Hydropus.IO.RunEq

/-!
# What a program with input and output imports

* `Hydropus/IO/Prog.lean`: programs as trees, the monad `Prog`, and `kit`, which is compiled.
* `Hydropus/IO/RunEq.lean`: what a driver finds at a kit, as one equation. The theorem `Hydropus.Entry.Proved.tree_correct` (option `checked`) speaks about the
  declarations of this file, so they are in the environment of each such program.

These files import nothing else, so a program that uses them can be compiled by both fronts.
-/
