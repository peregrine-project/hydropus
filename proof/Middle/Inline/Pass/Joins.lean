import Middle.Inline.Pass.Accept

/-!
# The pass `joins`

A join point with several jumps is copied to them in two cases (`Hyd.Opt.copies`):
* its body has `Opts.jpSmall` operations at most, with the code that its own jumps bring;
* each jump gives it a constructor or a literal for the `cases` with which it begins, and the alternatives that the jumps take are together not larger than the body (`Hyd.Opt.splits`).

**This pass can make a program longer**, by the first case: by `jpSmall` operations for each jump. A join point with one jump is the work of `shrink`, but for a jump
with two erased arguments or more, each of which can need a `let` (`Hyd.Opt.erasedArgs`). The checker justifies the pass.

`Opts.joinCall`: a join point is not copied if this makes a second copy of a call that comes back to the code after it and belongs to a recursion (`Hyd.Opt.deepCall`).
-/

namespace Middle.Inline.Passes

/-- **The pass `joins`.** -/
def joins (o : Hyd.Opt.Opts) : Pass :=
  .walk "joins" "A join point that is small, or that only selects an alternative that each jump knows, is copied to its jumps." (Hyd.joinsOpts o)

end Middle.Inline.Passes
