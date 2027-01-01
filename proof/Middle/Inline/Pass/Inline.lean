import Middle.Inline.Pass.Accept

/-!
# The pass `inline`

A call of a small function becomes a copy of its body, wherever the function is called (`Hyd.Opt.inlineCost`): up to `Opts.small` operations, with the small functions that will be inlined in
it. A function of any size with one occurrence moves to its call; no code is copied then, since nothing else needs the function. A loop breaker (`Hyd.Opt.breakers`) is never inlined. The
checker justifies the pass.

**This pass can make a program longer**: the copies of small functions add 100 operations and the size of the program at most in one run (`Opt.S.grow`).

`Opts.joinCall`: a small function with a recursive call that comes back is not copied to a call in tail position; `contify` takes these calls (`Opts.tailCall`).
In the groups `moves` and `copies` a function that applies one of its parameters waits too, where several branches end with its call: the compiler front makes such a function of the end of a
loop, with the loop itself as a parameter. `specialise` makes its copy for the loop, and there the application is a recursive call that `contify` sees (`Opts.tailApp`).

`Opts.clos`: a function that only builds closures is inlined also on a cycle. The groups `moves` and `copies` ask for it, since the next pass of the round then sees the partial applications.
-/

namespace Middle.Inline.Passes

/-- **The pass `inline`.** -/
def inline (o : Hyd.Opt.Opts) : Pass := .walk "inline" "The call of a function that is small, or that has no other call, becomes a copy of its body."
  { Hyd.inlineOpts o with tailCall := o.joinCall, tailApp := o.joinCall && o.clos }

end Middle.Inline.Passes
