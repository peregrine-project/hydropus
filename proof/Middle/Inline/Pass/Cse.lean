import Middle.Inline.Hyd.Fast.Passes
import Middle.Inline.Pass.Accept

/-!
# The pass `cse`

A projection, an operation on numbers, or a call of a function that makes no object is not computed again where its value is in scope. A call whose value nothing reads goes, if the function
only builds objects (`Hyd.Opt.pureV`): the instance of a monad stays in the code as such a call when the calls of its operations have become direct.

The pass is `Hyd.Opt.simp` with the options `Hyd.cseOpts`: it inlines no call and copies no code. In the list it comes twice, with `joins` between, which copies the join points that the first
run has made small enough. It comes after `inline`: both rules make functions smaller, and must not change what is inlined (`Hyd.inlineOpts`). The checker justifies it.

The call of a function that makes an object is not shared, since the object would then have two owners and no update in place (`Hyd.Opt.freshOf`).
-/

namespace Middle.Inline.Passes

/-- **The pass `cse`.** -/
def cse (o : Hyd.Opt.Opts) : Pass :=
  .walk "cse" "A projection, an operation or a call that makes no object is not computed a second time where its value is known, and unused calls that only build objects go." (Hyd.cseOpts o)

end Middle.Inline.Passes
