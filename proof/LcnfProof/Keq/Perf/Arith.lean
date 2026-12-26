-- The performance program `Arith` (adapted to Lean v4.36),
-- without the `#erase` line, for `#keq_sweep`.
import LeanToLambdaBox
import LcnfProof.Keq.Perf.Prelude

namespace Perf.Arith
open P

def benchArith (n : Nat) : Nat :=
  pow (nat_lit 2) (add (sub (mul (nat_lit 3) n) n) (nat_lit 3))

end Perf.Arith
