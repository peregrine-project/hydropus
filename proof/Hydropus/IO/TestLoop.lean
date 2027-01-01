import Hydropus.IO.Test

/-! # Tests: loops with a number of rounds from the input, and a message of any length -/

namespace Hydropus.IO.Test

#eval checkPure ``loopKit (nodes loopTree 4)
#eval checkPure ``sumKit (nodes sumTree 2)
#eval checkTree ``loopKit loopTree (List.cons (list 5 fun _ => 4) (List.cons (list 2 fun _ => 4) (List.cons (list 1 id) .nil)))
#eval checkTree ``sumKit sumTree (List.cons (6 :: list 7 (· * 9999)) (List.cons (list 2 id) (List.cons (4 :: list 2 id) .nil)))

end Hydropus.IO.Test
