import Hydropus.IO.Test

/-! # Tests: the program of the template, also in Lean's `IO`, and errors as responses -/

namespace Hydropus.IO.Test

#eval checkPure ``progKit (nodes (Prog.tree prog) 3)
#eval checkPure ``errKit (nodes errTree 0)
#eval checkTree ``progKit (Prog.tree prog) (List.cons (list 1 fun _ => 3) (List.cons (list 3 id) (List.cons .nil .nil)))
#eval checkTree ``errKit errTree (List.cons (list 2 id) (List.cons (list 1 fun _ => 8) (List.cons (list 2 fun _ => 0) .nil)))
#eval (prog : _root_.IO Nat)

end Hydropus.IO.Test
