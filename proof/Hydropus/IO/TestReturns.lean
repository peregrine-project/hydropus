import Hydropus.IO.ReturnsInst
import Hydropus.IO.TestWord

/-!
# Tests: the module returns at the heap limit that the cost gives

For each program and input the module runs in VeIR's interpreter at the heap limit `start + A`, where `A` is the bound of `costOf` on the bytes, as in
`Output.Computes`. It has to return the right word and to use at most `A` bytes. The linked side has number kernels that fail.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcRlink

namespace Hydropus.IO.Test.Returns

/-- The state is a pair of a closure and a number, and the next closure captures the closure of the old state. -/
def capState (x : Nat) : Nat :=
  let s : (Nat → Nat) × Nat := Nat.rec (motive := fun _ => (Nat → Nat) × Nat) (fun y => y, 1) (fun _ s => (fun y => s.1 y + s.2, s.2 + x)) 3
  s.1 x + s.2

/-- **A closure captures a list, and then the cells of the list are reset and reused** in a second list; the closure still reads the first one. -/
def capList (x : Nat) : Nat :=
  let l : List Nat := Nat.rec (motive := fun _ => List Nat) .nil (fun k l => (k + x) :: l) 3
  let sum : List Nat → Nat := fun l => List.rec (motive := fun _ => Nat) 0 (fun a _ r => a + r) l
  let f : Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun y => y + sum l) (fun _ g y => g (g y)) 1
  let l' : List Nat := List.rec (motive := fun _ => List Nat) .nil (fun a _ r => (a + 1) :: r) l
  f (sum l') + f 1

/-- A closure is applied to the elements of a list that nobody else has, so its cells are used again. -/
def mapClo (x : Nat) : Nat :=
  let g : Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun y => y + x) (fun _ g y => g (g y)) 1
  let l : List Nat := Nat.rec (motive := fun _ => List Nat) .nil (fun k l => (k + x) :: l) 3
  let l' : List Nat := List.rec (motive := fun _ => List Nat) .nil (fun a _ r => g a :: r) l
  List.rec (motive := fun _ => Nat) 0 (fun a _ r => a + r) l'

/-- `inClass` says whether the program is in the class `oneRunB` of the theorems; the cost has to be a bound in each case. -/
def check (inClass : Bool) (n : Name) (f : Nat → Nat) (inputs : List Nat) : CoreM Unit := do
  let q ← moduleOf isFunB n
  let s ← (sourceOf {} (mkConst n)).run'
  unless checksB none s.toUserSource do throwError "{n}: checksB"
  let r := ({} : Config).route
  let .ok ds := kernelPure r.box s.src | throwError "refused"
  unless oneRunB r.kind (r.dsBig ds) = inClass do throwError "{n}: the class"
  unless Instance.addB 2 (progC (srcOf (r.dsBig ds))) = (n == ``fTwo) do throwError "{n}: addB"
  for x in inputs do
    let a : Obs := .app .main (.num x)
    let some (.num v, R, A) := costOf (progC (srcOf (r.dsBig ds))) 5000 a | throwError "{n} at {x}: no cost"
    unless v = f x do throwError "{n} at {x}: value {v}"
    let start := (q.m₀ Word.rtN 0).nextBase
    let run := fun l => runObs (Word.oracleN q) a (q.m₀ Word.rtN l)
    match run (start + A) with
    | .ok (m, w) =>
      unless unbox w = (if f x < 2 ^ 63 then some (f x) else none) do throwError "{n} at {x}: wrong word"
      let used := m.nextBase - start
      unless used ≤ A do throwError "{n} at {x}: used {used}, bound {A}"
      -- the limit is effective: with 16 bytes less than used, the run fails
      unless (run (start + used - 16)) matches .fail _ do throwError "{n} at {x}: the limit has no effect"
      IO.println s!"{n} at {x}: R = {R}, A = {A}, start = {start}, used {used}"
    | .ub _ => throwError "{n} at {x}: undefined behaviour"
    | .fail _ => throwError "{n} at {x}: fails at the bound {A}"

#eval check true ``fTwo fTwo #[0, 1, 5, 2 ^ 62, 2 ^ 63 - 3, 2 ^ 63 - 1].toList
#eval check true ``fIter fIter #[0, 1, 5, 20, 100].toList
#eval check true ``fPart fPart #[0, 5, 2 ^ 63 - 1].toList
#eval check true ``fBranch fBranch #[0, 5, 6].toList
#eval check true ``Word.dbl Word.dbl #[5, 2 ^ 62, 2 ^ 63 - 1].toList
#eval check true ``Word.dblRec Word.dblRec #[0, 5, 100].toList
#eval check true ``fPair fPair #[0, 5, 2 ^ 31].toList
#eval check true ``Instance.capRec Instance.capRec #[0, 5, 2 ^ 59, 2 ^ 60 - 1].toList
#eval check true ``capState capState #[0, 1, 5].toList
#eval check true ``capList capList #[0, 1, 5].toList
#eval check true ``mapClo mapClo #[0, 1, 5].toList
#eval check true ``Instance.sqPair Instance.sqPair #[0, 5, 2 ^ 31].toList

/-! ## The premises of `two_word`, `dbl_word` and `sq_word` that the kernel does not evaluate, for the stored sources -/

/-- `hp`, `ho`, `hb` and `hc`, at the default options with `io`. -/
def premises (u : Middle.Inline.Hyd.Prep.UserSource) : Bool :=
  let c : Config := { io := .function }
  match kernelPure c.route.box u.src with
  | .ok ds => (match emit c ds with | .ok o => o.whole | .error _ => false) && oneRunB c.route.kind (c.route.dsBig ds)
  | .error _ => false

-- a stored source `x` is data without compiled code, so it is compiled here, with its parts unfolded
run_elab for x in #[`Hydropus.IO.Instance.two, `Hydropus.IO.Instance.dbl, `Hydropus.IO.Instance.sq] do
  let env ← getEnv
  let e ← Core.transform (mkApp3 (mkConst ``Instance.userOf) (mkConst (x ++ `source)) (mkConst (x ++ `new)) (mkConst (x ++ `main))) (pre := fun
    | e@(.const n _) => match if x.isPrefixOf n then (env.find? n).bind (·.value?) else none with
      | some v => return .visit v
      | none => return .continue e
    | _ => return .continue)
  let type := mkConst ``Middle.Inline.Hyd.Prep.UserSource
  addAndCompile <| .defnDecl { name := x ++ `compiled, levelParams := .nil, type, value := e, hints := .abbrev, safety := .safe }
  unless ← Meta.evalExpr Bool (mkConst ``Bool) (.app (mkConst ``premises) (mkConst (x ++ `compiled))) do throwError "{x}: a premise is false"
  logInfo m!"{x}: hp, ho, hb and hc hold"

end Hydropus.IO.Test.Returns
