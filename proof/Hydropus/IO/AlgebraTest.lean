import Batteries.Lean.LawfulMonad
import Hydropus.IO.Test
import Hydropus.IO.AlgebraHandler
import Hydropus.IO.AlgebraEnv

/-!
# The algebra at the test programs

* `prog` is written against `MonadNatIO`, so it has a value in `Free`, in `Prog` and in Lean's `IO`. `prog_natural` is its free theorem, a computation with the laws of a morphism, and
  `prog_tree` and `prog_io` are the agreement of the three.
* `loopTree`, `sumTree` and `errTree` are written in `Prog`, with other codes. `loopM`, `sumM` and `errM` are the same programs against any handler; they are natural, and at
  `Prog` they are the test programs.
* Runs against environments, one of which adapts.
-/

namespace Hydropus.IO.Test

/-! ## The program of the template -/

/-- `prog` as a family. -/
def progC : ClassProg Nat := fun _ => prog

theorem prog_natural : Natural progC := by
  intro m n _ _ _ _ _ _ φ
  simp only [progC, prog, φ.app_bind, φ.app_put, φ.app_get, φ.app_pure]

/-- **The tree that is compiled is the value of `prog` in the free monad.** -/
theorem prog_tree : (prog : Prog Nat).tree = (prog : Free Nat).toTree := prog_natural.tree

/-- **`prog` in Lean's `IO` is the interpretation of the compiled tree** by the handler that prints and reads. That `IO` is lawful is an instance of Batteries;
what its primitives do is not said. -/
theorem prog_io : (prog : _root_.IO Nat) = (Free.ofTree (prog : Prog Nat).tree).interp (handlerOf _root_.IO) := prog_natural.of_tree _root_.IO

/-! ## The other programs, against any handler -/

section
variable {m : Type → Type} [Monad m] (h : Nat → Nat → m Nat)

/-- `down` against a handler. -/
def downM : Nat → m Unit
  | 0 => pure ()
  | n + 1 => do let _ ← h 0 n; downM n

/-- `foldRead` against a handler. -/
def foldReadM {σ : Type} (code : Nat) (f : σ → Nat → σ) : Nat → σ → m σ
  | 0, s => pure s
  | n + 1, s => do let w ← h code n; foldReadM code f n (f s w)

/-- The program of `loopTree`. -/
def loopM : m Nat := do let n ← h 1 0; downM h n; return n

/-- The program of `sumTree`. -/
def sumM : m Nat := do
  let n ← h 2 0
  let s ← foldReadM h 3 (fun (s : Nat × Nat) w => ((s.1 + w) % 65521, (s.2 + s.1 + w) % 65521)) n (1, 0)
  let _ ← h 0 s.2
  return s.1

/-- The program of `errTree`. -/
def errM : m Nat := do
  let r ← h 1 0
  match r with
  | n + 1 => return n
  | 0 => do
    let r ← h 1 1
    match r with
    | n + 1 => return n
    | 0 => return 99

end

section
variable {m n : Type → Type} [Monad m] [Monad n] (φ : MonadMap m n) (h : Nat → Nat → m Nat)

theorem app_downM (k : Nat) : φ.app (downM h k) = downM (fun c a => φ.app (h c a)) k := by
  induction k with
  | zero => exact φ.app_pure ()
  | succ k ih => simp [downM, φ.app_bind, ih]

theorem app_foldReadM {σ : Type} (code : Nat) (f : σ → Nat → σ) (k : Nat) (s : σ) :
    φ.app (foldReadM h code f k s) = foldReadM (fun c a => φ.app (h c a)) code f k s := by
  induction k generalizing s with
  | zero => exact φ.app_pure s
  | succ k ih => simp [foldReadM, φ.app_bind, ih]

end

theorem loop_natural : HandlerNatural fun _ _ h => loopM h := by
  intro m n _ _ _ _ φ h
  simp only [loopM, φ.app_bind, φ.app_pure, app_downM]

theorem sum_natural : HandlerNatural fun _ _ h => sumM h := by
  intro m n _ _ _ _ φ h
  simp only [sumM, φ.app_bind, φ.app_pure, app_foldReadM]

theorem err_natural : HandlerNatural fun _ _ h => errM h := by
  intro m n _ _ _ _ φ h
  simp only [errM, φ.app_bind]
  refine congrArg (_ >>= ·) (funext fun r => ?_)
  cases r with
  | succ r => exact φ.app_pure r
  | zero =>
    refine (φ.app_bind _ _).trans (congrArg (_ >>= ·) (funext fun r => ?_))
    cases r with
    | succ r => exact φ.app_pure r
    | zero => exact φ.app_pure 99

theorem downM_prog (k : Nat) : downM Prog.call k = down k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [downM, down, ih]; rfl

theorem foldReadM_prog {σ : Type} (code : Nat) (f : σ → Nat → σ) (k : Nat) (s : σ) : foldReadM Prog.call code f k s = foldRead code f k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [foldReadM, foldRead, ih]

/-- The trees of the tests are the values of these programs in the free monad. -/
theorem loop_tree : loopTree = (loopM Free.call).toTree := by
  rw [← Free.tree_embed, ← loop_natural.agree.1]
  simp only [loopM, downM_prog]
  rfl

theorem sum_tree : sumTree = (sumM Free.call).toTree := by
  rw [← Free.tree_embed, ← sum_natural.agree.1]
  simp only [sumM, foldReadM_prog]
  rfl

theorem err_tree : errTree = (errM Free.call).toTree := by
  rw [← Free.tree_embed, ← err_natural.agree.1]
  rfl

/-- In a lawful monad `sumM` is the interpretation of the tree that is compiled. The same holds for the other two. -/
theorem sum_agree {m : Type → Type} [Monad m] [LawfulMonad m] (h : Nat → Nat → m Nat) : sumM h = (Free.ofTree sumTree).interp h := by
  rw [sum_tree, Free.ofTree_toTree]
  exact sum_natural.agree.2 m h

/-! ## Runs -/

/-- An environment that adapts: it answers a question with the sum of all that was printed, and counts the operations. -/
def adder : Env (Nat × Nat) := fun s c a => if c = 0 then (0, (s.1 + a, s.2 + 1)) else (s.1 + 5, (s.1, s.2 + 1))

#guard ((Prog.tree prog).play adder (0, 0)).ops == List.cons (1, 0) (List.cons (0, 5) (List.cons (0, 6) .nil))
#guard ((Prog.tree prog).play adder (0, 0)).result == 10
#guard ((Prog.tree prog).play adder (0, 0)).state == (11, 3)
#guard (loopTree.play adder (0, 0)).state == (10, 6)
#guard loopTree.trace (loopTree.play adder (2, 0)).responses == ((loopTree.play adder (2, 0)).ops, some (loopTree.play adder (2, 0)).result)
#guard (sumTree.play Env.ofList (List.cons 2 (List.cons 10 (List.cons 20 (List.cons 0 (List.cons 7 .nil)))))).state == List.cons 7 .nil
#guard (errTree.play Env.ofList (List.cons 0 (List.cons 4 .nil))).result == 3

/-- The run in `IO` through the free monad prints 3 and 4 and gives 6, as `prog` itself does in `TestTree.lean`. -/
def progIO : _root_.IO Nat := (prog : Free Nat).interp (handlerOf _root_.IO)
/-- info: 3
4
---
info: 6 -/
#guard_msgs in
#eval progIO

end Hydropus.IO.Test
