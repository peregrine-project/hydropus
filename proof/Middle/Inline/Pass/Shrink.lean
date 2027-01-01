import Middle.Inline.Hyd.Fast.Passes
import Middle.Inline.Pass.Accept

/-!
# The passes `reduce` and `shrink`

* `reduce`: the program of the front has projections and `cases` of constructors that it has just made (`kcDs`), and `let`s that nothing reads (`deadDs`). Both parts have
  a simulation of their own. They rewrite every function, so with a set of functions that stay their results are proposals, which the checker accepts.
* `shrink`: the reductions of `Hyd.Opt.simp` inside of a function, with `Hyd.Opt.dce`. A join point with one jump moves to the jump; operations on literals are computed; known cases and
  projections, copies, unused `let`s, parameters of join points and join points go. No rule makes a function longer. The checker justifies it. What can copy code is in `inline` and `joins`.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure
open Middle.M4 (progP natPrimsB_num PB)
open LcnfProof.PassB (mainName)

namespace Middle.Inline.Passes

theorem keeps_kc (ds : Ds) : Keeps ds (kcDs ds) :=
  SimBy.keeps (R := VC (maxCases ds)) {
    main := fun _ _ h => ⟨_, kcDs_evalDecl natPrimsB_num (pr := PB) h⟩
    app := fun k _ _ _ _ _ hf hx h => ⟨_, (stmt_allF (Middle.MachineFrag.NumPrims.fo natPrimsB_num _) ds (Nat.le_refl _) k).2.2.2
      _ _ _ _ _ hf (.cons hx .nil) h⟩
    num := .num
    only := fun _ _ h => by cases h; rfl }

theorem keeps_dead (ds : Ds) : Keeps ds (Middle.Dead.deadDs ds) :=
  SimBy.keeps (R := Middle.M4.Dead.VD (Middle.Dead.dropOf ds) (Middle.Dead.maxLets ds)) {
    main := fun _ _ h => ⟨_, Middle.M4.Dead.deadDs_evalDecl natPrimsB_num (pr := PB) h⟩
    app := fun k _ _ _ _ _ hf hx h => ⟨_, (Middle.M4.Dead.stmt_all natPrimsB_num ds (Nat.le_refl _) k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h⟩
    num := .num
    only := fun _ _ h => by cases h; rfl }

theorem keeps_shrink (ds : Ds) : Keeps ds (shrinkDs ds) := (keeps_kc ds).trans (keeps_dead _)

/-- The reductions; with functions that stay, as proposals for the other functions. -/
def reduceRun (K : Keep) (ds : Ds) : Ds :=
  if K.isEmpty then shrinkDs ds else
    let T : Std.HashMap Name (Decl .impure) := (shrinkDs (others K ds)).foldl (fun m d => m.insertIfNew d.name d) {}
    Hyd.acceptDs PB Hyd.fuelG (tabO K T) ds

theorem reduceRun_empty (ds : Ds) : reduceRun {} ds = shrinkDs ds := by simp [reduceRun]

theorem keeps_reduce (K : Keep) (ds : Ds) : Keeps ds (reduceRun K ds) := by
  unfold reduceRun
  split
  · exact keeps_shrink ds
  · exact keeps_accept _ _ ds

theorem reduceRun_size (K : Keep) (ds : Ds) : (reduceRun K ds).size = ds.size := by
  unfold reduceRun
  split
  · simp [shrinkDs, kcDs, Middle.Dead.deadDs]
  · exact accept_size _ _ _ _

/-- **The pass `reduce`.** -/
def reduce : Pass :=
  .pure "reduce" "Projections and cases of constructors that the code has just made are computed, and lets that nothing reads go." reduceRun keeps_reduce
    (size := fun K ds => Grow.of_eq (reduceRun_size K ds))

/-- **The pass `shrink`.** -/
def shrink (o : Hyd.Opt.Opts) : Pass :=
  .walk "shrink" "Copies, known cases and projections, operations on literals, join points with one jump, and dead code go." (Hyd.shrinkOpts o)

end Middle.Inline.Passes
