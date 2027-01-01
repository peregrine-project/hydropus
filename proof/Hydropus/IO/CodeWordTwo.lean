import Hydropus.IO.Instance
import Hydropus.IO.TwoClass

/-!
# Instances of `code_of_runs_word` and `map_of_runs`: `addTwo`

The kernel of Lean checks all premises about the source: `checksB` (`two_checks`), the class (`two_class`), and that the source computes `x + 2` for all `x`
(`two_at`; the evaluator of the source runs with a free `k` in the literal). Left as premises are the tower of cardinals and four computations that say
which output the theorem is about: `hp`, `ho` and `hb`. The kernel checks that there is a `ds` with `hp` (`two_pure` in `CodeRightInst.lean`). It
cannot evaluate `ho` with `hb`, which run VeIR's parser on the text. When `#io_source` runs, compiled code computes all three for the source in memory, at
the default options (`outB`), and not for `twoU.src`, which is made from the stored data.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF
open KleeneReal (Runs IsNum)

namespace Hydropus.IO.Instance

universe u

/-- The declarations of the model for `addTwo`. -/
noncomputable abbrev twoP : List ConstantInfo := NaturalModel.E4.Gen.Mach.classP (modelView two.model) (modelNames two.model)

theorem two_class : inClassFun 300 (modelNames two.model) (modelView two.model) twoU.src = true := two_class_built

/-- **The source of `addTwo` computes `x + 2` for all `x`.** -/
theorem two_at : RunsAt twoP twoU.src.e (· + 2) where
  check := by krfl
  run k := ⟨.app (.const ``Nat.succ .nil) (.app (.const ``Nat.succ .nil) (.lit (.natVal k))), .of_eval (n := 300) (by krfl), .succ (.succ (.lit k))⟩

variable {κ : ℕ → Cardinal.{u}} {c : Config} {ds : Array (Decl .impure)} {o : Output}

/-- **The emitted code of the stored source of `addTwo` on machine words**, for all inputs below `2^63`: the number `x + 2`, as a word if it is below `2^63`,
or the model fails at every bound. -/
theorem two_code (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hp : kernelPure c.route.box twoU.src = .ok ds) (ho : emit c ds = .ok o)
    (hb : o.whole = true) :
    ∀ x < 2 ^ 63, o.Runs c (fun call => runObs call (.app .main (.num x)))
      fun m₀ res => NumFreed (x + 2) m₀ res ∧ (x + 2 < 2 ^ 63 → res.2 = box (x + 2)) :=
  code_of_runs_word hm hi rfl two_checks two_class hp ho hb two_at

/-- **One closure of the stored source of `addTwo` at many inputs.** -/
theorem two_map (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hp : kernelPure c.route.box twoU.src = .ok ds) (ho : emit c ds = .ok o)
    (hb : o.whole = true) {xs : List ℕ} (hxs : ∀ x ∈ xs, x < 2 ^ 63 ∧ x + 2 < 2 ^ 63) :
    o.Runs c (fun call => mapObs call xs) (MapFreed (· + 2) xs) :=
  map_of_runs hm hi rfl two_checks two_class hp ho hb two_at hxs

end Hydropus.IO.Instance
