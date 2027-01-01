import Hydropus.IO.CodePairEnv4
import Hydropus.IO.CodePairEnv5
import Hydropus.IO.CodePairEnv6
import Hydropus.IO.CodePairEnv10
import Hydropus.IO.CodePairEnv11
import Hydropus.IO.CodePairEnv12
import Hydropus.IO.ItClass
import Hydropus.IO.TwiceClass

/-!
# Instances of `code_of_runs_pair`: `twice` at `addTwo`, and iteration at `twoUp`

The kernel of Lean checks all premises about the two sources: `checksB` (`tw_checks`, `it_checks`), the class (`tw_class`, `it_class`), and that the source
computes `n + 4` (`tw_at`) or `n + n` (`it_at`, by induction) for all `n`. Left as premises are the tower of cardinals and four computations that say which
output the theorem is about: `hp`, `ho` and `hb`. Compiled code computes all three in `#io_pair`, for the source in memory at the default options with
`io`, and not for `twU.src` and `itU.src`, which are made from the stored data.
-/

set_option autoImplicit false

open Lean.Compiler.LCNF

namespace Hydropus.IO.Instance

universe u

/-- The two programs as Lean functions. -/
theorem twice_addTwo (n : ℕ) : twice addTwo n = n + 4 := rfl

theorem iter_twoUp : ∀ n : ℕ, iter twoUp n = n + n
  | 0 => rfl
  | n + 1 => by
    show (iter twoUp n).succ.succ = _
    rw [iter_twoUp n]
    omega

theorem tw_checks : checksB none twU = true := checksB_of_parts rfl tw_decls (opsB_of_parts tw_ops1 tw_ops2) tw_rest tw_end tw_front
theorem it_checks : checksB none itU = true := checksB_of_parts rfl it_decls (opsB_of_parts it_ops1 it_ops2) it_rest it_end it_front

theorem tw_class : Pair.inClassPair 300 (modelNames tw.model) (modelView tw.model) twU.src = true := tw_class_built
theorem it_class : Pair.inClassPair 300 (modelNames it.model) (modelView it.model) itU.src = true := it_class_built

/-- **The source of `twice` at `addTwo` computes `twice addTwo n` for all `n`.** -/
theorem tw_at : Pair.RunsAtPair twP twU.src.e (twice addTwo) where
  check := by krfl
  run k := ⟨.app (.const ``Nat.succ .nil) (.app (.const ``Nat.succ .nil) (.app (.const ``Nat.succ .nil) (.app (.const ``Nat.succ .nil) (.lit (.natVal k))))),
    .of_eval (n := 300) (by krfl), .succ (.succ (.succ (.succ (.lit k))))⟩

variable {κ : ℕ → Cardinal.{u}} {c : Config} {ds : Array (Decl .impure)} {o : Output}

/-- **The emitted code of the stored source of `twice` and `addTwo`**: at each `n < 2^63` the driver applies the closure of `twice` to that of `addTwo` and
to the word of `n`, and gets the number `twice addTwo n`, as a word if it is below `2^63`; or the model fails at every bound. -/
theorem tw_code (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hp : kernelPure c.route.box twU.src = .ok ds) (ho : emit c ds = .ok o)
    (hb : o.whole = true) :
    ∀ n < 2 ^ 63, o.Runs c (fun call => runObs call (Pair.obs n))
      fun m₀ res => NumFreed (twice addTwo n) m₀ res ∧ (twice addTwo n < 2 ^ 63 → res.2 = box (twice addTwo n)) :=
  Pair.code_of_runs_pair hm hi rfl tw_checks tw_class hp ho hb tw_at

/-- **The emitted code of the stored source of `iter` and `twoUp`**, as `tw_code`, with the number `iter twoUp n`. -/
theorem it_code (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hp : kernelPure c.route.box itU.src = .ok ds) (ho : emit c ds = .ok o)
    (hb : o.whole = true) :
    ∀ n < 2 ^ 63, o.Runs c (fun call => runObs call (Pair.obs n))
      fun m₀ res => NumFreed (iter twoUp n) m₀ res ∧ (iter twoUp n < 2 ^ 63 → res.2 = box (iter twoUp n)) := by
  have h := Pair.code_of_runs_pair hm hi rfl it_checks it_class hp ho hb it_at
  intro n hn
  rw [iter_twoUp n]
  exact h n hn

end Hydropus.IO.Instance
