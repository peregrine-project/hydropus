import Hydropus.IO.CodeWordDblRun
import Hydropus.IO.CodeWordEnv3
import Hydropus.IO.CodeWordEnv4
import Hydropus.IO.CodeWordEnv5
import Hydropus.IO.DblClass

/-!
# Instances of `code_of_runs_word` and `map_of_runs`: `double`

The kernel of Lean checks all premises about the source: `checksB` (`dbl_checks`), the class (`dbl_class`), and that the source computes `x + x` for all `x`
(`dbl_at`, by induction). Left as premises are the tower of cardinals and three computations that say which output the theorem is about: `hp`, `ho` and
`hb`, as in `CodeWordTwo.lean`. For `x` from `2^62` on, the result is a number object.
-/

set_option autoImplicit false

open Lean.Compiler.LCNF

namespace Hydropus.IO.Instance

universe u

theorem dbl_checks : checksB none dblU = true := checksB_of_parts rfl dbl_decls (opsB_of_parts dbl_ops1 dbl_ops2) dbl_rest dbl_end dbl_front

theorem dbl_class : inClassFun 300 (modelNames dbl.model) (modelView dbl.model) dblU.src = true := dbl_class_built

variable {κ : ℕ → Cardinal.{u}} {c : Config} {ds : Array (Decl .impure)} {o : Output}

/-- **The emitted code of the stored source of `double` on machine words**, for all inputs below `2^63`: the number `x + x`, as a word if it is below `2^63`,
or the model fails at every bound. -/
theorem dbl_code (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hp : kernelPure c.route.box dblU.src = .ok ds) (ho : emit c ds = .ok o)
    (hb : o.whole = true) :
    ∀ x < 2 ^ 63, o.Runs c (fun call => runObs call (.app .main (.num x)))
      fun m₀ res => NumFreed (x + x) m₀ res ∧ (x + x < 2 ^ 63 → res.2 = box (x + x)) :=
  code_of_runs_word hm hi rfl dbl_checks dbl_class hp ho hb dbl_at

/-- **One closure of the stored source of `double` at many inputs.** -/
theorem dbl_map (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hp : kernelPure c.route.box dblU.src = .ok ds) (ho : emit c ds = .ok o)
    (hb : o.whole = true) {xs : List ℕ} (hxs : ∀ x ∈ xs, x < 2 ^ 63 ∧ x + x < 2 ^ 63) :
    o.Runs c (fun call => mapObs call xs) (MapFreed (fun x => x + x) xs) :=
  map_of_runs hm hi rfl dbl_checks dbl_class hp ho hb dbl_at hxs

end Hydropus.IO.Instance
