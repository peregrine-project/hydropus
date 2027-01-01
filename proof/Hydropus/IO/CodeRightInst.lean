import Hydropus.IO.CodeRight
import Hydropus.IO.CodeWordDbl
import Hydropus.IO.CodeWordTwo

/-!
# Instances of `right_of_runs` and `user_of_runs`: `addTwo` and `double`

The kernel of Lean checks the premises about the source, now also `plainB` (`two_plain`, `dbl_plain`).

* `two_pure`, `dbl_pure`: there is a `ds` with the premise `hp`, at all options. So `two_user` and `dbl_user` have no premise but the tower of cardinals.
* `two_right`, `dbl_right` have as premises the tower, `hp`, `ho` and `hb` of `CodeWordTwo.lean`, and that the model returns at the input. The
  kernel cannot evaluate `ho` with `hb`, at any options: `emit` gives a whole module only after VeIR's parser has read its text
  (`Middle.RouteRR.RcM.checkedText`), and the parser is `partial`, so it is an opaque constant for the kernel.
-/

set_option autoImplicit false

open Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink
open Middle.RouteRR.RcM (VBuilt)
open Middle.Inline.Big (NumLink)

namespace Hydropus.IO.Instance

universe u

theorem dbl_plain : plainB dblU.src = true := by decide +kernel

/-- **`kernelPure` gives a λpure program for `addTwo`**, at all options. -/
theorem two_pure (b : Middle.Red.BoxOpts) : ∃ ds, kernelPure b twoU.src = .ok ds := pure_of_B (by decide +kernel) b

/-- **`kernelPure` gives a λpure program for `double`**, at all options. -/
theorem dbl_pure (b : Middle.Red.BoxOpts) : ∃ ds, kernelPure b dblU.src = .ok ds := pure_of_B (by decide +kernel) b

variable {κ : ℕ → Cardinal.{u}} {c : Config} {ds : Array (Decl .impure)} {o : Output} {C : PureVeir.Compiler.Compiled} {q : VBuilt}

/-- **`addTwo` at an input `x < 2^63` where the model returns**: the module returns, and every result is the number `x + 2`, as a word if it is below
`2^63`. `C` and `q` are the module that `emit` built from the stored source, and `o.text` is its text (`right_of_runs`). -/
theorem two_right (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hp : kernelPure c.route.box twoU.src = .ok ds) (ho : emit c ds = .ok o)
    (hb : o.whole = true) (hq : c.route.emitBig o.pure = some (C, q)) {x : ℕ} (hx : x < 2 ^ 63)
    {l : Nat} {L : NumLink} {F fi fuel lv : Nat} {y : MemoryState × RuntimeValue}
    (h : runObs (model c.route o.pure C q L F fi fuel lv) (.app .main (.num x)) (q.m₀ L.rt l) = .ok y) :
    (∃ res, runObs (interpretSym (q.M L.rt)) (.app .main (.num x)) (q.m₀ L.rt l) = .ok res) ∧
      ∀ res, runObs (interpretSym (q.M L.rt)) (.app .main (.num x)) (q.m₀ L.rt l) = .ok res →
        NumFreed (x + 2) (q.m₀ L.rt l) res ∧ (x + 2 < 2 ^ 63 → res.2 = box (x + 2)) :=
  (right_of_runs (two_code hm hi hp ho hb x hx) hq).2 l L F fi fuel lv y h

/-- **`double` at an input `x < 2^63` where the model returns**: as `two_right`, with `x + x`. -/
theorem dbl_right (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hp : kernelPure c.route.box dblU.src = .ok ds) (ho : emit c ds = .ok o)
    (hb : o.whole = true) (hq : c.route.emitBig o.pure = some (C, q)) {x : ℕ} (hx : x < 2 ^ 63)
    {l : Nat} {L : NumLink} {F fi fuel lv : Nat} {y : MemoryState × RuntimeValue}
    (h : runObs (model c.route o.pure C q L F fi fuel lv) (.app .main (.num x)) (q.m₀ L.rt l) = .ok y) :
    (∃ res, runObs (interpretSym (q.M L.rt)) (.app .main (.num x)) (q.m₀ L.rt l) = .ok res) ∧
      ∀ res, runObs (interpretSym (q.M L.rt)) (.app .main (.num x)) (q.m₀ L.rt l) = .ok res →
        NumFreed (x + x) (q.m₀ L.rt l) res ∧ (x + x < 2 ^ 63 → res.2 = box (x + x)) :=
  (right_of_runs (dbl_code hm hi hp ho hb x hx) hq).2 l L F fi fuel lv y h

/-- **The user's term `addTwo` at `x` is `x + 2` by definition and no other number**, for each `x` at which the prepared source has a number. No
computed premise is left. -/
theorem two_user (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    ∃ p p', Programs none twoU p p' ∧
      ∀ x n, SrcNum p' (.app .main (.num x)) n → n = x + 2 ∧ OnlyNum p (.app .main (.num x)) (x + 2) :=
  let ⟨_, hp⟩ := two_pure .off
  user_of_runs hm hi rfl two_checks two_plain two_class hp two_at

/-- **The user's term `double` at `x` is `x + x` by definition and no other number**, as `two_user`. -/
theorem dbl_user (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) :
    ∃ p p', Programs none dblU p p' ∧
      ∀ x n, SrcNum p' (.app .main (.num x)) n → n = x + x ∧ OnlyNum p (.app .main (.num x)) (x + x) :=
  let ⟨_, hp⟩ := dbl_pure .off
  user_of_runs hm hi rfl dbl_checks dbl_plain dbl_class hp dbl_at

end Hydropus.IO.Instance
