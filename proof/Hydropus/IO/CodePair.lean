import Hydropus.IO.CodeWord

/-!
# A function argument from the same module: `F : (Nat → Nat) → Nat → Nat` at `h : Nat → Nat`

The main term is a typed selector: `main 0` is `F`, and `main 1` is `h`. The driver builds both closures, applies the first to the second, and then to the
word of the number `n`. This is the observation `obs n` of a closed term, so the theorems for observations hold for it.

* **`pair_correct`**: if the prepared program has the number `k` at `n`, the driver gets `k`, as in `input_correct`.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF EraseProof
open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink
open Middle.FrontProg.Inst

namespace Hydropus.IO.Pair

/-- `(main 0) (main 1) n`. -/
def obs (n : Nat) : Obs := .app (.app (.app .main (.num 0)) (.app .main (.num 1))) (.num n)

theorem obs_small {n : Nat} (hn : n < 2 ^ 63) : (obs n).Small :=
  ⟨⟨⟨trivial, show 0 < 2 ^ 63 by decide⟩, trivial, show 1 < 2 ^ 63 by decide⟩, hn⟩

/-- **`F` at a function of the same module.** If the prepared program has the number `k` for `(main 0) (main 1) n`, then the user's term is `k` by
definition and no other number, and the driver gets the number `k` from the module, the word of `k` if `k < 2^63`; or the model fails at every bound.
What `Output.Runs` and the linked side assume is in the docstring of `code_of_runs_word`. That the prepared program has a number at `n` is a premise. -/
theorem pair_correct {c : Config} {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output}
    (hcfg : u.user.cfg = cfgK) (h : checksB fuel u = true) (hpl : plainB u.src = true) (hp : kernelPure c.route.box u.src = .ok ds)
    (ho : emit c ds = .ok o) (hb : o.whole = true) :
    ∃ p p', Programs fuel u p p' ∧ ∀ n < 2 ^ 63, ∀ k, SrcNum p' (obs n) k →
      OnlyNum p (obs n) k ∧ o.Runs c (fun call => runObs call (obs n)) fun m₀ res => NumFreed k m₀ res ∧ (k < 2 ^ 63 → res.2 = box k) := by
  obtain ⟨p, p', hP, hw, H⟩ := front_num hcfg h hpl hp
  refine ⟨p, p', hP, fun n hn k hk' => ?_⟩
  obtain ⟨h1, h2⟩ := H _ _ hk'
  obtain ⟨rfl, hk, C, q, hq, hl, hg, ht⟩ := emit_big ho hb
  refine ⟨h1, C, q, hq, ht, fun L μ hμ => ?_⟩
  rcases back_num (route_direct c) hk hq hl hg (obs_small hn) (dsBig_wcheck hw) (passes_num h2) L μ hμ with ⟨res, h4, h5⟩ | h4
  · exact .inl ⟨res, h4, h5, box_of_freed h5⟩
  · exact .inr h4

end Hydropus.IO.Pair
