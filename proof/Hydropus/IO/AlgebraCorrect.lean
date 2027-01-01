import Hydropus.IO.Open
import Hydropus.IO.AlgebraEnv

/-!
# `tree_correct` for an environment

`tree_correct` is a statement for every list of responses. By `Tree.trace_play` it holds at the responses of any environment, also one that adapts.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec
open Middle.FrontProg.Inst

namespace Hydropus.IO

/-- **`tree_correct` for environments.** `T` is a tree in Lean whose operations and results the source has in its typed environment (`hT`, at every list). For every environment `e`
and every start state, the module at the responses of the run of `T` against `e` performs the operations of this run and gives its result, or an operation of the model fails.

**`hT` is a premise on the source** and not computed: no theorem gives it for a program, since none links a tree in Lean to the typed environment (the docstring of
`tree_correct`). The driver gets the responses as a list; that `e` gives this list to these operations is `Env.answer_play`. The rest is as in `tree_correct`: the source is the
prepared program `p'`, the linked allocators and kernels are assumed to meet their contracts (`NumLink`), and no theorem shows that a run returns. -/
theorem tree_correct_env {c : Config} {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output} {t : Lean.Expr}
    (hcfg : u.user.cfg = cfgK) (ht : kitOf u.user = some t) (h : checksB fuel u = true) (hpl : plainB u.src = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true) :
    ∃ p p', Programs fuel u p p' ∧ ∀ T : Tree, (∀ rs, Trace (SrcNum p') .start rs (T.trace rs).1 (T.trace rs).2) →
      ∀ (σ : Type) (e : Env σ) (s : σ), SmallTrace (T.play e s).responses (T.play e s).ops (some (T.play e s).result) →
        Trace (OnlyNum p) .start (T.play e s).responses (T.play e s).ops (some (T.play e s).result) ∧
          o.Runs c (fun call => drive call (T.play e s).responses) (KitFreed (T.play e s).ops (some (T.play e s).result)) := by
  obtain ⟨p, p', hP, H⟩ := tree_correct hcfg ht h hpl hp ho hb
  refine ⟨p, p', hP, fun T hT σ e s hs => H _ _ _ ?_ hs⟩
  exact T.forall_env (fun rs out => Trace (SrcNum p') .start rs out.1 out.2) hT e s

end Hydropus.IO
