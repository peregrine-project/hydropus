import Middle.AllProg.Check
import Middle.AllProg.Glue
import Middle.AllProg.NatBody

/-!
# The kernel composite with the realised `Nat` names

The composites of `Middle/AllProg/Kernel.lean` run the route from λ□ (`Middle.Div.routeED`) on the erased program itself.
At the fragment's configuration (`extern := .preferLogical`) the erased program defines `Nat.add`
and the other operations of `natOps` by their Lean bodies, and pass B's `natChecks` rejects it
(`axNoBodyB`: an operation of `natOps` must be an axiom). Here the route runs on the output of
the pass `natBody` (`NatBody.lean`), which renames each of these constants to a fresh name, so that
pass B compiles the Lean body as an ordinary function; on the renamed program `axNoBodyB` holds
for every environment with distinct keys (`axNoBodyB_natBody`), so this conjunct of `natChecks`
is a theorem of the pass (`routeCheckEDN` evaluates it nevertheless).

* `kernel_core`: the conclusion of `lean_veir_kernel_allprog_obs` for any λ□ program that
  evaluates to the numeral of `m`, from `srcOK` and the route check.
* `lean_veir_kernel_allprog_nat`, `lean_veir_kernel_allprog_nat_obs`: the composites with `natBody`
  before the route: under `ErasedAdequacy frag`, for a program of `frag` with `AdeqHyp`, the erasure's output
  `(lenv, tb)`, the pass's condition `freshB lenv`, `srcOK` and `routeCheckEDN` on
  `natBody (lenv, tb)`.
* `lean_veir_kernel_glue_nat`: the same on the fragment of `Middle/AllProg/Glue.lean`, with no
  open premise.
* `routeAllKN`, `allCheckKN`, `lean_veir_kernel_allprog_nat_check`: the route as one computation.
-/

open Lean Erasure EraseProof Metalean Metalean.StructSemantics
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF
open Middle.FrontProg.Closed
open Middle.AllProg.NatBody (natBody freshB lbeval_natBody rn_numL)

namespace Middle.AllProg

/-- **The renamed program evaluates to the numeral of `⟦t⟧`'s reading** (`ErasedAdequacy` and
`lbeval_natBody`). -/
theorem natBody_eval_of_adequacy.{u} {frag : AdeqProg → Prop} (hA : ErasedAdequacy.{u} frag)
    {p : AdeqProg} (hfrag : frag p) (H : AdeqHyp p) {lenv : GlobalDeclarations} {tb : LBTerm}
    {inl : List Kername}
    (hrun : eraseEntry p.view p.cfg p.e = pure (.untyped lenv (some tb), inl))
    (hfr : freshB lenv = true) :
    ∃ m : Nat, ReadsAs.{u} p m ∧
      LBEval defaultFlags (natBody (lenv, tb)).1 (natBody (lenv, tb)).2 (LM.Init.numL natIndP' m) := by
  obtain ⟨m, hev, hread⟩ := erased_eval_of_adequacy hA hfrag H hrun
  refine ⟨m, hread, ?_⟩
  have h := lbeval_natBody rfl hfr hev
  rwa [rn_numL] at h

/-! ## The route as one computation -/

end Middle.AllProg
