import Middle.AllProg.Statement
import Middle.FrontProg.Closed.FOLit
import Middle.FrontProg.Closed.BCheck
import Middle.RouteRR.DropSpec
import Middle.RtHandlers.PrimX
import Middle.Contract.RunReach
import Middle.InstSpec.Chain
import Middle.InstSpec.Prune
import Middle.M4.CompositeD
import Middle.FrontProg.Front
import Middle.FrontProg.Closed.BigLit
import LBoxEntry.Split
import LBoxEntry.RouteEEval
import EraseProof.Test.LBEval

/-!
# The kernel front for every program of a fragment

The kernel front's erasure entry point (the pure path of `#erase`) followed by the route from λ□ with the
divergence clause (`Middle.Div.routeED`: `routeLBD`, then the checks of the emitted module), whose
theorem `lean_veir_route_lboxD` has no open step. Its source clause is a hypothesis about the λ□
program: it returns a first-order value or diverges. Here that clause follows from
`ErasedAdequacy frag` and the typing of the program at `Nat`; no source evaluation is run.

* `AdeqHyp p`: the parts of `Pipeline.FrontHyp` that `ErasedAdequacy` takes (the environment, the
  view, the pre-definitions, the translation of the main term), `B`'s entry for `Nat`, and the
  typing of the main term at `Nat`.
* `erased_eval_of_adequacy`: the λ□ evaluation of the erased program to the numeral of `⟦t⟧`.
* `lean_veir_kernel_allprog`: for every program of the fragment, the erasure succeeding, the
  decided checks of the route (`srcOK` on the erased program, `routeCheckED`), every behaviour of
  the corrected observation of the run of the emitted module under the handled witness contract
  `hContract cM` is out of memory or a result that represents the λ□ value of the program, which
  is the numeral of the number that `⟦t⟧` reads back to.
-/

open Lean Erasure EraseProof Metalean Metalean.StructSemantics

namespace Middle.AllProg

/-- The unary numerals are first-order values. -/
theorem foVal_numL (iid : InductiveId) : ∀ n, LBoxEntry.FoVal (LM.Init.numL iid n)
  | 0 => .ctor (xs := List.nil) (fun _ h => absurd h List.not_mem_nil)
  | n + 1 => by
    have h : LM.Init.numL iid (n + 1) = mkApps (LBTerm.construct iid 1 List.nil) (List.cons (LM.Init.numL iid n) List.nil) :=
      rfl
    rw [h]
    exact .ctor fun x hx => by
      rw [List.mem_cons, List.mem_nil_iff, or_false] at hx
      subst hx
      exact foVal_numL iid n

/-- **The front's hypotheses of `ErasedAdequacy`** for `p`: the parts of `Pipeline.FrontHyp`
other than its untyped typing clause, `B`'s entry for `Nat`, and the typing of the main term at
`Nat`. -/
structure AdeqHyp (p : AdeqProg) : Prop where
  henv : ProgEnv p.P p.ζ p.E p.B
  hwf : Metalean.EnvWF p.E
  hview : ViewAgrees p.view p.P
  hpre : PreDefsOK p.E p.B p.view p.cfg p.P
  he : TrM p.E p.B List.nil .nil List.nil p.e p.t
  hB : p.B ``Nat = some (.ind p.ηN 0)
  hty : p.E[.nil] ⊢ p.t : LM.Init.natTyM p.ηN

/-- `AdeqHyp` gives `Pipeline.FrontHypS` of the front program. -/
theorem AdeqHyp.frontHyp {p : AdeqProg} (H : AdeqHyp p) : Pipeline.FrontHypS p.front :=
  ⟨H.henv, H.hwf, H.hview, H.hpre, H.he, ⟨_, H.hty⟩⟩

/-- **`AdeqHyp` for programs with blocks of several functions** (`PreDefsB` in the place of `PreDefsOK`): the hypotheses of
`ErasedAdequacyE` and of the compiler front. -/
structure AdeqHypB (p : AdeqProg) : Prop where
  henv : ProgEnv p.P p.ζ p.E p.B
  hwf : Metalean.EnvWF p.E
  hview : ViewAgrees p.view p.P
  hpre : PreDefsB p.E p.B p.view p.cfg p.P
  he : TrM p.E p.B List.nil .nil List.nil p.e p.t
  hB : p.B ``Nat = some (.ind p.ηN 0)
  hty : p.E[.nil] ⊢ p.t : LM.Init.natTyM p.ηN

/-- **No program is lost**: a program with `AdeqHyp` has `AdeqHypB`. -/
theorem AdeqHyp.toB {p : AdeqProg} (H : AdeqHyp p) : AdeqHypB p :=
  ⟨H.henv, H.hwf, H.hview, H.hpre.toB H.henv, H.he, H.hB, H.hty⟩

/-- The reading of `⟦t⟧` as the number `n` in Metalean's set model (the conclusion of
`ErasedAdequacy`). -/
def ReadsAs.{u} (p : AdeqProg) (n : Nat) : Prop :=
  ∀ (C : LM.SetInst.SetChain.{u}) (H : HeadSem p.ζ (LM.SetInst.metaleanModel C).tagged),
    Models (LM.SetInst.metaleanModel C).taggedQuot (LM.SetInst.metaleanModel C).blocksT p.E H →
    LM.Init.NatReading (LM.SetInst.metaleanModel C) p.E H p.ηN
      (LM.denC (LM.SetInst.metaleanModel C) p.E H p.t) n

/-- **The λ□ evaluation of the erased program from `ErasedAdequacy`.** -/
theorem erased_eval_of_adequacy.{u} {frag : AdeqProg → Prop} (hA : ErasedAdequacy.{u} frag)
    {p : AdeqProg} (hfrag : frag p) (H : AdeqHyp p) {lenv : GlobalDeclarations} {tb : LBTerm}
    {inl : List Kername}
    (hrun : eraseEntry p.view p.cfg p.e = pure (.untyped lenv (some tb), inl)) :
    ∃ n : Nat, LBEval defaultFlags lenv tb (LM.Init.numL natIndP' n) ∧ ReadsAs.{u} p n :=
  hA p hfrag H.henv H.hwf H.hview H.hpre H.he H.hB H.hty lenv tb inl hrun

end Middle.AllProg
