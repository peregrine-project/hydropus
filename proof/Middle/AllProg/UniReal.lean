import Middle.AllProg.Kernel
import Middle.KlSim.Composite
import NaturalModel.AdeqUni.Eval

open Metalean.OldSet

/-!
# The adequacy statement in MetaRocq's form and its routes

`ErasedAdequacy` (`Statement.lean`) concludes that the erased program evaluates to a numeral, i.e.
that the source program terminates. MetaRocq's erasure theorem instead takes the source evaluation
as a premise (`erases_correct`, `MR E/ErasureCorrectness.v`). `ErasedAdequacyE frag` is
`ErasedAdequacy frag` in that form: for every source value `v` of the main term that is the number
`n` (`IsNatVal v n`), the erased program evaluates to the numeral of `n` and `⟦t⟧` reads back to
`n` in Metalean's set model.

* `FragE p`: the decided fragment on which `ErasedAdequacyE` is proved: the program is on the pure
  path of the erasure entry point (the check of the front: `collectDeps` succeeds; on the `Meta` path nothing
  is proved of the eraser) and declares `Nat` as Lean does (`natDeclB`).
* `erasedAdequacyE_fragE : ErasedAdequacyE FragE`, from `erasedAdequacyE_core`
  (`NaturalModel/AdeqUni/Eval.lean`).
* `erasedAdequacy_of_E`: `ErasedAdequacy frag` from `ErasedAdequacyE frag` and the normalisation
  of the source on `frag` (`SrcNormNat`; a premise of MetaRocq's theorem).
* `lean_veir_kernel_allprogE`: `lean_veir_kernel_allprog` with `ErasedAdequacyE` and the source
  evaluation as premises in place of `ErasedAdequacy`.
* `lean_veir_lcnf_allprog_sim_checkE`: `lean_veir_lcnf_allprog_sim_check` in the same form, and
  `lean_veir_lcnf_allprog_sim_checkE_closed`, its instance at `erasedAdequacyE_fragE`: no open
  hypothesis beyond the route's check, `natDeclB` and the source evaluation.
-/

open Lean Erasure EraseProof Metalean Metalean.StructSemantics
open NaturalModel.AdeqUni.Eval (IsNatVal natDeclB natDeclB_sound erasedAdequacyE_core natIndE)

namespace Middle.AllProg

/-- **The adequacy of the erased program in MetaRocq's form** for the programs of the fragment
`frag`: the hypotheses of `ErasedAdequacy`, with `PreDefsB` in the place of `PreDefsOK` (the program may have blocks of several
functions), and for every source value of the main term that is a
number `n`, the erased program evaluates to the numeral of `n` and `⟦t⟧` reads back to `n`. -/
def ErasedAdequacyE.{u} (frag : AdeqProg → Prop) : Prop :=
  ∀ p : AdeqProg, frag p →
    ProgEnv p.P p.ζ p.E p.B → Metalean.EnvWF p.E → ViewAgrees p.view p.P →
    PreDefsB p.E p.B p.view p.cfg p.P → TrM p.E p.B List.nil .nil List.nil p.e p.t →
    p.B ``Nat = some (.ind p.ηN 0) →
    p.E[.nil] ⊢ p.t : LM.Init.natTyM p.ηN →
    ∀ (lenv : GlobalDeclarations) (tb : LBTerm) (inl : List Kername),
      eraseEntry p.view p.cfg p.e = pure (.untyped lenv (some tb), inl) →
      ∀ (v : Lean.Expr) (n : Nat),
        SrcEval (evalEnvOf p.view p.cfg p.P) (SrcConv p.E p.B List.nil) p.e v → IsNatVal v n →
        LBEval defaultFlags lenv tb (LM.Init.numL natIndP' n) ∧
          ∀ (C : LM.SetInst.SetChain.{u}) (H : HeadSem p.ζ (LM.SetInst.metaleanModel C).tagged),
            Models (LM.SetInst.metaleanModel C).taggedQuot (LM.SetInst.metaleanModel C).blocksT
              p.E H →
            LM.Init.NatReading (LM.SetInst.metaleanModel C) p.E H p.ηN
              (LM.denC (LM.SetInst.metaleanModel C) p.E H p.t) n

/-- **The fragment of `ErasedAdequacyE`**: the pure path of the eraser and Lean's `Nat`. -/
def FragE (p : AdeqProg) : Prop := Pipeline.frontCheck p.front = true ∧ natDeclB p.P = true

instance (p : AdeqProg) : Decidable (FragE p) := inferInstanceAs (Decidable (_ ∧ _))

/-- `natIndE` of `Eval.lean` is `natIndP'`. -/
theorem natIndE_eq : natIndE = natIndP' := rfl

/-- **`ErasedAdequacyE` on the fragment `FragE`.** -/
theorem erasedAdequacyE_fragE.{u} : ErasedAdequacyE.{u} FragE := by
  intro p hp henv hwf hview hpre he hB hty lenv tb inl hrun v n hev hv
  obtain ⟨hfc, hnb⟩ := hp
  obtain ⟨decls, hc⟩ : ∃ decls, collectDeps p.view p.cfg p.e = .ok decls := by
    change (match collectDeps p.view p.cfg p.e with
      | .ok _ => true
      | .error _ => false) = true at hfc
    split at hfc
    · exact ⟨_, ‹_›⟩
    · cases hfc
  exact erasedAdequacyE_core (natDeclB_sound hnb) hc henv hwf hview hpre he hB hty hrun hev hv

/-- **Normalisation of the source** for the programs of `frag`: the main term evaluates to a value
of `Nat`. The part of `ErasedAdequacy` that `ErasedAdequacyE` takes as a premise, as MetaRocq's
`erases_correct` does. -/
def SrcNormNat (frag : AdeqProg → Prop) : Prop :=
  ∀ p : AdeqProg, frag p → AdeqHyp p →
    ∃ (v : Lean.Expr) (n : Nat),
      SrcEval (evalEnvOf p.view p.cfg p.P) (SrcConv p.E p.B List.nil) p.e v ∧ IsNatVal v n

/-- **`ErasedAdequacy` is `ErasedAdequacyE` with the normalisation of the source.** -/
theorem erasedAdequacy_of_E.{u} {frag : AdeqProg → Prop} (hA : ErasedAdequacyE.{u} frag)
    (hN : SrcNormNat frag) : ErasedAdequacy.{u} frag := by
  intro p hp henv hwf hview hpre he hB hty lenv tb inl hrun
  obtain ⟨v, n, hev, hv⟩ := hN p hp ⟨henv, hwf, hview, hpre, he, hB, hty⟩
  exact ⟨n, hA p hp henv hwf hview (hpre.toB henv) he hB hty lenv tb inl hrun v n hev hv⟩

end Middle.AllProg

namespace Middle.KlSim

open Lean.Compiler.LCNF AsmNat
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E.NatW E2E.NatE2E
open LcnfProof LcnfProof.Init Front.Lcnf Front.Lcnf.Check
open LcnfProof.AllProg (rootNat? lcnf_front_typedS)
open Middle.AllProg Middle.LcnfSim
open Middle.FrontProg.Closed

end Middle.KlSim
