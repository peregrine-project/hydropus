import Pipeline.Front
import LM.Init.Numeral
import LM.Metalean.Instance

open Metalean.OldSet

/-!
# The adequacy statement of the erased program

`ErasedAdequacy frag` replaces the hypothesis of erasure correctness that the source program
evaluates to a value in the composites of `Middle.AllProg`. It is stated for the programs of
a fragment `frag` (a predicate on `AdeqProg`), so that it can be proved for a fragment and widened.

For a program `p` of the fragment: `P` is the Lean form of the well-formed Metalean environment `E`
(`ProgEnv`), the view and the pre-definitions agree with `P`, the closed Lean term `e` translates
to the Metalean term `t` (`TrM`), `t` has type `Nat` (the inductive at the head `ηN`, which is
`B`'s entry for `Nat`), and the erasure of `e` succeeds with main term `tb` in the environment
`lenv`. The conclusion: there is a number `n` such that `tb` evaluates in λ□ to the unary numeral
`numL natIndP' n`, and `n` is the number that `⟦t⟧` reads back to in Metalean's set model
(`metaleanModel C`, for every universe chain `C` and every model `H` of `E`), as
`NatReading` (`LM/Init/NatValue.lean`) states it.

The statement concerns the erased program's evaluation `LBEval`, not the source's: Lean's source
is not canonical under `propext` and `Quot.sound` (an `Eq.rec` along them gives a closed term of
`Nat` that does not reduce), while in the erased program proofs are `□` and a case on `□` takes
its single branch.

This file only states `ErasedAdequacy`.
-/

open Lean Erasure EraseProof Metalean Metalean.StructSemantics

namespace Middle.AllProg

/-- The λ□ name of `Nat`: the first inductive of the block whose only name is `Nat`. -/
def natIndP' : InductiveId := { mutualBlockName := mutualBlockKername [``Nat], idx := 0 }

/-- A closed Lean term with the context of the erasure theorems and the head of `Nat`. -/
structure AdeqProg where
  P : List ConstantInfo
  ζ : Metalean.Sigs
  E : Metalean.Env ζ
  B : Binds ζ
  view : EnvView
  cfg : ErasureConfig
  e : Lean.Expr
  t : Metalean.Expr ζ 0 0
  ηN : Metalean.Head ζ (.inductive natSig)

/-- The front program of `p` (no level parameters). -/
def AdeqProg.front (p : AdeqProg) : Pipeline.FrontProg :=
  ⟨p.P, p.ζ, p.E, p.B, p.view, p.cfg, List.nil, p.e, p.t⟩

/-- **The adequacy of the erased program** for the programs of the fragment `frag`: a closed term
of type `Nat` whose erasure succeeds evaluates in λ□ to the unary numeral of the number its
denotation in Metalean's set model reads back to. -/
def ErasedAdequacy.{u} (frag : AdeqProg → Prop) : Prop :=
  ∀ p : AdeqProg, frag p →
    ProgEnv p.P p.ζ p.E p.B → Metalean.EnvWF p.E → ViewAgrees p.view p.P →
    PreDefsOK p.E p.B p.view p.cfg p.P → TrM p.E p.B List.nil .nil List.nil p.e p.t →
    p.B ``Nat = some (.ind p.ηN 0) →
    p.E[.nil] ⊢ p.t : LM.Init.natTyM p.ηN →
    ∀ (lenv : GlobalDeclarations) (tb : LBTerm) (inl : List Kername),
      eraseEntry p.view p.cfg p.e = pure (.untyped lenv (some tb), inl) →
      ∃ n : Nat, LBEval defaultFlags lenv tb (LM.Init.numL natIndP' n) ∧
        ∀ (C : LM.SetInst.SetChain.{u}) (H : HeadSem p.ζ (LM.SetInst.metaleanModel C).tagged),
          Models (LM.SetInst.metaleanModel C).taggedQuot (LM.SetInst.metaleanModel C).blocksT
            p.E H →
          LM.Init.NatReading (LM.SetInst.metaleanModel C) p.E H p.ηN
            (LM.denC (LM.SetInst.metaleanModel C) p.E H p.t) n

end Middle.AllProg
