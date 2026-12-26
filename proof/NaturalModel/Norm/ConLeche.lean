import NaturalModel.Norm.Statements
import CLAccept.Accept

/-!
# Completeness of con-leche's checker on NF-A (statement)

`ConLecheCompleteNFAStatement`: if con-leche's verified checker (`checkDecls .verified`) accepts
a stream `ds` with the environment `env`, and the Metalean environment `E` corresponds to `env`
under the acceptance bridge (`CLAccept.EnvCorr`), then every definition whose type and value
translate (`TrX`) to `t`, `e` such that `E` extended by `def t e` is a well-formed NF-A
environment, under a fresh name, is accepted after `ds` with a large enough con-leche `maxNatSize`
(the checker's only size parameter). It is the converse of the acceptance theorem of `CLAccept` on
definitions, restricted to NF-A. `Norm3ConLecheComplete.lean` shows that this statement is false
and states restatements of it.

`conLecheCompleteNFA_hyps_nil` shows that the hypotheses on the base are met by the empty stream.
-/

namespace NaturalModel.Norm

open Metalean

/-- **ConLecheCompleteNFAStatement**. -/
def ConLecheCompleteNFAStatement : Prop :=
  ∀ (pins : List ConLeche.NatOpPinSet) (N : Nat) (ds : List ConLeche.Declaration)
    (env : ConLeche.Env) {ζ : Sigs} (E : Env ζ) (B : CLAccept.CBinds ζ)
    (cv : ConLeche.ConstantVal) (value : ConLeche.Expr) (hint : ConLeche.ReducibilityHint)
    (t e : Expr ζ cv.levelParams.length 0),
    ConLeche.Cached.checkDecls .verified pins N ds.toArray = .ok env →
    (∀ lps, CLAccept.EnvCorr E B lps env) →
    NFAEnv (E.snoc (.def t e)) → EnvWF (E.snoc (.def t e)) →
    CLAccept.TrX B (.ofNames cv.levelParams) 0 0 cv.type t →
    CLAccept.TrX B (.ofNames cv.levelParams) 0 0 value e →
    env.find? cv.name = none →
    ∃ (N' : Nat) (env' : ConLeche.Env),
      ConLeche.Cached.checkDecls .verified pins N' (ds ++ [ConLeche.Declaration.defnDecl cv value hint]).toArray =
        .ok env'

/-- The base hypotheses hold for the empty stream: the empty Metalean environment corresponds
to con-leche's empty environment. -/
theorem conLecheCompleteNFA_hyps_nil (lps : CLAccept.LvCtx) :
    CLAccept.EnvCorr (Env.nil : Env .nil) (CLAccept.CBinds.empty .nil) lps ConLeche.Env.empty ∧
      NFAEnv (Env.nil : Env .nil) :=
  ⟨CLAccept.envCorr_empty lps, .nil⟩

/-- The checker accepts the empty stream. -/
theorem checkDecls_nil (pins : List ConLeche.NatOpPinSet) (N : Nat) :
    ∃ env, ConLeche.Cached.checkDecls .verified pins N ([] : List ConLeche.Declaration).toArray =
      .ok env := ⟨_, rfl⟩

end NaturalModel.Norm
