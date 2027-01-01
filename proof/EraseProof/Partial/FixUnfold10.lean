import EraseProof.Partial.FixEval10
import EraseProof.Partial.Tail5

/-!
# The unfolding of the `constFix` fixpoint erases the pre-definition

The `constFix` rule of the erasure relation erases a δ-recursive constant `c` to the fixpoint `F = fix (fixDefs ms) i` of its
block, whose bodies erase the pre-definitions with fix variables for the recursive calls (`vfix` locals). The unfolding of `F`
(`cunfoldFix`) is the body of `c` with the fixpoints of the members for the fix variables, and that is an erasure of the
pre-definition in the empty context (`SimRecPre.BlockErases.start`, MetaRocq's `erases_subst0` for the unfolding of `tFix`):
`constFix_unfold10`. So the simulation of the pre-definition's run after a `deltaRec` step needs no fix-variable locals: it is the
fundamental lemma's motive at the closed erasure of the pre-definition.

Counterpart: MetaRocq's `erases_subst0` (`MR E/ESubstitution.v:612`) at the unfolding of `tFix`.
-/

open Lean Erasure
open Metalean (Defeq EnvWF TypeEq WHRed)

namespace EraseProof.Partial

open SimRecPre TrApps

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name}

/-- **The unfolding of the `constFix` fixpoint is an erasure of the pre-definition** (in the
empty context, closed), with erased dependencies when the fixpoint has them. -/
theorem constFix_unfold10 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {d : DefinitionVal} {us : List Level} {pre : Lean.Expr} {ms : List (FixMember ζ lps.length)} {i : Nat}
    (hc : findDecl σ.decls c = some (.defnInfo d)) (hco : σ.casesOn? c = none)
    (hat : σ.isAtom c = false) (hax : σ.axiomatized (.defnInfo d) = false)
    (hrp : σ.recPre? (.defnInfo d) = some pre) (hBk : BlockErases E B lps σ d.levelParams us c ms i) :
    ∃ G, Erases E B lps σ .nil [] (Pure.instLevels d.levelParams us pre) G ∧ cunfoldFix (fixDefs ms) i = some (0, G) ∧
      (∀ {lenv : GlobalDeclarations}, ErasesDeps E B σ lenv (.fix (fixDefs ms) i) → ErasesDeps E B σ lenv G) ∧
      closedn 0 G = true :=
  hBk.start henv hE hsub hc hco hat hax hrp

end

end EraseProof.Partial
