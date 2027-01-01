import Hydropus.IO.Total
import Hydropus.IO.AlgebraEnv

/-!
# Programs with input and output against an environment, from one check of the program

`tree_correct_env` (`AlgebraCorrect.lean`) with the class `InKit` in place of the premise on the evaluator of the source: see `kit_total`.
-/

open Lean Lean.Compiler.LCNF
open Metalean (Sigs Head)
open EraseProof (Binds)
open EraseProof.Test.NVL (nSig)
open Middle.FrontProg.Closed (FrontSrc)
open NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach

namespace Hydropus.IO

universe u

/-- **`tree_correct_env` from one check of the program.** `T` is a tree in Lean, and a standard environment of the declarations knows its operations and results for the
source, by computation or by a proof (`hT`, at every list). For every environment `e` and every start state, the module at the responses of the run of `T` against `e` performs
the operations of this run and gives its result, or an operation of the model fails.

`e₀` is the term as it was written, and `src.e` the term after the replacements by `@[csimp]` theorems, equal in the environment (`EqObs`); without them it is `src.e`.
`hT` remains a premise: it links a tree of the logic in which this theorem is stated to a term of the environment. -/
theorem tree_correct_env_total {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {src : FrontSrc}
    {ds : Array (Decl .impure)} {o : Output} (hbox : boxB src = true) {P : List ConstantInfo} (hcl : InKit P src)
    (hp : kernelPure c.route.box src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)    {ζ : Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)} (S : StdEnv P E B ηN) (T : Tree) {e₀ : Lean.Expr}
    (hT : ∀ rs, Trace (EqObs E B ηN e₀ src.e) .start rs (T.trace rs).1 (T.trace rs).2)
    (σ : Type) (e : Env σ) (s : σ) (hs : SmallTrace (T.play e s).responses (T.play e s).ops (some (T.play e s).result)) :
    o.Runs c (fun call => drive call (T.play e s).responses) (KitFreed (T.play e s).ops (some (T.play e s).result)) := by
  obtain ⟨ops, res, -, H, R⟩ := kit_total.{u} hm hi hbox hcl hp ho hb (T.play e s).responses
  obtain ⟨rfl, rfl⟩ := H S e₀ _ _ (T.forall_env (fun rs out => Trace (EqObs E B ηN e₀ src.e) .start rs out.1 out.2) hT e s)
  exact R hs

end Hydropus.IO
