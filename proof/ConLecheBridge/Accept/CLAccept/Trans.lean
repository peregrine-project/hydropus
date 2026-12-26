import CLAccept.Install.RulesG.Rel
import MetaleanExt.Compat.Typing.Inversion
import MetaleanExt.Compat.Metatheory.Unique
import MetaleanExt.Compat.Metatheory.Injectivity
import MetaleanExt.Compat.Metatheory.SubjectReduction
import Metalean.Typing.Inversion
import CLAccept.Carve.Trans

/-!
# The translation of con-leche's terms into Metalean's

con-leche's checker works on locally nameless terms: a binder is opened with `.fvar d ty` at
depth `d`, where `d` counts the binders opened so far, so an `fvar` index is a de Bruijn *level*.
Metalean's variables are de Bruijn levels too (`Var n = Fin n`, the newest variable is
`Fin.last n`). So the translation sends `.fvar i _` to `.var i`, and a loose `.bvar j` of a term
that lies under `n - d` binders not yet opened to `.var (n - 1 - j)`.

`TrX B lps d n e x`: the con-leche term `e`, whose free variables are `fvar 0 … fvar (d-1)` and
whose loose bound variables are below `n - d`, is the Metalean term `x : Expr ζ lps.ℓ n`.
Constants and literals are read through `B`, which gives each con-leche name a closed Metalean head term,
polymorphic in its universe levels (`CHead`): `.const η` for a definition, axiom or theorem;
the closed η-expanded former, constructor or recursor term for an inductive head (group 2).
Level parameters are read through `lps` (the declaration's level parameter names).

A `let` is translated with its value inlined into its body (`.letE T' v' (b'.inst v').wk`), as
lean-to-lambdabox's `TrM` translates it (`ML Frontend/Translate.lean:337-340`); its type and value
are kept, so Metalean's `zeta` reduces it to the inlined body.

`TrX` does not read the types the `fvar`s carry; they enter through `FvTys` (every `fvar i ty`
occurring in a term has `ty = tys i`), and the context correspondence (`CtxOK`, `Statement.lean`).
-/
