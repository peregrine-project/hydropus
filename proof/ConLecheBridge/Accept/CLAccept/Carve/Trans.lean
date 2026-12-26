import CLAccept.Carve.Install.RulesG.Rel
import MetaleanExt.Compat.Typing.Inversion
import MetaleanExt.Compat.Metatheory.Unique
import MetaleanExt.Compat.Metatheory.Injectivity
import MetaleanExt.Compat.Metatheory.SubjectReduction
import Metalean.Typing.Inversion
import CLAccept.Carve.MathlibBase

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
the closed η-expanded former, constructor or recursor term for an inductive head.
Level parameters are read through `lps` (the declaration's level parameter names).

A `let` is translated with its value inlined into its body (`.letE T' v' (b'.inst v').wk`), as
lean-to-lambdabox's `TrM` translates it (`ML Frontend/Translate.lean:337-340`); its type and value
are kept, so Metalean's `zeta` reduces it to the inlined body.

`TrX` does not read the types the `fvar`s carry; they enter through `FvTys` (every `fvar i ty`
occurring in a term has `ty = tys i`), and the context correspondence (`CtxOK`, `Statement.lean`).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Subst Ren)

abbrev CExpr := ConLeche.Expr
abbrev CLevel := ConLeche.Level
abbrev CName := ConLeche.Name

/-! ## Levels -/

/-- A level context: `ℓ` Metalean level parameters, read off con-leche's parameter names. -/
structure LvCtx where
  ℓ : Nat
  idx : CName → Option (Fin ℓ)

/-- The level context of a list of names (a name reads its first occurrence). -/
def LvCtx.ofNames (lps : List CName) : LvCtx := ⟨lps.length, lps.finIdxOf?⟩

/-- con-leche's level, with parameters read by `lps`, as a Metalean level. -/
def TrL (lps : LvCtx) : CLevel → Option (Metalean.Level lps.ℓ)
  | .zero => some .zero
  | .succ u => (TrL lps u).map .succ
  | .max a b => do pure (.max (← TrL lps a) (← TrL lps b))
  | .imax a b => do pure (.imax (← TrL lps a) (← TrL lps b))
  | .param n => (lps.idx n).map .param

/-- A list of levels as a Metalean level vector of length `k`. -/
def TrLs (lps : LvCtx) (us : List CLevel) (k : Nat) :
    Option (Fin k → Metalean.Level lps.ℓ) := do
  let ls ← us.mapM (TrL lps)
  if h : ls.length = k then some fun i => ls[i.val]'(by omega) else none

/-- A con-leche constant's Metalean head: a closed term in its `nl` universe levels. -/
structure CHead (ζ : Sigs) where
  nl : Nat
  term : ∀ {ℓ : Nat}, (Fin nl → Metalean.Level ℓ) → Metalean.Expr ζ ℓ 0
  /-- The head is natural in its levels (as `.const η` is, `Metalean.Expr.inst_const`). -/
  term_inst : ∀ {ℓ ℓ' : Nat} (ls : Fin nl → Metalean.Level ℓ)
      (σ : Metalean.Param ℓ → Metalean.Level ℓ'), (term ls){σ} = term fun i => (ls i){σ}

/-- A closed, level-free Metalean term (the translation of a literal). -/
structure LitHead (ζ : Sigs) where
  term : ∀ {ℓ : Nat}, Metalean.Expr ζ ℓ 0
  /-- The term mentions no level parameter. -/
  term_inst : ∀ {ℓ ℓ' : Nat} (σ : Metalean.Param ℓ → Metalean.Level ℓ'),
      (term (ℓ := ℓ)){σ} = term

/-- A structure's Metalean head: the block `I` of the inductive head `η`, the
structure's sort and constructor, and `I.IsStructure s c`. A con-leche projection `.proj S i e`
is read as the structure's recursor (`Inductive.IsStructure.projTerm`); that the block is the
environment's (`(E.get η).block = I`) is the invariant `ProjB` (`Proj/Defs.lean`). -/
structure SHead (ζ : Sigs) where
  ι : Metalean.IndSig
  η : Head ζ (.inductive ι)
  I : Metalean.Inductive ζ ι
  s : Fin ι.nsorts
  c : Fin (ι.nctors s)
  hst : I.IsStructure s c

/-- The binding of con-leche's names and literals, and of structure names to their
structure heads, which the projection clause reads. -/
structure CBinds (ζ : Sigs) where
  const : CName → Option (CHead ζ)
  lit : ConLeche.Literal → Option (LitHead ζ)
  proj : CName → Option (SHead ζ) := fun _ => none

/-! ## Terms -/

/-- `TrX B lps d n e x`: see the module docstring. -/
inductive TrX {ζ : Sigs} (B : CBinds ζ) (lps : LvCtx) (d : Nat) :
    (n : Nat) → CExpr → Metalean.Expr ζ lps.ℓ n → Prop
  | fvar {n i : Nat} {ty : CExpr} (h : i < d) (hn : d ≤ n) :
      TrX B lps d n (.fvar i ty) (.var ⟨i, by omega⟩)
  | bvar {n j : Nat} (h : d + j < n) :
      TrX B lps d n (.bvar j) (.var ⟨n - 1 - j, by omega⟩)
  | sort {n : Nat} {u : CLevel} {l : Metalean.Level lps.ℓ} (hn : d ≤ n) :
      TrL lps u = some l → TrX B lps d n (.sort u) (.sort l)
  | const {n : Nat} {c : CName} {us : List CLevel} {h : CHead ζ}
      {ls : Fin h.nl → Metalean.Level lps.ℓ} (hn : d ≤ n) :
      B.const c = some h → TrLs lps us h.nl = some ls →
      TrX B lps d n (.const c us) (h.term ls).wkClosed
  | lit {n : Nat} {l : ConLeche.Literal} {h : LitHead ζ} (hn : d ≤ n) :
      B.lit l = some h → TrX B lps d n (.lit l) (h.term (ℓ := lps.ℓ)).wkClosed
  | app {n : Nat} {f a : CExpr} {f' a' : Metalean.Expr ζ lps.ℓ n} :
      TrX B lps d n f f' → TrX B lps d n a a' → TrX B lps d n (.app f a) (.app f' a')
  | lam {n : Nat} {A b : CExpr} {A' : Metalean.Expr ζ lps.ℓ n}
      {b' : Metalean.Expr ζ lps.ℓ (n + 1)} :
      TrX B lps d n A A' → TrX B lps d (n + 1) b b' → TrX B lps d n (.lam A b) (.lam A' b')
  | forallE {n : Nat} {A b : CExpr} {A' : Metalean.Expr ζ lps.ℓ n}
      {b' : Metalean.Expr ζ lps.ℓ (n + 1)} :
      TrX B lps d n A A' → TrX B lps d (n + 1) b b' →
      TrX B lps d n (.forallE A b) (.forallE A' b')
  | letE {n : Nat} {T v b : CExpr} {T' v' : Metalean.Expr ζ lps.ℓ n}
      {b' : Metalean.Expr ζ lps.ℓ (n + 1)} :
      TrX B lps d n T T' → TrX B lps d n v v' → TrX B lps d (n + 1) b b' →
      TrX B lps d n (.letE T v b) (.letE T' v' (b'.inst v').wk)
  /-- A projection of a bound structure: the structure's recursor
  (`IsStructure.projTerm`) at any levels `ls` and parameters `ps`. The motives ask the
  translation typed, which fixes `ls` and fixes `ps` up to conversion (`recr_inv`,
  `Defeq.ind_inj`; `Proj/PEq.lean`), as `TypedExt` does for `TrM.projStruct`. -/
  | proj {n : Nat} {S : CName} {i : Nat} {e : CExpr} {h : SHead ζ}
      {ls : Fin h.ι.nlevels → Metalean.Level lps.ℓ}
      {ps : Fin h.ι.nparams → Metalean.Expr ζ lps.ℓ n} {m : Metalean.Expr ζ lps.ℓ n}
      (hi : i < (h.ι.ctors h.s h.c).nfields) :
      B.proj S = some h → TrX B lps d n e m →
      TrX B lps d n (.proj S i e) (h.hst.projTerm h.η ls ps ⟨i, hi⟩ m)

/-- Every `fvar i ty` occurring in a term (not inside the types `fvar`s carry) is below `d` and
carries `tys i`. -/
def FvTys (tys : Nat → CExpr) (d : Nat) : CExpr → Prop
  | .fvar i ty => i < d ∧ ty = tys i
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .app f a => FvTys tys d f ∧ FvTys tys d a
  | .lam A b | .forallE A b => FvTys tys d A ∧ FvTys tys d b
  | .letE T v b => FvTys tys d T ∧ FvTys tys d v ∧ FvTys tys d b
  | .proj _ _ e => FvTys tys d e

variable {ζ : Sigs} {B : CBinds ζ} {lps : LvCtx}

/-- A con-leche term without projections. -/
def NoProj : CExpr → Prop
  | .proj _ _ _ => False
  | .app f a => NoProj f ∧ NoProj a
  | .lam A b => NoProj A ∧ NoProj b
  | .forallE A b => NoProj A ∧ NoProj b
  | .letE T v b => NoProj T ∧ NoProj v ∧ NoProj b
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => True

theorem noProj_natLitToConstructor (k : Nat) : NoProj (ConLeche.natLitToConstructor k) := by
  cases k <;> exact (by simp [ConLeche.natLitToConstructor, NoProj])

theorem noProj_instantiate1 {a : CExpr} (ha : NoProj a) :
    ∀ {e : CExpr} {k : Nat}, NoProj e → NoProj (e.instantiate1 a k)
  | .bvar i, k, _ => by
    simp only [ConLeche.Expr.instantiate1]
    split
    · exact ha
    · split <;> trivial
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => trivial
  | .app _ _, _, h => ⟨noProj_instantiate1 ha h.1, noProj_instantiate1 ha h.2⟩
  | .lam _ _, _, h => ⟨noProj_instantiate1 ha h.1, noProj_instantiate1 ha h.2⟩
  | .forallE _ _, _, h => ⟨noProj_instantiate1 ha h.1, noProj_instantiate1 ha h.2⟩
  | .letE _ _ _, _, h =>
    ⟨noProj_instantiate1 ha h.1, noProj_instantiate1 ha h.2.1, noProj_instantiate1 ha h.2.2⟩
  | .proj _ _ _, _, h => h.elim

namespace TrX

theorem le {d n : Nat} {e : CExpr} {x : Metalean.Expr ζ lps.ℓ n}
    (h : TrX B lps d n e x) : d ≤ n := by
  induction h <;> omega

/-- **The translation of a term without projections is a function** (a projection's
parameters are data of the clause, `TrX.proj`; two translations of a term with projections are
convertible when typed, `Proj/PEq.lean`). -/
theorem det_np {d n : Nat} {e : CExpr} {x y : Metalean.Expr ζ lps.ℓ n} (hnp : NoProj e)
    (hx : TrX B lps d n e x) (hy : TrX B lps d n e y) : x = y := by
  induction hx with
  | fvar => cases hy; rfl
  | bvar => cases hy; rfl
  | sort _ hl => cases hy with | sort _ hl' => rw [hl] at hl'; cases hl'; rfl
  | const _ hB hls =>
    cases hy with
    | const _ hB' hls' =>
      rw [hB] at hB'; cases hB'; rw [hls] at hls'; cases hls'; rfl
  | lit _ hB => cases hy with | lit _ hB' => rw [hB] at hB'; cases hB'; rfl
  | app _ _ ihf iha => cases hy with | app hf ha => rw [ihf hnp.1 hf, iha hnp.2 ha]
  | lam _ _ ihA ihb => cases hy with | lam hA hb => rw [ihA hnp.1 hA, ihb hnp.2 hb]
  | forallE _ _ ihA ihb => cases hy with | forallE hA hb => rw [ihA hnp.1 hA, ihb hnp.2 hb]
  | letE _ _ _ ihT ihv ihb =>
    cases hy with | letE hT hv hb => rw [ihT hnp.1 hT, ihv hnp.2.1 hv, ihb hnp.2.2 hb]
  | proj => exact hnp.elim

end TrX

end CLAccept
