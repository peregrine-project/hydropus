import LeanToLambdaBox.Erasure.Entry
import EraseProof.Target
import MetaleanExt.Compat.Syntax.Expr
import MetaleanExt.Compat.Syntax.Eligible
import Metalean.Typing.Defs
import Metalean.Typing.Env.Defs
import Metalean.Typing.TypeEq
import Metalean.Syntax.Structure
import MetaleanExt.Compat.Frontend.Translate
import CLAccept.Carve.LargeElim

/-!
# The definitions of the statements

The definitions that the statements about erasure use: the bridge between Lean terms and
declarations and Metalean terms and environments (`MBinding`, `Binds`, `TrLevel`, `MLCtx`, `SatTr`,
`TrM`, `SrcConv`, `ProgEnv`), the notions that the rules of source evaluation read (`EvalEnv`,
atoms, constructor values), erasability (`IsArity`, `IsErasable`, `ErasableS`), the closure
predicates (`ConstsIn`, `ConstAt`, `KernameInj`, `SubEnv`, `evalEnvOf`, `PreDefsOK`, `ViewAgrees`),
the conditions of the fragment (`PhaseIDecl`, `BlockNamesInj`, `ArityTypes`), and the side conditions
of the erasure relations (`Subsingleton`, `FieldsErasable`, `RecFixOf`, `ErasesInd`). The source
evaluation `SrcEvalM` and the erasure relation `ErasesM` are in `Pipeline/Spec/Machine.lean`; λ□
evaluation is in `EraseProof/Target.lean`.

The η-terms of the saturating rules are the translator's own total term builders
`Metalean.Frontend.{indTerm, ctorTerm, recrTerm, wrapCase, quotTerm}`, which are
trusted; check C6 exempts exactly what they reach.

Citations: `ML <file>:<line>` is a file of Metalean (`Metalean/`, commit `0146928`); `MR <file>`
is a file of MetaRocq (commit `4b201296`), `E/`, `P/`, `S/` standing for `erasure/theories/`,
`pcuic/theories/`, `safechecker/theories/`; `L4 <file>` is a file of `proof/` in the lean4lean
development that this one ports; MC is Sozeau et al.,
"Correct and Complete Type Checking and Certified Erasure for Coq, in Coq" (J. ACM 2025).
-/

open Lean Erasure
open Metalean (Defeq TypeEq IsType CtxWF)

namespace EraseProof

/-! ## 1. Names -/

/-- What a Lean name denotes in a Metalean environment: `Frontend.Binding`
(`ML Frontend/Table.lean:17`) with heads instead of positions. `order` is the constructor's
Metalean field order (`metaOrderOf`, `ML Frontend/Inductive.lean:135`), `orders` those of the
block's constructors. Reference: none (Lean's names vs Metalean's heads). -/
inductive MBinding (ζ : Metalean.Sigs) where
  | const {kind : Metalean.ConstKind} {nl : Nat} (η : Metalean.Head ζ (.const kind nl))
  | ind {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
  | ctor {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (c : Fin (ι.nctors s)) (order : List Nat)
  | recr {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (orders : List (List (List Nat)))
  | quot (η : Metalean.Head ζ .quot) (kind : Metalean.Export.QuotKind)

/-- The name table: `Frontend.Table` (`ML Frontend/Table.lean:26`) as a function. -/
abbrev Binds (ζ : Metalean.Sigs) := Name → Option (MBinding ζ)

/-- Bindings that need saturation (`translateSpecial`, `ML Frontend/Translate.lean:234`). -/
def MBinding.isSpecial {ζ : Metalean.Sigs} : MBinding ζ → Bool
  | .const _ => false
  | _ => true

/-- Weakening along one new entry (heads move by `Head.there`). -/
def MBinding.wk {ζ : Metalean.Sigs} {sig : Metalean.Sig} : MBinding ζ → MBinding (ζ.snoc sig)
  | .const η => .const η.there
  | .ind η s => .ind η.there s
  | .ctor η s c o => .ctor η.there s c o
  | .recr η s os => .recr η.there s os
  | .quot η k => .quot η.there k

/-- The table after one new entry, before its own names are bound. -/
def Binds.wk {ζ : Metalean.Sigs} {sig : Metalean.Sig} (B : Binds ζ) : Binds (ζ.snoc sig) :=
  fun n => (B n).map MBinding.wk

/-- Bind one name. -/
def Binds.set {ζ : Metalean.Sigs} (B : Binds ζ) (n : Name) (b : MBinding ζ) : Binds ζ :=
  fun m => if m = n then some b else B m

/-! ## 2. Levels -/

/-- `translateLevel` (`ML Frontend/Translate.lean:42`) on Lean levels; level metavariables do not
translate. -/
def TrLevel (lps : List Name) : Lean.Level → Option (Metalean.Level lps.length)
  | .zero => some .zero
  | .succ l => (TrLevel lps l).map .succ
  | .max a b => do pure (.max (← TrLevel lps a) (← TrLevel lps b))
  | .imax a b => do pure (.imax (← TrLevel lps a) (← TrLevel lps b))
  | .param n => (lps.finIdxOf? n).map .param
  | .mvar _ => none

/-- `translateLevels` (`ML Frontend/Translate.lean:52`). -/
def TrLevels (lps : List Name) (us : List Lean.Level) (k : Nat) :
    Option (Fin k → Metalean.Level lps.length) := do
  let ls ← us.mapM (TrLevel lps)
  if h : ls.length = k then some fun i => ls[i.val]'(by omega) else none

/-! ## 3. Local contexts -/

/-- What a Lean local denotes: a Metalean variable (λ/Π binder) or, for a `let`, its translated
value (the translator inlines lets, `ML Frontend/Translate.lean:339-342`; `Ctx` has no let
entries, `ML Syntax/Ctx.lean:20`), or, for the fix variable of a fixpoint body, the translation of
the constant it stands for. Reference: lean4lean
`VLocalDecl` (`L4 Typing/Basic.lean:19`), which has no entry for a fix variable. -/
inductive MLDecl (ζ : Metalean.Sigs) (ℓ n : Nat) where
  | vlam (v : Fin n)
  | vlet (val : Metalean.Expr ζ ℓ n)
  | vfix (val : Metalean.Expr ζ ℓ n)

/-- The Metalean term a local denotes. -/
def MLDecl.denote {ζ : Metalean.Sigs} {ℓ n : Nat} : MLDecl ζ ℓ n → Metalean.Expr ζ ℓ n
  | .vlam v => .var v
  | .vlet e => e
  | .vfix e => e

/-- Weakening by one new (last) Metalean variable. -/
def MLDecl.wk {ζ : Metalean.Sigs} {ℓ n : Nat} : MLDecl ζ ℓ n → MLDecl ζ ℓ (n + 1)
  | .vlam v => .vlam v.castSucc
  | .vlet e => .vlet e.wk
  | .vfix e => .vfix e.wk

/-- The constant translation a fix-variable local stands for. -/
def MLDecl.fixVal? {ζ : Metalean.Sigs} {ℓ n : Nat} : MLDecl ζ ℓ n → Option (Metalean.Expr ζ ℓ n)
  | .vfix e => some e
  | _ => none

/-- The locals of a Lean term, innermost first: bound variables (`none`) and the traversal's free
variables (`some x`). Reference: lean4lean `VLCtx` (`L4 Typing/Basic.lean`). -/
abbrev MLCtx (ζ : Metalean.Sigs) (ℓ n : Nat) := List (Option FVarId × MLDecl ζ ℓ n)

/-- Enter a λ/Π binder: every entry is weakened, the new local is the last variable. -/
def MLCtx.pushLam {ζ : Metalean.Sigs} {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) (x : Option FVarId) :
    MLCtx ζ ℓ (n + 1) :=
  (x, .vlam (Fin.last n)) :: Δ.map fun (y, d) => (y, d.wk)

/-- The denotation of the bound variable `i` (entries of free variables are skipped). -/
def MLCtx.findB {ζ : Metalean.Sigs} {ℓ n : Nat} : MLCtx ζ ℓ n → Nat → Option (Metalean.Expr ζ ℓ n)
  | [], _ => none
  | (none, d) :: _, 0 => some d.denote
  | (none, _) :: Δ, i + 1 => findB Δ i
  | (some _, _) :: Δ, i => findB Δ i

/-- The denotation of the free variable `x`. -/
def MLCtx.findF {ζ : Metalean.Sigs} {ℓ n : Nat} : MLCtx ζ ℓ n → FVarId → Option (Metalean.Expr ζ ℓ n)
  | [], _ => none
  | (some y, d) :: Δ, x => if y == x then some d.denote else findF Δ x
  | (none, _) :: Δ, x => findF Δ x

/-- The constant translation that the free variable `x` stands for, if its local is a fix
variable (`MLDecl.vfix`). -/
def MLCtx.findFix {ζ : Metalean.Sigs} {ℓ n : Nat} :
    MLCtx ζ ℓ n → FVarId → Option (Metalean.Expr ζ ℓ n)
  | [], _ => none
  | (some y, d) :: Δ, x => if y == x then d.fixVal? else findFix Δ x
  | (none, _) :: Δ, x => findFix Δ x

/-! ## 4. Nat literals (own copy of Metalean's) -/

/-- Shape of `Nat.zero` (copy of `ML Checker/Acceleration/Literal.lean:16`). -/
abbrev natZeroSig : Metalean.CtorSig 1 :=
  { nfields := 0, nrecFields := 0, recursiveArity := ![], recursiveTarget := ![] }

/-- Shape of `Nat.succ` (copy of `ML Checker/Acceleration/Literal.lean:22`). -/
abbrev natSuccSig : Metalean.CtorSig 1 :=
  { nfields := 0, nrecFields := 1, recursiveArity := ![0], recursiveTarget := ![0] }

/-- Shape of `Nat` (copy of `ML Checker/Acceleration/Literal.lean:28 Nat.sig`). -/
abbrev natSig : Metalean.IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nindices _ := 0
  nctors _ := 2
  ctors _
    | 0 => natZeroSig
    | 1 => natSuccSig

/-- The unary literal: copy of `Expr.natLit` (`ML Checker/Acceleration/Literal.lean:116`), what
Metalean's fast checker's `Denotes` relates `natLit k` to (`ML Checker/Fast/FExpr.lean:980`). -/
def natLitM {ζ : Metalean.Sigs} {ℓ n : Nat} (ηNat : Metalean.Head ζ (.inductive natSig)) :
    Nat → Metalean.Expr ζ ℓ n
  | 0 => .ctor ηNat 0 0 ![] ![] ![] ![]
  | k + 1 => .ctor ηNat 0 1 ![] ![] ![] ![natLitM ηNat k]

/-! ## 5. Terms: `TrM` -/

/-- The proof projection `maj.f` of a one-constructor (`c`), index-free inductive `η s` as Metalean's
translator builds it (`proofProjection`, `ML Checker/Slow/Projection.lean:54`, which is `partial`),
as a total function: a `recr` at level `0` whose minor returns the field (`fun fs => f`,
`caseOrdinary` under `caseTele`) and whose motive is `fun x => F` over the motive telescope, `F` the
type of field `f` with the parameters and, for the earlier fields, their proof projections of `x`
substituted (`ordinaryFieldExpr`; `proofProjectionType` substitutes the same terms, into the
dependent positions only). -/
def projProofTerm {ζ : Metalean.Sigs} (E : Metalean.Env ζ) {ι : Metalean.IndSig}
    (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) {ℓ : Nat}
    (ls : Fin ι.nlevels → Metalean.Level ℓ) (hi : ι.nindices s = 0) {n : Nat}
    (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n) (f : Nat) (maj : Metalean.Expr ζ ℓ n) :
    Metalean.Expr ζ ℓ n :=
  let ps' : Fin ι.nparams → Metalean.Expr ζ ℓ (n + ι.nindices s + 1) :=
    fun p => (ps p).wkN (ι.nindices s + 1)
  let x : Metalean.Expr ζ ℓ (n + ι.nindices s + 1) := .var (Fin.last (n + ι.nindices s))
  let fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ ℓ (n + ι.nindices s + 1) :=
    fun j => if h : j.val < f then projProofTerm E η s c ls hi ps' j.val x else .prop
  let F : Metalean.Expr ζ ℓ (n + ι.nindices s + 1) :=
    if h : f < (ι.ctors s c).nfields then
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps' fds ⟨f, h⟩
    else .prop
  let ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n :=
    fun _ => Metalean.Ctx.lam F ((E.get η).block.motiveTele η ls ps s)
  .recr η s ls .zero ps ms
    (fun t d => if h : f < (ι.ctors t d).nfields then
      Metalean.Ctx.lam ((ι.ctors t d).caseOrdinary ⟨f, h⟩) ((E.get η).block.caseTele η ls ps ms t d)
      else .prop)
    (fun i => absurd i.isLt (by omega)) maj
termination_by f

/-- A Lean term whose head is a constant bound to a saturating binding. -/
def SpecialHead {ζ : Metalean.Sigs} (B : Binds ζ) (e : Lean.Expr) : Prop :=
  ∃ c us b, e.getAppFn = .const c us ∧ B c = some b ∧ b.isSpecial = true

/-- Metalean's field order for a constructor: ordinary fields in Lean order, then recursive fields
in Lean order (`metaOrderOf`, `ML Frontend/Inductive.lean:135`). -/
def MetaOrderOK (order : List Nat) (nf nr : Nat) : Prop :=
  ∃ ords recs, order = ords ++ recs ∧ ords.length = nf ∧ recs.length = nr ∧
    ords.Pairwise (· < ·) ∧ recs.Pairwise (· < ·) ∧ order.Perm (List.range (nf + nr))

/-! `LeanLargeElim` (Lean's recursor of the block eliminates into every sort) is defined in
`CLAccept.Carve.LargeElim`, which imports only Metalean and is shared with the con-leche bridge. -/

/-- The level arguments of a recursor: the motive's universe comes first iff the block eliminates
into every sort (`LeanLargeElim`; `translateSpecial`, leanElim mode,
`ML Frontend/Translate.lean:289-297`). -/
def RecrLevels {ζ : Metalean.Sigs} {ι : Metalean.IndSig} (I : Metalean.Inductive ζ ι)
    (lps : List Name) (us : List Lean.Level) (l : Metalean.Level lps.length)
    (us' : List Lean.Level) : Prop :=
  (LeanLargeElim I ∧ ∃ u, us = u :: us' ∧ TrLevel lps u = some l) ∨
  (¬ LeanLargeElim I ∧ us' = us ∧ l = .zero)

/-- Arity of a quotient constant (`translateSpecial`, `ML Frontend/Translate.lean:240-249`). -/
def quotArity : Metalean.Export.QuotKind → Nat
  | .type => 2
  | .ctor => 3
  | .lift => 6
  | .ind => 5

/-- `saturate` (`ML Frontend/Translate.lean:226`) for each saturating binding: the translated
arguments `args` of a constant with levels `us` give the Metalean term. With at least the arity
the node takes the first arguments (constructor fields permuted by the order, recursor minors
wrapped by `wrapCase`); with fewer, the η-term applied to all of them. -/
inductive SatTr {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (lps : List Name) {n : Nat} :
    MBinding ζ → List Lean.Level → List (Metalean.Expr ζ lps.length n) →
    Metalean.Expr ζ lps.length n → Prop
  | indSat {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Metalean.Level lps.length}
      (ps : Fin ι.nparams → Metalean.Expr ζ lps.length n)
      (is : Fin (ι.nindices s) → Metalean.Expr ζ lps.length n) (rest) :
      TrLevels lps us ι.nlevels = some ls →
      SatTr E lps (.ind η s) us (List.ofFn ps ++ List.ofFn is ++ rest)
        ((Metalean.Expr.ind η s ls ps is).appList rest)
  | indEta {args : List (Metalean.Expr ζ lps.length n)} {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Metalean.Level lps.length} :
      TrLevels lps us ι.nlevels = some ls → args.length < ι.nparams + ι.nindices s →
      SatTr E lps (.ind η s) us args
        ((Metalean.Frontend.indTerm (E.get η).block η s ls).wkClosed.appList args)
  | ctorSat {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Metalean.Level lps.length}
      (ps : Fin ι.nparams → Metalean.Expr ζ lps.length n) (fs rest)
      (fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ lps.length n)
      (recFds : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ lps.length n) :
      TrLevels lps us ι.nlevels = some ls →
      fs.length = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields →
      order.length = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields →
      (∀ o : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields),
        ∃ j a, order[o.val]? = some j ∧ fs[j]? = some a ∧ Fin.append fds recFds o = a) →
      SatTr E lps (.ctor η s c order) us (List.ofFn ps ++ fs ++ rest)
        ((Metalean.Expr.ctor η s c ls ps fds recFds).appList rest)
  | ctorEta {args : List (Metalean.Expr ζ lps.length n)} {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Metalean.Level lps.length}
      {t₀ : Metalean.Expr ζ lps.length 0} :
      TrLevels lps us ι.nlevels = some ls →
      args.length < ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) →
      Metalean.Frontend.ctorTerm (E.get η).block η s c ls order = .ok t₀ →
      SatTr E lps (.ctor η s c order) us args (t₀.wkClosed.appList args)
  | recrSat {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Metalean.Level lps.length} {l : Metalean.Level lps.length}
      (mo : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat)
      (A : Fin (ι.recrEnd s) → Metalean.Expr ζ lps.length n) (rest)
      (mins : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Metalean.Expr ζ lps.length n) :
      RecrLevels (E.get η).block lps us l us' → TrLevels lps us' ι.nlevels = some ls →
      (∀ t c, (orders[t.val]?.bind (·[c.val]?)) = some (mo t c)) →
      (∀ t c, Metalean.Frontend.wrapCase (E.get η).block η ls
        (fun p => A (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
        (fun t => A (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve) t c (mo t c)
        (A (Metalean.IndSig.RecrBinder.case (s := s) t c).resolve) = .ok (mins t c)) →
      SatTr E lps (.recr η s orders) us (List.ofFn A ++ rest)
        ((Metalean.Expr.recr η s ls l
          (fun p => A (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
          (fun t => A (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve) mins
          (fun i => A (Metalean.IndSig.RecrBinder.index i).resolve)
          (A (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve)).appList rest)
  | recrEta {args : List (Metalean.Expr ζ lps.length n)} {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Metalean.Level lps.length} {l : Metalean.Level lps.length}
      (mo : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat) {t₀ : Metalean.Expr ζ lps.length 0} :
      RecrLevels (E.get η).block lps us l us' → TrLevels lps us' ι.nlevels = some ls →
      (∀ t c, (orders[t.val]?.bind (·[c.val]?)) = some (mo t c)) →
      args.length < ι.recrEnd s →
      Metalean.Frontend.recrTerm (E.get η).block η s ls l mo = .ok t₀ →
      SatTr E lps (.recr η s orders) us args (t₀.wkClosed.appList args)
  | quotType {η : Metalean.Head ζ .quot} {u : Metalean.Level lps.length} :
      us.mapM (TrLevel lps) = some [u] →
      SatTr E lps (.quot η .type) us ([α, r] ++ rest) ((Metalean.Expr.quot η u α r).appList rest)
  | quotMk {η : Metalean.Head ζ .quot} {u : Metalean.Level lps.length} :
      us.mapM (TrLevel lps) = some [u] →
      SatTr E lps (.quot η .ctor) us ([α, r, a] ++ rest)
        ((Metalean.Expr.quotMk η u α r a).appList rest)
  | quotLift {η : Metalean.Head ζ .quot} {u v : Metalean.Level lps.length} :
      us.mapM (TrLevel lps) = some [u, v] →
      SatTr E lps (.quot η .lift) us ([α, r, β, f, h, a] ++ rest)
        ((Metalean.Expr.quotLift η u v α r β f h a).appList rest)
  | quotInd {η : Metalean.Head ζ .quot} {u : Metalean.Level lps.length} :
      us.mapM (TrLevel lps) = some [u] →
      SatTr E lps (.quot η .ind) us ([α, r, β, f, a] ++ rest)
        ((Metalean.Expr.quotInd η u α r β f a).appList rest)
  | quotEta {args : List (Metalean.Expr ζ lps.length n)} {η : Metalean.Head ζ .quot} {ls' : List (Metalean.Level lps.length)}
      {t₀ : Metalean.Expr ζ lps.length 0} :
      us.mapM (TrLevel lps) = some ls' → args.length < quotArity kind →
      Metalean.Frontend.quotTerm η (E.get η).eqHead kind ls' = .ok t₀ →
      SatTr E lps (.quot η kind) us args (t₀.wkClosed.appList args)

/-- `e` has type `T` in a context that extends `Γ`: `Γ` embeds in `Γ'` by an injective renaming
`ρ` that preserves the types of the variables. A projection's major is typed in the context where
the Metalean term places it, which extends the context of its translation: a minor premise that
`wrapCase` (`ML Frontend/Translate.lean:84`) wraps lies under the case telescope, between the
minor's context and the minor's own binders. -/
def TypedExt {ζ : Metalean.Sigs} (E : Metalean.Env ζ) {ℓ n : Nat} (Γ : Metalean.Ctx ζ ℓ 0 n)
    (e T : Metalean.Expr ζ ℓ n) : Prop :=
  ∃ (m : Nat) (Γ' : Metalean.Ctx ζ ℓ 0 m) (ρ : Metalean.Ren n m), Function.Injective ρ ∧
    (∀ v, Γ'.get (ρ v) = (Γ.get v).rename ρ) ∧ E[Γ'] ⊢ e.rename ρ : T.rename ρ

/-- `TrM E B lps Γ Δ e t`: the Lean term `e` (locally nameless; loose bound variables and the
traversal's free variables denote the locals `Δ`) is the Lean form of the Metalean term `t` in
the context `Γ`. Rule by rule after `translateWith` (`ML Frontend/Translate.lean:318-347`), as a
relation: the translator is `partial` and decides projections with an unverified `inferType`.
Reference: lean4lean `TrExprS` (`L4 Typing/Basic.lean:19`). -/
inductive TrM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) :
    {n : Nat} → Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n → Lean.Expr →
    Metalean.Expr ζ lps.length n → Prop
  /-- `ML Frontend/Translate.lean:320`. -/
  | bvar : Δ.findB i = some t → TrM E B lps Γ Δ (.bvar i) t
  /-- The traversal's locals (no Metalean counterpart). -/
  | fvar : Δ.findF x = some t → TrM E B lps Γ Δ (.fvar x) t
  /-- `:322`. -/
  | sort : TrLevel lps u = some l → TrM E B lps Γ Δ (.sort u) (.sort l)
  /-- `:325` with `translateConst` (`:65`). -/
  | const {kind : Metalean.ConstKind} {nl : Nat} {η : Metalean.Head ζ (.const kind nl)}
      {ls : Fin nl → Metalean.Level lps.length} :
      B c = some (.const η) → TrLevels lps us nl = some ls →
      TrM E B lps Γ Δ (.const c us) (.const η ls)
  /-- `:326` with `translateSpecial` (`:234`): the whole spine, arguments translated one by one. -/
  | special {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      {as : List Lean.Expr} {as' : List (Metalean.Expr ζ lps.length n)}
      {b : MBinding ζ} {t : Metalean.Expr ζ lps.length n} :
      B c = some b → b.isSpecial = true → as.length = as'.length →
      (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → TrM E B lps Γ Δ a a') →
      SatTr E lps b us as' t → TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t
  /-- `:328-330`, heads that do not saturate. -/
  | app : ¬ SpecialHead B f → TrM E B lps Γ Δ f f' → TrM E B lps Γ Δ a a' →
      TrM E B lps Γ Δ (.app f a) (.app f' a')
  /-- `:331-333`. -/
  | lam : TrM E B lps Γ Δ A A' → TrM E B lps (Γ.snoc A') (Δ.pushLam none) b b' →
      TrM E B lps Γ Δ (.lam x A b bi) (.lam A' b')
  /-- `:334-336`. -/
  | forallE : TrM E B lps Γ Δ A A' → TrM E B lps (Γ.snoc A') (Δ.pushLam none) b b' →
      TrM E B lps Γ Δ (.forallE x A b bi) (.forallE A' b')
  /-- `:337-340`: the body is translated with the let-bound local denoting the value. -/
  | letE : TrM E B lps Γ Δ T T' → TrM E B lps Γ Δ v v' →
      TrM E B lps Γ ((none, .vlet v') :: Δ) b b' →
      TrM E B lps Γ Δ (.letE x T v b nd) (.letE T' v' b'.wk)
  /-- Metadata is dropped by the export. -/
  | mdata : TrM E B lps Γ Δ e t → TrM E B lps Γ Δ (.mdata d e) t
  /-- Nat literals as unary constructor chains (`ML Checker/Fast/FExpr.lean:980`), of the
  constructors that Lean's kernel names ``Nat.zero`` and ``Nat.succ`` when it reads a literal (the
  `Nat` literal extension of the kernel). -/
  | lit {ηNat : Metalean.Head ζ (.inductive natSig)} {o₀ o₁ : List Nat} :
      B ``Nat = some (.ind ηNat 0) → B ``Nat.zero = some (.ctor ηNat 0 0 o₀) →
      B ``Nat.succ = some (.ctor ηNat 0 1 o₁) →
      TrM E B lps Γ Δ (.lit (.natVal k)) (natLitM ηNat k)
  /-- Projections of a structure (`project`, `ML Checker/Slow/Projection.lean:96-106`). -/
  | projStruct {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Metalean.Level lps.length}
      {ps : Fin ι.nparams → Metalean.Expr ζ lps.length n}
      {is : Fin (ι.nindices s) → Metalean.Expr ζ lps.length n}
      (hst : (E.get η).block.IsStructure s c) (hi : i < (ι.ctors s c).nfields) :
      B S = some (.ind η s) → TrM E B lps Γ Δ e e' → TypedExt E Γ e' (.ind η s ls ps is) →
      TrM E B lps Γ Δ (.proj S i e) (hst.projTerm η ls ps ⟨i, hi⟩ e')
  /-- Projections of a proof of a one-constructor, index-free, non-recursive inductive that is not
  a structure (`project`, `ML Checker/Slow/Projection.lean:96-113`): the translator's proof
  projection `projProofTerm` (`proofProjection`, `:54`) on the major. -/
  | projProof {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Metalean.Level lps.length}
      {ps : Fin ι.nparams → Metalean.Expr ζ lps.length n}
      {is : Fin (ι.nindices s) → Metalean.Expr ζ lps.length n} (hi : ι.nindices s = 0) :
      B S = some (.ind η s) → (∀ t : Fin ι.nsorts, t = s) → (∀ d : Fin (ι.nctors s), d = c) →
      (ι.ctors s c).nrecFields = 0 → i < (ι.ctors s c).nfields →
      ¬ (E.get η).block.IsStructure s c →
      TrM E B lps Γ Δ e e' → TypedExt E Γ e' (.ind η s ls ps is) →
      TrM E B lps Γ Δ (.proj S i e) (projProofTerm E η s c ls hi ps i e')

/-- `a` and `b` are the Lean forms of definitionally equal closed Metalean terms: every typed
translation of `a` is definitionally equal, at its type, to a translation of `b`. The conversion
premise of the source semantics in the statements. Reference: the conclusion of
`subject_reduction_eval` (`MR P/PCUICWcbvEval.v`). -/
def SrcConv {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (a b : Expr) : Prop :=
  ∀ {t T : Metalean.Expr ζ lps.length 0}, TrM E B lps .nil [] a t → E[.nil] ⊢ t : T →
    ∃ t', TrM E B lps .nil [] b t' ∧ E[.nil] ⊢ t ≡ t' : T

/-! ## 6. Declarations: `ProgEnv` -/

/-- First declaration named `c`. Reference: `lookup_env` (`MR common/theories/Environment.v:483`). -/
def findDecl (decls : List ConstantInfo) (c : Name) : Option ConstantInfo :=
  decls.find? (·.name == c)

/-- A constant's Lean type translates to a type of the constant's translation (its η-term for
saturating bindings): type inference on constants is sound by lookup. Reference: `on_global_env`
typing of a declaration's type (MC §3.6). -/
def ConstTyped {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (ci : ConstantInfo) : Prop :=
  ∃ T t₀ : Metalean.Expr ζ ci.levelParams.length 0, TrM E B ci.levelParams .nil [] ci.type T ∧
    TrM E B ci.levelParams .nil [] (.const ci.name (ci.levelParams.map .param)) t₀ ∧
    E[.nil] ⊢ t₀ : T

/-- The extended table agrees with the old one, weakened, outside the new names. -/
def BindsExt {ζ : Metalean.Sigs} {sig : Metalean.Sig} (B : Binds ζ) (B' : Binds (ζ.snoc sig))
    (names : List Name) : Prop :=
  ∀ n, n ∉ names → B' n = B.wk n

/-- The body of a type under exactly its first `k` `Π`-binders (the `Π` analogue of
`Erasure.peelLams`, `LeanToLambdaBox/Erasure/Pure.lean:26`). -/
def peelForalls (k : Nat) (e : Expr) : Option Expr :=
  (fun o : Option Expr => o.bind fun e => if e.isForall then some e.bindingBody! else none)^[k]
    (some e)

/-- An inductive block of Lean declarations is the Lean form of the Metalean block at the head `η`
of `E'` (the environment after the block): the block's types (`Is`), constructors (`Cs`) and
recursors (`Rs`), their counts and positions (the recursor's parameter, motive, minor and index
counts are those of the block), the shape of every constructor's and every recursor's Lean type, the arity of every
minor premise of the recursors' Lean types, Metalean's field orders, the table entries, and the type of every constant (`ConstTyped`). Model:
`analyzeBlock` (`ML Frontend/Inductive.lean:227`) without reproducing it; recursor rules are not
related (Metalean has none). -/
structure IndBlock {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) {ι : Metalean.IndSig}
    (η : Metalean.Head ζ (.inductive ι)) (lps : List Name) (Is : Fin ι.nsorts → InductiveVal)
    (Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal) (Rs : Fin ι.nsorts → RecursorVal)
    (orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat) : Prop where
  levels : lps.length = ι.nlevels
  ind : ∀ s, B (Is s).name = some (.ind η s) ∧ (Is s).levelParams = lps ∧
    (Is s).all = List.ofFn (fun t => (Is t).name) ∧ (Is s).numParams = ι.nparams ∧
    (Is s).numIndices = ι.nindices s ∧ (Is s).ctors = List.ofFn (fun c => (Cs s c).name) ∧
    (Is s).isUnsafe = false ∧ (Is s).numNested = 0
  ctor : ∀ s c, B (Cs s c).name = some (.ctor η s c (orders s c)) ∧
    (Cs s c).levelParams = lps ∧ (Cs s c).induct = (Is s).name ∧ (Cs s c).cidx = c.val ∧
    (Cs s c).numParams = ι.nparams ∧
    (Cs s c).numFields = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields ∧
    (Cs s c).isUnsafe = false ∧
    MetaOrderOK (orders s c) (ι.ctors s c).nfields (ι.ctors s c).nrecFields
  /-- The Lean type of a constructor is `Π (params) (fields), I.{lps} params indices`: under its
  `nparams + numFields` leading `Π`s it is the inductive at the block's level parameters applied
  to the parameters, as the bound variables of the leading binders, and to the indices, as Lean's
  kernel checks (`is_valid_ind_app`). `ConstTyped` relates the type to Metalean's only up to
  definitional equality. -/
  ctorType : ∀ s c, ∃ body idx, peelForalls (ι.nparams + (Cs s c).numFields) (Cs s c).type =
      some body ∧ idx.length = ι.nindices s ∧
    body = mkAppN (.const (Is s).name (lps.map .param))
      ((List.range ι.nparams).reverse.map (fun i => .bvar (i + (Cs s c).numFields)) ++ idx).toArray
  recr : ∀ s, (Rs s).name = mkRecName (Is s).name ∧
    B (Rs s).name = some (.recr η s (List.ofFn fun t => List.ofFn fun c => orders t c)) ∧
    (LeanLargeElim (E.get η).block → ∃ u, (Rs s).levelParams = u :: lps) ∧
    (¬ LeanLargeElim (E.get η).block → (Rs s).levelParams = lps) ∧ (Rs s).isUnsafe = false ∧
    (Rs s).all = (Is s).all ∧ (Rs s).numParams = ι.nparams ∧ (Rs s).numMotives = ι.nsorts ∧
    (Rs s).numMinors = (List.ofFn fun t => ι.nctors t).sum ∧ (Rs s).numIndices = ι.nindices s
  /-- The Lean type of a recursor is `Π (params) (motives) (minors) (indices) (major),
  motive_s indices major`: under its `recrEnd s` leading `Π`s it is the variable of the motive of
  sort `s` (the binder at position `nparams + s`) applied to the variables of the indices and of the
  major, as Lean's kernel generates it (`mk_rec_infos`, `declare_recursors`,
  `src/kernel/inductive.cpp`). `ConstTyped` relates the type to Metalean's only up to definitional
  equality. -/
  recrType : ∀ s, peelForalls (ι.recrEnd s) (Rs s).type = some (mkAppN
    (.bvar (ι.recrEnd s - 1 - (ι.nparams + s.val)))
    ((List.range (ι.nindices s + 1)).reverse.map .bvar).toArray)
  /-- The major premise of a recursor's Lean type is of the recursor's inductive: the binder after
  the parameters, motives, minor premises and indices has a type headed by the inductive of the
  recursor's sort (`I.{lps} params indices`), as Lean's kernel generates it (`mk_rec_infos`,
  `src/kernel/inductive.cpp`). `ConstTyped` relates the type to Metalean's only up to definitional
  equality. -/
  recMajor : ∀ s, ∃ x dom body bi us, peelForalls (ι.recrEnd s - 1) (Rs s).type =
      some (.forallE x dom body bi) ∧ dom.getAppFn = .const (Is s).name us
  /-- The minor premise of constructor `c` of sort `t` in a recursor's Lean type has
  `nfields + 2 * nrecFields` leading `Π`s, one per field and one per induction hypothesis, as
  Metalean's ι-rule applies the minor (`iotaRhs`, `ML Syntax/Inductive/Iota.lean:161`). It is the
  arity the `casesOn` recognizer reads (`Erasure.minorArity`), which `ConstTyped` does not fix:
  it relates the Lean type to Metalean's up to metadata and definitional equality. -/
  minors : ∀ s t c, minorArity (Rs s).type
      (ι.nparams + ι.nsorts + ((List.ofFn fun t => ι.nctors t).take t.val).sum + c.val) =
    (ι.ctors t c).nfields + 2 * (ι.ctors t c).nrecFields
  /-- The shape that `recShape` reads from a recursor's Lean type agrees with Metalean's block: the
  motive of sort `t` binds the indices and the major premise; the minor premise of constructor `c`
  of sort `t` binds the constructor's fields, then one induction hypothesis per recursive field, in
  Metalean's order of the recursive fields, about the field at its Lean position in `orders t c`,
  recursing into the sort `recursiveTarget`, under `recursiveArity` binders. Lean's kernel builds
  the minor premises so (`mk_rec_infos`, `src/kernel/inductive.cpp`), and Metalean's ι applies the
  minor to the induction hypotheses of the recursive fields in that order (`iotaIHs`,
  `ML Syntax/Inductive/Iota.lean:94`); `ConstTyped` relates the types only up to definitional
  equality. -/
  recIHs : ∀ s, ∃ motives mins, recShape ι.nparams ι.nsorts (Rs s).type
      (List.ofFn fun t => List.ofFn fun c =>
        (ι.ctors t c).nfields + (ι.ctors t c).nrecFields).flatten = some (motives, mins) ∧
    motives.map List.length = List.ofFn (fun t => ι.nindices t + 1) ∧
    ∀ t c, (mins[((List.ofFn fun t => ι.nctors t).take t.val).sum + c.val]?).map
      (fun mi => (mi.fields.length, mi.ihs.map fun h => (h.member, h.field, h.binders.length))) =
      some ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields, List.ofFn fun k =>
        (((ι.ctors t c).recursiveTarget k).val,
          (orders t c).getD ((ι.ctors t c).nfields + k.val) 0, (ι.ctors t c).recursiveArity k))
  /-- A constructor field that Metalean's block uses as an index variable of the constructor's
  result is, in the Lean constructor type, an index field (`indexFields`): Lean's kernel decides
  large elimination by the syntactic occurrence of the field among the result's arguments
  (`elim_only_at_universe_zero`, `src/kernel/inductive.cpp`), and Metalean's `Subsingleton` by
  `targetIndices` (`Ctor.Eligible`, `ML Syntax/Inductive/LargeElimination.lean:27`). -/
  indexVars : ∀ s c, (∃ (i : Fin (ι.nindices s)) (f : Fin (ι.ctors s c).nfields),
      (((E.get η).block.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) →
    (indexFields ι.nparams (Cs s c).type).any Option.isSome = true

/-- The Lean declarations of a block, in the order `ProgEnv` adds them. -/
def IndBlock.decls {ι : Metalean.IndSig} (Is : Fin ι.nsorts → InductiveVal)
    (Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal) (Rs : Fin ι.nsorts → RecursorVal) :
    List ConstantInfo :=
  List.ofFn (fun s => .recInfo (Rs s)) ++
    (List.ofFn fun s => List.ofFn fun c => ConstantInfo.ctorInfo (Cs s c)).flatten ++
    List.ofFn (fun s => .inductInfo (Is s))

/-- The quotient kind of Lean's `QuotVal` in Metalean's export format. -/
def quotKindOf : Lean.QuotKind → Metalean.Export.QuotKind
  | .type => .type
  | .ctor => .ctor
  | .lift => .lift
  | .ind => .ind

/-- A quotient constant as Lean's kernel declares it (`Declaration.quotDecl`; Metalean's loader
binds the names without reading the types, `ML Checker/Slow/Loader.lean:74`): each of the
four names has its kind, the declared type of `Quot` is the arity
`{α : Sort u} → (α → α → Prop) → Sort u`, and those of `Quot.mk` and `Quot.lift` are `Π`-telescopes
of their arities (`quotArity`), `{α : Sort u} → (r : α → α → Prop) → α → Quot r` and
`{α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) → (∀ a b, r a b → f a = f b) →
Quot r → β`. `ConstTyped` relates the types to Metalean's only up to definitional equality, as for
constructors (`IndBlock.ctorType`). -/
def QuotShape (q : QuotVal) : Prop :=
  (q.name = ``Quot ∧ q.kind = .type ∧ ∃ u, arityShape q.type = some (2, u)) ∨
    (q.name = ``Quot.mk ∧ q.kind = .ctor ∧ (peelForalls 3 q.type).isSome) ∨
    (q.name = ``Quot.lift ∧ q.kind = .lift ∧ (peelForalls 6 q.type).isSome) ∨
    (q.name = ``Quot.ind ∧ q.kind = .ind)

/-- Every constant of `e`, and the structure of every projection of `e`, satisfies `p`, as
`Erasure.exprConsts` collects them. Reference: `term_global_deps` (`MR E/EAstUtils.v:406`; the
inductive of `tProj` at `:422`). -/
def ConstsIn (p : Name → Prop) : Expr → Prop
  | .const c _ => p c
  | .app f a => ConstsIn p f ∧ ConstsIn p a
  | .lam _ t b _ | .forallE _ t b _ => ConstsIn p t ∧ ConstsIn p b
  | .letE _ t v b _ => ConstsIn p t ∧ ConstsIn p v ∧ ConstsIn p b
  | .mdata _ e => ConstsIn p e
  | .proj S _ e => p S ∧ ConstsIn p e
  | _ => True

/-- Every occurrence of the constant `c` in the term is at the universe levels `us`. -/
def ConstAt (c : Name) (us : List Level) : Expr → Prop
  | .const c' us' => c' = c → us' = us
  | .app f a => ConstAt c us f ∧ ConstAt c us a
  | .lam _ t b _ | .forallE _ t b _ => ConstAt c us t ∧ ConstAt c us b
  | .letE _ t v b _ => ConstAt c us t ∧ ConstAt c us v ∧ ConstAt c us b
  | .mdata _ e | .proj _ _ e => ConstAt c us e
  | _ => True

/-- `ProgEnv P ζ E B`: the newest-first list of Lean declarations `P` is the Lean form of the
Metalean environment `E` with name table `B`, one entry per declaration (block), after Metalean's
loader (`ML Checker/Slow/Loader.lean:55-130`): safe axioms, definitions (whose value mentions only older
declarations; `all`, the block that the user declared, which Lean's kernel does not read, may have more
members, see `PreDefsB` and `SingleBlocks`), theorems as `opaque` (`:65-72`, `:126`),
opaques, inductive blocks, quotients (with `Eq`, as Lean declares them, `QuotShape`).
Names are fresh, and the universe parameters of each declaration are distinct, as Lean's kernel
checks (`check_duplicated_univ_params`). The value of a theorem, which Metalean does not load, does
not mention the declaration itself, as the kernel checks it before adding the declaration. The
value of an opaque, which Metalean does not load either (its entry asks only for some inhabitant
of the type), is translated and typed at the opaque's type, as the kernel checks it
(`add_opaque`): the eraser emits it. Reference:
`wf_ext Σ` (`MR P/PCUICTyping.v:507`), lean4lean `TrEnv'` (`L4 Env.lean:39`). -/
inductive ProgEnv : List ConstantInfo → (ζ : Metalean.Sigs) → Metalean.Env ζ → Binds ζ → Prop
  | nil : ProgEnv [] .nil .nil fun _ => none
  | «axiom» {v : AxiomVal} {t : Metalean.Expr ζ v.levelParams.length 0} :
      ProgEnv P ζ E B → findDecl P v.name = none → v.levelParams.Nodup → v.isUnsafe = false →
      TrM E B v.levelParams .nil [] v.type t →
      ProgEnv (.axiomInfo v :: P) (ζ.snoc (.const .«axiom» v.levelParams.length))
        (E.snoc (.«axiom» t)) (B.wk.set v.name (.const .here))
  | defn {v : DefinitionVal} {t e : Metalean.Expr ζ v.levelParams.length 0} :
      ProgEnv P ζ E B → findDecl P v.name = none → v.levelParams.Nodup → v.safety = .safe →
      v.name ∈ v.all →
      TrM E B v.levelParams .nil [] v.type t → TrM E B v.levelParams .nil [] v.value e →
      ProgEnv (.defnInfo v :: P) (ζ.snoc (.const .def v.levelParams.length))
        (E.snoc (.def t e)) (B.wk.set v.name (.const .here))
  | thm {v : TheoremVal} {t : Metalean.Expr ζ v.levelParams.length 0} :
      ProgEnv P ζ E B → findDecl P v.name = none → v.levelParams.Nodup → v.all = [v.name] →
      ConstsIn (· ≠ v.name) v.value →
      TrM E B v.levelParams .nil [] v.type t → E[.nil] ⊢ t : .prop →
      ProgEnv (.thmInfo v :: P) (ζ.snoc (.const .«opaque» v.levelParams.length))
        (E.snoc (.«opaque» t)) (B.wk.set v.name (.const .here))
  | «opaque» {v : OpaqueVal} {t e : Metalean.Expr ζ v.levelParams.length 0} :
      ProgEnv P ζ E B → findDecl P v.name = none → v.levelParams.Nodup → v.isUnsafe = false →
      v.all = [v.name] → TrM E B v.levelParams .nil [] v.type t →
      TrM E B v.levelParams .nil [] v.value e → E[.nil] ⊢ e : t →
      ProgEnv (.opaqueInfo v :: P) (ζ.snoc (.const .«opaque» v.levelParams.length))
        (E.snoc (.«opaque» t)) (B.wk.set v.name (.const .here))
  | induct {ι : Metalean.IndSig} {I : Metalean.Inductive ζ ι} {B' : Binds (ζ.snoc (.inductive ι))}
      {lps : List Name} {Is : Fin ι.nsorts → InductiveVal}
      {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal}
      {Rs : Fin ι.nsorts → RecursorVal} {orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat} :
      ProgEnv P ζ E B →
      ((IndBlock.decls Is Cs Rs).map (·.name)).Nodup →
      (∀ ci ∈ IndBlock.decls Is Cs Rs, findDecl P ci.name = none) →
      (∀ ci ∈ IndBlock.decls Is Cs Rs, ci.levelParams.Nodup) →
      BindsExt B B' ((IndBlock.decls Is Cs Rs).map (·.name)) →
      IndBlock (E.snoc (.inductive I)) B' .here lps Is Cs Rs orders →
      (∀ ci ∈ IndBlock.decls Is Cs Rs, ConstTyped (E.snoc (.inductive I)) B' ci) →
      ProgEnv (IndBlock.decls Is Cs Rs ++ P) (ζ.snoc (.inductive ι)) (E.snoc (.inductive I)) B'
  | quot {ηEq : Metalean.Head ζ (.inductive Metalean.Eq.sig)} {qs : List QuotVal}
      {B' : Binds (ζ.snoc .quot)} :
      ProgEnv P ζ E B → B ``Eq = some (.ind ηEq 0) →
      qs.map (·.name) = [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] →
      (∀ q ∈ qs, findDecl P q.name = none) → (∀ q ∈ qs, q.levelParams.Nodup) →
      BindsExt B B' (qs.map (·.name)) →
      (∀ q ∈ qs, B' q.name = some (.quot .here (quotKindOf q.kind)) ∧
        ConstTyped (E.snoc (.quot ηEq)) B' (.quotInfo q) ∧ QuotShape q) →
      ProgEnv (qs.reverse.map .quotInfo ++ P) (ζ.snoc .quot) (E.snoc (.quot ηEq)) B'

/-- The entry of a definition that is alone in its block (`ProgEnv.defn`). -/
theorem ProgEnv.defn1 {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
    {v : DefinitionVal} {t e : Metalean.Expr ζ v.levelParams.length 0} (h : ProgEnv P ζ E B)
    (hf : findDecl P v.name = none) (hn : v.levelParams.Nodup) (hs : v.safety = .safe)
    (ha : v.all = [v.name]) (ht : TrM E B v.levelParams .nil [] v.type t)
    (he : TrM E B v.levelParams .nil [] v.value e) :
    ProgEnv (.defnInfo v :: P) (ζ.snoc (.const .def v.levelParams.length)) (E.snoc (.def t e))
      (B.wk.set v.name (.const .here)) :=
  .defn h hf hn hs (ha ▸ List.mem_singleton.2 rfl) ht he

/-! ## 7. Source semantics -/

/-- The program's environment as evaluation sees it, with the configuration's `@[extern]`
remapping and its compiled pre-definitions. Reference: the environment of
`MR P/PCUICWcbvEval.v:231 eval`. -/
structure EvalEnv where
  decls : List ConstantInfo
  axiomatized : ConstantInfo → Bool
  /-- The compiled pre-definition through which a declaration is erased (`Erasure.preDef?`). -/
  recPre? : ConstantInfo → Option Expr

/-- The inductive of a recognized `casesOn` constant (the shipping recognizer `Erasure.casesInfo?`).
Reference: none (`tCase` is syntax in PCUIC). -/
def EvalEnv.casesOn? (σ : EvalEnv) (c : Name) : Option InductiveVal :=
  match casesInfo? σ.decls c with
  | some ci => match findDecl σ.decls ci.indName with
    | some (.inductInfo iv) => some iv
    | _ => none
  | none => none

/-- Position of the major premise of `T.casesOn` (`params, motive, indices, major, minors`). -/
def casesMajor (iv : InductiveVal) : Nat := iv.numParams + 1 + iv.numIndices

/-- Arity of `T.casesOn`. -/
def casesArity (iv : InductiveVal) : Nat := casesMajor iv + 1 + iv.ctors.length

/-- The arity of the quotient constants that are erased by their own rules: `Quot.mk α r a` (3)
and `Quot.lift α r β f h q` (6), the arities `visitConstApp` η-expands them to
(`LeanToLambdaBox/Erasure.lean:949`). `Quot` and `Quot.ind` have none: a type former and a
proof. -/
def quotEvalArity : Lean.QuotKind → Option Nat
  | .ctor => some 3
  | .lift => some 6
  | _ => none

/-- The arity of a constructor, recognized `casesOn`, erased quotient head (`quotEvalArity`) or
recursor (its parameters, motives, minor premises, indices and major premise), if it is one (the
`arity` that `visitConstApp` and `visitRec` η-expand to, `LeanToLambdaBox/Erasure.lean:940`,
`:996`). -/
def specialArity (σ : EvalEnv) (c : Name) : Option Nat :=
  match findDecl σ.decls c with
  | some (.ctorInfo cv) => some (cv.numParams + cv.numFields)
  | some (.quotInfo qv) => quotEvalArity qv.kind
  | some (.recInfo rv) => some (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1)
  | _ => (σ.casesOn? c).map casesArity

/-- Instantiate the leading Π-binders of a type with the arguments, in order (the type of the
application, as the oracle's `inferType` computes it, `LeanToLambdaBox/Erasure/Pure.lean:97`). -/
def piInst : List Expr → Expr → Option Expr
  | [], ty => some ty
  | a :: as, .forallE _ _ b _ => piInst as (b.instantiate1' a)
  | _ :: _, _ => none

/-- `body` under λ-binders with the names, domains and binder infos of the first `k` Π-binders of
the type. -/
def lamsOf : Nat → Expr → Expr → Option Expr
  | 0, _, body => some body
  | k + 1, .forallE n d b bi, body => (lamsOf k b body).map fun e => .lam n d e bi
  | _ + 1, _, _ => none

/-- The η-expansion of a constructor, recognized `casesOn`, erased quotient or recursor spine
`c.{us} as` with fewer arguments than its arity `ar` (`specialArity`): `fun xs => c.{us} as xs`
over the remaining `ar - |as|` binders of its type, the arguments `as` unevaluated under the new
binders. This is the term `withAppEtaToMinArity` (`LeanToLambdaBox/Erasure.lean:646`) erases:
binders from the Π-binders of the spine's type, `visitConstructor`/`visitCases`/`visitRec` on the
saturated spine. Reference: none (MetaRocq η-expands in λ□, `MR E/EEtaExpanded.v`). -/
def EvalEnv.etaSpine? (σ : EvalEnv) (c : Name) (us : List Level) (as : List Expr) : Option Expr :=
  match findDecl σ.decls c, specialArity σ c with
  | some ci, some ar =>
    if as.length < ar then
      (piInst as (Pure.instLevels ci.levelParams us ci.type)).bind fun ty =>
        lamsOf (ar - as.length) ty (mkAppN (.const c us)
          (as.map (·.liftLooseBVars' 0 (ar - as.length)) ++
            (List.range (ar - as.length)).reverse.map Expr.bvar).toArray)
    else none
  | _, _ => none

/-- A spine with an arity (`specialArity`) and at most that many arguments: such spines are
evaluated as a whole, by the rules for η-expansion, constructors, `casesOn`, quotients and
recursors, never by the rules for β or for the congruence of application. -/
def ShortSpine (σ : EvalEnv) (e : Expr) : Prop :=
  ∃ c us ar, e.getAppFn = .const c us ∧ specialArity σ c = some ar ∧ e.getAppNumArgs ≤ ar

/-- δ: definitions that the configuration does not remap, that are not recognized `casesOn`
constants and that are not erased through a compiled pre-definition (`EvalEnv.recPre?`; such a
constant has its own rule, which unfolds it to the pre-definition); theorems, axioms and opaques
have no δ (Metalean loads theorems as opaque). Reference: `eval_delta` (`MR P/PCUICWcbvEval.v:247`). -/
def EvalEnv.unfold? (σ : EvalEnv) (c : Name) : Option (ConstantInfo × Expr) :=
  match findDecl σ.decls c with
  | some ci@(.defnInfo v) =>
    if σ.axiomatized ci || (σ.casesOn? c).isSome || (σ.recPre? ci).isSome then none
    else some (ci, v.value)
  | _ => none

/-- The number of leading λ-binders of a term. -/
def lamArity : Expr → Nat
  | .lam _ _ b _ => lamArity b + 1
  | _ => 0

/-- A level that is zero under every assignment, structurally (port of `L4 Atoms.lean`). -/
def EvidentZero : Level → Bool
  | .zero => true
  | .max a b => EvidentZero a && EvidentZero b
  | .imax _ b => EvidentZero b
  | _ => false

/-- Declarations without δ that may head an evident proposition: axioms, opaques, theorems and
inductive type formers. Reference: `tInd` heads (`MR P/PCUICWcbvEval.v:51 atom`). -/
def DeltaFree : ConstantInfo → Bool
  | .axiomInfo _ | .opaqueInfo _ | .thmInfo _ | .inductInfo _ => true
  | _ => false

/-- An evident proposition `Π xs, h.{vs} a₁…aₙ` with `h` `DeltaFree`, of declared arity type with
exactly `n` binders, evidently in `Prop` (port of `L4 Atoms.lean`). Reference: `isPropositional`
(`MR P/PCUICFirstorder.v:109`). -/
def EvidentProp (decls : List ConstantInfo) : Expr → Bool
  | .forallE _ _ b _ => EvidentProp decls b
  | .mdata _ e => EvidentProp decls e
  | e => match e.getAppFn with
    | .const h vs => match findDecl decls h with
      | some ci => DeltaFree ci && match arityShape ci.type with
        | some (n, u) => n == e.getAppNumArgs && EvidentZero (Pure.instLevel ci.levelParams vs u)
        | none => false
      | none => false
    | _ => false

/-- Declarations that are evaluated by their own rules: constructors, recursors, and the
quotient constants other than the type former `Quot`, which is an atom (`Quot.ind`, a proof, has no
rule). -/
def OwnRules : ConstantInfo → Bool
  | .ctorInfo _ | .recInfo _ => true
  | .quotInfo q => match q.kind with
    | .type => false
    | _ => true
  | _ => false

/-- Theorems: δ-less, their statements are propositions (`ProgEnv.thm`). -/
def IsThm : ConstantInfo → Bool
  | .thmInfo _ => true
  | _ => false

/-- δ-less constants that are values: evident type formers (incl. inductive types and `Quot`),
proofs of evident propositions, and theorems. Reference: `tInd` in `MR P/PCUICWcbvEval.v:51 atom`. -/
def EvalEnv.isAtom (σ : EvalEnv) (c : Name) : Bool :=
  match findDecl σ.decls c with
  | some ci => (σ.unfold? c).isNone && (σ.casesOn? c).isNone && !OwnRules ci &&
      ((arityShape ci.type).isSome || EvidentProp σ.decls ci.type || IsThm ci)
  | none => false

/-- λ, sort, Π. Reference: `MR P/PCUICWcbvEval.v:51 atom`. -/
def SrcAtom : Expr → Prop
  | .lam .. | .sort _ | .forallE .. => True
  | _ => False

/-- A constructor value of the inductive `T`: the `i`-th constructor applied to its parameters and
fields. Reference: `mkApps (tConstruct ind i u) args` (`MR P/PCUICWcbvEval.v:500 value`). -/
def CtorValue (σ : EvalEnv) (T : Name) (m : Expr) (i : Nat) (fs : List Expr) : Prop :=
  ∃ C us cv ps, findDecl σ.decls C = some (.ctorInfo cv) ∧ cv.induct = T ∧ cv.cidx = i ∧
    ps.length = cv.numParams ∧ fs.length = cv.numFields ∧
    m = mkAppN (.const C us) (ps ++ fs).toArray

/-- The constructor form of a recursor's major value: a Nat literal is read as ``Nat.zero`` (for `0`)
or as ``Nat.succ`` applied to the literal `k` (for `k + 1`); any other term is unchanged. Lean's
kernel reads a literal major so before the recursor's ι (`nat_lit_to_constructor` in
`inductive_reduce_rec`), and Metalean's fast checker likewise (`litToCtor`,
`ML Checker/Fast/Whnf.lean:237`); Metalean's terms have no literal (`natLitM`). -/
def natLitCtor (e : Expr) : Expr :=
  match e.rawNatLit? with
  | some 0 => .const ``Nat.zero []
  | some (k + 1) => .app (.const ``Nat.succ []) (.lit (.natVal k))
  | none => e

/-- Heads excluded by `appCong`: λ, sort, Π, literals, constructor, `casesOn` and `Quot.mk` spines.
Reference: the side condition of `eval_app_cong` (`MR P/PCUICWcbvEval.v:311`: `~~ (isLambda f' ||
isFixApp f' || isArityHead f' || isConstructApp f' || isPrimApp f')`; literals are values,
`isPrimApp`; a `Quot.mk` value is a constructor value of the quotient). -/
def BlocksCong (σ : EvalEnv) : Expr → Prop
  | .lam .. | .sort _ | .forallE .. | .lit _ => True
  | e => (∃ c us cv, e.getAppFn = .const c us ∧ findDecl σ.decls c = some (.ctorInfo cv)) ∨
    (∃ c us iv, e.getAppFn = .const c us ∧ σ.casesOn? c = some iv) ∨
    (∃ c us qv, e.getAppFn = .const c us ∧ findDecl σ.decls c = some (.quotInfo qv) ∧
      qv.kind = .ctor)

/-- Spines headed by an atom constant (port of `L4 Source/Eval.lean`). -/
inductive AtomSpine (σ : EvalEnv) : Expr → Prop
  | const : σ.isAtom c = true → AtomSpine σ (.const c us)
  | app : AtomSpine σ f → AtomSpine σ (.app f a)

/-- The inductive `T` is declared in `Prop`: its type is an arity whose sort is evidently zero.
Reference: `isPropositional` (`MR P/PCUICFirstorder.v:109`), on the declared sort. -/
def EvalEnv.propInd (σ : EvalEnv) (T : Name) : Bool :=
  match findDecl σ.decls T with
  | some (.inductInfo iv) => match arityShape iv.type with
    | some (_, u) => EvidentZero u
    | none => false
  | _ => false

/-- The statement of a constant spine `h.{us} as`: the declared type of `h` instantiated at the
levels and the arguments (`piInst`). -/
def EvalEnv.spineType? (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const h us => (findDecl σ.decls h).bind fun ci =>
    piInst e.getAppArgs.toList (Pure.instLevels ci.levelParams us ci.type)
  | _ => none

/-- The sort level of the discriminant's type of `T.casesOn.{us}`: `T`'s declared sort at the last
levels of `us` (a large-eliminating `casesOn` has the motive's level first), what `visitCases` reads
with `Backend.typeLevel` (`LeanToLambdaBox/Erasure.lean:868`) on a typed discriminant. -/
def casesSortLevel (iv : InductiveVal) (us : List Level) : Option Level :=
  (arityShape iv.type).map fun (_, u) =>
    Pure.instLevel iv.levelParams (us.drop (us.length - iv.levelParams.length)) u

/-- `visitCases` reduces `T.casesOn.{us}` at erasure time, without a λ□ `case`: `T` has one
constructor and the discriminant's sort may be zero (`Level.isNeverZero` fails,
`LeanToLambdaBox/Erasure.lean:868,895`). -/
def CasesReduced (iv : InductiveVal) (us : List Level) : Prop :=
  iv.ctors.length = 1 ∧ ∃ l, casesSortLevel iv us = some l ∧ l.isNeverZero = false

/-- Neutral proofs built by projections: a projection of a `Prop` inductive out of an atom spine or
out of such a projection, applied to arguments. Reference: none (PCUIC evaluates proofs to
constructors, `MR P/PCUICWcbvEval.v:264 eval_proj`; theorems have no δ here). -/
inductive PropProj (σ : EvalEnv) : Expr → Prop
  | proj : σ.propInd S = true → AtomSpine σ e → PropProj σ (.proj S i e)
  | projProj : σ.propInd S = true → PropProj σ e → PropProj σ (.proj S i e)
  | app : PropProj σ f → PropProj σ (.app f a)

/-- The inductive type declared under a name. -/
def EvalEnv.indOf? (σ : EvalEnv) (t : Name) : Option InductiveVal :=
  match findDecl σ.decls t with
  | some (.inductInfo iv) => some iv
  | _ => none

/-- The constructor declared under a name. -/
def EvalEnv.ctorOf? (σ : EvalEnv) (c : Name) : Option ConstructorVal :=
  match findDecl σ.decls c with
  | some (.ctorInfo cv) => some cv
  | _ => none

/-- The inductive types of a recursor's block and their constructors, in order, as `visitRec` reads
them (`LeanToLambdaBox/Erasure.lean:974-980`). -/
def EvalEnv.recBlock? (σ : EvalEnv) (rv : RecursorVal) :
    Option (List InductiveVal × List ConstructorVal) := do
  let ivs ← rv.all.mapM σ.indOf?
  let cvs ← (ivs.flatMap (·.ctors)).mapM σ.ctorOf?
  pure (ivs, cvs)

/-- The name of the recursor of the `j`-th motive of a block whose types are `all`: `T.rec` of
the `j`-th type `T` for `j < all.length`, otherwise the recursor `T₀.rec_<j - all.length + 1>`
of the first type `T₀` of the block, the recursor of an auxiliary type of a nested block, as
Lean's kernel names it (`elim_nested_inductive`, `src/kernel/inductive.cpp`). -/
def blockRecName (all : List Name) (j : Nat) : Name :=
  if j < all.length then mkRecName (all.getD j .anonymous)
  else .str (all.headD .anonymous) ("rec_" ++ toString (j - all.length + 1))

/-- The recursors of the motives of a recursor's block, in the order of the motives
(`blockRecName`). -/
def EvalEnv.blockRecs? (σ : EvalEnv) (rv : RecursorVal) : Option (List RecursorVal) :=
  (List.range rv.numMotives).mapM fun j =>
    match findDecl σ.decls (blockRecName rv.all j) with
    | some (.recInfo r) => some r
    | _ => none

/-- A value of the constructor of a recursor rule: the constructor `r.ctor` applied to its
parameters and to `r.nfields` fields. For a recursor of an auxiliary type of a nested block the
constructor is one of the container type (`List.cons` for a type of trees whose nodes carry a list
of subtrees), its parameters those of the container. Reference: the major premise of
the kernel's ι (`inductive_reduce_rec`, `src/kernel/inductive.h`). -/
def RuleValue (σ : EvalEnv) (r : RecursorRule) (m : Expr) (fs : List Expr) : Prop :=
  ∃ us cv qs, findDecl σ.decls r.ctor = some (.ctorInfo cv) ∧ qs.length = cv.numParams ∧
    cv.numFields = r.nfields ∧ fs.length = r.nfields ∧ m = mkAppN (.const r.ctor us) (qs ++ fs).toArray

/-- Weak call-by-value evaluation of closed source terms. Constructor, recognized `casesOn`,
erased quotient and recursor spines are evaluated as a whole: with fewer arguments than their
arity they are η-expanded, the arguments unevaluated under the new binders (`eta`; the eraser's
`withAppEtaToMinArity`), so that later arguments arrive by `beta`, evaluated, as in λ□; a
saturated constructor evaluates its arguments (`eval_construct`); a saturated `casesOn` evaluates
only its major premise and continues with the alternative of the major's constructor
(`eval_iota`). Theorems have no δ, so a proof may evaluate to an atom spine instead of a constructor: a
`casesOn` of a field-less `Prop` constructor and a `Prop` projection then proceed as λ□'s
`eval_iota_sing` and `eval_proj_prop` do (`casesProof`, `projProp`). `Quot.mk` and `Quot.lift` spines are evaluated as a whole too
(`quotMk`, `quotLift`, the quotient ι). A saturated recursor of a single inductive without
indices whose recursive fields take no arguments and come last evaluates its minor premises and its
major premise, then continues with the minor of the major's constructor (a Nat literal's being
``Nat.zero`` or ``Nat.succ``, `natLitCtor`) applied to the fields and to the induction hypotheses
(`recIota`, the recursor ι). A recursive definition with a compiled
pre-definition (structural or well-founded recursion, `Erasure.preDef?`, in which the
`@[macro_inline]` definitions are inlined) has no δ: applied to exactly as many arguments as the pre-definition has leading λs,
it evaluates the arguments and continues with the pre-definition applied to their values, under the
conversion premise `C` (`deltaRec`); a shorter application has no rule. Reference:
`MR P/PCUICWcbvEval.v:231 eval`; MC §5.6. -/
inductive SrcEval (σ : EvalEnv) (C : Expr → Expr → Prop) : Expr → Expr → Prop
  /-- `eval_beta` (`MR P/PCUICWcbvEval.v:234`). -/
  | beta : ¬ ShortSpine σ (.app f a) → SrcEval σ C f (.lam n A b bi) → SrcEval σ C a a' →
      SrcEval σ C (b.instantiate1' a') v → SrcEval σ C (.app f a) v
  /-- `eval_zeta` (`:241`). -/
  | zeta : SrcEval σ C val val' → SrcEval σ C (b.instantiate1' val') v →
      SrcEval σ C (.letE n T val b nd) v
  /-- `eval_delta` (`:247`). -/
  | delta : σ.unfold? c = some (ci, body) →
      SrcEval σ C (Pure.instLevels ci.levelParams us body) v → SrcEval σ C (.const c us) v
  /-- A recursive definition, not a recognized `casesOn`, that the configuration
  erases through its compiled pre-definition `pre` (`EvalEnv.recPre?`), applied to as many
  arguments as `pre` has leading λs
  (at least one): the arguments evaluate to `vs`, the application of the constant to `vs` is
  convertible to that of `pre` (`C`; `SrcConv` in the statements), and the latter evaluates to
  `v`. Lean's code generator runs the definition so (`addAndCompilePartialRec`,
  `Lean/Elab/PreDefinition/Basic.lean:280`), and λ□ unfolds the emitted fixpoint at the first
  argument (`eval_fix`, `MR P/PCUICWcbvEval.v:273`). -/
  | deltaRec {as vs : List Expr} : findDecl σ.decls c = some ci → ci.isDefinition = true →
      σ.casesOn? c = none → σ.isAtom c = false → σ.axiomatized ci = false →
      σ.recPre? ci = some pre → 0 < lamArity pre → as.length = lamArity pre →
      as.length = vs.length →
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEval σ C a v) →
      C (mkAppN (.const c us) vs.toArray)
        (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) →
      SrcEval σ C (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v →
      SrcEval σ C (mkAppN (.const c us) as.toArray) v
  /-- `eval_atom` on `tInd`/propositional constants (`:331`). -/
  | constAtom : σ.isAtom c = true → SrcEval σ C (.const c us) (.const c us)
  /-- A spine with an arity (`specialArity`) and missing arguments is its η-expansion,
  a λ. -/
  | eta {as : List Expr} : σ.etaSpine? c us as = some e' →
      SrcEval σ C (mkAppN (.const c us) as.toArray) e'
  /-- `eval_construct` (`:303`): a saturated constructor spine evaluates its arguments. -/
  | ctor {as vs : List Expr} : findDecl σ.decls c = some (.ctorInfo cv) →
      as.length = cv.numParams + cv.numFields → as.length = vs.length →
      (∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → SrcEval σ C a v) →
      SrcEval σ C (mkAppN (.const c us) as.toArray) (mkAppN (.const c us) vs.toArray)
  /-- `eval_iota` (`:253`): a saturated recognized `casesOn`; the major evaluates to a constructor
  value; the alternative of its constructor is applied to its fields. -/
  | casesIota {as : List Expr} : σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEval σ C m mv → CtorValue σ iv.name mv i fs →
      as[casesMajor iv + 1 + i]? = some alt → SrcEval σ C (mkAppN alt fs.toArray) v →
      SrcEval σ C (mkAppN (.const c us) as.toArray) v
  /-- `eval_iota` on a Nat literal major (`casesOnLit`): `0` and `k+1`. -/
  | casesLitZero {as : List Expr} : σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEval σ C m (.lit (.natVal 0)) → as[casesMajor iv + 1]? = some alt → SrcEval σ C alt v →
      SrcEval σ C (mkAppN (.const c us) as.toArray) v
  | casesLitSucc {as : List Expr} : σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEval σ C m (.lit (.natVal (k + 1))) → as[casesMajor iv + 2]? = some alt →
      SrcEval σ C (.app alt (.lit (.natVal k))) v → SrcEval σ C (mkAppN (.const c us) as.toArray) v
  /-- `eval_iota` on a proof that is not a constructor (as λ□ `eval_iota_sing`,
  `MR E/EWcbvEval.v:162`, which the eraser applies at erasure time, `Erases.casesReduced`): a
  saturated recognized `casesOn` whose discriminant's sort is zero at its levels and whose inductive's
  only constructor `cn` has no field, on a major that evaluates to an atom spine (a theorem, an
  axiom, an opaque proof) whose declared statement is the type of `cn` at some parameters, continues
  with the alternative. Metalean: proof irrelevance at the statement makes the major `cn ps`, then
  ι. -/
  | casesProof {as ps : List Expr} : σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEval σ C m mv → AtomSpine σ mv →
      casesSortLevel iv us = some l → EvidentZero l = true → iv.ctors = [cn] → findDecl σ.decls cn = some (.ctorInfo cv) → cv.numFields = 0 →
      σ.spineType? mv = some st → ps.length = cv.numParams →
      piInst ps (Pure.instLevels cv.levelParams vs cv.type) = some st →
      as[casesMajor iv + 1]? = some alt → SrcEval σ C alt v →
      SrcEval σ C (mkAppN (.const c us) as.toArray) v
  /-- `Quot.mk α r a` evaluates its element, the type and the relation unevaluated (as
  `eval_construct` on the quotient's constructor). -/
  | quotMk : findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor → SrcEval σ C a a' →
      SrcEval σ C (mkAppN (.const c us) [α, r, a].toArray) (mkAppN (.const c us) [α, r, a'].toArray)
  /-- The quotient ι (`quotIota`, `ML Syntax/Reduction.lean:74`: `Quot.lift f h (Quot.mk r a) ⤳ f
  a`) as `eval_beta`: `f` evaluates to a λ and `q` to `Quot.mk α' r' a`; the λ's body continues at
  the element `a`. The type, the relation, the result type and the compatibility proof are not
  evaluated. -/
  | quotLift : findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift →
      SrcEval σ C f (.lam x A b bi) → SrcEval σ C q (mkAppN (.const c' us') [α', r', a].toArray) →
      findDecl σ.decls c' = some (.quotInfo qv') → qv'.kind = .ctor →
      SrcEval σ C (b.instantiate1' a) v →
      SrcEval σ C (mkAppN (.const c us) [α, r, β, f, h, q].toArray) v
  /-- The recursor ι (`WHRed.iota`, `ML Syntax/Reduction.lean:60`) under call by value, as the
  eraser's fixpoint computes it: a saturated recursor `T.rec` of a single inductive `T` without
  indices, whose induction hypotheses take no arguments (`recShape` of the recursor's type; a
  recursive field may precede other fields of its constructor), evaluates its minor premises and its
  major premise. The minor of a constructor whose induction hypotheses are not about its last
  fields is an atom (`SrcAtom`: Metalean permutes that constructor's fields and wraps its minor,
  `Frontend.wrapCase`, so the minor itself is simulated without its typing). The major is a
  constructor value of `T`, a Nat literal read as its constructor form
(`natLitCtor`), and the value of its constructor's minor is
  applied to the fields and to the values `ihvs` of one induction hypothesis `T.rec ps ms mvs f` per
  recursive field `f` (`rfs`, in the order of the minor's induction hypotheses), at the values `mvs`
  of the minors. The induction hypotheses are evaluated before the minor is applied, as λ□
  evaluates the arguments of an application; the parameters and the motive are not
  evaluated. -/
  | recIota {ps ms mins mvs fs rfs ihvs : List Expr} : findDecl σ.decls c = some (.recInfo rv) →
      rv.all = [T] → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) → rv.numIndices = 0 →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEval σ C m mv) →
      (∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
        mi.ihs.map (fun h => (h.field, h.binders)) ≠
          (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
        SrcAtom m) →
      SrcEval σ C maj mj → CtorValue σ T (natLitCtor mj) k fs → minors[k]? = some mi →
      mvs[k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
        SrcEval σ C (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEval σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEval σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  /-- The recursor ι of a block: `T.rec` of a member `T` of a block of inductive types
  without indices (`T` at position `j` of `rv.all`), whose induction hypotheses take no arguments
  and are about the last fields, applied to parameters, motives, minors and a major premise that
  evaluates to a constructor value of `T` (its `k`-th constructor, whose minor premise follows those
  of the members before `T`). The induction hypothesis of a recursive field `f` into the member
  `m` is `T_m.rec ps ms mvs f`. The recursors of the block's members are declarations, of the same
  block, that read the same minor premises and motives, and the block's members have the same
  sort, as Lean's kernel generates them. For a block of one type it is `recIota`. -/
  | recIotaMut {ps ms mins mvs fs rfs ihvs : List Expr} {ivs : List InductiveVal} {j : Nat} :
      findDecl σ.decls c = some (.recInfo rv) → T ∈ rv.all → c = mkRecName T →
      σ.recBlock? rv = some (ivs, cvs) → rv.numIndices = 0 → (∀ iv ∈ ivs, iv.numIndices = 0) →
      rv.all.idxOf? T = some j →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.all.length) →
      (∀ T' ∈ rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧
        rv'.all = rv.all ∧
        recShape rv'.numParams rv'.numMotives rv'.type (cvs.map (·.numFields)) =
          some (motives, minors)) →
      (∀ iv ∈ ivs, ∀ iv' ∈ ivs,
        (arityShape iv.type).map Prod.snd = (arityShape iv'.type).map Prod.snd) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEval σ C m mv) →
      SrcEval σ C maj mj → CtorValue σ T (natLitCtor mj) k fs →
      minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi →
      mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEval σ C (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEval σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEval σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  /-- The recursor ι of a nested block: a recursor `c` of the `j`-th motive of a block
  whose first type `T₀` has auxiliary types (`numNested ≠ 0`; `c` is `T.rec` of a type `T` of the
  block or the recursor `T₀.rec_i` of an auxiliary type, `blockRecName`). The recursors of the
  block's motives (`blockRecs?`) have the same types of the block, counts and shape (`recShape`
  at the field counts of their rules, in order), no indices, and induction hypotheses without
  arguments about the last fields. Applied to parameters, motives, minors and a major premise,
  it evaluates the minors and the major; the major is a value of the constructor of the `k`-th
  rule of `c` (`RuleValue`, a constructor of the container for an auxiliary type), whose minor
  follows those of the rules of the recursors before `c`; the value of that minor is applied to
  the fields and to the values of the induction hypotheses, the hypothesis of a field into the
  motive `m` being the recursor of `m` applied to `ps ms mvs f`. As `recIotaMut`, with the
  constructors and field counts read from the recursors' rules (`RecursorRule`). -/
  | recIotaNested {ps ms mins mvs fs rfs ihvs : List Expr} {rvs : List RecursorVal}
      {Ts : List Name} {j k : Nat} :
      findDecl σ.decls c = some (.recInfo rv) → rv.all = T₀ :: Ts → σ.indOf? T₀ = some iv₀ →
      iv₀.numNested ≠ 0 → rv.numMotives = rv.all.length + iv₀.numNested →
      σ.blockRecs? rv = some rvs → rvs[j]? = some rv →
      c = blockRecName rv.all j → rv.numIndices = 0 →
      (∀ r ∈ rvs, r.all = rv.all ∧ r.numParams = rv.numParams ∧ r.numMotives = rv.numMotives ∧
        r.numMinors = rv.numMinors ∧ r.numIndices = 0 ∧
        recShape r.numParams r.numMotives r.type ((rvs.flatMap (·.rules)).map (·.nfields)) =
          some (motives, minors)) →
      (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.numMotives) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEval σ C m mv) →
      SrcEval σ C maj mj → rv.rules[k]? = some rl → RuleValue σ rl mj fs →
      minors[((rvs.take j).map (·.rules.length)).sum + k]? = some mi →
      mvs[((rvs.take j).map (·.rules.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEval σ C (mkAppN (.const (blockRecName rv.all h.member) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEval σ C (mkAppN mk (fs ++ ihvs).toArray) v →
      SrcEval σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  /-- `eval_proj` (`:264`). -/
  | proj : SrcEval σ C e m → CtorValue σ S m 0 fs → fs[i]? = some a → SrcEval σ C (.proj S i e) a
  /-- `eval_proj` on a proof that is not a constructor (λ□ `eval_proj_prop`, `MR E/EWcbvEval.v:238`):
  the projection of a `Prop` inductive out of a neutral proof is a neutral proof (`PropProj`). -/
  | projProp : σ.propInd S = true → SrcEval σ C e m → (AtomSpine σ m ∨ PropProj σ m) →
      SrcEval σ C (.proj S i e) (.proj S i m)
  /-- Nat literals are values (`eval_atom` on primitive values). -/
  | lit : SrcEval σ C (.lit (.natVal k)) (.lit (.natVal k))
  /-- `eval_app_cong` (`:311`). -/
  | appCong : ¬ ShortSpine σ (.app f a) → SrcEval σ C f f' → ¬ BlocksCong σ f' → SrcEval σ C a a' →
      SrcEval σ C (.app f a) (.app f' a')
  /-- Metadata is transparent. -/
  | mdata : SrcEval σ C e v → SrcEval σ C (.mdata d e) v
  /-- `eval_atom` (`:331`) on λ, sort, Π. -/
  | atom : SrcAtom e → SrcEval σ C e e

/-- Induction hypotheses about the last fields take no arguments: the binder premise of
`SrcEval.recIota` from the trailing shape. -/
theorem SrcEval.binders_of_trailing {minors : List RecMinor}
    (hihs : ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) :
    ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [] := by
  intro mi hmi h hh
  have hm : (h.field, h.binders) ∈ mi.ihs.map (fun h => (h.field, h.binders)) :=
    List.mem_map_of_mem hh
  rw [hihs mi hmi] at hm
  obtain ⟨f, -, hf⟩ := List.mem_map.1 hm
  exact (Prod.mk.inj hf).2.symm

/-- When every minor premise has trailing induction hypotheses, the λ-minor premise of
`SrcEval.recIota` holds vacuously. -/
theorem SrcEval.atom_of_trailing {minors : List RecMinor} {mins : List Expr}
    (hihs : ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) :
    ∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
      mi.ihs.map (fun h => (h.field, h.binders)) ≠
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
      SrcAtom m :=
  fun _ _ mi _ hmi htr => absurd (hihs mi (List.mem_of_getElem? hmi)) htr

/-! ## 8. Erasability -/

/-- `T` is convertible to `Π Δ, Sort u`. Reference: `isArity` (`MR P/PCUICTyping.v:29`), up to
conversion as in `MR E/Extract.v:18 isErasable`. -/
def IsArity {ζ : Metalean.Sigs} {ℓ n : Nat} (E : Metalean.Env ζ) (Γ : Metalean.Ctx ζ ℓ 0 n)
    (T : Metalean.Expr ζ ℓ n) : Prop :=
  ∃ (k : Nat) (Δ : Metalean.Ctx ζ ℓ n (n + k)) (u : Metalean.Level ℓ), E[Γ] ⊢ T ≡ Metalean.Ctx.pi (.sort u) Δ typ

/-- A type former or a proof. Reference: `MR E/Extract.v:18 isErasable`. -/
def IsErasable {ζ : Metalean.Sigs} {ℓ n : Nat} (E : Metalean.Env ζ) (Γ : Metalean.Ctx ζ ℓ 0 n)
    (t : Metalean.Expr ζ ℓ n) : Prop :=
  ∃ T, E[Γ] ⊢ t : T ∧ (IsArity E Γ T ∨ E[Γ] ⊢ T : .prop)

/-- Erasability of a Lean term through its translation. Reference: `isErasable` on the PCUIC
term of a source term. -/
def ErasableS {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) {n : Nat}
    (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n) (e : Expr) : Prop :=
  ∃ t, TrM E B lps Γ Δ e t ∧ IsErasable E Γ t

/-! ## 9. Closures, views (ports of `L4 Source/Restrict.lean`, `L4 Core/Scope.lean`) -/

/-- The expressions the pure traversal reads from a closure `decls`: every type, and the values of
the definitions that are not recognized `casesOn` constants and of the opaques (not of theorems,
which are erased as proofs; not of recognized `casesOn` constants, which the traversal turns into λ□
`case`). -/
def ReadExpr (decls : List ConstantInfo) (ci : ConstantInfo) (x : Expr) : Prop :=
  x = ci.type ∨
    (∃ d, ci = .defnInfo d ∧ x = d.value ∧ (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ d.name).isNone) ∨
    ∃ o, ci = .opaqueInfo o ∧ x = o.value

/-- Kernames of the program's constants are distinct. Reference: none. -/
def KernameInj (decls : List ConstantInfo) : Prop :=
  ∀ c₁ c₂, (findDecl decls c₁).isSome → (findDecl decls c₂).isSome →
    toKername c₁ = toKername c₂ → c₁ = c₂

/-- `decls` is a sub-environment of `P`. Reference: `extends` (`MR common/theories/Environment.v`). -/
def SubEnv (decls P : List ConstantInfo) : Prop :=
  ∀ ci ∈ decls, findDecl P ci.name = some ci

/-- `decls` is closed under what the pure traversal and the recognizer read: the constants of the
expressions the traversal reads (`ReadExpr`: types; values of definitions other than recognized
`casesOn` constants, and of opaques; not theorem values), the block members (`ConstantInfo.all`),
the constructors of an inductive, the inductive of a constructor, and the block of a recursor
(`RecursorVal.all`, which `Erasure.casesInfo?` reads). Reference: the closure property of
`MR E/ErasureFunction.v:1602 erase_global_deps`. -/
def DepClosed (decls : List ConstantInfo) : Prop :=
  ∀ ci ∈ decls, (∀ x, ReadExpr decls ci x → ConstsIn (fun c => (findDecl decls c).isSome) x) ∧
    (∀ n ∈ ci.all, (findDecl decls n).isSome) ∧
    (∀ iv, ci = .inductInfo iv → ∀ n ∈ iv.ctors, (findDecl decls n).isSome) ∧
    (∀ cv, ci = .ctorInfo cv → (findDecl decls cv.induct).isSome) ∧
    (∀ r, ci = .recInfo r → ∀ n ∈ r.all, (findDecl decls n).isSome)

/-- A constant of `decls` that, if it is a recursor, has the recursors of the members of its
block in `decls`, and, if its block is nested, the recursors of all motives of the block
(`blockRecName`): the induction hypotheses in the ι-rule of a mutual or nested block apply these
recursors. -/
def SibIn (decls : List ConstantInfo) (c : Name) : Prop :=
  (findDecl decls c).isSome ∧ ∀ rv, findDecl decls c = some (.recInfo rv) →
    (∀ T' ∈ rv.all, (findDecl decls (mkRecName T')).isSome) ∧
    ∀ T₀ Ts iv₀, rv.all = T₀ :: Ts → findDecl decls T₀ = some (.inductInfo iv₀) →
      iv₀.numNested ≠ 0 → ∀ j < rv.all.length + iv₀.numNested,
        (findDecl decls (blockRecName rv.all j)).isSome

/-- The evaluation environment of `P` under the configuration's remapping, with the
compiled pre-definitions through which the configuration erases structural and well-founded recursion
(`Erasure.preDef?`). -/
def evalEnvOf (view : EnvView) (cfg : ErasureConfig) (P : List ConstantInfo) : EvalEnv :=
  ⟨P, axiomatized view cfg, preDef? view cfg⟩

/-- No definition of `P` belongs to a block of several members. -/
def SingleBlocks (P : List ConstantInfo) : Prop :=
  ∀ d, ConstantInfo.defnInfo d ∈ P → d.all = [d.name]

/-- `SingleBlocks` as a check. -/
def singleBlocksC (P : List ConstantInfo) : Bool :=
  P.all fun
    | .defnInfo d => d.all == [d.name]
    | _ => true

theorem singleBlocks_of_C {P : List ConstantInfo} (h : singleBlocksC P = true) : SingleBlocks P :=
  fun _ hd => beq_iff_eq.1 (List.all_eq_true.1 h _ hd)

/-- The compiled pre-definitions of `P` are well formed: the pre-definition `pre` of a declaration
`ci` of `P` mentions only `ci` and declarations older than `ci` (after it in the newest-first `P`),
mentions `ci` only at `ci`'s own level parameters (Lean's structural recursion is
universe-monomorphic), and it is the Lean form of a closed Metalean term of `ci`'s type. Lean's
kernel checks the `_unsafe_rec` companion against that type (`add_mutual`), in the environment of
its elaboration (`addAndCompilePartialRec`, `Lean/Elab/PreDefinition/Basic.lean:280`). No definition of
`P` belongs to a block of several members (`single`); `PreDefsB` is the condition for programs with such
blocks. Reference: none. -/
structure PreDefsOK {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView)
    (cfg : ErasureConfig) (P : List ConstantInfo) : Prop where
  single : SingleBlocks P
  pre : ∀ P₁ ci P₀ pre, P = P₁ ++ ci :: P₀ → preDef? view cfg ci = some pre →
    ConstsIn (fun c => c = ci.name ∨ (findDecl P₀ c).isSome) pre ∧
    ConstAt ci.name (ci.levelParams.map .param) pre ∧
    ∃ p T : Metalean.Expr ζ ci.levelParams.length 0,
      TrM E B ci.levelParams .nil [] pre p ∧ TrM E B ci.levelParams .nil [] ci.type T ∧
      E[.nil] ⊢ p : T

instance {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView} {cfg : ErasureConfig}
    {P : List ConstantInfo} : CoeFun (PreDefsOK E B view cfg P) fun _ => ∀ P₁ ci P₀ pre, P = P₁ ++ ci :: P₀ →
      preDef? view cfg ci = some pre →
      ConstsIn (fun c => c = ci.name ∨ (findDecl P₀ c).isSome) pre ∧
      ConstAt ci.name (ci.levelParams.map .param) pre ∧
      ∃ p T : Metalean.Expr ζ ci.levelParams.length 0,
        TrM E B ci.levelParams .nil [] pre p ∧ TrM E B ci.levelParams .nil [] ci.type T ∧
        E[.nil] ⊢ p : T := ⟨PreDefsOK.pre⟩

/-- **The condition on compiled pre-definitions for programs with blocks of several functions.** A
definition of `P` is alone in its block or has a compiled pre-definition. For a declaration with one, the
members of its block are definitions of `P` with the same block, the same level parameters and a compiled
pre-definition each. `P` is split after the oldest of them (`P₁ ++ P₀`), and the pre-definition mentions the
members, at their own level parameters, and declarations of `P₀`; it is the Lean form of a
closed Metalean term of the declaration's type. A member of a block of several definitions is no recognized
`casesOn` and no atom (`cases`): evaluation gives such a constant its own rule. `PreDefsOK.toB`: `PreDefsOK` gives it. Reference: none
(Lean's kernel has no mutual definitions; the block is that of the code generator's companions). -/
structure PreDefsB {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView)
    (cfg : ErasureConfig) (P : List ConstantInfo) : Prop where
  single : ∀ d, ConstantInfo.defnInfo d ∈ P →
    d.all = [d.name] ∨ (preDef? view cfg (.defnInfo d)).isSome
  cases : ∀ d, ConstantInfo.defnInfo d ∈ P →
    d.all.length = 1 ∨ ((evalEnvOf view cfg P).casesOn? d.name = none ∧ (evalEnvOf view cfg P).isAtom d.name = false)
  pre : ∀ ci ∈ P, ∀ pre, preDef? view cfg ci = some pre → ci.name ∈ ci.all ∧ ci.all.Nodup ∧
    ∃ P₁ P₀, P = P₁ ++ P₀ ∧
      (∀ g ∈ ci.all, ∃ d, findDecl P₁ g = some (.defnInfo d) ∧ d.all = ci.all ∧
        d.levelParams = ci.levelParams ∧ (preDef? view cfg (.defnInfo d)).isSome) ∧
      ConstsIn (fun c => c ∈ ci.all ∨ (findDecl P₀ c).isSome) pre ∧
      (∀ g ∈ ci.all, ConstAt g (ci.levelParams.map .param) pre) ∧
      ∃ p T : Metalean.Expr ζ ci.levelParams.length 0,
        TrM E B ci.levelParams .nil [] pre p ∧ TrM E B ci.levelParams .nil [] ci.type T ∧
        E[.nil] ⊢ p : T

/-- The view `#erase` reads agrees with `P` on `P`'s names. Reference: `Σ ∼_ext X`
(`abstract_env_ext_rel`, hypothesis of `MR E/ErasureFunctionProperties.v:657 erase_correct`). -/
def ViewAgrees (view : EnvView) (P : List ConstantInfo) : Prop :=
  ∀ ci ∈ P, view.find? ci.name = some ci

/-! ### The Phase I fragment, as a sufficient condition -/

/-- A level without metavariables. -/
def LevelPlain : Level → Bool
  | .zero | .param _ => true
  | .succ l => LevelPlain l
  | .max a b | .imax a b => LevelPlain a && LevelPlain b
  | .mvar _ => false

/-- No free variable, metavariable, level metavariable or string literal; under `cfg.nat = .machine`
no Nat literal and none of `Nat.zero`, `Nat.succ`, `Int.ofNat`, `Int.negSucc`, `Nat.casesOn`,
`Int.casesOn`. -/
def PlainExpr (cfg : ErasureConfig) : Expr → Prop
  | .fvar _ | .mvar _ | .lit (.strVal _) => False
  | .lit (.natVal _) => cfg.nat = .peano
  | .sort u => LevelPlain u = true
  | .const c us => (∀ u ∈ us, LevelPlain u = true) ∧
      (cfg.nat = .machine → c ∉ [``Nat.zero, ``Nat.succ, ``Int.ofNat, ``Int.negSucc,
        ``Nat.casesOn, ``Int.casesOn])
  | .app f a => PlainExpr cfg f ∧ PlainExpr cfg a
  | .lam _ t b _ | .forallE _ t b _ => PlainExpr cfg t ∧ PlainExpr cfg b
  | .letE _ t v b _ => PlainExpr cfg t ∧ PlainExpr cfg v ∧ PlainExpr cfg b
  | .mdata _ e | .proj _ _ e => PlainExpr cfg e
  | .bvar _ => True

/-- A Nat literal occurs. -/
def HasNatLit : Expr → Bool
  | .lit (.natVal _) => true
  | .app f a => HasNatLit f || HasNatLit a
  | .lam _ t b _ | .forallE _ t b _ => HasNatLit t || HasNatLit b
  | .letE _ t v b _ => HasNatLit t || HasNatLit v || HasNatLit b
  | .mdata _ e | .proj _ _ e => HasNatLit e
  | _ => false

/-- `decls` contains what the pure traversal reads from `e`: the constants of `e` and of every read
expression, the members and constructors of every inductive block, the inductive of every
constructor, `T` and `T.rec` for every recognized `T.casesOn` (whose value is not read), `T.rec`
for every inductive `T` with one constructor (the oracle reads its universe parameters to type a
projection of `T`), and `Nat` if a Nat literal is read. -/
def ReadClosed (decls : List ConstantInfo) (e : Expr) : Prop :=
  let inD := fun c => (findDecl decls c).isSome = true
  ConstsIn inD e ∧ (HasNatLit e → inD ``Nat) ∧
  ∀ ci ∈ decls, (∀ x, ReadExpr decls ci x → ConstsIn inD x ∧ (HasNatLit x → inD ``Nat)) ∧
    (∀ n ∈ ci.all, inD n) ∧ (∀ iv, ci = .inductInfo iv → ∀ n ∈ iv.ctors, inD n) ∧
    (∀ cv, ci = .ctorInfo cv → inD cv.induct) ∧
    (∀ iv, EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name = some iv →
      inD iv.name ∧ inD (mkRecName iv.name)) ∧
    (∀ iv, ci = .inductInfo iv → iv.ctors.length = 1 → inD (mkRecName iv.name))

/-- An inductive of `decls` whose fields the traversal may read: its `casesOn` is recognized or it has
one constructor (so it may be projected), and some constructor has a field. -/
def Eliminated (decls : List ConstantInfo) (iv : InductiveVal) : Prop :=
  ((EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ (.str iv.name "casesOn")).isSome ∨
    ∃ cn, iv.ctors = [cn]) ∧
    ∃ cn ∈ iv.ctors, ∃ cv, findDecl decls cn = some (.ctorInfo cv) ∧ 0 < cv.numFields

/-- The Lean sort of the inductive `iv` (`arityShape`) is `Prop` or never `Prop`: the fragment
test's condition on an eliminated inductive (`PhaseIDecl`, `sortZeroOrPos_of_phase`). Under the
renovated Lean kernel (lean4#14977) a large-eliminating block in `Sort u` may have fields at level
`u` (`Box (α : Sort u) : Sort u`), which are proofs at `u := 0` only; the erasure of a `casesOn`
or recursor whose discriminant's sort may be zero erases the fields under this condition
(`eligible_of_sortZeroOrPos`). -/
def SortZeroOrPos (iv : InductiveVal) : Prop :=
  ∃ k u, arityShape iv.type = some (k, u) ∧ (u = .zero ∨ u.isNeverZero = true)

/-- A recursor in the shape the fragment test admits, which the eraser does not keep as a constant:
`T.rec` of a member `T` of a block of inductive types of `decls`, which eliminates into every sort,
either of a block (one type or a mutual block) without indices whose induction hypotheses take no
arguments and are about the last fields of their constructor (`Erasure.recShapeInFragment`), or of
one inductive type with indices whose minor premises have no induction hypotheses
(`Erasure.recShapeIdxInFragment`), or of one inductive type with indices whose induction hypotheses
take no arguments and are about the last fields of their constructor
(`Erasure.recShapeIdxIhInFragment`), and outside the cases of `Erasure.recStaysConstant`, over the
block that `visitRec` reads from `decls`. -/
def RecInFragment (cfg : ErasureConfig) (decls : List ConstantInfo) (r : RecursorVal) : Prop :=
  ∃ T ivs cvs, r.name = mkRecName T ∧ T ∈ r.all ∧
    EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ r = some (ivs, cvs) ∧
    (recShapeInFragment r ivs cvs || recShapeIdxInFragment r ivs cvs ||
      recShapeIdxIhInFragment r ivs cvs) = true ∧
    recStaysConstant cfg.nat r ivs cvs = false

/-- **A recursor with induction hypotheses at any field position**: `T.rec` of a member `T` of a
block of `decls` without indices whose induction hypotheses take no arguments, at any
field position (`Erasure.recShapeGenE`), with a constructor without induction hypotheses in every
member (`Erasure.noRecCtorE`), not kept as a constant. -/
def RecRoute6 (cfg : ErasureConfig) (decls : List ConstantInfo) (r : RecursorVal) : Prop :=
  ∃ T ivs cvs, r.name = mkRecName T ∧ T ∈ r.all ∧
    EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ r = some (ivs, cvs) ∧
    (recShapeGenE r ivs cvs && noRecCtorE r ivs cvs) = true ∧
    recStaysConstant cfg.nat r ivs cvs = false

/-- **`Nat.rec` kept as a constant**: the recursor is `Nat.rec` and the eraser keeps it as a
constant (`Erasure.recStaysConstant`, under `nat := .machine`), over the block that `visitRec` reads
from `decls`. The complement of `RecInFragment` and `RecRoute6` at `Nat.rec`: both ask that the
recursor is not kept. Its λ□ constant has the body `Erasure.natRecMachineBody`. -/
def NatRecKept (cfg : ErasureConfig) (decls : List ConstantInfo) (r : RecursorVal) : Prop :=
  r.name = ``Nat.rec ∧ ∃ ivs cvs,
    EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ r = some (ivs, cvs) ∧
    recStaysConstant cfg.nat r ivs cvs = true

/-- The recursors of the members of the block of every recursor of `decls` are in `decls`, in the
shape the fragment admits, unless the block has the recursor's own name (one inductive): what the
fragment test reads besides a recursor (`Erasure.closureStep`, `companionSiblings`). -/
def RecSibsOK (cfg : ErasureConfig) (decls : List ConstantInfo) : Prop :=
  ∀ R, .recInfo R ∈ decls → ∀ n ∈ R.all, mkRecName n = R.name ∨
    ∃ R', .recInfo R' ∈ decls ∧ R'.name = mkRecName n ∧
      (RecInFragment cfg decls R' ∨ RecRoute6 cfg decls R')

/-- `RecSibsOK` for a list whose recursors are of blocks of one inductive. -/
theorem RecSibsOK.of_single {cfg : ErasureConfig} {decls : List ConstantInfo}
    (h : decls.all (fun | .recInfo R => R.all.map mkRecName == [R.name] | _ => true) = true) :
    RecSibsOK cfg decls := by
  intro R hR n hn
  have h1 := List.all_eq_true.1 h _ hR
  simp only [beq_iff_eq] at h1
  have h2 : mkRecName n ∈ R.all.map mkRecName := List.mem_map_of_mem hn
  rw [h1, List.mem_singleton] at h2
  exact .inl h2

/-- `x` mentions recursors of `decls` only in the shape that the fragment admits
(`RecInFragment`): what the fragment test checks of every recursor a read expression names
(`Erasure.declExclusion`). -/
def RecShaped (cfg : ErasureConfig) (decls : List ConstantInfo) (x : Expr) : Prop :=
  ConstsIn (fun c => ∀ rv, findDecl decls c = some (.recInfo rv) →
    RecInFragment cfg decls rv ∨ RecRoute6 cfg decls rv) x

/-- The fragment test reads the compiled pre-definitions (`Erasure.preDef?`) of the closure as it
reads values: their constants are in the closure (`Nat` for a Nat literal), they are plain
(`PlainExpr`), and they name recursors only in the shape the fragment admits (`RecShaped`). -/
def PreRead (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Prop :=
  ∀ ci ∈ decls, ∀ pre, preDef? view cfg ci = some pre →
    ConstsIn (fun c => (findDecl decls c).isSome) pre ∧
    (HasNatLit pre → (findDecl decls ``Nat).isSome) ∧ PlainExpr cfg pre ∧ RecShaped cfg decls pre

/-- A declaration of the closure is inside the first-phase fragment (Phase I): every quotient
constant; a recursor as `T.rec` of a recognized `T.casesOn` of the closure or of an inductive `T` of
the closure with one constructor, or in a shape that `RecInFragment` or `RecRoute6` admits, or
`Nat.rec` when the eraser keeps it as a constant (`NatRecKept`, under `nat := .machine`); safe, with
no `_unsafe_rec` companion (definitions and opaques: a `partial def` is an opaque with one), except
a definition by structural recursion (`Erasure.isStructuralRecursive`) under
`structural := .kernel` and one with a compiled pre-definition (`Erasure.preDef?`), and no
`implemented_by` target except that of a generated `T.ctorIdx` (`Erasure.genCtorIdx`); a definition
of a block of several functions only with a compiled pre-definition (`Erasure.mutualFix`);
inductives not nested, of a sort that is syntactically `Prop`, never zero, or, when the traversal
cannot eliminate them (`Eliminated`), not zero under every assignment (`PUnit`); when their
`casesOn` is recognized, of a sort that is never zero or without a constructor field that is an index of
the constructor's type (`substFields`); no `@[extern]` constructor under `preferAxiom`. -/
def PhaseIDecl (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) :
    ConstantInfo → Prop
  | .quotInfo _ => True
  | .recInfo r => (∃ T iv, r.name = mkRecName T ∧
      EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ (.str T "casesOn") = some iv ∧
      (findDecl decls (.str T "casesOn")).isSome) ∨
    (∃ T iv, r.name = mkRecName T ∧ findDecl decls T = some (.inductInfo iv) ∧
      iv.ctors.length = 1) ∨
    RecInFragment cfg decls r ∨ RecRoute6 cfg decls r ∨ NatRecKept cfg decls r
  | .defnInfo d => d.safety = .safe ∧ (view.find? (Compiler.mkUnsafeRecName d.name) = none ∨
      ((isStructuralRecursive (.defnInfo d) && cfg.structural == .kernel) ||
        (preDef? view cfg (.defnInfo d)).isSome) = true) ∧
      ((view.implementedBy? d.name).isNone || genCtorIdx view d) = true ∧
      (d.all = [d.name] ∨ (preDef? view cfg (.defnInfo d)).isSome = true)
  | .opaqueInfo o => o.isUnsafe = false ∧ view.find? (Compiler.mkUnsafeRecName o.name) = none ∧
      view.implementedBy? o.name = none
  | .axiomInfo a => a.isUnsafe = false ∧ view.implementedBy? a.name = none
  | .thmInfo _ => True
  | .inductInfo iv => iv.isUnsafe = false ∧ iv.numNested = 0 ∧
      (∃ n u, arityShape iv.type = some (n, u) ∧ (u = .zero ∨ u.isNeverZero = true ∨
        (mayBeNonZero iv.levelParams u = true ∧ ¬ Eliminated decls iv))) ∧
      ((EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ (.str iv.name "casesOn")).isSome →
        ∀ cn ∈ iv.ctors, ∀ cv, findDecl decls cn = some (.ctorInfo cv) →
          (substFields iv.type cv.numParams cv.type).all (·.isNone) = true)
  | .ctorInfo cv => cv.isUnsafe = false ∧ (cfg.1 = .preferAxiom → view.isExtern cv.name = false)

/-- Declarations that the λ□ environment holds as constants under their kername: definitions,
theorems, opaques and axioms (inductive types, constructors and recursors are inductive blocks or
are not emitted; `Quot.mk` and `Quot.lift` are erased by their own rules, `Quot` spines are types,
and the traversal holds `Quot.ind` as a λ□ axiom only when the oracle keeps a proof headed by
it). -/
def EmitsConst : ConstantInfo → Bool
  | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ => true
  | _ => false

/-- No two λ□ global declarations of the closure share a kername (the block-name half of the
collision check of `Erasure.collectDeps`): distinct inductive blocks have distinct block names
(`mutualBlockKername`), and no block name is the kername of a closure constant held as a λ□
constant (`EmitsConst`). An inductive type's own kername is not a λ□ declaration, so a root-level
`T` with `toKername T = mutualBlockKername [T]` is no collision. -/
def BlockNamesInj (decls : List ConstantInfo) : Prop :=
  ∀ iv₁ iv₂, (∃ ci ∈ decls, ci = .inductInfo iv₁) → (∃ ci ∈ decls, ci = .inductInfo iv₂) →
    (mutualBlockKername iv₁.all = mutualBlockKername iv₂.all → iv₁.all = iv₂.all) ∧
    ∀ ci ∈ decls, EmitsConst ci = true → toKername ci.name ≠ mutualBlockKername iv₁.all

/-- The declared type of every inductive of `decls` is syntactically an arity `Π x̄, Sort u`
(`arityShape`), which the fragment test checks on every inductive of the closure
(`Erasure.sortDecided`, run by `Erasure.collectDeps`): Lean's kernel also accepts an inductive
whose type reaches its sort only through δ, whose sort `casesSortLevel` cannot read. Reference:
`ind_arity_eq` (`MR common/theories/EnvironmentTyping.v:1651`), which requires the syntactic
arity. -/
def ArityTypes (decls : List ConstantInfo) : Prop :=
  ∀ iv, (∃ ci ∈ decls, ci = .inductInfo iv) → (arityShape iv.type).isSome

/-! ## 10. The side conditions of the erasure relations -/

/-- The λ□ block name of an inductive (`register_inductive`, `LeanToLambdaBox/Erasure.lean:464`,
`mutualBlockKername`, `LeanToLambdaBox/Basic.lean:47`). -/
def blockKername (iv : InductiveVal) : Kername :=
  mutualBlockKername iv.all

/-- The λ□ inductive of the Lean inductive `T`. -/
def IndIdOf (σ : EvalEnv) (T : Name) : Option InductiveId :=
  match findDecl σ.decls T with
  | some (.inductInfo iv) => (iv.all.idxOf? T).map fun j => ⟨blockKername iv, j⟩
  | _ => none

/-- A spine whose head is a constructor, a recognized `casesOn` constant, an erased quotient
constant (`quotEvalArity`) or a recursor. -/
def SpecialSpine (σ : EvalEnv) (e : Expr) : Prop :=
  ∃ c us, e.getAppFn = .const c us ∧
    ((∃ cv, findDecl σ.decls c = some (.ctorInfo cv)) ∨ (σ.casesOn? c).isSome ∨
      (∃ qv, findDecl σ.decls c = some (.quotInfo qv) ∧ (quotEvalArity qv.kind).isSome) ∨
      ∃ rv, findDecl σ.decls c = some (.recInfo rv))

/-- The number of fields of a constructor of `σ`. -/
def ctorFields (σ : EvalEnv) (c : Name) : Option Nat :=
  match findDecl σ.decls c with
  | some (.ctorInfo cv) => some cv.numFields
  | _ => none

/-- The inductive `T` is in `Prop` in the Metalean environment. Reference: `isPropositional`
(`MR P/PCUICFirstorder.v:109`), on Metalean's level of the block. -/
def PropInductive {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (T : Name) : Prop :=
  ∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts),
    B T = some (.ind η s) ∧ (E.get η).block.level = .zero

/-- `t` is a proof. Reference: `Is_proof` (`MR P/PCUICElimination.v:22`). -/
def IsProof {ζ : Metalean.Sigs} {ℓ n : Nat} (E : Metalean.Env ζ) (Γ : Metalean.Ctx ζ ℓ 0 n)
    (t : Metalean.Expr ζ ℓ n) : Prop :=
  ∃ T, E[Γ] ⊢ t : T ∧ E[Γ] ⊢ T : .prop

/-- Elimination of `T` is informative only through a subsingleton: whenever a constructor
application of `T` is a proof, `T` has at most one constructor and every field of the application
is a proof. Reference: `Subsingleton` (`MR P/PCUICElimination.v:45`), with Metalean's saturated
constructor nodes (fields `fds`, `recFds` after the parameters `ps`) in place of `mkApps (tConstruct
ind n u) args` and `skipn (ind_npars mdecl) args`, in the well-formed environment `E` and context
`Γ` (MetaRocq quantifies over well-formed extensions, which `E` is a fixed one of here; PCUIC typing
in `Γ` implies `wf_local Σ Γ`). -/
def Subsingleton {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (T : Name) : Prop :=
  ∀ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts),
    B T = some (.ind η s) →
    ∀ {ℓ n : Nat} (Γ : Metalean.Ctx ζ ℓ 0 n) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Metalean.Level ℓ)
      (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n)
      (fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ ℓ n)
      (recFds : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ ℓ n),
      Metalean.EnvWF E → E[Γ] ⊢ ok → IsProof E Γ (.ctor η s c ls ps fds recFds) →
      ι.nctors s ≤ 1 ∧ (∀ f, IsProof E Γ (fds f)) ∧ ∀ f, IsProof E Γ (recFds f)

/-- Every field of a typed constructor node of `T` is erasable: the erasure of a `casesOn` that is
reduced at erasure time (`CasesReduced`) replaces these fields by `□`.
Reference: none (MetaRocq reduces `case` on proofs at run time, `MR E/EWcbvEval.v:162`). -/
def FieldsErasable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (T : Name) : Prop :=
  ∀ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts),
    B T = some (.ind η s) →
    ∀ {ℓ n : Nat} (Γ : Metalean.Ctx ζ ℓ 0 n) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Metalean.Level ℓ)
      (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n)
      (fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ ℓ n)
      (recFds : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ ℓ n),
      Metalean.EnvWF E → E[Γ] ⊢ ok → (∃ U, E[Γ] ⊢ .ctor η s c ls ps fds recFds : U) →
      (∀ f, IsErasable E Γ (fds f)) ∧ ∀ f, IsErasable E Γ (recFds f)

/-- The members of a recursor's block as `visitRec` builds them for `recFix`
(`LeanToLambdaBox/Erasure.lean:986-992`), from the `gi`-th minor premise on: each inductive type
with the binder names of its motive's type, its λ□ inductive, and, for each of its constructors, the
position of its minor premise among all minors, the minor's shape and the constructor's argument
mask, every field kept (`register_inductive` without `remove_irrel_constr_args`). -/
def recMembers (σ : EvalEnv) (minors : List RecMinor) :
    Nat → List InductiveVal → List (List Name) → Option (List RecMember)
  | gi, iv :: ivs, xs :: xss => do
    let indid ← IndIdOf σ iv.name
    let masks ← iv.ctors.mapM fun c => (ctorFields σ c).map fun k =>
      (Array.replicate k .keep : ConstructorArgMask)
    let ms := (minors.drop gi).take iv.ctors.length
    let rest ← recMembers σ minors (gi + iv.ctors.length) ivs xss
    pure (⟨iv.name, xs, indid, (List.range ms.length).map fun c =>
      (gi + c, ms.getD c default, masks.getD c #[])⟩ :: rest)
  | _, _, _ => pure []

/-- The λ□ fixpoint that `visitRec` builds for the recursor `rv` applied at the levels `us`
(`recFix`, `LeanToLambdaBox/Erasure.lean:787`), with the shapes `minors` of its minor premises
(`recShape`): the function of the major premise's inductive `rv.getMajorInduct` in the fixpoint of
the block's members (`recMembers`). The `case` on the major premise is replaced by its alternative
applied to `□` (`direct`) only if the major's declared sort may be zero at the levels, and then the
fields of the block's one-constructor inductives are erasable (`FieldsErasable`); the block's
inductives are subsingletons when their values are proofs (`Subsingleton`, as for a `casesOn`);
the fixpoint is closed under the bindings of the minors and has no free variable. Reference: none
(MetaRocq has no recursors). -/
def RecFixOf {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv)
    (rv : RecursorVal) (us : List Level) (minors : List RecMinor) (F : LBTerm) : Prop :=
  ∃ ivs cvs motives members T ivT j direct, σ.recBlock? rv = some (ivs, cvs) ∧
    recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) ∧
    minors.length = rv.numMinors ∧ recMembers σ minors 0 ivs motives = some members ∧
    rv.getMajorInduct = T ∧ findDecl σ.decls T = some (.inductInfo ivT) ∧
    rv.all.idxOf? T = some j ∧
    (direct = false → ∃ l, casesSortLevel ivT us = some l ∧ l.isNeverZero = true) ∧
    (direct = true → ∀ iv ∈ ivs, iv.ctors.length = 1 → FieldsErasable E B iv.name) ∧
    (∀ t ∈ rv.all, Subsingleton E B t) ∧
    F = recFix rv.numMinors rv.numParams direct members j ∧
    closedn rv.numMinors F = true ∧ ∀ x, hasFVar x F = false

/-- The let-bindings of `visitRec`'s output (`LeanToLambdaBox/Erasure.lean:1003`): the erased minor
premises bound in order around `b`, the one at position `d` under the `d` bindings before it. -/
def recLets : Nat → List (LBTerm × RecMinor) → LBTerm → LBTerm
  | _, [], b => b
  | d, (m, mi) :: ms, b => .letIn (binderNameOf mi.name) (lbLift d 0 m) (recLets (d + 1) ms b)

/-! ### Blocks of functions

The eraser turns a block of definitions by structural recursion into one λ□ fixpoint with a body for each member
(`Erasure.visitMutual`). A body is the erasure of the member's compiled pre-definition, in which each member of the block is a
fix variable; the fixpoint abstracts all of them. A definition that is alone in its block is a block of one member. Counterpart:
MetaRocq's `erases_tFix` (`MR E/Extract.v:122`) for a block; there the members are bound variables of the source. -/

/-- A member of a block of functions: its name, the fix variable that stands for it, its compiled pre-definition, the translation
of the constant, and the erased pre-definition. -/
structure FixMember (ζ : Metalean.Sigs) (ℓ : Nat) where
  name : Name
  x : FVarId
  pre : Lean.Expr
  t : Metalean.Expr ζ ℓ 0
  b : LBTerm

/-- The locals of the bodies: a fix variable for each member. -/
def fixCtx {ζ : Metalean.Sigs} {ℓ : Nat} (ms : List (FixMember ζ ℓ)) : MLCtx ζ ℓ 0 :=
  ms.map fun m => (some m.x, .vfix m.t)

/-- The free variables `xs` become the bound variables `k, k + 1, …`. -/
def absFixAt : List FVarId → Nat → LBTerm → LBTerm
  | [], _, b => b
  | x :: xs, k, b => absFixAt xs (k + 1) (toBvar x k b)

/-- The fix variables `xs` of a block become bound: the last one is the innermost (`Erasure.mkDef`). -/
def absFix (xs : List FVarId) (b : LBTerm) : LBTerm := absFixAt xs.reverse 0 b

/-- The definitions of the λ□ fixpoint of a block. -/
def fixDefs {ζ : Metalean.Sigs} {ℓ : Nat} (ms : List (FixMember ζ ℓ)) : List (@FixDef LBTerm) :=
  ms.map fun m => ⟨fixDefName m.name, absFix (ms.map (·.x)) m.b, 0⟩

/-- A member of a block of several functions is a definition that is not axiomatized, no recognized `casesOn` and no atom. -/
def FixMemberC {ζ : Metalean.Sigs} {ℓ : Nat} (σ : EvalEnv) (m : FixMember ζ ℓ) : Prop :=
  (∀ ci, findDecl σ.decls m.name = some ci → ci.isDefinition = true ∧ σ.axiomatized ci = false) ∧ σ.casesOn? m.name = none ∧
    σ.isAtom m.name = false

/-- The side conditions on a block `ms`, whose members have the level parameters `lvls` and are used at the levels `us` in a
context with the level parameters `lps`: distinct names and fix variables; each member is a declaration with a compiled
pre-definition, which mentions the members only at their own level parameters and has a translation. A block has one member or its
members satisfy `FixMemberC`; for one member, the rule `constFix` has these conditions as premises. -/
structure FixBlockC {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (σ : EvalEnv) (lvls : List Name)
    (us : List Level) (ms : List (FixMember ζ lps.length)) : Prop where
  names : (ms.map (·.name)).Nodup
  vars : (ms.map (·.x)).Nodup
  decl : ∀ m ∈ ms, ∃ ci, findDecl σ.decls m.name = some ci ∧ σ.recPre? ci = some m.pre ∧ ci.levelParams = lvls
  at_ : ∀ m ∈ ms, ∀ m' ∈ ms, ConstAt m'.name (lvls.map .param) m.pre
  tr : ∀ m ∈ ms, ∃ p : Metalean.Expr ζ lvls.length 0, TrM E B lvls .nil [] m.pre p
  trC : ∀ m ∈ ms, TrM E B lps .nil [] (.const m.name us) m.t
  multi : ms.length = 1 ∨ ∀ m ∈ ms, FixMemberC σ m

mutual
/-- The erasure relation. `σ` gives the atoms (erased only to `□`), the constructors and the
recognized `casesOn` constants. Constructor and `casesOn` spines are erased as a whole (λ□
`construct` applied to parameters, fields and extra arguments; λ□ `case` on the major with one
alternative per constructor, applied to the extra arguments); spines with fewer arguments than
the arity erase as their η-expansion; a `casesOn` on a one-constructor inductive with
erasable fields may erase as its reduced form (`casesReduced`, as the eraser emits it when the
discriminant's sort may be zero). `Quot.mk α r a` erases as its element and `Quot.lift α r β f h q`
as `f` applied to `q`. A recursor spine erases as the fixpoint of its block over its
let-bound minors, as the eraser emits it, or with closed minors substituted (`recLet`,
`recFix`). A constant erased through its compiled pre-definition erases as a λ□ constant (`const`) or
as its fixpoint (`constFix`), and a recursive call inside the fixpoint body as the fix variable
(`fixVar`). Constructors of `Prop` inductives and eliminations of
inductives that are not subsingletons have no rule but `box`, as in MetaRocq. Reference: `MR E/Extract.v:88 erases`; MC §7.3, Fig. 18. -/
inductive Erases {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) : {n : Nat} → Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n → Expr →
    LBTerm → Prop
  /-- `erases_tRel` (`MR E/Extract.v:89`). -/
  | bvar : Erases E B lps σ Γ Δ (.bvar i) (.bvar i)
  /-- `erases_tVar` (`:90`), the traversal's free variables. -/
  | fvar : Erases E B lps σ Γ Δ (.fvar x) (.fvar x)
  /-- `erases_tLambda` (`:93`); the binder's translation is a type (lean4lean's `TrExprS.lam`
  requires `IsType` likewise). -/
  | lam : TrM E B lps Γ Δ A A' → E[Γ] ⊢ A' typ → Erases E B lps σ (Γ.snoc A') (Δ.pushLam none) b b' →
      Erases E B lps σ Γ Δ (.lam x A b bi) (.lambda (binderNameOf x) b')
  /-- `erases_tLetIn` (`:96`); the value's translation is typed (lean4lean's `TrExprS.letE`
  requires `HasType` likewise). -/
  | letE : TrM E B lps Γ Δ v v₀ → (∃ T, E[Γ] ⊢ v₀ : T) → Erases E B lps σ Γ Δ v v' →
      Erases E B lps σ Γ ((none, .vlet v₀) :: Δ) b b' →
      Erases E B lps σ Γ Δ (.letE x T v b nd) (.letIn (binderNameOf x) v' b')
  /-- `erases_tApp` (`:101`), heads other than constructors and `casesOn`. -/
  | app : ¬ SpecialSpine σ f → Erases E B lps σ Γ Δ f f' → Erases E B lps σ Γ Δ a a' →
      Erases E B lps σ Γ Δ (.app f a) (.app f' a')
  /-- `erases_tConst` (`:104`), for constants that are neither atoms nor special nor recursors. -/
  | const : σ.isAtom c = false → specialArity σ c = none →
      (∀ rv, findDecl σ.decls c ≠ some (.recInfo rv)) →
      Erases E B lps σ Γ Δ (.const c us) (.const (toKername c))
  /-- Inside the fixpoint body of a constant erased through its compiled pre-definition, a
  recursive call: the constant erases to the fix variable `x` (`visitConst`,
  `LeanToLambdaBox/Erasure.lean:940`), a fix-variable local of `Δ` (`MLDecl.vfix`) that stands
  for the constant's translation at the call's levels; `mkDef` abstracts it. -/
  | fixVar {t : Metalean.Expr ζ lps.length n} :
      σ.isAtom c = false → TrM E B lps Γ Δ (.const c us) t → Δ.findFix x = some t →
      Erases E B lps σ Γ Δ (.const c us) (.fvar x)
  /-- A definition, not a recognized `casesOn`, erased through its compiled pre-definition `pre`,
  as its λ□ fixpoint (the form the unfolding of `tFix` substitutes for the recursive calls): one
  definition for each member of the block `ms` of `c` (`FixBlockC`; one member for a definition that is
  alone in its block), named after it, recursive-argument index 0, whose body abstracts the fix
  variables of the block from an erasure of the member's pre-definition at the constant's levels `us`,
  in which the fix variable of a member stands for the member's translation (`fixCtx`); the fixpoint is
  closed, without free variables. Reference: `erases_tFix` (`MR E/Extract.v:122`). -/
  | constFix {ms : List (FixMember ζ lps.length)} {i : Nat} {m : FixMember ζ lps.length} :
      findDecl σ.decls c = some ci → ci.isDefinition = true → σ.casesOn? c = none →
      σ.isAtom c = false → σ.axiomatized ci = false → σ.recPre? ci = some pre →
      FixBlockC E B lps σ ci.levelParams us ms → ms[i]? = some m → m.name = c →
      (∀ m' ∈ ms, Erases E B lps σ .nil (fixCtx ms) (Pure.instLevels ci.levelParams us m'.pre) m'.b) →
      closedn 0 (.fix (fixDefs ms) i) = true → (∀ y, hasFVar y (.fix (fixDefs ms) i) = false) →
      Erases E B lps σ Γ Δ (.const c us) (.fix (fixDefs ms) i)
  /-- `erases_tConstruct` (`:106`, `~~ isPropositional`) under applications, parameters
  kept. -/
  | ctor {as : List Expr} {as' : List LBTerm} :
      findDecl σ.decls c = some (.ctorInfo cv) → ¬ PropInductive E B cv.induct →
      IndIdOf σ cv.induct = some iid →
      cv.numParams + cv.numFields ≤ as.length → as.length = as'.length →
      (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → Erases E B lps σ Γ Δ a a') →
      Erases E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) (mkApps (.construct iid cv.cidx []) as')
  /-- `erases_tCase` (`:111`, `Subsingleton`): `casesOn` with at least its arity, not reduced at
  erasure time (`CasesReduced`); parameters, motive and indices are dropped; alternatives under their
  fields' binders. -/
  | cases {pre alts extra : List Expr} {brs : List (List BinderName × LBTerm)} {extra' : List LBTerm} :
      σ.casesOn? c = some iv → ¬ CasesReduced iv us → Subsingleton E B iv.name →
      IndIdOf σ iv.name = some iid →
      pre.length = casesMajor iv → alts.length = iv.ctors.length →
      Erases E B lps σ Γ Δ maj maj' →
      brs.length = alts.length → (∀ (i : Nat) cn, iv.ctors[i]? = some cn → (ctorFields σ cn).isSome) →
      (∀ (i : Nat) cn alt br k, iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields σ cn = some k → ErasesAlt E B lps σ Γ Δ k alt br) →
      extra.length = extra'.length →
      (∀ (i : Nat) a a', extra[i]? = some a → extra'[i]? = some a' → Erases E B lps σ Γ Δ a a') →
      Erases E B lps σ Γ Δ (mkAppN (.const c us) (pre ++ [maj] ++ alts ++ extra).toArray)
        (mkApps (.case (iid, iv.numParams) maj' brs) extra')
  /-- The reduced form of a `casesOn` on a one-constructor inductive whose fields are erasable
  (`FieldsErasable`): the erased alternative applied to `□` for each field and to the extra
  arguments; the discriminant is not erased (`visitCases`, `LeanToLambdaBox/Erasure.lean:870`;
  `eval_iota_sing`, `MR E/EWcbvEval.v:162`, at erasure time). The eraser emits it exactly when
  `CasesReduced` (the discriminant's sort may be zero); the rule does not read the `casesOn`'s
  levels, so it is stable under universe instantiation (`Erases.instLevels`). Constructors with
  index fields are not modelled (excluded from the fragment by `Erasure.collectDeps`). -/
  | casesReduced {pre extra : List Expr} {extra' : List LBTerm} :
      σ.casesOn? c = some iv → FieldsErasable E B iv.name →
      iv.ctors = [cn] → findDecl σ.decls cn = some (.ctorInfo cv) →
      (indexFields cv.numParams cv.type).all (·.isNone) = true →
      pre.length = casesMajor iv → Erases E B lps σ Γ Δ alt alt' →
      extra.length = extra'.length →
      (∀ (i : Nat) a a', extra[i]? = some a → extra'[i]? = some a' → Erases E B lps σ Γ Δ a a') →
      Erases E B lps σ Γ Δ (mkAppN (.const c us) (pre ++ [maj] ++ [alt] ++ extra).toArray)
        (mkApps alt' (List.replicate cv.numFields .box ++ extra'))
  /-- A spine with an arity (`specialArity`) and missing arguments erases as its η-expansion
  (`EvalEnv.etaSpine?`; `withAppEtaToMinArity`). -/
  | eta {as : List Expr} : σ.etaSpine? c us as = some e' → Erases E B lps σ Γ Δ e' t →
      Erases E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) t
  /-- `erases_tProj` (`:118`, `Subsingleton`), on a structure whose block is in `Prop` or whose
  declared sort is never zero: a block whose level may be both `0` and not `0` (sort `Sort u`) is
  not propositional in λ□, while its projection out of a proof erased to `□` would need λ□'s
  `projProp` (the `casesOn` counterpart is `¬ CasesReduced`). -/
  | proj : Subsingleton E B S → IndIdOf σ S = some iid → findDecl σ.decls S = some (.inductInfo iv) →
      (PropInductive E B S ∨ ∃ n u, arityShape iv.type = some (n, u) ∧ u.isNeverZero = true) →
      Erases E B lps σ Γ Δ e e' →
      Erases E B lps σ Γ Δ (.proj S i e) (.proj ⟨iid, iv.numParams, i⟩ e')
  /-- Nat literals under `cfg.nat = .peano` (`visitLiteral`). -/
  | litZero : IndIdOf σ ``Nat = some iid → Erases E B lps σ Γ Δ (.lit (.natVal 0)) (.construct iid 0 [])
  | litSucc : IndIdOf σ ``Nat = some iid → Erases E B lps σ Γ Δ (.lit (.natVal k)) t →
      Erases E B lps σ Γ Δ (.lit (.natVal (k + 1))) (.app (.construct iid 1 []) t)
  /-- `Quot.mk α r a` with at least its three arguments: the erasure of the element applied to the
  extra arguments; a quotient is represented by its elements, as in Lean's code generator
  (`visitConstApp`, `LeanToLambdaBox/Erasure.lean:949`). -/
  | quotMk {extra : List Expr} {extra' : List LBTerm} :
      findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor → Erases E B lps σ Γ Δ a a' →
      extra.length = extra'.length →
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' → Erases E B lps σ Γ Δ x x') →
      Erases E B lps σ Γ Δ (mkAppN (.const c us) ([α, r, a] ++ extra).toArray) (mkApps a' extra')
  /-- `Quot.lift α r β f h q` with at least its six arguments: the erasure of `f` applied to that of
  `q` and to the extra arguments (`visitConstApp`, `LeanToLambdaBox/Erasure.lean:953`). -/
  | quotLift {extra : List Expr} {extra' : List LBTerm} :
      findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift → Erases E B lps σ Γ Δ f f' →
      Erases E B lps σ Γ Δ q q' → extra.length = extra'.length →
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' → Erases E B lps σ Γ Δ x x') →
      Erases E B lps σ Γ Δ (mkAppN (.const c us) ([α, r, β, f, h, q] ++ extra).toArray)
        (mkApps f' (q' :: extra'))
  /-- A recursor applied to its parameters, motives, minor premises, indices and major premise and
  to extra arguments, as `visitRec` erases it (`LeanToLambdaBox/Erasure.lean:971`): the erased
  minors let-bound in order (`recLets`) around the block's fixpoint (`RecFixOf`) applied to the erased
  indices and major premise, the whole applied to the erased extra arguments; the parameters and
  motives are dropped. -/
  | recLet {ps ms mins is extra : List Expr} {mins' is' extra' : List LBTerm} :
      findDecl σ.decls c = some (.recInfo rv) → RecFixOf E B σ rv us minors F →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      is.length = rv.numIndices → mins.length = mins'.length →
      (∀ (i : Nat) x x', mins[i]? = some x → mins'[i]? = some x' → Erases E B lps σ Γ Δ x x') →
      is.length = is'.length →
      (∀ (i : Nat) x x', is[i]? = some x → is'[i]? = some x' → Erases E B lps σ Γ Δ x x') →
      Erases E B lps σ Γ Δ maj maj' → extra.length = extra'.length →
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' → Erases E B lps σ Γ Δ x x') →
      Erases E B lps σ Γ Δ (mkAppN (.const c us) (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).toArray)
        (mkApps (recLets 0 (mins'.zip minors)
          (mkApps F ((is' ++ [maj']).map (lbLift rv.numMinors 0)))) extra')
  /-- A recursor application whose minor premises are erased to closed λ□ values, which the λ□
  evaluation of `recLet`'s bindings substitutes into the fixpoint: the fixpoint with the erased
  minors substituted, applied to the erased indices, major premise and extra arguments. It is the
  form of the induction hypotheses in the λ□ unfolding of the fixpoint. -/
  | recFix {ps ms mins is extra : List Expr} {ws is' extra' : List LBTerm} :
      findDecl σ.decls c = some (.recInfo rv) → RecFixOf E B σ rv us minors F →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      is.length = rv.numIndices → mins.length = ws.length →
      (∀ (i : Nat) x x', mins[i]? = some x → ws[i]? = some x' → Erases E B lps σ Γ Δ x x') →
      (∀ w ∈ ws, closedn 0 w = true ∧ (∀ x, hasFVar x w = false) ∧ LBFixed w) →
      is.length = is'.length →
      (∀ (i : Nat) x x', is[i]? = some x → is'[i]? = some x' → Erases E B lps σ Γ Δ x x') →
      Erases E B lps σ Γ Δ maj maj' → extra.length = extra'.length →
      (∀ (i : Nat) x x', extra[i]? = some x → extra'[i]? = some x' → Erases E B lps σ Γ Δ x x') →
      Erases E B lps σ Γ Δ (mkAppN (.const c us) (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).toArray)
        (mkApps (substl ws.reverse F) (is' ++ [maj'] ++ extra'))
  /-- Metadata is transparent. -/
  | mdata : Erases E B lps σ Γ Δ e e' → Erases E B lps σ Γ Δ (.mdata d e) e'
  /-- `erases_box` (`:140`). -/
  | box : ErasableS E B lps Γ Δ e → Erases E B lps σ Γ Δ e .box

/-- A `casesOn` alternative erased under its `k` field binders: leading λs are peeled, missing
ones η-introduced (`lambdaOrIntroToArity`, `LeanToLambdaBox/Erasure.lean:592`). A λ may also be
η-introduced (`intro` has no shape premise): its branch is then a λ□ β-redex of the peeled one, and
the relation is closed under substituting a λ for an alternative that is a variable. Reference: the
branches of `MR E/Extract.v:111 erases_tCase`. -/
inductive ErasesAlt {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) : {n : Nat} → Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n → Nat →
    Expr → List BinderName × LBTerm → Prop
  | done : Erases E B lps σ Γ Δ e t → ErasesAlt E B lps σ Γ Δ 0 e ([], t)
  | lam : TrM E B lps Γ Δ A A' → E[Γ] ⊢ A' typ →
      ErasesAlt E B lps σ (Γ.snoc A') (Δ.pushLam none) k b (ns, t) →
      ErasesAlt E B lps σ Γ Δ (k + 1) (.lam x A b bi) (binderNameOf x :: ns, t)
  | intro : TrM E B lps Γ Δ e e' →
      E[Γ] ⊢ e' : .forallE A' B'' →
      ErasesAlt E B lps σ (Γ.snoc A') (Δ.pushLam none) k (.app (e.liftLooseBVars' 0 1) (.bvar 0))
        (ns, t) →
      ErasesAlt E B lps σ Γ Δ (k + 1) e (nm :: ns, t)
end

/-- The λ□ environment holds the erasure of `T`'s block: parameters, one body per type in `all`
order, constructors in order with their field counts, `propositional` iff the type is in `Prop`.
Reference: `MR E/Extract.v:282 erases_mutual_inductive_body`, `:276 erases_one_inductive_body`. -/
def ErasesInd {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv)
    (lenv : GlobalDeclarations) (T : Name) : Prop :=
  ∃ iv, findDecl σ.decls T = some (.inductInfo iv) ∧
    ∀ j n, iv.all[j]? = some n → ∃ iv' mib ob, findDecl σ.decls n = some (.inductInfo iv') ∧
      lookupInd lenv ⟨blockKername iv, j⟩ = some (mib, ob) ∧ mib.npars = iv.numParams ∧
      ob.ctors.length = iv'.ctors.length ∧
      (∀ (k : Nat) cn, iv'.ctors[k]? = some cn → ∃ (cv : ConstructorVal) (cb : ConstructorBody), findDecl σ.decls cn = some (.ctorInfo cv) ∧
        ob.ctors[k]? = some cb ∧ cb.nargs = cv.numFields) ∧
      (ob.propositional = true ↔ PropInductive E B n)

/-- A constant's λ□ body erases its Lean value: none for declarations without value and for
remapped externs; for a definition erased through its compiled pre-definition `pre`
(`EvalEnv.recPre?`), the λ□ fixpoint of its block at the place of the definition: one definition for each
member (`FixBlockC`), named after it, recursive-argument index 0, whose body abstracts the fix variables of
the block from an erasure of the member's pre-definition in which the fix variable of a member is a local
(`MLDecl.vfix`) standing for the member's translation at the block's level parameters, closed and without
free variables (`visitMutual`, `LeanToLambdaBox/Erasure.lean:1269`); an erasure of the value otherwise. Reference:
`MR E/Extract.v:264 erases_constant_body`. -/
def ErasesDecl {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv)
    (ci : ConstantInfo) (cb : ConstantBody) : Prop :=
  match ci.value? (allowOpaque := true) with
  | none => cb.cst_body = none
  | some v => (σ.axiomatized ci = true ∧ cb.cst_body = none) ∨
    (σ.axiomatized ci = false ∧ σ.recPre? ci = none ∧ ∃ b', cb.cst_body = some b' ∧
      Erases E B ci.levelParams σ .nil [] v b') ∨
    (σ.axiomatized ci = false ∧ ∃ (pre : Expr) (ms : List (FixMember ζ ci.levelParams.length)) (i : Nat)
      (m : FixMember ζ ci.levelParams.length), σ.recPre? ci = some pre ∧
      cb.cst_body = some (.fix (fixDefs ms) i) ∧
      FixBlockC E B ci.levelParams σ ci.levelParams (ci.levelParams.map .param) ms ∧
      ms[i]? = some m ∧ m.name = ci.name ∧
      (∀ m' ∈ ms, Erases E B ci.levelParams σ .nil (fixCtx ms) m'.pre m'.b) ∧
      closedn 0 (.fix (fixDefs ms) i) = true ∧ ∀ y, hasFVar y (.fix (fixDefs ms) i) = false)

/-- The λ□ environment contains erasures of the erased term's dependencies, transitively, incl.
the inductive blocks of its constructors, cases and projections. Reference:
`MR E/Extract.v:306 erases_deps`. -/
inductive ErasesDeps {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv)
    (lenv : GlobalDeclarations) : LBTerm → Prop
  | box : ErasesDeps E B σ lenv .box
  | bvar : ErasesDeps E B σ lenv (.bvar i)
  | fvar : ErasesDeps E B σ lenv (.fvar x)
  | lambda : ErasesDeps E B σ lenv b → ErasesDeps E B σ lenv (.lambda na b)
  | letIn : ErasesDeps E B σ lenv v → ErasesDeps E B σ lenv b →
      ErasesDeps E B σ lenv (.letIn na v b)
  | app : ErasesDeps E B σ lenv f → ErasesDeps E B σ lenv a → ErasesDeps E B σ lenv (.app f a)
  /-- `erases_deps_tConst` (`:324`), indexed by the source constant. -/
  | const : findDecl σ.decls c = some ci → lookupConst lenv (toKername c) = some cb →
      ErasesDecl E B σ ci cb → (∀ b, cb.cst_body = some b → ErasesDeps E B σ lenv b) →
      ErasesDeps E B σ lenv (.const (toKername c))
  /-- `erases_deps_tConstruct` (`:329`). -/
  | construct : IndIdOf σ T = some iid → ErasesInd E B σ lenv T →
      (∀ a ∈ args, ErasesDeps E B σ lenv a) → ErasesDeps E B σ lenv (.construct iid c args)
  /-- `erases_deps_tCase` (`:334`). -/
  | case : IndIdOf σ T = some iid → ErasesInd E B σ lenv T → ErasesDeps E B σ lenv d →
      (∀ br ∈ brs, ErasesDeps E B σ lenv br.2) → ErasesDeps E B σ lenv (.case (iid, np) d brs)
  /-- `erases_deps_tProj` (`:343`). -/
  | proj : IndIdOf σ T = some p.indType → ErasesInd E B σ lenv T → ErasesDeps E B σ lenv d →
      ErasesDeps E B σ lenv (.proj p d)
  /-- `erases_deps_tFix` (`:352`). -/
  | fix : (∀ d ∈ defs, ErasesDeps E B σ lenv d.body) → ErasesDeps E B σ lenv (.fix defs i)

end EraseProof
