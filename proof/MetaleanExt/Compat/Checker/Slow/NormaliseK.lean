/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Slow.Normalise
public import MetaleanExt.Compat.Level.Kernel

/-!
# Compatibility: the normaliser's queries with the kernel-reducible level decisions

`QueryK.reduce`, …, `QueryK.body` are `Metalean.Checker.Slow.Query`'s functions
(`Metalean/Checker/Slow/Normalise.lean`) with the same bodies, elaborated with the instances of
`Metalean.Compat.Level.Kernel` (priority `high`): the tests `level{ls} = .zero` (`reduce`),
`u = .zero` (`body`), `IsStructure` (`proofRecr`, `stuckRecr`, `readRecr`, `canonical`) and the
comparison of index forms (`proofRecr`) are decided by instances the kernel evaluates. The
equation lemmas (`proofRecr_eq`, …, `reduce_eq`, `body_eq`) state that each twin is upstream's
function. The twins still decide the equality of terms and of normal forms (`stuckRecr`,
`proofRecr`) by the derived `DecidableEq` instances of `Expr` and `Form`, which compare levels by
upstream's `Level.instDecidableEq`.

Counterpart: none (an implementation device for kernel evaluation).
-/

@[expose] public section

namespace Metalean.Checker.Slow

open Normalisation Program

variable {ζ : Sigs} {ℓ n : Nat}

namespace QueryK

open Query (select)

variable {E : Env ζ} {α : Type} {ι : IndSig}

scoped instance (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Decidable (SingletonCase (E := E) η (s := s) c) :=
  decidable_of_iff
    ((∀ j, j = c) ∧ (∀ _ : Fin (ι.ctors s c).nfields, False) ∧
      (∀ _ : Fin (ι.ctors s c).nrecFields, False) ∧ ¬(E.get η).block.IsStructure s c)
    ⟨fun ⟨hu, hf, hr, hn⟩ => ⟨hu, ⟨hf⟩, ⟨hr⟩, hn⟩,
      fun h => ⟨h.unique, h.fields.elim, h.recursive.elim, h.nonstruct⟩⟩

section

variable (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
  (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ)
  (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : Fin ι.nsorts → Expr ζ ℓ n)
  (cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n)
  (is : Fin (ι.nindices s) → Expr ζ ℓ n)
  (stop : Program (Query E ℓ) α) (next : Expr ζ ℓ n → Program (Query E ℓ) α)

def params :=
  Fin.mapM fun p => ask (Query.term (E := E) Γ (ps p) ((E.get η).block.paramType ls ps p))

def indices :=
  Fin.mapM fun i => ask (Query.term (E := E) Γ (is i) ((E.get η).block.indexType ls s ps is i))

def proofRecr (a : Expr ζ ℓ n) : Program (Query E ℓ) α :=
  let D := (E.get η).block
  select (D.IsStructure s)
    (fun c h => next (D.iotaRhs η ls u ps ms cs s c (fun f => h.projTerm η ls ps f a) h.recursive))
    (select (SingletonCase (E := E) η (s := s)) (fun c h => do
      let js := (D.ctors s c).targetIndex ls ps h.fields.elim
      let xs ← indices Γ η s ls ps is
      let ys ← indices Γ η s ls ps js
      if xs = ys then next (D.iotaRhs η ls u ps ms cs s c h.fields.elim h.recursive.elim)
      else stop) stop)

def stuckRecr (a : Expr ζ ℓ n) : Program (Query E ℓ) α :=
  let D := (E.get η).block
  select (D.IsStructure s) (fun c h =>
    let fs := fun f => h.projTerm η ls ps f a
    if ∃ f, Expr.recr η s ls u ps ms cs is a = fs f then stop
    else next (D.iotaRhs η ls u ps ms cs s c fs h.recursive)) stop

def dataRecr : Expr ζ ℓ n → Program (Query E ℓ) α
  | .ctor (ι := ι') _ t c _ _ fs rs =>
    if he : ι' = ι then by
      subst ι'
      exact if ht : t = s then by
        subst t
        exact next ((E.get η).block.iotaRhs η ls u ps ms cs s c fs rs)
      else .invalid
    else .invalid
  | a => stuckRecr η s ls u ps ms cs is stop next a

def applyFn (a : Expr ζ ℓ n) : Expr ζ ℓ n → Program (Query E ℓ) α
  | .lam _ b => next (b.inst a)
  | _ => stop

def liftQuot (f : Expr ζ ℓ n) : Expr ζ ℓ n → Program (Query E ℓ) α
  | .quotMk _ _ _ _ b => next (.app f b)
  | _ => stop

def reduce (stop : Program (Query E ℓ) α) (next : Expr ζ ℓ n → Program (Query E ℓ) α) :
    Expr ζ ℓ n → Program (Query E ℓ) α
  | .const (kind := .def) η ls => next (E.get η).defValue{ls}.wkClosed
  | .letE _ v b => next (b.inst v)
  | .app f a => reduce (applyFn stop next a f) (fun g => next (.app g a)) f
  | .quotLift η u v d r b f h a =>
    reduce (liftQuot stop next f a) (fun a' => next (.quotLift η u v d r b f h a')) a
  | .recr η s ls u ps ms cs is a =>
    if (E.get η).block.level{ls} = .zero then proofRecr Γ η s ls u ps ms cs is stop next a
    else reduce (dataRecr η s ls u ps ms cs is stop next a)
      (fun a' => next (.recr η s ls u ps ms cs is a')) a
  | _ => stop

def readRecr (a : Expr ζ ℓ n) : Program (Query E ℓ) (Form E ℓ n .neutral × Expr ζ ℓ n) :=
  let D := (E.get η).block
  select (D.IsStructure s) (fun _ h =>
    select (fun f => Expr.recr η s ls u ps ms cs is a = h.projTerm η ls ps f a) (fun f _ => do
      let ps' ← params Γ η ls ps
      let (a', _) ← ask (.neutral Γ a)
      pure (.proj η h ls ps' f a', h.projType η ls ps f a)) .invalid) do
    let ps' ← params Γ η ls ps
    let ms' ← Fin.mapM fun t => ask (.term Γ (ms t) (D.motiveType η ls ps u t))
    let cs' ← Fin.mapM fun t => Fin.mapM fun c => ask (.term Γ (cs t c) (D.caseFnType η ls ps ms t c))
    let is' ← indices Γ η s ls ps is
    let a' ← ask (.term Γ a (.ind η s ls ps is))
    pure (.recr η s ls u ps' ms' cs' is' a', Inductive.motiveResult (ms s) is a)

def readNeutral : Expr ζ ℓ n → Program (Query E ℓ) (Form E ℓ n .neutral × Expr ζ ℓ n)
  | .var i => pure (.var i, Γ.get i)
  | .const (kind := kind) η ls =>
    if h : kind ≠ .def then pure (.const η ls h, (E.get η).constType{ls}.wkClosed)
    else .invalid
  | .app f a => do
    let (f', F) ← ask (.neutral Γ f)
    let .forallE A B ← ask (.head Γ F) | .invalid
    pure (.app f' (← ask (.term Γ a A)), B.inst a)
  | .quotLift η u v d r b f h a => do
    let d' ← ask (.type Γ d)
    let r' ← ask (.term Γ r (Quot.relType d))
    let b' ← ask (.type Γ b)
    let f' ← ask (.term Γ f (.forallE d b.wk))
    let h' ← ask (.term Γ h (Quot.compatType (E.get η).eqHead v d r b f))
    let (a', _) ← ask (.neutral Γ a)
    pure (.quotLift η u v d'.1 r' b'.1 f' h' a', b)
  | .recr η s ls u ps ms cs is a => readRecr Γ η s ls u ps ms cs is a
  | _ => .invalid

def readType : Expr ζ ℓ n → Program (Query E ℓ) (Form E ℓ n .normal × Level ℓ)
  | .sort u => pure (.sort u, .succ u)
  | .forallE A B => do
    let (d, u) ← ask (.type Γ A)
    let (c, v) ← ask (.type (Γ.snoc A) B)
    pure (.forallE d c, .imax u v)
  | .ind η s ls ps is => do
    let ps' ← params Γ η ls ps
    let is' ← indices Γ η s ls ps is
    pure (.ind η s ls ps' is', (E.get η).block.level{ls})
  | .quot η u d r => do
    let (d', _) ← ask (.type Γ d)
    pure (.quot η u d' (← ask (.term Γ r (Quot.relType d))), .max .one u)
  | a => do
    let (z, T) ← ask (.neutral Γ a)
    let .sort u ← ask (.head Γ T) | .invalid
    pure (.ne z, u)

def readData : Expr ζ ℓ n → Program (Query E ℓ) (Form E ℓ n .normal)
  | .ctor η s c ls ps fs rs => do
    let C := (E.get η).block.ctors s c
    let ps' ← params Γ η ls ps
    let fs' ← Fin.mapM fun f => ask (.term Γ (fs f) (C.ordinaryFieldExpr ls ps fs f))
    let rs' ← Fin.mapM fun r => ask (.term Γ (rs r) (C.recursiveFieldExpr η ls ps fs r))
    pure (.ctor η s c ls ps' fs' rs')
  | .quotMk η u d r a => do
    let (d', _) ← ask (.type Γ d)
    let r' ← ask (.term Γ r (Quot.relType d))
    pure (.quotMk η u d' r' (← ask (.term Γ a d)))
  | a => do pure (.ne (← ask (.neutral Γ a)).1)

def canonical (a : Expr ζ ℓ n) : Expr ζ ℓ n → Program (Query E ℓ) (Form E ℓ n .normal)
  | .sort _ => do pure (← readType Γ a).1
  | .forallE A B => do
    let (d, _) ← ask (.type Γ A)
    let b ← ask (.term (Γ.snoc A) (.app a.wk (.var (Fin.last n))) B)
    pure (.lam d b)
  | .ind η s ls ps _ => select ((E.get η).block.IsStructure s) (fun c h => do
    let ps' ← params Γ η ls ps
    let fs' ← Fin.mapM fun f => ask (.term Γ (h.projTerm η ls ps f a) (h.projType η ls ps f a))
    pure (.ctor η s c ls ps' fs' h.no_recursive.elim)) (readData Γ a)
  | _ => readData Γ a

end

def body : Query E ℓ α → Program (Query E ℓ) α
  | .head Γ a => reduce Γ (pure a) (fun b => ask (.head Γ b)) a
  | .type Γ A => do readType Γ (← ask (.head Γ A))
  | .term Γ a A => do
    let T ← ask (.head Γ A)
    let (d, u) ← readType Γ T
    if u = .zero then pure (.proof d)
    else canonical Γ (← ask (.head Γ a)) T
  | .neutral Γ a => readNeutral Γ a


/-! ## The twins are upstream's functions -/

theorem stuckRecr_eq : @stuckRecr = @Query.stuckRecr := by
  repeat (apply funext; intro)
  simp only [stuckRecr, Query.stuckRecr]
  congr!

theorem proofRecr_eq : @proofRecr = @Query.proofRecr := by
  repeat (apply funext; intro)
  simp only [proofRecr, Query.proofRecr, indices, Query.indices]
  congr!

theorem dataRecr_eq : @dataRecr = @Query.dataRecr := by
  repeat (apply funext; intro)
  rename_i a
  cases a <;> simp only [dataRecr, Query.dataRecr, stuckRecr_eq]

theorem applyFn_eq : @applyFn = @Query.applyFn := by
  repeat (apply funext; intro)
  rename_i f
  cases f <;> rfl

theorem liftQuot_eq : @liftQuot = @Query.liftQuot := by
  repeat (apply funext; intro)
  rename_i a
  cases a <;> rfl

theorem reduce_eq {E : Env ζ} {α : Type} (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) :
    ∀ (stop : Program (Query E ℓ) α) (next : Expr ζ ℓ n → Program (Query E ℓ) α),
      reduce Γ stop next e = Query.reduce Γ stop next e := by
  induction e with
  | app f a ihf _ =>
    intro stop next
    simp only [reduce, Query.reduce, ihf, applyFn_eq]
  | quotLift η u v d r b f h a _ _ _ _ _ iha =>
    intro stop next
    simp only [reduce, Query.reduce, iha, liftQuot_eq]
  | recr η s ls u ps ms cs is a _ _ _ _ iha =>
    intro stop next
    simp only [reduce, Query.reduce, iha, proofRecr_eq, dataRecr_eq]
    congr!
  | const η ls =>
    rename_i kind _
    cases kind <;> intro stop next <;> rfl
  | _ => intro stop next; rfl

theorem readRecr_eq : @readRecr = @Query.readRecr := by
  repeat (apply funext; intro)
  simp only [readRecr, Query.readRecr, params, Query.params, indices, Query.indices]
  congr!

theorem readNeutral_eq : @readNeutral = @Query.readNeutral := by
  repeat (apply funext; intro)
  rename_i a
  cases a <;> simp only [readNeutral, Query.readNeutral, readRecr_eq]
  congr!

theorem canonical_eq : @canonical = @Query.canonical := by
  repeat (apply funext; intro)
  rename_i A
  cases A <;> simp only [canonical, Query.canonical, readType, Query.readType, readData,
    Query.readData, params, Query.params] <;> congr!

theorem body_eq : @body = @Query.body := by
  repeat (apply funext; intro)
  rename_i q
  cases q <;> simp only [body, Query.body, reduce_eq, readType, Query.readType, canonical_eq,
    readNeutral_eq, params, Query.params, indices, Query.indices] <;> congr!

end QueryK

end Metalean.Checker.Slow
