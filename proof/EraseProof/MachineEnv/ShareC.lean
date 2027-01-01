import EraseProof.MachineEnv.SlowC

/-!
# The type of a large term, with each part typed once

A proof that `omega` writes shares its parts: `Nat.testBit_two_pow_sub_succ._proof_1_3` has 2529 parts in memory, and as a tree 472006 nodes. Lean's kernel
keeps the type of each part, and so types it once. The translated term is a tree, and `SlowC.recC` types each copy anew.

`inferK` is `SlowW.infer` with the types of the parts that it has met in the same context, each with its derivation. A part is looked up by a number
that is read off its top (`keyOf`) and then compared; a comparison takes about a microsecond for a node, the typing of a node several hundred. The conversions
are those of the given checker `R`. The result carries a derivation, as everywhere, so there is no separate proof.

Counterpart: Lean's kernel, `type_checker::infer_type_core` with its table of types.
-/

open Metalean Metalean.Checker.Slow

namespace EraseProof.ProgModel.SlowC

open EraseProof.ProgModel.SlowF (seqM seqLtM)
open EraseProof.ProgModel.SlowD (litTyped? litLong)

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- Terms with their types in one context, and a number that is read off the top of each. -/
abbrev Types (E : Env ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) : Type := List (Nat × (e : Expr ζ ℓ n) × {t : Expr ζ ℓ n // E[Γ] ⊢ e : t})

/-- The monad of the typing in one context. -/
abbrev TM (E : Env ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) : Type → Type := StateT (Types E Γ) (Except Metalean.Frontend.Failure)

/-- The nodes that one comparison visits, for terms with large parts (`walkMax` for the others). -/
def shareWalk : Nat := 2 ^ 20

/-- `deqC?` for terms of at most `shareWalk` nodes. -/
def deqS? {n : Nat} (e₁ e₂ : Expr ζ ℓ n) : Except Metalean.Frontend.Failure (PLift (e₁ = e₂)) :=
  if (walkEq 1000 e₁ e₂ shareWalk).isSome then deqH? e₁ e₂ else .error (.reject .notDefEq)

/-- `R.checkTypeEq`, for types that may have large parts: the same type is seen by a walk. -/
def typeEqS (R : SlowF.Rec E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (t t₁ : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) (ht₁ : E[Γ] ⊢ t₁ typ) :
    Except Metalean.Frontend.Failure (PLift (E[Γ] ⊢ t ≡ t₁ typ)) :=
  match deqS? t t₁ with
  | .ok ⟨h⟩ => .ok ⟨have ⟨_, ht⟩ := ht; h ▸ .ofDefEq ht⟩
  | .error _ => R.checkTypeEq hE hΓ t t₁ ht ht₁

/-- The type of `e`: one that was kept, or the one that `x` finds, which is then kept. -/
def keepT {n : Nat} {Γ : Ctx ζ ℓ 0 n} (e : Expr ζ ℓ n) (x : TM E Γ {t : Expr ζ ℓ n // E[Γ] ⊢ e : t}) : TM E Γ {t : Expr ζ ℓ n // E[Γ] ⊢ e : t} := do
  let key := keyOf keyDepth e
  for ⟨key', e', t, h⟩ in ← get do
    if key' == key then
      if let .ok ⟨he⟩ := deqS? e' e then return ⟨t, he ▸ h⟩
  let r ← x
  modify fun s => (⟨key, e, r⟩ :: s : Types E Γ)
  return r

/-- `x` in a context of its own. -/
def fresh {α : Type} {n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Γ' : Ctx ζ ℓ 0 m} (x : TM E Γ' α) : TM E Γ α := fun s => do
  let (a, _) ← x .nil
  return (a, s)

/-- **The type of a term, each part typed once** in its context, `k` levels deep; below them, and for the terms not listed here, by `R`. -/
def inferK (R : SlowF.Rec E ℓ) (hE : EnvWF E) : Nat → {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → (E[Γ] ⊢ ok) → (e : Expr ζ ℓ n) → TM E Γ {t : Expr ζ ℓ n // E[Γ] ⊢ e : t}
  | 0, _, _, hΓ, e => R.infer hE hΓ e
  | k + 1, _, Γ, hΓ, e =>
    let against (e t₁ : Expr ζ ℓ _) (ht : E[Γ] ⊢ t₁ typ) : TM E Γ (PLift (E[Γ] ⊢ e : t₁)) := do
      let ⟨t₂, he⟩ ← inferK R hE k hΓ e
      let ⟨hconv⟩ ← typeEqS R hE hΓ t₂ t₁ he.regular ht
      pure ⟨hconv.conv he⟩
    let isType {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) : TM E Γ {l : Level ℓ // E[Γ] ⊢ t : .sort l} := do
      let ⟨_, hts⟩ ← inferK R hE k hΓ t
      R.ensureSort hE hΓ hts
    match e with
    | .app e e₁ => keepT _ do
      let ⟨_, hfn⟩ ← inferK R hE k hΓ e
      let ⟨t, t', hpi⟩ ← R.ensureForall hE hΓ hfn
      let ⟨t₁, harg⟩ ← inferK R hE k hΓ e₁
      have hinv : E[Γ] ⊢ t typ ∧ E[Γ.snoc t] ⊢ t' typ :=
        have ⟨_, hty⟩ := hpi.regular
        hty.forallE_inv
      let ⟨hconv⟩ ← typeEqS R hE hΓ t₁ t harg.regular hinv.1
      pure ⟨t'.inst e₁, (by
        have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hinv
        exact .appDF ht ht' hpi (hconv.conv harg) (ht'.inst_congr (hconv.conv harg)))⟩
    | .lam t e' => keepT _ do
      let ⟨l, ht⟩ ← isType hΓ t
      let ⟨t', he'⟩ ← fresh (inferK R hE k (hΓ.snoc ⟨l, ht⟩) e')
      pure ⟨.forallE t t',
        have ⟨_, ht'⟩ := he'.regular
        .lamDF ht ht' ht' he' he'⟩
    | .forallE t t' => keepT _ do
      let ⟨l, ht⟩ ← isType hΓ t
      let ⟨l₁, ht'⟩ ← fresh (isType (hΓ.snoc ⟨l, ht⟩) t')
      pure ⟨.sort (.imax l l₁), .forallEDF ht ht' ht'⟩
    | .letE t v e' => keepT _ do
      let ⟨l, ht⟩ ← isType hΓ t
      let ⟨hv⟩ ← against v t ⟨l, ht⟩
      let ⟨r, hb⟩ ← inferK R hE k hΓ (e'.inst v)
      pure ⟨r,
        have ⟨_, hr⟩ := hb.regular
        (Defeq.zeta ht hv hr hb).left⟩
    | .ind η s ls ps is => keepT _ do
      have hB := (hE.entryWF η).block
      let ⟨hps⟩ ← seqLtM fun p hlt =>
        against (ps p) ((E.get η).block.paramType ls ps p) (Inductive.paramType_isType hB p hlt)
      let ⟨his⟩ ← seqLtM fun i hlt =>
        against (is i) ((E.get η).block.indexType ls s ps is i) (Inductive.indexType_isType (hB.indices s) i hΓ hps hlt)
      pure ⟨.sort (E.get η).block.level{ls}, .indDF hps his⟩
    | .ctor η s c ls ps fds recFds =>
      match litTyped? (.ctor η s c ls ps fds recFds) with
      | some r => pure r
      | none => if litLong (.ctor η s c ls ps fds recFds) then throw .internal else keepT _ do
        have hB := (hE.entryWF η).block
        let ⟨hps⟩ ← seqLtM fun p hlt =>
          against (ps p) ((E.get η).block.paramType ls ps p) (Inductive.paramType_isType hB p hlt)
        let ⟨hfds⟩ ← seqLtM fun f hlt =>
          against (fds f) (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fds f)
            ⟨_, ((hB.ctors s c).ordinaryFieldExpr_congr hB.params f hps hlt).left⟩
        let ⟨hrecFds⟩ ← seqM fun f =>
          against (recFds f) (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fds f)
            ((hB.ctors s c).recursiveFieldExpr rfl f hΓ hps hfds)
        pure ⟨.ind η s ls ps fun index => ((E.get η).block.ctors s c).targetIndex ls ps fds index,
          .ctorDF hps hfds hrecFds
            (fun f => (hB.ctors s c).ordinaryFieldExpr_congr hB.params f hps (fun g _ => hfds g))
            (fun f => ((hB.ctors s c).recursiveFieldExpr_congr hB.params rfl f hps hfds).choose_spec)
            ((hE.entryWF η).ctorType s c hps hfds)⟩
    | e => R.infer hE hΓ e

/-- The levels of `inferK`. -/
def shareDepth : Nat := 4096

/-- The size of a term, as a tree, from which `inferK` types it. -/
def shareFrom : Nat := 4096

/-- What is left of a budget of nodes after a walk over a term, `k` levels deep, or `none` if it is used up. It counts as `walkEq` does for a term and itself, without a comparison. -/
def nodesLeft : Nat → {n : Nat} → Expr ζ ℓ n → Nat → Option Nat
  | 0, _, _, _ => none
  | _ + 1, _, _, 0 => none
  | k + 1, _, e, b + 1 =>
    let all {j n : Nat} (f : Fin j → Expr ζ ℓ n) (b : Nat) : Option Nat := (List.ofFn f).foldlM (fun b e => nodesLeft k e b) b
    match e with
    | .var _ | .sort _ | .const _ _ => some b
    | .app f a => (nodesLeft k f b).bind (nodesLeft k a)
    | .lam t c | .forallE t c => (nodesLeft k t b).bind (nodesLeft k c)
    | .letE t v c => ((nodesLeft k t b).bind (nodesLeft k v)).bind (nodesLeft k c)
    | .ind _ _ _ ps is => (all ps b).bind (all is)
    | .ctor _ _ _ _ ps fds recFds => ((all ps b).bind (all fds)).bind (all recFds)
    | .recr _ _ _ _ ps ms mins is maj =>
      ((((nodesLeft k maj b).bind (all is)).bind (all ps)).bind (all ms)).bind fun b =>
        (List.ofFn fun t => List.ofFn (mins t)).flatten.foldlM (fun b e => nodesLeft k e b) b
    | .quot _ _ α r => (nodesLeft k α b).bind (nodesLeft k r)
    | .quotMk _ _ α r a => ((nodesLeft k α b).bind (nodesLeft k r)).bind (nodesLeft k a)
    | .quotLift _ _ _ α r β f h a =>
      (((((nodesLeft k α b).bind (nodesLeft k r)).bind (nodesLeft k β)).bind (nodesLeft k f)).bind (nodesLeft k h)).bind (nodesLeft k a)
    | .quotInd _ _ α r β f a => ((((nodesLeft k α b).bind (nodesLeft k r)).bind (nodesLeft k β)).bind (nodesLeft k f)).bind (nodesLeft k a)

/-- `R.checkAgainst`, and for a term of `shareFrom` nodes or more by `inferK`. -/
def checkShared (R : SlowF.Rec E ℓ) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (e t₁ : Expr ζ ℓ n) (ht : E[Γ] ⊢ t₁ typ) :
    Except Metalean.Frontend.Failure (PLift (E[Γ] ⊢ e : t₁)) :=
  if (nodesLeft 1000 e shareFrom).isSome then R.checkAgainst hE hΓ e t₁ ht else do
    let (⟨t₂, he⟩, _) ← inferK R hE shareDepth hΓ e .nil
    let ⟨hconv⟩ ← typeEqS R hE hΓ t₂ t₁ he.regular ht
    pure ⟨hconv.conv he⟩

end EraseProof.ProgModel.SlowC
