import LcnfProof.ProgModel.LargeOf
import LcnfProof.ProgModel.SlowF

/-!
# Auxiliary definitions for the translation of terms with projections

The projection rule of the translation `TrM` (`TrM.projStruct`) asks for a typing of the translated
major premise in the context `Γ` (`TypedExt`). The translation `trTL` of `TrGenTL.lean` computes this
typing. It uses the definitions of this file:

* `hasProj`: a term contains a projection;
* `typedExt_of`: a typing in `Γ` gives `TypedExt`;
* `spineOf`: the head and the arguments of an application (`spineOf_eq`);
* `trArgs`: the translation of a list of arguments by a given translation of terms, with the
  derivations.
-/

open Lean Metalean Metalean.Checker.Slow
open Frontend (Failure)

namespace EraseProof.ProgModel

/-- The term contains a projection. -/
def hasProj : Lean.Expr → Bool
  | .proj .. => true
  | .app f a => hasProj f || hasProj a
  | .lam _ t b _ | .forallE _ t b _ => hasProj t || hasProj b
  | .letE _ t v b _ => hasProj t || hasProj v || hasProj b
  | .mdata _ e => hasProj e
  | _ => false

/-- The value of a successful run, as an option. -/
def ofExcept {α : Type} : Except Frontend.Failure α → Option α
  | .ok a => some a
  | .error _ => none

theorem typedExt_of {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {e T : Metalean.Expr ζ ℓ n}
    (h : E[Γ] ⊢ e : T) : TypedExt E Γ e T :=
  ⟨n, Γ, Ren.id, Function.injective_id, fun v => by rw [Metalean.Expr.rename_id]; rfl,
    by simpa using h⟩

/-- The head and the arguments of an application spine. -/
def spineOf : Lean.Expr → Lean.Expr × List Lean.Expr
  | .app f a => ((spineOf f).1, (spineOf f).2 ++ [a])
  | e => (e, [])

theorem spineOf_eq : ∀ e : Lean.Expr, e = (spineOf e).2.foldl .app (spineOf e).1
  | .app f a => by
    simp only [spineOf, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact congrArg (Lean.Expr.app · a) (spineOf_eq f)
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const .. | .lam .. | .forallE .. | .letE .. | .lit _
  | .mdata .. | .proj .. => rfl

variable {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (lps : List Name)

/-- The arguments of a spine, each translated by `f`, with their derivations. -/
def trArgs {n : Nat} (Γ : Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n)
    (f : (e : Lean.Expr) → Option {t : Metalean.Expr ζ lps.length n // TrM E B lps Γ Δ e t}) :
    (as : List Lean.Expr) → Option {as' : List (Metalean.Expr ζ lps.length n) //
      as.length = as'.length ∧
        ∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → TrM E B lps Γ Δ a a'}
  | [] => some ⟨[], rfl, fun i a a' h _ => by simp at h⟩
  | a :: as =>
    match f a, trArgs Γ Δ f as with
    | some ⟨a', ha⟩, some ⟨as', hl, hs⟩ =>
      some ⟨a' :: as', by simp [hl], fun i x x' h1 h2 => by
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1 h2; exact ha
        | succ i => exact hs i x x' (by simpa using h1) (by simpa using h2)⟩
    | _, _ => none

/-- **The typed translation**, with `k` nested steps. -/
def trT (R : SlowF.Rec E lps.length) (hE : EnvWF E) : Nat → {n : Nat} →
    (Γ : Ctx ζ lps.length 0 n) → E[Γ] ⊢ ok → (Δ : MLCtx ζ lps.length n) → (e : Lean.Expr) →
    Option {t : Metalean.Expr ζ lps.length n // TrM E B lps Γ Δ e t}
  | 0, _, _, _, _, _ => none
  | k + 1, _, Γ, hΓ, Δ, e =>
    if hasProj e then
      match e with
      | .lam _ A b _ => do
        let ⟨A', hA⟩ ← trT R hE k Γ hΓ Δ A
        let ⟨hAt⟩ ← ofExcept (SlowF.checkIsTypeP R hE hΓ A')
        let ⟨b', hb⟩ ← trT R hE k (Γ.snoc A') (.snoc hΓ hAt) (Δ.pushLam none) b
        pure ⟨.lam A' b', .lam hA hb⟩
      | .forallE _ A b _ => do
        let ⟨A', hA⟩ ← trT R hE k Γ hΓ Δ A
        let ⟨hAt⟩ ← ofExcept (SlowF.checkIsTypeP R hE hΓ A')
        let ⟨b', hb⟩ ← trT R hE k (Γ.snoc A') (.snoc hΓ hAt) (Δ.pushLam none) b
        pure ⟨.forallE A' b', .forallE hA hb⟩
      | .app f a =>
        if hs : specialB B f = false then do
          let ⟨f', hf⟩ ← trT R hE k Γ hΓ Δ f
          let ⟨a', ha⟩ ← trT R hE k Γ hΓ Δ a
          pure ⟨.app f' a', .app (not_specialHead B hs) hf ha⟩
        else
          match hsp : spineOf (.app f a) with
          | (.const c us, as) =>
            match hB : B c with
            | some b =>
              if hspec : b.isSpecial = true then
                match trArgs E B lps Γ Δ (fun x => trT R hE k Γ hΓ Δ x) as with
                | some ⟨as', hl, hargs⟩ =>
                  match ht : trSat E lps (largeOf E B c) b us as' with
                  | some t => some ⟨t, by
                      have hsat := trSat_sound E lps
                        (fun he => LargeOK.of E B (largeOf_ok E B) hB he) ht
                      have h := TrM.special (Γ := Γ) (Δ := Δ) hB hspec hl hargs hsat
                      have he := spineOf_eq (.app f a)
                      rw [hsp] at he
                      rw [he, ← EraseProof.mkAppN_toArray]
                      exact h⟩
                  | none => none
                | none => none
              else none
            | none => none
          | _ => none
      | .mdata _ e => do
        let ⟨t, h⟩ ← trT R hE k Γ hΓ Δ e
        pure ⟨t, .mdata h⟩
      | .proj S i e => do
        let ⟨e', he⟩ ← trT R hE k Γ hΓ Δ e
        let ⟨T, hT⟩ ← ofExcept (R.infer hE hΓ e')
        let ⟨T', hT'⟩ ← ofExcept (R.whnfType hE hΓ T hT.regular)
        match T', hT' with
        | .ind (ι := ι) η s ls ps is, hT' =>
          match hB : B S with
          | some (.ind (ι := ι') η' s') =>
            match Head.indDecEq? η' η with
            | .ok ⟨⟨hι, hη⟩⟩ =>
              if hs : s' = hι ▸ s then
                if h0 : 0 < ι.nctors s then
                  if hst : (E.get η).block.IsStructure s ⟨0, h0⟩ then
                    if hi : i < (ι.ctors s ⟨0, h0⟩).nfields then
                      some ⟨hst.projTerm η ls ps ⟨i, hi⟩ e',
                        .projStruct hst hi (by subst hι; cases hη; subst hs; exact hB) he
                          (typedExt_of (hT'.conv hT))⟩
                    else none
                  else none
                else none
              else none
            | .error _ => none
          | _ => none
        | _, _ => none
      | _ => none
    else
      match h : trGen E B lps (largeOf E B) Δ e with
      | some t => some ⟨t, trGen_sound E B lps (largeOf E B) (largeOf_ok E B) h⟩
      | none => none

/-- The typed translation of a closed term, or `Sort 0`. -/
def trTK (R : SlowF.Rec E lps.length) (hE : EnvWF E) (k : Nat) (e : Lean.Expr) :
    Metalean.Expr ζ lps.length 0 :=
  match trT E B lps R hE k .nil SlowF.ctxWF_nil [] e with
  | some r => r.1
  | none => .sort .zero

theorem trTK_sound {R : SlowF.Rec E lps.length} {hE : EnvWF E} {k : Nat} {e : Lean.Expr}
    (h : (trT E B lps R hE k .nil SlowF.ctxWF_nil [] e).isSome = true) :
    TrM E B lps .nil [] e (trTK E B lps R hE k e) := by
  unfold trTK
  revert h
  cases trT E B lps R hE k .nil SlowF.ctxWF_nil [] e with
  | none => intro h; cases h
  | some r => intro _; exact r.2

end EraseProof.ProgModel
