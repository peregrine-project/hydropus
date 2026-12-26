import LcnfProof.ProgModel.TrGenT

/-!
# The translation of terms with projections, typed by the fuelled checker

`trTL R hE k Γ hΓ Δ e` translates a Lean term `e` that may contain projections to a Metalean term. It
follows `e` through λ, Π, applications, `let` and metadata down to the subterms without projections,
which it hands to `trGen`. At a projection `.proj S i e` it translates `e` to `e'`, infers the type
of `e'`, puts it in weak-head normal form with the checker `R` (`SlowF.lean`), and applies
`TrM.projStruct` when that is a structure bound to `S`. Each binder type of a λ or Π that it passes
is checked to be a type, so the context stays well formed. The number `k` bounds the depth. The
result carries its `TrM` derivation, so no soundness theorem is needed.
-/

open Lean Metalean Metalean.Checker.Slow
open Frontend (Failure)

namespace EraseProof.ProgModel

variable {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (lps : List Name)

/-- The translation of a term with projections, with its `TrM` derivation. At a `let` (`TrM.letE`)
the value is inlined in the local context. -/
def trTL (R : SlowF.Rec E lps.length) (hE : EnvWF E) : Nat → {n : Nat} →
    (Γ : Ctx ζ lps.length 0 n) → E[Γ] ⊢ ok → (Δ : MLCtx ζ lps.length n) → (e : Lean.Expr) →
    Option {t : Metalean.Expr ζ lps.length n // TrM E B lps Γ Δ e t}
  | 0, _, _, _, _, _ => none
  | k + 1, _, Γ, hΓ, Δ, e =>
    if hasProj e then
      match e with
      | .lam _ A b _ => do
        let ⟨A', hA⟩ ← trTL R hE k Γ hΓ Δ A
        let ⟨hAt⟩ ← ofExcept (SlowF.checkIsTypeP R hE hΓ A')
        let ⟨b', hb⟩ ← trTL R hE k (Γ.snoc A') (.snoc hΓ hAt) (Δ.pushLam none) b
        pure ⟨.lam A' b', .lam hA hb⟩
      | .forallE _ A b _ => do
        let ⟨A', hA⟩ ← trTL R hE k Γ hΓ Δ A
        let ⟨hAt⟩ ← ofExcept (SlowF.checkIsTypeP R hE hΓ A')
        let ⟨b', hb⟩ ← trTL R hE k (Γ.snoc A') (.snoc hΓ hAt) (Δ.pushLam none) b
        pure ⟨.forallE A' b', .forallE hA hb⟩
      | .app f a =>
        if hs : specialB B f = false then do
          let ⟨f', hf⟩ ← trTL R hE k Γ hΓ Δ f
          let ⟨a', ha⟩ ← trTL R hE k Γ hΓ Δ a
          pure ⟨.app f' a', .app (not_specialHead B hs) hf ha⟩
        else
          match hsp : spineOf (.app f a) with
          | (.const c us, as) =>
            match hB : B c with
            | some b =>
              if hspec : b.isSpecial = true then
                match trArgs E B lps Γ Δ (fun x => trTL R hE k Γ hΓ Δ x) as with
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
        let ⟨t, h⟩ ← trTL R hE k Γ hΓ Δ e
        pure ⟨t, .mdata h⟩
      | .letE _ T v b _ => do
        let ⟨T', hT⟩ ← trTL R hE k Γ hΓ Δ T
        let ⟨v', hv⟩ ← trTL R hE k Γ hΓ Δ v
        let ⟨b', hb⟩ ← trTL R hE k Γ hΓ ((none, .vlet v') :: Δ) b
        pure ⟨.letE T' v' b'.wk, .letE hT hv hb⟩
      | .proj S i e => do
        let ⟨e', he⟩ ← trTL R hE k Γ hΓ Δ e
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


end EraseProof.ProgModel
