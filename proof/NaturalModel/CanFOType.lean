import NaturalModel.CanEnvL

open Metalean.OldSet

/-!
# Canonicity at closed first-order types (`List Nat`, `Prod Nat Bool`, …)

`FOType E T`: `T` is a sort of a block without ordinary fields (`Nat`, `Bool`, enumerations), or a
sort of a block all of whose ordinary fields are parameters, applied to parameters that are again
`FOType`s (`List Nat`, `Prod Nat Bool`, `Option (List Bool)`, `List (Prod Nat Nat)`). Its code is
first-order in every glued model whose blocks denote glued codes (`foCode_of_foType`), so a closed
term of such a type is `≡` to a first-order value (`can_closed_firstorder_deql`).
-/

namespace NaturalModel.Can

open CategoryTheory Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

universe u

variable {ζ : Sigs}

/-- Closed first-order types. -/
inductive FOType (E : Env ζ) : Expr ζ 0 0 → Prop
  | base {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
      (hnf : ∀ s c, (ι.ctors s c).nfields = 0) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level 0)
      (ps : Fin ι.nparams → Expr ζ 0 0) (is : Fin (ι.nindices s) → Expr ζ 0 0) :
      FOType E (.ind η s ls ps is)
  | poly {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) (s : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 0)
      (is : Fin (ι.nindices s) → Expr ζ 0 0)
      (hfields : ∀ s' c (f : Fin (ι.ctors s' c).nfields), ∃ p : Fin ι.nparams,
        (((E.get η).block.ctors s' c).ordinary f).type = .var (Fin.castAdd f.val p))
      (hps : ∀ p, FOType E (ps p)) :
      FOType E (.ind η s ls ps is)

variable {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}

/-- **The code of a closed first-order type is first-order.** -/
theorem foCode_of_foType (hG : GlueBlocksNE E ε) {T : Expr ζ 0 0} (h : FOType E T) :
    FOCode E ε (cden E ε ![] T) := by
  induction h with
  | base η hne hnf s ls ps is =>
    exact foCode_of_noFields (hG.atoms η hne) hnf ls s _ _
  | poly η hne s ls ps is hfields _ ih =>
    change FOCode E ε (ε (.ind η s ls _ _))
    rw [hG.atoms η hne]
    refine .mk η ls _ s _ fun s' c vfds f => ?_
    obtain ⟨p, hty⟩ := hfields s' c f
    unfold fcode
    rw [hty]
    change FOCode E ε (Fin.append (fun p => cden E ε ![] (ps p)) _ (Fin.castAdd _ p))
    rw [Fin.append_left]
    exact ih p

/-- **Canonicity at closed first-order types for `DEQL` environments** (no hypothesis): a closed
`t : List Nat` (and so on) is `≡` to a first-order value. -/
theorem can_closed_firstorder_deql (hD : DEQL E) (hE : EnvWF E) {T t : Expr ζ 0 0}
    (hT : FOType E T) (ht : E[.nil] ⊢ t : T) : ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : T := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deql.{0} hD hE
  obtain ⟨v, hv, hd, -⟩ := can_closed_firstorder_deqg hrule hE hM hD.toG hG ht (foCode_of_foType hG hT)
  exact ⟨v, hv, hd⟩

/-- The same for `DEQP` environments. -/
theorem can_closed_firstorder_deqp (hD : DEQP E) (hE : EnvWF E) {T t : Expr ζ 0 0}
    (hT : FOType E T) (ht : E[.nil] ⊢ t : T) : ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : T := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deqp.{0} hD hE
  obtain ⟨v, hv, hd, -⟩ := can_closed_firstorder_deqg hrule hE hM hD.toG hG ht (foCode_of_foType hG hT)
  exact ⟨v, hv, hd⟩

end NaturalModel.Can
