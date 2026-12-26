import NaturalModel.CanEnvT
import NaturalModel.CanFOVec

open Metalean.OldSet

/-!
# First-order canonicity over `DEQT` environments

`FOTy E P e`: `e` is built from the variables marked by `P` and sorts of non-`Eq` blocks whose
ordinary fields are, recursively, of this form over the block's parameters (`List α`,
`Prod α β`, `Option α`, records with fields `xs : List Nat`, `o : Option (List Bool)`, …), or
sorts of blocks without ordinary fields at any parameters and indices (`Nat`, `Bool`,
enumerations). `FOTypeT E T` is the closed case. Every closed `FOTypeI` is an `FOTypeT`
(`FOTypeI.toT`), and over a well-formed `DEQT` environment a closed term of a closed `FOTypeT` is
`≡` to a first-order value with the same denotation (`can_closed_firstorder_deqt`,
`can_closed_firstorder_deqt_val`).
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem
  CaseTrees.Indexed.NatBlock

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

/-- **First-order types relative to the variables `P`.** -/
inductive FOTy (E : Env ζ) : {ℓ n : Nat} → (Fin n → Prop) → Expr ζ ℓ n → Prop
  | var {ℓ n : Nat} {P : Fin n → Prop} (i : Fin n) (h : P i) : FOTy E (ℓ := ℓ) P (.var i)
  | base {ℓ n : Nat} {P : Fin n → Prop} {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
      (hnf : ∀ s c, (ι.ctors s c).nfields = 0) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
      (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n) :
      FOTy E (ℓ := ℓ) P (.ind η s ls ps is)
  | ind {ℓ n : Nat} {P : Fin n → Prop} {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
      (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
      (is : Fin (ι.nindices s) → Expr ζ ℓ n)
      (hfields : ∀ s' c (f : Fin (ι.ctors s' c).nfields),
        FOTy E (fun j : Fin (ι.nparams + f.val) => j.val < ι.nparams)
          (((E.get η).block.ctors s' c).ordinary f).type)
      (hps : ∀ p, FOTy E P (ps p)) :
      FOTy E (ℓ := ℓ) P (.ind η s ls ps is)

/-- **Closed first-order types** (with fields of polymorphic block types). -/
def FOTypeT (E : Env ζ) (T : Expr ζ 0 0) : Prop := FOTy E (fun _ : Fin 0 => False) T

variable {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}

/-- **The codes of first-order types are first-order** at values of the marked variables that
are first-order codes. -/
theorem foCode_of_foTy (hG : GlueBlocksNE E ε) {ℓ n : Nat} {P : Fin n → Prop} {e : Expr ζ ℓ n}
    (h : FOTy E P e) :
    ∀ (lv : Fin ℓ → Level 0) (δ : Fin n → ZFSet.{u}), (∀ i, P i → FOCode E ε (δ i)) →
      FOCode E ε (zden (canZ E) ε ![] δ e{lv}) := by
  induction h with
  | var i hi =>
    intro lv δ hδ
    exact hδ i hi
  | base η hne hnf s ls ps is =>
    intro lv δ _
    exact foCode_of_noFields (hG.atoms η hne) hnf _ s _ _
  | ind η hne s ls ps is _ _ ihf ihp =>
    intro lv δ hδ
    change FOCode E ε (ε (.ind η s _ _ _))
    rw [hG.atoms η hne]
    refine .mk η _ _ s _ fun s' c vfds f => ?_
    unfold fcode
    refine ihf s' c f _ _ fun j hj => ?_
    have e : j = Fin.castAdd f.val (⟨j.val, hj⟩ : Fin _) := Fin.ext rfl
    rw [e, Fin.append_left]
    exact ihp ⟨j.val, hj⟩ lv δ hδ

theorem instL_nil0' (e : Expr ζ 0 0) : InstLevel.inst (![] : Fin 0 → Level 0) e = e := by
  rw [show (![] : Fin 0 → Level 0) = Level.param from funext fun i => i.elim0]
  exact Expr.instL_param e

/-- **The code of a closed first-order type is first-order.** -/
theorem foCode_of_foTypeT (hG : GlueBlocksNE E ε) {T : Expr ζ 0 0} (h : FOTypeT E T) :
    FOCode E ε (cden E ε ![] T) := by
  have := foCode_of_foTy hG h ![] ![] fun i => i.elim0
  rwa [instL_nil0'] at this

/-- **`FOTypeI`s are `FOTypeT`s.** -/
theorem FOTypeI.toT {T : Expr ζ 0 0} (h : FOTypeI E T) : FOTypeT E T := by
  induction h with
  | base η hne hnf s ls ps is => exact .base η hne hnf s ls ps is
  | mixed η hne s ls ps is hfields _ ih =>
    refine .ind η hne s ls ps is (fun s' c f => ?_) ih
    rcases hfields s' c f with ⟨p, hty⟩ | ⟨ι', η', s'', ls', ps', is', hne', hnf', hty⟩
    · rw [hty]
      refine .var _ ?_
      simp
    · rw [hty]
      exact .base η' hne' hnf' s'' ls' ps' is'

/-- **Canonicity at closed first-order types for `DEQT` environments** (no hypothesis). -/
theorem can_closed_firstorder_deqt (hD : DEQT E) (hE : EnvWF E) {T t : Expr ζ 0 0}
    (hT : FOTypeT E T) (ht : E[.nil] ⊢ t : T) : ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : T := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deqt.{0} hD hE
  obtain ⟨v, hv, hd, -⟩ := can_closed_firstorder_deqg hrule hE hM hD.toG hG ht (foCode_of_foTypeT hG hT)
  exact ⟨v, hv, hd⟩

/-- **Canonicity at first-order types over `DEQT` environments**: a closed `t` of a closed `FOTypeT` is `≡` to a
first-order value `v` with the same denotation in the glued model. -/
theorem can_closed_firstorder_deqt_val (hD : DEQT E) (hE : EnvWF E) {T t : Expr ζ 0 0}
    (hT : FOTypeT E T) (ht : E[.nil] ⊢ t : T) :
    ∃ ε : Atom ζ 0 → ZFSet.{u}, ZRules (canZ E) E ε ![] ∧
      ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : T ∧ cden E ε ![] t = cden E ε ![] v := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deqt.{u} hD hE
  exact ⟨ε, hrule, can_closed_firstorder_deqg hrule hE hM hD.toG hG ht (foCode_of_foTypeT hG hT)⟩

end NaturalModel.Can
