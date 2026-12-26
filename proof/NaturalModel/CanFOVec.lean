import NaturalModel.CanVec

open Metalean.OldSet

/-!
# First-order canonicity over `DEQI` environments — closed vectors of numbers

`FOTypeI`: closed types `I ps is` of non-`Eq` blocks whose ordinary fields are parameters (with
first-order parameter types) or sorts of blocks without ordinary fields (`Nat`, enumerations),
with arbitrary closed indices. Over a well-formed `DEQI` environment a closed term of such a type
is `≡` to a first-order value (`can_closed_firstorder_deqi`); for example a closed
`t : Vec Nat i` (`can_vec_nat`).
-/

namespace NaturalModel.Can

open Metalean CaseTrees.Indexed.NatBlock CaseTrees.Indexed.TestHead

variable {ζ : Sigs}

/-- Closed first-order types with indices. -/
inductive FOTypeI (E : Env ζ) : Expr ζ 0 0 → Prop
  | base {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
      (hnf : ∀ s c, (ι.ctors s c).nfields = 0) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level 0)
      (ps : Fin ι.nparams → Expr ζ 0 0) (is : Fin (ι.nindices s) → Expr ζ 0 0) :
      FOTypeI E (.ind η s ls ps is)
  | mixed {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) (s : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 0)
      (is : Fin (ι.nindices s) → Expr ζ 0 0)
      (hfields : ∀ s' c (f : Fin (ι.ctors s' c).nfields),
        (∃ p : Fin ι.nparams,
          (((E.get η).block.ctors s' c).ordinary f).type = .var (Fin.castAdd f.val p)) ∨
        (∃ (ι' : IndSig) (η' : Head ζ (.inductive ι')) (s'' : Fin ι'.nsorts)
          (ls' : Fin ι'.nlevels → Level ι.nlevels)
          (ps' : Fin ι'.nparams → Expr ζ ι.nlevels (ι.nparams + f.val))
          (is' : Fin (ι'.nindices s'') → Expr ζ ι.nlevels (ι.nparams + f.val)),
          ι' ≠ Eq.sig ∧ (∀ s c, (ι'.ctors s c).nfields = 0) ∧
          (((E.get η).block.ctors s' c).ordinary f).type = .ind η' s'' ls' ps' is'))
      (hps : ∀ p, FOTypeI E (ps p)) :
      FOTypeI E (.ind η s ls ps is)

variable {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}

/-- **The code of a closed first-order type is first-order.** -/
theorem foCode_of_foTypeI (hG : GlueBlocksNE E ε) {T : Expr ζ 0 0} (h : FOTypeI E T) :
    FOCode E ε (cden E ε ![] T) := by
  induction h with
  | base η hne hnf s ls ps is =>
    exact foCode_of_noFields (hG.atoms η hne) hnf ls s _ _
  | mixed η hne s ls ps is hfields _ ih =>
    change FOCode E ε (ε (.ind η s ls _ _))
    rw [hG.atoms η hne]
    refine .mk η ls _ s _ fun s' c vfds f => ?_
    rcases hfields s' c f with ⟨p, hty⟩ | ⟨ι', η', s'', ls', ps', is', hne', hnf', hty⟩
    · unfold fcode
      rw [hty]
      change FOCode E ε (Fin.append (fun p => cden E ε ![] (ps p)) _ (Fin.castAdd _ p))
      rw [Fin.append_left]
      exact ih p
    · unfold fcode
      rw [hty]
      exact foCode_of_noFields (hG.atoms η' hne') hnf' _ s'' _ _

/-- **Canonicity at closed first-order types for `DEQI` environments** (no hypothesis). -/
theorem can_closed_firstorder_deqi (hD : DEQI E) (hE : EnvWF E) {T t : Expr ζ 0 0}
    (hT : FOTypeI E T) (ht : E[.nil] ⊢ t : T) : ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : T := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deqi.{0} hD hE
  obtain ⟨v, hv, hd, -⟩ := can_closed_firstorder_deqg hrule hE hM hD.toG hG ht (foCode_of_foTypeI hG hT)
  exact ⟨v, hv, hd⟩

variable {ηN : Head ζ (.inductive natSig)} {ηV : Head ζ (.inductive vecSig)}

/-- `Vec Nat i` is a closed first-order type. -/
theorem foTypeI_vecNat (hbV : (E.get ηV).block = vecBlock ηN) (i : Expr ζ 0 0) :
    FOTypeI E (vecT ηV (natT ηN) i) := by
  refine .mixed ηV vecSig_ne_eq 0 Fin.elim0 ![natT ηN] ![i] (fun s' c f => ?_) (fun p => ?_)
  · rw [hbV]
    rcases c with ⟨_ | _ | _, hc⟩
    · exact absurd f.isLt (by show ¬ (f.val < 0); omega)
    · obtain ⟨_ | _ | _, hf⟩ := f
      · exact .inr ⟨natSig, ηN, 0, Fin.elim0, Fin.elim0, Fin.elim0, natSig_ne_eq,
          (natBlock_natBlock (ζ := ζ)).noFields, rfl⟩
      · exact .inl ⟨0, rfl⟩
      · exact absurd hf (by show ¬ (_ + 2 < 2); omega)
    · exact absurd hc (by show ¬ (_ + 2 < 2); omega)
  · obtain ⟨_ | _, hp⟩ := p
    · exact .base ηN natSig_ne_eq (natBlock_natBlock (ζ := ζ)).noFields 0 _ _ _
    · exact absurd hp (by show ¬ (_ + 1 < 1); omega)

/-- **Closed vectors of natural numbers are first-order values**: over a well-formed `DEQI`
environment containing `vecBlock` (over a head of signature `natSig`), a closed `t : Vec Nat i` is
`≡` to a value built from `nil`, `cons`, `zero`, `succ`. -/
theorem can_vec_nat (hD : DEQI E) (hE : EnvWF E) (hbV : (E.get ηV).block = vecBlock ηN)
    {i t : Expr ζ 0 0} (ht : E[.nil] ⊢ t : vecT ηV (natT ηN) i) :
    ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : vecT ηV (natT ηN) i :=
  can_closed_firstorder_deqi hD hE (foTypeI_vecNat hbV i) ht

/-- `FOType`s are `FOTypeI`s. -/
theorem FOType.toI {T : Expr ζ 0 0} (h : FOType E T) : FOTypeI E T := by
  induction h with
  | base η hne hnf s ls ps is => exact .base η hne hnf s ls ps is
  | poly η hne s ls ps is hfields _ ih =>
    exact .mixed η hne s ls ps is (fun s' c f => .inl (hfields s' c f)) ih

/-- **Closed lists of natural numbers over `DEQI` environments.** -/
theorem can_list_nat_deqi {ηL : Head ζ (.inductive CaseTrees.Rec.listSig)} (hD : DEQI E)
    (hE : EnvWF E) (hbL : (E.get ηL).block = CaseTrees.Rec.listBlock) {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : CaseTrees.Rec.listT ηL (natT ηN)) :
    ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : CaseTrees.Rec.listT ηL (natT ηN) :=
  can_closed_firstorder_deqi hD hE (foType_listNat hbL).toI ht

/-- **Canonicity at first-order types over `DEQI` environments**: a closed `t` of a closed `FOTypeI` is `≡` to a
first-order value `v` with the same denotation in the glued model. -/
theorem can_closed_firstorder_deqi_val (hD : DEQI E) (hE : EnvWF E) {T t : Expr ζ 0 0}
    (hT : FOTypeI E T) (ht : E[.nil] ⊢ t : T) :
    ∃ ε : Atom ζ 0 → ZFSet.{u}, NaturalModel.ZSem.ZRules (canZ E) E ε ![] ∧
      ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : T ∧ cden E ε ![] t = cden E ε ![] v := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deqi.{u} hD hE
  exact ⟨ε, hrule, can_closed_firstorder_deqg hrule hE hM hD.toG hG ht (foCode_of_foTypeI hG hT)⟩

end NaturalModel.Can
