import NaturalModel.CanFOType
import NaturalModel.CanNatNum
import CaseTrees.Rec.ListRec

/-!
# A worked instance — closed lists of natural numbers

For the blocks `natBlock` (`CaseTrees.Indexed.NatBlock`) and `listBlock` (`CaseTrees.Rec.ListRec`,
`inductive List (α : Type) | nil | cons (head : α) (tail : List α)`): `listBlock` is a `GBlock`
with `SideOK`, `natBlock` an `FBlock`, `List Nat` is an `FOType`, and over every well-formed `DEQL`
environment containing them a closed `t : List Nat` is `≡` to a first-order value
(`can_list_nat`).
-/

namespace NaturalModel.Can

open Metalean CaseTrees.Indexed.NatBlock CaseTrees.Rec

variable {ζ : Sigs}

theorem natBlock_fblock : FBlock (natBlock : Inductive ζ natSig) where
  noIdx := (natBlock_natBlock (ζ := ζ)).noIdx
  arity0 := (natBlock_natBlock (ζ := ζ)).arity0
  large := (natBlock_natBlock (ζ := ζ)).large
  fieldInd s c f := absurd (f.isLt.trans_eq ((natBlock_natBlock (ζ := ζ)).noFields s c)) (Nat.not_lt_zero _)

theorem natBlock_sideOK (E : Env ζ) : SideOK E (natBlock : Inductive ζ natSig) := by
  intro s c f
  exact absurd (f.isLt.trans_eq ((natBlock_natBlock (ζ := ζ)).noFields s c)) (Nat.not_lt_zero _)

theorem listBlock_gblock : GBlock (listBlock : Inductive ζ listSig) where
  noIdx _ := rfl
  arity0 _ c := by
    rcases c with ⟨_ | _ | _, hc⟩
    · intro f; rfl
    · intro f; rfl
    · exact absurd hc (by show ¬ (_ + 2 < 2); omega)
  large _ := by simp
  fieldKind _ c f := by
    rcases c with ⟨_ | _ | _, hc⟩
    · exact absurd f.isLt (by show ¬ (f.val < 0); omega)
    · refine .inl ⟨0, .succ .zero, ?_, rfl, fun _ => le_refl _⟩
      obtain ⟨_ | _, hf⟩ := f
      · rfl
      · exact absurd hf (by show ¬ (_ + 1 < 1); omega)
    · exact absurd hc (by show ¬ (_ + 2 < 2); omega)

theorem listBlock_sideOK (E : Env ζ) : SideOK E (listBlock : Inductive ζ listSig) := by
  intro s c f ι' η' s' ls' ps' is' hty
  rcases c with ⟨_ | _ | _, hc⟩
  · exact absurd f.isLt (by show ¬ (f.val < 0); omega)
  · obtain ⟨_ | _, hf⟩ := f
    · cases hty
    · exact absurd hf (by show ¬ (_ + 1 < 1); omega)
  · exact absurd hc (by show ¬ (_ + 2 < 2); omega)

theorem listSig_ne_eq : listSig ≠ Eq.sig :=
  fun h => absurd (congrArg IndSig.nparams h) (by decide)

variable {E : Env ζ} {ηN : Head ζ (.inductive natSig)} {ηL : Head ζ (.inductive listSig)}

/-- `List Nat` is a closed first-order type. -/
theorem foType_listNat (hbL : (E.get ηL).block = listBlock) :
    FOType E (listT ηL (natT ηN)) := by
  refine .poly ηL listSig_ne_eq 0 Fin.elim0 ![natT ηN] Fin.elim0 (fun s' c f => ?_) (fun p => ?_)
  · rw [hbL]
    rcases c with ⟨_ | _ | _, hc⟩
    · exact absurd f.isLt (by show ¬ (f.val < 0); omega)
    · obtain ⟨_ | _, hf⟩ := f
      · exact ⟨0, rfl⟩
      · exact absurd hf (by show ¬ (_ + 1 < 1); omega)
    · exact absurd hc (by show ¬ (_ + 2 < 2); omega)
  · obtain ⟨_ | _, hp⟩ := p
    · exact .base ηN natSig_ne_eq (natBlock_natBlock (ζ := ζ)).noFields 0 _ _ _
    · exact absurd hp (by show ¬ (_ + 1 < 1); omega)

/-- **Closed lists of natural numbers are first-order values**: over a well-formed `DEQL`
environment containing `listBlock` (and a block of signature `natSig`), a closed `t : List Nat` is `≡` to a value
built from `nil`, `cons`, `zero`, `succ`. -/
theorem can_list_nat (hD : DEQL E) (hE : EnvWF E) (hbL : (E.get ηL).block = listBlock) {t : Expr ζ 0 0} (ht : E[.nil] ⊢ t : listT ηL (natT ηN)) :
    ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : listT ηL (natT ηN) :=
  can_closed_firstorder_deql hD hE (foType_listNat hbL) ht

/-- **Closed natural numbers are numerals** over `DEQL` environments. -/
theorem can_nat_numeral_deql (hD : DEQL E) (hE : EnvWF E) (hb : (E.get ηN).block = natBlock)
    {t : Expr ζ 0 0} (ht : E[.nil] ⊢ t : natT ηN) : ∃ k, E[.nil] ⊢ t ≡ natNum ηN k : natT ηN := by
  obtain ⟨ε, -, -, hG, hcl⟩ := can_closed_deql.{0} hD hE
  exact can_nat_numeral_of hb hG hcl ht

end NaturalModel.Can
