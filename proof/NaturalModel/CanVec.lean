import NaturalModel.CanEnvI
import NaturalModel.CanListNat
import CaseTrees.Indexed.TestHead

/-!
# A worked instance — closed vectors

For the block `vecBlock` (`CaseTrees.Indexed.TestHead`: `Vec (A : Type) : Nat → Type`,
`nil : Vec A 0`, `cons {m} (a : A) (v : Vec A m) : Vec A (m+1)`): `vecBlock` is an `IBlock` with
indices and `SideOKI` over a `natBlock` head, so `DEQI` environments extend by it
(`deqi_snoc_vec`), and over every well-formed `DEQI` environment containing it a closed
`t : Vec A i` is `≡` to a constructor (`can_head_vec`).
-/

namespace NaturalModel.Can

open Metalean CaseTrees.Indexed.NatBlock CaseTrees.Indexed.TestHead

variable {ζ : Sigs}

theorem vecBlock_iblock (ηN : Head ζ (.inductive natSig)) : IBlock (vecBlock ηN) where
  arity0 _ c f := by
    rcases c with ⟨_ | _ | _, hc⟩
    · exact absurd f.isLt (by show ¬ (f.val < 0); omega)
    · rfl
    · exact absurd hc (by show ¬ (_ + 2 < 2); omega)
  large _ := by simp
  fieldKind _ c f := by
    rcases c with ⟨_ | _ | _, hc⟩
    · exact absurd f.isLt (by show ¬ (f.val < 0); omega)
    · obtain ⟨_ | _ | _, hf⟩ := f
      · exact .inr ⟨natSig, ηN, 0, Fin.elim0, Fin.elim0, Fin.elim0, natSig_ne_eq, rfl⟩
      · exact .inl ⟨0, .succ .zero, rfl, rfl, fun _ => le_refl _⟩
      · exact absurd hf (by show ¬ (_ + 2 < 2); omega)
    · exact absurd hc (by show ¬ (_ + 2 < 2); omega)

theorem vec_hasIdx : HasIdx vecSig := ⟨0, by decide⟩

theorem vecSig_ne_eq : vecSig ≠ Eq.sig :=
  fun h => absurd (congrArg IndSig.nparams h) (by decide)

theorem natBlock_sideOKI (E : Env ζ) : SideOKI E (natBlock : Inductive ζ natSig) := by
  intro s c f
  exact absurd (f.isLt.trans_eq ((natBlock_natBlock (ζ := ζ)).noFields s c)) (Nat.not_lt_zero _)

theorem vecBlock_sideOKI {E : Env ζ} {ηN : Head ζ (.inductive natSig)}
    (hbN : (E.get ηN).block = natBlock) : SideOKI E (vecBlock ηN) := by
  intro s c f ι' η' s' ls' ps' is' hty
  rcases c with ⟨_ | _ | _, hc⟩
  · exact absurd f.isLt (by show ¬ (f.val < 0); omega)
  · obtain ⟨_ | _ | _, hf⟩ := f
    · cases hty
      rw [hbN]
      exact ⟨natBlock_fblock.not_varF,
        fun ⟨s, hs⟩ => hs ((natBlock_natBlock (ζ := ζ)).noIdx s)⟩
    · cases hty
    · exact absurd hf (by show ¬ (_ + 2 < 2); omega)
  · exact absurd hc (by show ¬ (_ + 2 < 2); omega)

/-- `DEQI` environments with a `natBlock` head extend by `vecBlock`. -/
theorem deqi_snoc_vec {E : Env ζ} {ηN : Head ζ (.inductive natSig)} (hD : DEQI E)
    (hbN : (E.get ηN).block = natBlock) : DEQI (E.snoc (.inductive (vecBlock ηN))) :=
  .iblock vecSig_ne_eq (vecBlock_iblock ηN) vec_hasIdx (vecBlock_sideOKI hbN) hD

/-- `DEQI` environments extend by `natBlock`. -/
theorem deqi_snoc_nat {E : Env ζ} (hD : DEQI E) : DEQI (E.snoc (.inductive (natBlock : Inductive ζ natSig))) :=
  .fblock natSig_ne_eq natBlock_fblock (natBlock_sideOKI E) hD

/-- **Closed vectors have constructor heads**: over a well-formed `DEQI` environment, a closed
`t : Vec A i` is `≡` to `nil` or `cons`. -/
theorem can_head_vec {E : Env ζ} {ηV : Head ζ (.inductive vecSig)} (hD : DEQI E) (hE : EnvWF E)
    {A i t : Expr ζ 0 0} (ht : E[.nil] ⊢ t : vecT ηV A i) :
    ∃ (c : Fin (vecSig.nctors 0)) (ps₀ : Fin 1 → Expr ζ 0 0)
      (fds₀ : Fin (vecSig.ctors 0 c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (vecSig.ctors 0 c).nrecFields → Expr ζ 0 0),
      E[.nil] ⊢ t ≡ .ctor ηV 0 c Fin.elim0 ps₀ fds₀ rfds₀ : vecT ηV A i :=
  can_head_deqi hD hE vecSig_ne_eq ht

end NaturalModel.Can
