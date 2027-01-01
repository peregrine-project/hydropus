import NaturalModel.Er.Heads.Ctor
import NaturalModel.Struct3.SK.GenRecAll

/-!
# `HeadCases` for the constructors of one block declared first

`headCases_ctor_all`: for every valid block `I` of inductive types declared first, at every level,
with the λ□ environment `ρG` of one inductive type with all the constructors of the block, there
are head values and a closed erasure with `HeadCases` for the constructors of the block. It is the
port of `OC_all` to `HeadCases`, for the constructors.
-/

set_option autoImplicit false

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.E4 (ErParamsZ ofErParams ofErParams_closed HeadCases HCCtor headCases_of_heads)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- The constructors of the block, and no other head. -/
def allowCtor (ζ : Sigs) : Allow ζ :=
  ⟨fun _ => False, fun _ => True, fun _ => False, fun _ => False⟩

/-- `headCases_ctor_all` at a block of `genSigX` with a flat numbering. -/
theorem headCases_ctor_gen {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat}
    {fl : (s : Fin ns) → Fin (Ns s) → Fin N} {k j : Fin N → Nat}
    {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns}
    (flN : Nat → Nat → Nat) (hflN : ∀ s c, flN s.val c.val = (fl s c).val)
    (I : ∀ {ζ : Sigs}, Inductive ζ (genSigX nl np ns Ns ni N fl k j ar tg))
    (hI : InductiveWF Env.nil (I (ζ := Sigs.nil))) :
    ∃ (N' : Nat) (r : Fin N' → Nat)
      (H : HeadSem (Sigs.nil.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))
        (MR hm hi (ρG N' r)))
      (Ep : ErParamsZ (Sigs.nil.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))),
      HeadSound (Env.nil.snoc (.inductive I)) (MR hm hi (ρG N' r)) H ν0 ∧ Ep.Closed ∧
      HeadCases (Env.nil.snoc (.inductive I)) H (SR hm hi (ρG N' r)) Ep (allowCtor _) := by
  refine ⟨N, fun c => k c + j c, HRX hm hi I, ofErParams (EpX iidG flN), HSRX hm hi I hI,
    ofErParams_closed (hcRX _), headCases_of_heads (fun _ h => h.elim) (fun η _ => ?_)
      (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)⟩
  cases η with
  | here =>
    exact hcCtor_genX hm hi (WGX hm hi I) I (fun us => (I (ζ := Sigs.nil)).level.eval us - 1)
      (fun us h => (Nat.succ_pred_eq_of_ne_zero h).symm)
      (hsRXZ hm hi I hI _ (fun us h => (Nat.succ_pred_eq_of_ne_zero h).symm))
      (fun _ _ _ t v => wGX_iff hm hi I t v) (wfRX I hI) (HSRX hm hi I hI) Env.Prefix.refl
      (HeadSem.ExtendsP.refl _) (wfRX I hI) (HS0X hm hi) flN hflN (fun _ _ _ => rfl)
  | there η => exact nomatch η

/-- **`HeadCases` for the constructors of every valid block declared first**, at every level. -/
theorem headCases_ctor_all (ι : IndSig) (I : ∀ {ζ : Sigs}, Inductive ζ ι)
    (hI : InductiveWF Env.nil (I (ζ := Sigs.nil))) :
    ∃ (N : Nat) (r : Fin N → Nat) (H : HeadSem (Sigs.nil.snoc (.inductive ι)) (MR hm hi (ρG N r)))
      (Ep : ErParamsZ (Sigs.nil.snoc (.inductive ι))),
      HeadSound (Env.nil.snoc (.inductive I)) (MR hm hi (ρG N r)) H ν0 ∧ Ep.Closed ∧
      HeadCases (Env.nil.snoc (.inductive I)) H (SR hm hi (ρG N r)) Ep (allowCtor _) := by
  cases ι with
  | mk nl np ns ni Ns C =>
    obtain ⟨D, hD⟩ : ∃ D : Fin (NT ns Ns) → CtorSig ns, D = ctorT ⟨nl, np, ns, ni, Ns, C⟩ :=
      ⟨_, rfl⟩
    have hC : C = fun s c =>
        { nfields := (D (flT Ns s c)).nfields
          nrecFields := (D (flT Ns s c)).nrecFields
          recursiveArity := (D (flT Ns s c)).recursiveArity
          recursiveTarget := (D (flT Ns s c)).recursiveTarget } := by
      subst hD
      funext s c
      exact (ctorT_flT ⟨nl, np, ns, ni, Ns, C⟩ s c).symm
    subst hC
    clear hD
    exact headCases_ctor_gen hm hi (k := fun i => (D i).nfields) (j := fun i => (D i).nrecFields)
      (ar := fun i => (D i).recursiveArity) (tg := fun i => (D i).recursiveTarget)
      (flNT ns Ns) (flNT_spec ns Ns) I hI

end NaturalModel.Struct3.SK.GP
