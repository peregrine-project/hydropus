import NaturalModel.Er.Heads.CtorBlock
import NaturalModel.Er.Heads.Recr
import NaturalModel.Er.Heads.RecrSub

/-!
# `HeadCases` for one block of inductive types declared first

`headCases_block_all`: for every valid block `I` of inductive types declared first, with the λ□
environment `ρG` of one inductive type with all the constructors of the block, there are head values
and a closed erasure with `HeadCases` for the constructors and the recursors of the block. The one
condition (`SubOK`): a syntactic subsingleton with a constructor whose level is `0` at some
assignment is a proposition at every assignment and has no recursive field. It is the port of
`OC_all` and `OC_allZ` to `HeadCases`.
-/

set_option autoImplicit false

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.E4 (ErParamsZ ofErParams ofErParams_closed HeadCases headCases_of_heads)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- The constructors and recursors of the block, and no other head. -/
def allowInd (ζ : Sigs) : Allow ζ :=
  ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

/-- **The blocks whose recursor case is proved**: a syntactic subsingleton with a constructor whose
level is `0` at some assignment is a proposition at every assignment and has no recursive field.
Every block that is no syntactic subsingleton satisfies it. -/
def SubOK {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) : Prop :=
  I.Subsingleton → (∃ s, ι.nctors s ≠ 0) → (∃ us, I.level.eval us = 0) →
    (∀ us, I.level.eval us = 0) ∧ ∀ s c, (ι.ctors s c).nrecFields = 0

/-- The erasure of the reference recursor `RSv` at a subsingleton, over an erasure `Ep`. -/
def withRSv {ns : Nat} {Ns : Fin ns → Nat} {N : Nat} (fl : (s : Fin ns) → Fin (Ns s) → Fin N)
    (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) (tg : (c : Fin N) → Fin (j c) → Fin ns)
    {ζ : Sigs} (Ep : ErParams ζ) : ErParamsZ ζ :=
  ⟨fun η _ => Ep.cst η, Ep.ctor,
    fun _ s xs _ => if h : s < ns then RSv Ns fl k j ar tg (ns + 1) ⟨s, h⟩ xs else .box⟩

theorem withRSv_closed {ns : Nat} {Ns : Fin ns → Nat} {N : Nat}
    {fl : (s : Fin ns) → Fin (Ns s) → Fin N} {k j : Fin N → Nat}
    {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns}
    {ζ : Sigs} {Ep : ErParams ζ} (hc : Ep.Closed) : (withRSv fl k j ar tg Ep).Closed := by
  refine ⟨fun η _ => hc.cst η, hc.ctor, fun η s d ms m hms _ => ?_⟩
  show closedn d (dite _ _ _) = true
  split
  · exact closedn_RSv _ _ _ _ _ _ hms _ _
  · rfl

/-- `headCases_block_all` at a block of `genSigX` with a flat numbering. -/
theorem headCases_block_gen {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat}
    {fl : (s : Fin ns) → Fin (Ns s) → Fin N} {k j : Fin N → Nat}
    {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns}
    (law : FlatLaw ns Ns N fl) (flN : Nat → Nat → Nat) (hflN : ∀ s c, flN s.val c.val = (fl s c).val)
    (I : ∀ {ζ : Sigs}, Inductive ζ (genSigX nl np ns Ns ni N fl k j ar tg))
    (hI : InductiveWF Env.nil (I (ζ := Sigs.nil)))
    (hz : SubOK (I (ζ := Sigs.nil))) :
    ∃ (N' : Nat) (r : Fin N' → Nat)
      (H : HeadSem (Sigs.nil.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))
        (MR hm hi (ρG N' r)))
      (Ep : ErParamsZ (Sigs.nil.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))),
      HeadSound (Env.nil.snoc (.inductive I)) (MR hm hi (ρG N' r)) H ν0 ∧ Ep.Closed ∧
      HeadCases (Env.nil.snoc (.inductive I)) H (SR hm hi (ρG N' r)) Ep (allowInd _) := by
  have hlevZ : ∀ us, (I (ζ := Sigs.nil)).level.eval us ≠ 0 →
      (I (ζ := Sigs.nil)).level.eval us = ((I (ζ := Sigs.nil)).level.eval us - 1) + 1 :=
    fun us h => (Nat.succ_pred_eq_of_ne_zero h).symm
  let Eb : ErParams (Sigs.nil.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg))) :=
    EpX iidG flN
  have hcl : Eb.Closed := hcRX _
  -- the constructor case, for every erasure with the λ□ constructors
  have hctor: ∀ (Ep : ErParamsZ (Sigs.nil.snoc (.inductive
        (genSigX nl np ns Ns ni N fl k j ar tg)))),
      (∀ s c args, Ep.ctor (Head.here : Head _ (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))
        s c args = Eb.ctor Head.here s c args) →
      NaturalModel.E4.HCCtor (Env.nil.snoc (.inductive I)) (HRX hm hi I)
        (SR hm hi (ρG N fun c => k c + j c)) Ep
        (Head.here : Head _ (.inductive (genSigX nl np ns Ns ni N fl k j ar tg))) := by
    intro Ep hEp
    exact hcCtor_genX hm hi (WGX hm hi I) I _ hlevZ (hsRXZ hm hi I hI _ hlevZ)
      (fun _ _ _ t v => wGX_iff hm hi I t v) (wfRX I hI) (HSRX hm hi I hI) Env.Prefix.refl
      (HeadSem.ExtendsP.refl _) (wfRX I hI) (HS0X hm hi) flN hflN
      (fun _ _ _ => by erw [hEp]; rfl)
  -- the assembly, from the recursor case of an erasure with the λ□ constructors
  have main : ∀ (Ep : ErParamsZ (Sigs.nil.snoc (.inductive
        (genSigX nl np ns Ns ni N fl k j ar tg)))),
      Ep.Closed → (∀ s c args, Ep.ctor
        (Head.here : Head _ (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))
        s c args = Eb.ctor Head.here s c args) →
      NaturalModel.E4.HCRecr (Env.nil.snoc (.inductive I)) (HRX hm hi I)
        (SR hm hi (ρG N fun c => k c + j c)) Ep
        (Head.here : Head _ (.inductive (genSigX nl np ns Ns ni N fl k j ar tg))) →
      ∃ (N' : Nat) (r : Fin N' → Nat)
        (H : HeadSem (Sigs.nil.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))
          (MR hm hi (ρG N' r)))
        (Ep : ErParamsZ (Sigs.nil.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))),
        HeadSound (Env.nil.snoc (.inductive I)) (MR hm hi (ρG N' r)) H ν0 ∧ Ep.Closed ∧
        HeadCases (Env.nil.snoc (.inductive I)) H (SR hm hi (ρG N' r)) Ep (allowInd _) := by
    intro Ep hc hk hr
    refine ⟨N, fun c => k c + j c, HRX hm hi I, Ep, HSRX hm hi I hI, hc,
      headCases_of_heads (fun _ h => h.elim) (fun η _ => ?_) (fun η _ => ?_)
        (fun _ h => h.elim) (fun _ h => h.elim)⟩
    · cases η with
      | here => exact hctor Ep hk
      | there η => exact nomatch η
    · cases η with
      | here => exact hr
      | there η => exact nomatch η
  by_cases h0 : ∀ s, (genSigX nl np ns Ns ni N fl k j ar tg).nctors s = 0
  · refine main (ofErParams Eb) (ofErParams_closed hcl) (fun _ _ _ => rfl) ?_
    exact hcRecr_empty hm hi (WGX hm hi I) I
      (fun us n h => hsRXZ hm hi I hI (fun us => (I (ζ := Sigs.nil)).level.eval us - 1) hlevZ us
        (by omega) |> fun hs => by
          have e : (I (ζ := Sigs.nil)).level.eval us - 1 = n := by omega
          exact e ▸ hs)
      (wfRX I hI) (HSRX hm hi I hI) Env.Prefix.refl (HeadSem.ExtendsP.refl _) h0
  by_cases hsp : (I (ζ := Sigs.nil)).Subsingleton ∧ ∀ us, (I (ζ := Sigs.nil)).level.eval us = 0
  · obtain ⟨hsub, hp⟩ := hsp
    have hex := not_forall.1 h0
    have hrec := (hz hsub hex ⟨fun _ => 0, hp _⟩).2
    have hj : ∀ c, j c = 0 := fun c => by
      rw [← law.left c]
      exact hrec _ _
    refine main (withRSv fl k j ar tg Eb) (withRSv_closed hcl) (fun _ _ _ => rfl) ?_
    exact hcRecr_prop hm hi (WGX hm hi I) I (wfRX I hI) (HSRX hm hi I hI) Env.Prefix.refl
      (HeadSem.ExtendsP.refl _) (wfRX I hI) (HS0X hm hi) law (nctors_le_one hsub) hj hp hsub
      (fun s _ _ => dite_eq_left s.isLt)
  · have hz' : ∀ us, (I (ζ := Sigs.nil)).level.eval us = 0 → ¬ (I (ζ := Sigs.nil)).Subsingleton :=
      fun us h hsub => hsp ⟨hsub, (hz hsub (not_forall.1 h0) ⟨us, h⟩).1⟩
    refine main (ofErParams Eb) (ofErParams_closed hcl) (fun _ _ _ => rfl) ?_
    exact hcRecr_genX hm hi (WGX hm hi I) I _ hlevZ (hsRXZ hm hi I hI _ hlevZ)
      (fun _ _ _ t v => wGX_iff hm hi I t v) (wfRX I hI) (HSRX hm hi I hI) Env.Prefix.refl
      (HeadSem.ExtendsP.refl _) (wfRX I hI) (HS0X hm hi) hz' law (fun _ _ _ => rfl)

/-- **`HeadCases` for every valid block declared first that satisfies `SubOK`.** -/
theorem headCases_block_all (ι : IndSig) (I : ∀ {ζ : Sigs}, Inductive ζ ι)
    (hI : InductiveWF Env.nil (I (ζ := Sigs.nil)))
    (hz : SubOK (I (ζ := Sigs.nil))) :
    ∃ (N : Nat) (r : Fin N → Nat) (H : HeadSem (Sigs.nil.snoc (.inductive ι)) (MR hm hi (ρG N r)))
      (Ep : ErParamsZ (Sigs.nil.snoc (.inductive ι))),
      HeadSound (Env.nil.snoc (.inductive I)) (MR hm hi (ρG N r)) H ν0 ∧ Ep.Closed ∧
      HeadCases (Env.nil.snoc (.inductive I)) H (SR hm hi (ρG N r)) Ep (allowInd _) := by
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
    exact headCases_block_gen hm hi (k := fun i => (D i).nfields) (j := fun i => (D i).nrecFields)
      (ar := fun i => (D i).recursiveArity) (tg := fun i => (D i).recursiveTarget)
      (lawT ns Ns) (flNT ns Ns) (flNT_spec ns Ns) I hI hz

end NaturalModel.Struct3.SK.GP
