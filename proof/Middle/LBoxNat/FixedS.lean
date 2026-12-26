import Middle.LBoxNat.ShrinkS

/-!
# Strict values are fixed

A term is `FixedS R L` when every strict evaluation (`LBEvalS R`) of it in `L` returns the term
itself. `evalS_fixed`: a value of `LBEvalS R` in `L` is fixed, when the realizer's results are
(`RFixed R L`). The shrinking simulation uses this where an evaluated value is substituted. It
needs no declaration of `Bool` or
`Decidable` in `L` (a value that does not evaluate is fixed).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS)
open AsmNat (isRAxApp isRAxApp_mkApps mkApps_const_inj)

namespace Middle.LBoxNat

open Middle (mkApps_snoc')

variable {R : Realizer} {L : GlobalDeclarations}

/-- The realizer's results are fixed in `L`. -/
def RFixed (R : Realizer) (L : GlobalDeclarations) : Prop :=
  ∀ c ar g ws r, R c = some (ar, g) → g ws = some r → FixedS R L r

theorem headOf_mkApps_eq {h : LBTerm} {as : List LBTerm} :
    EraseProof.headOf (mkApps h as) = EraseProof.headOf h := headOf_mkApps

/-- A constructor spine of fixed arguments is fixed. -/
theorem fixedS_ctorSpine {i : InductiveId} {c : Nat} : ∀ (xs : List LBTerm),
    (∀ x ∈ xs, FixedS R L x) → FixedS R L (mkApps (.construct i c []) xs) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro _ w hw
    cases hw with
    | atom => rfl
  | append_singleton init x ih =>
    intro hx w hw
    have hF := ih fun y hy => hx y (List.mem_append_left _ hy)
    have hA := hx x (by simp)
    rw [mkApps_snoc'] at hw ⊢
    cases hw with
    | box h₁ =>
      have := congrArg EraseProof.headOf (hF _ h₁)
      simp [headOf_mkApps, EraseProof.headOf] at this
    | beta h₁ =>
      have := congrArg EraseProof.headOf (hF _ h₁)
      simp [headOf_mkApps, EraseProof.headOf] at this
    | fix _ h₁ =>
      have := congrArg EraseProof.headOf (hF _ h₁)
      simp [headOf_mkApps, EraseProof.headOf] at this
    | fixValue _ h₁ =>
      have := congrArg EraseProof.headOf (hF _ h₁)
      simp [headOf_mkApps, EraseProof.headOf] at this
    | construct _ _ h₃ _ h₅ =>
      rw [hF _ h₃, hA _ h₅]
    | appCong h₁ h₂ =>
      rw [hF _ h₁] at h₂
      simp [isConstructApp, headOf_mkApps, EraseProof.headOf] at h₂
    | axPartial h₁ =>
      have := congrArg EraseProof.headOf (hF _ h₁)
      simp [headOf_mkApps, EraseProof.headOf] at this
    | axFull h₁ =>
      have := congrArg EraseProof.headOf (hF _ h₁)
      simp [headOf_mkApps, EraseProof.headOf] at this
    | fix' h => cases h
    | atom ha => simp [lbAtom] at ha

theorem fixedS_box : FixedS R L .box := by
  intro w hw; cases hw; rfl

theorem fixedS_prim (p : PrimVal) : FixedS R L (.prim p) := by
  intro w hw
  cases hw with
  | prim => rfl
  | atom ha => simp [lbAtom] at ha

theorem fixedS_lambda (na : BinderName) (b : LBTerm) : FixedS R L (.lambda na b) := by
  intro w hw; cases hw; rfl

theorem fixedS_fixT (ds : List (@FixDef LBTerm)) (i : Nat) : FixedS R L (.fix ds i) := by
  intro w hw; cases hw; rfl

/-- **A strict value is fixed.** -/
theorem evalS_fixed (hR : RFixed R L) {t v : LBTerm} (h : LBEvalS R defaultFlags L t v) :
    FixedS R L v := by
  induction h with
  | box => exact fixedS_box
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | @fixValue f mfix idx argsv a av narg fn h₁ h₂ h₃ h₄ h₅ ihf iha =>
    intro w hw
    cases hw with
    | box h₁' =>
      have := congrArg EraseProof.headOf (ihf _ h₁')
      simp [headOf_mkApps, EraseProof.headOf] at this
    | beta h₁' =>
      have := congrArg EraseProof.headOf (ihf _ h₁')
      simp [headOf_mkApps, EraseProof.headOf] at this
    | fix _ h₁' _ h₄' =>
      obtain ⟨e1, e2, e3⟩ := EraseProof.Test.LBEval.mkApps_fix_inj (ihf _ h₁')
      subst e1; subst e2; subst e3
      rw [h₄] at h₄'
      simp only [Option.some.injEq, Prod.mk.injEq] at h₄'
      omega
    | fixValue _ h₁' h₂' =>
      rw [ihf _ h₁', iha _ h₂']
    | fix' h => cases h
    | construct _ _ h₁' =>
      have := congrArg EraseProof.headOf (ihf _ h₁')
      simp [headOf_mkApps, EraseProof.headOf] at this
    | appCong h₁' h₂' =>
      rw [ihf _ h₁'] at h₂'
      simp [isFixApp, isFixT, headOf_mkApps, EraseProof.headOf, defaultFlags] at h₂'
    | axPartial h₁' =>
      have := congrArg EraseProof.headOf (ihf _ h₁')
      simp [headOf_mkApps, EraseProof.headOf] at this
    | axFull h₁' =>
      have := congrArg EraseProof.headOf (ihf _ h₁')
      simp [headOf_mkApps, EraseProof.headOf] at this
    | atom ha => simp [lbAtom] at ha
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projProp => exact fixedS_box
  | @construct ind c mdecl idecl cdecl f args a a' h₁ h₂ h₃ h₄ h₅ ihf iha =>
    intro w hw
    cases hw with
    | box h₁' =>
      have := congrArg EraseProof.headOf (ihf _ h₁')
      simp [headOf_mkApps, EraseProof.headOf] at this
    | beta h₁' =>
      have := congrArg EraseProof.headOf (ihf _ h₁')
      simp [headOf_mkApps, EraseProof.headOf] at this
    | fix _ h₁' =>
      have := congrArg EraseProof.headOf (ihf _ h₁')
      simp [headOf_mkApps, EraseProof.headOf] at this
    | fixValue _ h₁' =>
      have := congrArg EraseProof.headOf (ihf _ h₁')
      simp [headOf_mkApps, EraseProof.headOf] at this
    | fix' h => cases h
    | construct _ _ h₃' _ h₅' =>
      rw [ihf _ h₃', iha _ h₅']
    | appCong h₁' h₂' =>
      rw [ihf _ h₁'] at h₂'
      simp [isConstructApp, headOf_mkApps, EraseProof.headOf] at h₂'
    | axPartial h₁' =>
      have := congrArg EraseProof.headOf (ihf _ h₁')
      simp [headOf_mkApps, EraseProof.headOf] at this
    | axFull h₁' =>
      have := congrArg EraseProof.headOf (ihf _ h₁')
      simp [headOf_mkApps, EraseProof.headOf] at this
    | atom ha => simp [lbAtom] at ha
  | @appCong f f' a a' h₁ h₂ h₃ ihf iha =>
    intro w hw
    simp only [Bool.or_eq_false_iff] at h₂
    obtain ⟨⟨⟨⟨⟨hl, hfx⟩, hb⟩, hc⟩, hp⟩, hr⟩ := h₂
    cases hw with
    | box h₁' => rw [← ihf _ h₁'] at hb; cases hb
    | beta h₁' => rw [← ihf _ h₁'] at hl; cases hl
    | fix _ h₁' =>
      rw [← ihf _ h₁'] at hfx
      simp [isFixApp, isFixT, headOf_mkApps, EraseProof.headOf, defaultFlags] at hfx
    | fixValue _ h₁' =>
      rw [← ihf _ h₁'] at hfx
      simp [isFixApp, isFixT, headOf_mkApps, EraseProof.headOf, defaultFlags] at hfx
    | fix' h => cases h
    | construct _ _ h₃' =>
      rw [← ihf _ h₃'] at hc
      simp [isConstructApp, headOf_mkApps, EraseProof.headOf] at hc
    | appCong h₁' _ h₃' => rw [ihf _ h₁', iha _ h₃']
    | axPartial h₁' hl' hR' =>
      rw [← ihf _ h₁', isRAxApp_mkApps hl' hR'] at hr; cases hr
    | axFull h₁' hl' hR' =>
      rw [← ihf _ h₁', isRAxApp_mkApps hl' hR'] at hr; cases hr
    | atom ha => simp [lbAtom] at ha
  | prim => exact fixedS_prim _
  | atom ha =>
    rename_i t
    cases t with
    | box => exact fixedS_box
    | lambda na b => exact fixedS_lambda na b
    | fix ds i => exact fixedS_fixT ds i
    | construct ind c args =>
      cases args with
      | nil => exact fixedS_ctorSpine (i := ind) (c := c) [] (by simp)
      | cons => simp [lbAtom] at ha
    | _ => simp [lbAtom] at ha
  | @axConst c ar g h₁ h₂ h₃ =>
    intro w hw
    cases hw with
    | delta hl hb =>
      rw [h₁] at hl; cases hl; cases hb
    | axConst => rfl
    | atom ha => simp [lbAtom] at ha
  | @axPartial f c vs ar g a v h₁ h₂ h₃ h₄ h₅ ihf iha =>
    intro w hw
    rw [mkApps_snoc'] at hw ⊢
    cases hw with
    | box h₁' =>
      have := congrArg EraseProof.headOf (ihf _ h₁')
      simp [headOf_mkApps, EraseProof.headOf] at this
    | beta h₁' =>
      have := congrArg EraseProof.headOf (ihf _ h₁')
      simp [headOf_mkApps, EraseProof.headOf] at this
    | fix _ h₁' =>
      have := congrArg EraseProof.headOf (ihf _ h₁')
      simp [headOf_mkApps, EraseProof.headOf] at this
    | fixValue _ h₁' =>
      have := congrArg EraseProof.headOf (ihf _ h₁')
      simp [headOf_mkApps, EraseProof.headOf] at this
    | fix' h => cases h
    | construct _ _ h₁' =>
      have := congrArg EraseProof.headOf (ihf _ h₁')
      simp [headOf_mkApps, EraseProof.headOf] at this
    | appCong h₁' h₂' =>
      rw [ihf _ h₁', isRAxApp_mkApps h₂ h₃] at h₂'
      simp at h₂'
    | axPartial h₁' _ _ _ h₅' =>
      obtain ⟨rfl, rfl⟩ := mkApps_const_inj (ihf _ h₁')
      rw [iha _ h₅', mkApps_snoc']
    | axFull h₁' _ h₃' h₄' =>
      obtain ⟨rfl, rfl⟩ := mkApps_const_inj (ihf _ h₁')
      rw [h₃] at h₃'
      simp only [Option.some.injEq, Prod.mk.injEq] at h₃'
      omega
    | atom ha => simp [lbAtom] at ha
  | axFull _ _ h₃ _ _ h₆ _ _ => exact hR _ _ _ _ _ h₃ h₆

/-- `RNatS`'s results are fixed in every environment. -/
theorem rNatS_fixed : RFixed RNatS L := by
  intro c ar g ws r hc hg
  obtain ⟨op, xs, -, rfl⟩ := rNatS_res hc hg
  cases op.f xs with
  | nat n =>
    simp only [AsmNat.NatRes.toLB, AsmNat.enc]
    split
    · exact fixedS_prim _
    · exact fixedS_lambda _ _
  | bool b => exact fixedS_ctorSpine (i := AsmNat.boolInd) [] (by simp)
  | dec b =>
    exact fixedS_ctorSpine (i := AsmNat.decInd) (c := 0) [.box, AsmNat.boolT b, .box] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact fixedS_box
      · exact fixedS_ctorSpine (i := AsmNat.boolInd) [] (by simp)
      · exact fixedS_box)

end Middle.LBoxNat
