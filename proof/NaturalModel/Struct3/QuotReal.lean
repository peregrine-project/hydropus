import NaturalModel.Struct3.FundOpen
import NaturalModel.Struct3.AsmInst
import MetaleanExt.StructSemantics.QuotSound

/-!
# Quotients in the assembly model

`QuotRel S Q`: the code of a quotient (at level `max 1 l`, `QuotModel.quotM`) is realised by the
realizers of the representatives of a class (the assembly tower: `rel_quotM`, `quotRel_tower`). With it, and with
Metalean's quotient head values (`QuotHeadOK`):

* `real_quotMk`: `Quot.mk r a` is realised by the erasure of `a` (`Quot.mk` erases to the
  identity);
* `real_quotLift`: `Quot.lift f h q` is realised by the application of the erasure of `f` to that
  of `q`: a realizer of `q` realises some representative `y`, the function's realizer applied to
  it realises `f y`, and `f y` is the value of `Quot.lift f h q` because `f` is compatible with the
  relation (Metalean's `compat_of_mem`).
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof QuotModel
open NaturalModel.SetModel.Real (RParams ErParams substl_app)

universe u

variable {M : StructModel.{u}} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) (Q : QuotModel M)

/-- Quotient codes (at level `max 1 ℓ`, `QuotModel.quotM`: the quotient of a proposition is a type,
Lean kernel lean4#14977, lean4#16595) are realised by the realizers of representatives. -/
def QuotRel : Prop :=
  ∀ {ℓ : Nat} (A : M.U ℓ) (r : M.El A → M.El A → Prop) (x : M.El (Q.quotM A r)) w,
    S.Rel (Q.quotM A r) x w ↔ ∃ y, Q.quotEquivM A r x = Quot.mk r y ∧ S.Rel A y w

theorem quotRel_tower {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) (hΛ : Cardinal.lift.{u} (Cardinal.mk LBTerm) < κ 0) :
    QuotRel (asmTowerStruct hm hi hΛ (kleene.{u} ρ)) (asmQuot hm hi hΛ (kleene.{u} ρ)) := by
  intro ℓ A r x w
  exact rel_quotM hm hi hΛ (kleene.{u} ρ) A r x w

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ} {pf : ProofOracle ζ}
  {S Q}

section

variable (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf) (hQ : QuotRel S Q)
  {η : Head ζ .quot} (hq : QuotHeadOK Q H η)
include hE HS hpf hQ hq

/-- **`Quot.mk` is realised by the erasure of its argument.** -/
theorem real_quotMk {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {l : Level 0} {α r a : Expr ζ 0 n}
    (hα : E[Γ] ⊢ α : .sort l) (hr : E[Γ] ⊢ r : Quot.relType α) {α' r' a' : Expr ζ 0 n}
    (hd' : E[Γ] ⊢ .quotMk η l α' r' a' ≡ .quotMk η l α r a : .quot η l α r)
    (ha' : E[Γ] ⊢ a' ≡ a : α) (iha : Real E H S Ep pf Γ a' α) :
    Real E H S Ep pf Γ (.quotMk η l α' r' a') (.quot η l α r) := by
  have hT : E[Γ] ⊢ .quot η l α r : .sort (.max .one l) := Defeq.quotDF hα hr
  have hl : (Level.max .one l).eval ν0 ≠ 0 := by
    rw [Level.eval_max]
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _))
  have hp : pf Γ (.quotMk η l α' r' a') = false := by
    simpa using (hpf Γ _ _ _ hΓ hd'.left hT).not.2 hl
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hE' : erS Ep pf Γ (.quotMk η l α' r' a') = erS Ep pf Γ a' := by
    rw [erS, boxIf_of_not hp]
  rw [hE', (snd hE HS hΓ hd' hγ).1]
  refine compR_mono ρ (fun w hw => ?_) (iha γ σ hσ)
  have hA := decode_of_typ hE HS hΓ hα hγ
  rw [hA, (snd hE HS hΓ ha' hγ).1] at hw
  obtain ⟨x, hx, hrx⟩ := hw
  have hmem : M.Mem (den E M H ν0 Γ a γ) (tyAt (l.eval ν0) (den E M H ν0 Γ α γ)) := ⟨x, hx⟩
  rw [decode_den_quot hq, den_quotMk, hq.quotMk, quotMk_eq hmem]
  have hxe : M.toElt hmem = x := M.enc_inj _ ((M.enc_toElt hmem).trans hx.symm)
  refine S.relO_enc.2 ((hQ _ _ _ w).2 ⟨M.toElt hmem, Equiv.apply_symm_apply _ _, ?_⟩)
  rw [hxe]
  exact hrx

/-- **`Quot.lift f h q` is realised by `f q`'s erasure.** -/
theorem real_quotLift (hEq : EqValid H (E.get η).eqHead) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {l₁ l₂ : Level 0} {α r β f h a : Expr ζ 0 n}
    (hα : E[Γ] ⊢ α : .sort l₁) (hr : E[Γ] ⊢ r : Quot.relType α) (hβ : E[Γ] ⊢ β : .sort l₂)
    (hf : E[Γ] ⊢ f : .forallE α β.wk)
    (hh : E[Γ] ⊢ h : Quot.compatType (E.get η).eqHead l₂ α r β f)
    {α' r' β' f' h' a' : Expr ζ 0 n}
    (hd' : E[Γ] ⊢ .quotLift η l₁ l₂ α' r' β' f' h' a' ≡ .quotLift η l₁ l₂ α r β f h a : β)
    (hf' : E[Γ] ⊢ f' ≡ f : .forallE α β.wk) (ha' : E[Γ] ⊢ a' ≡ a : .quot η l₁ α r)
    (ihf : Real E H S Ep pf Γ f' (.forallE α β.wk))
    (iha : Real E H S Ep pf Γ a' (.quot η l₁ α r)) :
    Real E H S Ep pf Γ (.quotLift η l₁ l₂ α' r' β' f' h' a') β := by
  by_cases hl₂ : l₂.eval ν0 = 0
  · exact real_proof hE HS hpf hΓ hd'.left hβ hl₂
  have hp : pf Γ (.quotLift η l₁ l₂ α' r' β' f' h' a') = false := by
    simpa using (hpf Γ _ _ l₂ hΓ hd'.left hβ).not.2 hl₂
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have F : SubstFacts E M H ν0 := substFacts hE
  rw [erS, boxIf_of_not hp, substl_app]
  have CF := ihf γ σ hσ
  have CA := iha γ σ hσ
  refine compR_app ρ CF.1 CA.1 fun wf wa hwf hwa => ?_
  obtain ⟨_, hrf⟩ := CF.2 wf hwf
  obtain ⟨hva, hra⟩ := CA.2 wa hwa
  rw [(snd hE HS hΓ hf' hγ).1] at hrf
  rw [(snd hE HS hΓ ha' hγ).1] at hra
  have hΓα : E[Γ.snoc α] ⊢ ok := hΓ.snoc ⟨_, hα⟩
  have hβw : E[Γ.snoc α] ⊢ β.wk : .sort l₂ := hβ.wk α
  have hAα : M.decode (den E M H ν0 Γ α γ) = tyAt (l₁.eval ν0) (den E M H ν0 Γ α γ) :=
    decode_of_typ hE HS hΓ hα hγ
  rw [den_forallE_eq hE hΓα hβw, M.decode_tyVal, hAα] at hrf
  obtain ⟨yf, hyf, hryf⟩ := hrf
  have hk := (S.rel_pi _ _ hl₂ yf wf).1 hryf
  rw [decode_den_quot hq] at hra
  obtain ⟨z, hz, hrz⟩ := hra
  obtain ⟨y0, hy0, hry0⟩ : ∃ y0, Q.quotEquivM _ _ z = Quot.mk _ y0 ∧
      S.Rel (tyAt (l₁.eval ν0) (den E M H ν0 Γ α γ)).2 y0 wa :=
    (hQ _ _ z wa).1 hrz
  have C := hk.2 y0 wa hva hry0
  refine compR_mono ρ (fun w hw => ?_) C
  rw [(snd hE HS hΓ hd' hγ).1]
  have hmemq : M.Mem (den E M H ν0 Γ a γ)
      (Q.quotTy (l₁.eval ν0) (den E M H ν0 Γ α γ) (den E M H ν0 Γ r γ)) := ⟨z, hz⟩
  rw [den_quotLift, hq.quotLift, quotLift_eq hmemq]
  have hzt : M.toElt hmemq = z := M.enc_inj _ ((M.enc_toElt hmemq).trans hz.symm)
  rw [hzt]
  have ihα : Sound E M H ν0 Γ α α (.sort l₁) := fun γ hγ => snd hE HS hΓ hα hγ
  have ihr : Sound E M H ν0 Γ r r (Quot.relType α) := fun γ hγ => snd hE HS hΓ hr hγ
  have ihβ : Sound E M H ν0 Γ β β (.sort l₂) := fun γ hγ => snd hE HS hΓ hβ hγ
  have ihfS : Sound E M H ν0 Γ f f (.forallE α β.wk) := fun γ hγ => snd hE HS hΓ hf hγ
  have hc := compat_of_mem hE hΓ hEq hα hr hβ hf ihα ihr ihβ ihfS hγ (snd hE HS hΓ hh hγ).2
  have key : ∀ x y, Relation.EqvGen (M.relOf (tyAt (l₁.eval ν0) (den E M H ν0 Γ α γ))
      (den E M H ν0 Γ r γ)) x y →
      M.app (den E M H ν0 Γ f γ) (M.enc (tyAt (l₁.eval ν0) (den E M H ν0 Γ α γ)) x) =
        M.app (den E M H ν0 Γ f γ) (M.enc (tyAt (l₁.eval ν0) (den E M H ν0 Γ α γ)) y) := by
    intro x y hxy
    induction hxy with
    | rel x y h => exact hc x y h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hrel := Quot.eqvGen_exact ((Quot.out_eq (Q.quotEquivM _ _ z)).trans hy0)
  rw [key _ _ hrel]
  have hy' : M.piElt _ _ _ (M.piEquiv _ _ yf) = yf := (M.piEquiv _ _).symm_apply_apply yf
  rw [← hyf, ← hy']
  rw [M.app_enc (tyAt (l₁.eval ν0) (den E M H ν0 Γ α γ)) hl₂ _ _ y0]
  have hB : M.decode (den E M H ν0 Γ β γ) = ⟨l₂.eval ν0, M.decodeAt _ (den E M H ν0 (Γ.snoc α)
      β.wk (Fin.snoc (α := fun _ => M.Obj) γ
        (M.enc (tyAt (l₁.eval ν0) (den E M H ν0 Γ α γ)) y0)))⟩ := by
    rw [F.wk hΓ ⟨_, hα⟩ hβ]
    exact decode_of_typ hE HS hΓ hβ hγ
  rw [hB]
  exact S.relO_enc.2 hw

end

section

variable (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf) (hQ : QuotRel S Q)
  (hqall : ∀ η : Head ζ .quot, QuotHeadOK Q H η)
  (hEq : ∀ η : Head ζ .quot, EqValid H (E.get η).eqHead)
include hE HS hpf hQ hqall

/-- **The `Quot.mk` field of `OpenCases`.** -/
theorem oc_quotMk {A : Allow ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot}
    {l α₁ α₂ r₁ r₂ a₁ a₂} (hα : E[Γ] ⊢ α₁ ≡ α₂ : .sort l) (hr : E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁)
    (ha : E[Γ] ⊢ a₁ ≡ a₂ : α₁) (iha : FT E H S Ep pf A Γ a₁ a₂ α₁) :
    FT E H S Ep pf A Γ (.quotMk η l α₁ r₁ a₁) (.quotMk η l α₂ r₂ a₂) (.quot η l α₁ r₁) := by
  intro hΓ
  have hd := Defeq.quotMkDF (η := η) hα hr ha
  refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;> rcases hu with hp | ⟨-, hu⟩
  · exact real_pf hE HS hpf hΓ hd.left hp
  · exact real_quotMk hE HS hpf hQ (hqall η) hΓ hα.left hr.left hd.left ha.left ((iha hΓ).1 hu)
  · exact real_pf hE HS hpf hΓ hd.right hp
  · exact real_quotMk hE HS hpf hQ (hqall η) hΓ hα.left hr.left hd.symm ha.symm ((iha hΓ).2 hu)

include hEq in
/-- **The `Quot.lift` field of `OpenCases`.** -/
theorem oc_quotLift {A : Allow ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ .quot}
    {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂}
    (hα : E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁) (hr : E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁)
    (hβ : E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂) (hf : E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk)
    (hh : E[Γ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁)
    (ha : E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁)
    (ihf : FT E H S Ep pf A Γ f₁ f₂ (.forallE α₁ β₁.wk))
    (iha : FT E H S Ep pf A Γ a₁ a₂ (.quot η l₁ α₁ r₁)) :
    FT E H S Ep pf A Γ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁)
      (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂) β₁ := by
  intro hΓ
  have hd := Defeq.quotLiftDF (η := η) hα hr hβ hf hh ha
  refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;> rcases hu with hp | ⟨-, huf, hua⟩
  · exact real_pf hE HS hpf hΓ hd.left hp
  · exact real_quotLift hE HS hpf hQ (hqall η) (hEq η) hΓ hα.left hr.left hβ.left hf.left hh.left
      hd.left hf.left ha.left ((ihf hΓ).1 huf) ((iha hΓ).1 hua)
  · exact real_pf hE HS hpf hΓ hd.right hp
  · exact real_quotLift hE HS hpf hQ (hqall η) (hEq η) hΓ hα.left hr.left hβ.left hf.left hh.left
      hd.symm hf.symm ha.symm ((ihf hΓ).2 huf) ((iha hΓ).2 hua)

end

end NaturalModel.Struct3
