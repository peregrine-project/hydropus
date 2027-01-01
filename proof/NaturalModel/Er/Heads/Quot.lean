import NaturalModel.Er.Heads.Defs
import NaturalModel.Struct3.QuotReal

/-!
# The quotient cases of `HeadCases`

`hcQuotMk_of_ok`, `hcQuotLift_of_ok`: for every model whose quotient codes are realised by the
realizers of representatives (`QuotRel`) and every quotient head with Metalean's head values
(`QuotHeadOK`, and a valid equality for `Quot.lift`), the fields `quotMk` and `quotLift` of
`HeadCases`. They are the ports of `real_quotMk` and `real_quotLift`
(`Struct3/QuotReal.lean`).
-/

set_option autoImplicit false

namespace NaturalModel.E4

open Metalean Metalean.StructSemantics EraseProof QuotModel
open NaturalModel.SetModel.Real (RParams substl_app)
open NaturalModel.Struct3

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)} {Q : QuotModel M}

/-- **The field `quotMk` of `HeadCases`**: `Quot.mk r a` is realised by the realizer of `a`. -/
theorem hcQuotMk_of_ok (hE : EnvWF E) (HS : HeadSound E M H ν0) (hQ : QuotRel S Q)
    {η : Head ζ .quot} (hq : QuotHeadOK Q H η) : HCQuotMk E H S η := by
  intro n Γ P hP hΓ l α r a T ta hty iha
  cases hty.generation with
  | quotMk hTT hα hr ha =>
    rename_i α₁ r₁ a₁
    have hd := Defeq.quotMkDF (η := η) hα hr ha
    refine realP_typeEq S hE HS hP hΓ hTT.symm ?_
    intro γ σ hσ
    have hγ := hP.val γ σ hσ
    rw [← (snd hE HS hΓ hd hγ).1]
    refine compR_mono ρ (fun w hw => ?_) (iha _ ha.right γ σ hσ)
    have hA := decode_of_typ hE HS hΓ hα.left hγ
    rw [hA, ← (snd hE HS hΓ ha hγ).1] at hw
    obtain ⟨x, hx, hrx⟩ := hw
    have hmem : M.Mem (den E M H ν0 Γ a₁ γ) (tyAt (l.eval ν0) (den E M H ν0 Γ α₁ γ)) := ⟨x, hx⟩
    rw [decode_den_quot hq, den_quotMk, hq.quotMk, quotMk_eq hmem]
    have hxe : M.toElt hmem = x := M.enc_inj _ ((M.enc_toElt hmem).trans hx.symm)
    refine S.relO_enc.2 ((hQ _ _ _ w).2 ⟨M.toElt hmem, Equiv.apply_symm_apply _ _, ?_⟩)
    rw [hxe]
    exact hrx

/-- **The field `quotLift` of `HeadCases`**: `Quot.lift f h q` is realised by the application of
the realizer of `f` to the realizer of `q`. -/
theorem hcQuotLift_of_ok (hE : EnvWF E) (HS : HeadSound E M H ν0) (hQ : QuotRel S Q)
    {η : Head ζ .quot} (hq : QuotHeadOK Q H η) (hEq : EqValid H (E.get η).eqHead) :
    HCQuotLift E H S η := by
  intro n Γ P hP hΓ l₁ l₂ α' r' β' f' h' a' T tf ta hl₂ hty ihf' iha'
  cases hty.generation with
  | quotLift hTT hα hr hβ hf hh ha =>
    rename_i α r β f h a
    have hd := Defeq.quotLiftDF (η := η) hα hr hβ hf hh ha
    refine realP_typeEq S hE HS hP hΓ hTT.symm ?_
    have ihf := ihf' _ hf.right
    have iha := iha' _ ha.right
    replace hr := hr.left
    replace hh := hh.left
    replace hα := hα.left
    replace hβ := hβ.left
    replace hf' := hf.symm
    replace ha' := ha.symm
    replace hf := hf.left
    have hd' := hd.symm
    intro γ σ hσ
    have hγ := hP.val γ σ hσ
    have F : SubstFacts E M H ν0 := substFacts hE
    rw [substl_app]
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

/-- **Both quotient fields at every quotient head of an environment with a model.** -/
theorem hcQuot_of_models (hE : EnvWF E) (HS : HeadSound E M H ν0) (hQ : QuotRel S Q)
    {Ind : IndInterp M} (hM : Models Q Ind E H) (η : Head ζ .quot) :
    HCQuotMk E H S η ∧ HCQuotLift E H S η := by
  have hok := hM.ok hE
  have heq : (E.get (E.get η).eqHead).block = Eq.block := by
    have h := hE.entryWF η
    generalize E.get η = e at h ⊢
    cases h with
    | quot h => exact h
  exact ⟨hcQuotMk_of_ok hE HS hQ (hok.quot η),
    hcQuotLift_of_ok hE HS hQ (hok.quot η) (Ind.eqValid _ hE (hok.ind _) heq)⟩

end NaturalModel.E4
