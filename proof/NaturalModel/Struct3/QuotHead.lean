import NaturalModel.Struct3.QuotReal
import NaturalModel.Struct3.PropAx

set_option autoImplicit false

/-!
# The certificate of the quotient head

`headOC_quot`: in a structural model whose quotient codes are realised by the realizers of
representatives (`QuotRel`), a quotient head `θ` of `E` with Metalean's head values (`QuotHeadOK`)
and a valid equality (`EqValid`) has a certificate: in every extension of `E`, `Quot.mk` and
`Quot.lift` are realised by their erasures (the argument, and the application of the function).
Both hypotheses are conditions on the head values of `θ` and of its equality, which every
extension keeps. `Models` gives both (`headOC_quot_of_models`).
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams)
open CategoryTheory

universe u

variable {M : StructModel.{u}} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) {Q : QuotModel M}

/-- `QuotHeadOK` at the image of a head in an extension. -/
theorem quotHeadOK_map {ζ ζ' : Sigs} {p : ζ ⟶ ζ'} {H : HeadSem ζ M} {H' : HeadSem ζ' M}
    (hX : H.ExtendsP p H') {θ : Head ζ .quot} (h : QuotHeadOK Q H θ) :
    QuotHeadOK Q H' (θ.map p) where
  quot := (hX.quot θ).trans h.quot
  quotMk := (hX.quotMk θ).trans h.quotMk
  quotLift := (hX.quotLift θ).trans h.quotLift
  quotInd := (hX.quotInd θ).trans h.quotInd

/-- `EqValid` at the image of a head in an extension. -/
theorem eqValid_map {ζ ζ' : Sigs} {p : ζ ⟶ ζ'} {H : HeadSem ζ M} {H' : HeadSem ζ' M}
    (hX : H.ExtendsP p H') {η : Head ζ (.inductive Eq.sig)} (h : EqValid H η) :
    EqValid H' (η.map p) := by
  intro us ps is h0 h1 h2
  rw [hX.ind η]
  exact h us ps is h0 h1 h2

/-- The equality head of a mapped quotient entry. -/
theorem eqHead_map {ζ ζ' : Sigs} (p : ζ ⟶ ζ') (e : Entry ζ .quot) :
    (e.map p).eqHead = e.eqHead.map p := by
  cases e with
  | quot η => rfl

/-- **The certificate of a quotient head.** -/
theorem headOC_quot (hQ : QuotRel S Q) {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ}
    {θ : Head ζ .quot} (hq : QuotHeadOK Q H θ) (hEq : EqValid H (E.get θ).eqHead) :
    HeadOC S E H Ep θ := by
  intro ζ' E' H' Ep' A' pre hX hEp hE' HS'
  have hpf : OracleOK E' (canonPf E') := canonPf_ok hE'
  have hq' := quotHeadOK_map hX hq
  have hEq' : EqValid H' (E'.get (θ.map pre.sigs)).eqHead := by
    rw [Env.get_map pre θ, eqHead_map]
    exact eqValid_map hX hEq
  refine ⟨?_, ?_⟩
  · intro n Γ l α₁ α₂ r₁ r₂ a₁ a₂ hα hr ha _ iha hΓ
    have hd := Defeq.quotMkDF (η := θ.map pre.sigs) hα hr ha
    refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;> rcases hu with hp | ⟨-, hu⟩
    · exact real_pf hE' HS' hpf hΓ hd.left hp
    · exact real_quotMk hE' HS' hpf hQ hq' hΓ hα.left hr.left hd.left ha.left ((iha hΓ).1 hu)
    · exact real_pf hE' HS' hpf hΓ hd.right hp
    · exact real_quotMk hE' HS' hpf hQ hq' hΓ hα.left hr.left hd.symm ha.symm ((iha hΓ).2 hu)
  · intro n Γ l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ hα hr hβ hf hh ha _ ihf iha hΓ
    have hd := Defeq.quotLiftDF (η := θ.map pre.sigs) hα hr hβ hf hh ha
    refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
      rcases hu with hp | ⟨-, huf, hua⟩
    · exact real_pf hE' HS' hpf hΓ hd.left hp
    · exact real_quotLift hE' HS' hpf hQ hq' hEq' hΓ hα.left hr.left hβ.left hf.left hh.left
        hd.left hf.left ha.left ((ihf hΓ).1 huf) ((iha hΓ).1 hua)
    · exact real_pf hE' HS' hpf hΓ hd.right hp
    · exact real_quotLift hE' HS' hpf hQ hq' hEq' hΓ hα.left hr.left hβ.left hf.left hh.left
        hd.symm hf.symm ha.symm ((ihf hΓ).2 huf) ((iha hΓ).2 hua)

/-- **The certificate of every quotient head of an environment with a model.** -/
theorem headOC_quot_of_models (hQ : QuotRel S Q) {Ind : IndInterp M} {ζ : Sigs} {E : Env ζ}
    {H : HeadSem ζ M} {Ep : ErParams ζ} (hE : EnvWF E) (hM : Models Q Ind E H)
    (θ : Head ζ .quot) : HeadOC S E H Ep θ := by
  have hok := hM.ok hE
  have heq : (E.get (E.get θ).eqHead).block = Eq.block := by
    have h := hE.entryWF θ
    generalize E.get θ = e at h ⊢
    cases h with
    | quot h => exact h
  intro ζ' E' H' Ep' A' pre
  exact headOC_quot S hQ (hok.quot θ) (Ind.eqValid _ hE (hok.ind _) heq) E' H' Ep' A' pre

end NaturalModel.Struct3
