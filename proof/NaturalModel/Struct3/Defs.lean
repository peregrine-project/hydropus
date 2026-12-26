import NaturalModel.Struct3.FundOpen

/-!
# Definitions

A definition `η` with universe arguments `ls` is realised by the erasure of its body:

* `real_const_of_body`: if the body's erasure is `Ep.cst η` and the body is realised at the
  constant's type, the constant is realised in every context where the oracle keeps it;
* `DefReal η`: at every `ls` where the constant's type is no proposition, the body erases to
  `Ep.cst η` and is realised;
* `real_const_def`: from `DefReal η`, `η` at any `ls` is realised in every context;
* `oc_const_of`, `oc_delta_of`: the fields `const` and `delta` of `OpenCases` from a realizer
  of every allowed constant that the oracle keeps.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams substl_closed)

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)} {Ep : ErParams ζ} {pf : ProofOracle ζ} {A : Allow ζ}

/-- **A constant is realised by the erasure of its body.** -/
theorem real_const_of_body (hE : EnvWF E) (HS : HeadSound E M H ν0) {nl : Nat}
    {η : Head ζ (.const .def nl)} {ls : Fin nl → Level 0} (hcl : closedn 0 (Ep.cst η) = true)
    (hb : Real E H S Ep pf .nil ((E.get η).defValue{ls}) ((E.get η).constType{ls}))
    (her : erS Ep pf .nil ((E.get η).defValue{ls}) = Ep.cst η) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) (hnp : pf Γ (.const η ls) = false) :
    Real E H S Ep pf Γ (.const η ls) ((E.get η).constType{ls}.wkClosed) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  rw [erS, boxIf_of_not hnp, substl_closed _ _ hcl]
  have hV := ((hE.entryWF η).value).instLevel ls
  obtain ⟨u', hT⟩ := (hE.entryWF η).type
  have hTls := hT.instLevel ls
  obtain ⟨_, hT'⟩ := EntryWF.constType (Γ := Γ) (hE.entryWF η) ls
  have hd : E[Γ] ⊢ .const η ls ≡ (E.get η).defValue{ls}.wkClosed :
      (E.get η).constType{ls}.wkClosed := Defeq.delta hT' (EntryWF.defValue (hE.entryWF η) ls)
  rw [(snd hE HS hΓ hd hγ).1, den_wkClosed hE hV hΓ γ, den_wkClosed hE hTls hΓ γ]
  have C := hb Fin.elim0 List.nil rfl
  rw [her] at C
  exact C

variable (E H S Ep pf) in
/-- At every universe argument where the type of the definition `η` is no proposition, its body
erases to `Ep.cst η` and is realised. -/
def DefReal {nl : Nat} (η : Head ζ (.const .def nl)) : Prop :=
  ∀ (ls : Fin nl → Level 0) (u : Level 0), E[.nil] ⊢ (E.get η).constType{ls} : .sort u →
    u.eval ν0 ≠ 0 →
    erS Ep pf .nil ((E.get η).defValue{ls}) = Ep.cst η ∧
      Real E H S Ep pf .nil ((E.get η).defValue{ls}) ((E.get η).constType{ls})

/-- **A definition with `DefReal` is realised** at every universe argument, in every context. -/
theorem real_const_def (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
    {nl : Nat} {η : Head ζ (.const .def nl)} (hcl : closedn 0 (Ep.cst η) = true)
    (hD : DefReal E H S Ep pf η) (ls : Fin nl → Level 0) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) :
    Real E H S Ep pf Γ (.const η ls) ((E.get η).constType{ls}.wkClosed) := by
  obtain ⟨u, hT⟩ := (hE.entryWF η).type
  have hTls := hT.instLevel ls
  have hTΓ : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort (u{ls}) := by
    simpa using hTls.wkClosed (Γ := Γ)
  cases hp : pf Γ (.const η ls)
  · have hu : (u{ls}).eval ν0 ≠ 0 := fun h0 => by
      have : pf Γ (.const η ls) = true := (hpf _ _ _ _ hΓ (.constDF hTΓ) hTΓ).2 h0
      rw [hp] at this
      exact absurd this (by simp)
    obtain ⟨her, hb⟩ := hD ls _ (by simpa using hTls) hu
    exact real_const_of_body hE HS hcl hb her hΓ hp
  · exact real_pf hE HS hpf hΓ (.constDF hTΓ) hp

variable (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
  (hK : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) (ls : Fin nl → Level 0)
    {n : Nat} {Γ : Ctx ζ 0 0 n}, E[Γ] ⊢ ok → A.const η → pf Γ (.const η ls) = false →
    Real E H S Ep pf Γ (.const η ls) ((E.get η).constType{ls}.wkClosed))
include hE HS hpf hK

theorem real_const_of {n nl : Nat} {kind : ConstKind} {Γ : Ctx ζ 0 0 n}
    {η : Head ζ (.const kind nl)} {ls : Fin nl → Level 0} {l : Level 0} (hΓ : E[Γ] ⊢ ok)
    (ht : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort l)
    (hu : Uses pf A Γ (.const η ls)) :
    Real E H S Ep pf Γ (.const η ls) ((E.get η).constType{ls}.wkClosed) := by
  rw [Uses] at hu
  cases hp : pf Γ (.const η ls)
  · rcases hu with h | ha
    · rw [hp] at h; exact absurd h (by simp)
    · exact hK η ls hΓ ha hp
  · exact real_pf hE HS hpf hΓ (.constDF ht) hp

/-- **The field `const` of `OpenCases`** from realizers of the allowed constants. -/
theorem oc_const_of {n nl : Nat} {kind : ConstKind} {Γ : Ctx ζ 0 0 n}
    {η : Head ζ (.const kind nl)} {ls : Fin nl → Level 0} {l : Level 0}
    (ht : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort l) :
    FT E H S Ep pf A Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed := fun hΓ =>
  ⟨real_const_of hE HS hpf hK hΓ ht, real_const_of hE HS hpf hK hΓ ht⟩

/-- **The field `delta` of `OpenCases`** from realizers of the allowed constants. -/
theorem oc_delta_of {n nl : Nat} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.const .def nl)}
    {ls : Fin nl → Level 0} {u : Level 0}
    (ht : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort u)
    (ihv : FT E H S Ep pf A Γ (E.get η).defValue{ls}.wkClosed (E.get η).defValue{ls}.wkClosed
      (E.get η).constType{ls}.wkClosed) :
    FT E H S Ep pf A Γ (.const η ls) (E.get η).defValue{ls}.wkClosed
      (E.get η).constType{ls}.wkClosed := fun hΓ =>
  ⟨real_const_of hE HS hpf hK hΓ ht, (ihv hΓ).1⟩

end NaturalModel.Struct3
