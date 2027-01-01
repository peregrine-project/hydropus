import NaturalModel.Er.Heads.Defs
import NaturalModel.Struct3.DefSnoc

/-!
# The constant case of `HeadCases`

One lemma for each way to obtain the realizer of a constant, for every environment and model.

* `hcConst_of_comp`: the erasure of the constant computes a realizer of its value, in the empty
  context, at every level instance. This is the port of `real_const_constC`: constants of every
  kind.
* `hcConst_of_value`: the same from the value of the body of a definition (`δ`). This is the port
  of `real_const_defC`: definitions whose erasure is a chosen term.
* `hcConst_of_er`: the erasure of a definition is an erasure of its body that keeps only heads of
  `A'`, and `HeadCases` holds at `A'`. This is the port of `real_const_of_body` and
  `real_const_snoc`, with `er_fundamental` in the place of `real_fundamental`.

The field `const` of `HeadCases` has no premise on the oracle, so the realizer is asked at every
level instance. Where the type of the constant is a proposition, the premise only says that the
erasure halts with a closed final value (`comp_of_prop`).
-/

set_option autoImplicit false

namespace NaturalModel.E4

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev substl_closed)
open NaturalModel.Struct3

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)} {Ep : ErParamsZ ζ}

variable (E H S Ep) in
/-- At every level instance, the erasure of the constant `η` computes a realizer of the value of
`η` at the value of its type, and it is closed. -/
def CstReal {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) : Prop :=
  ∀ ls : Fin nl → Level 0, closedn 0 (Ep.cst η (zpat ls)) = true ∧
    Comp S (M.decode (den E M H ν0 .nil ((E.get η).constType{ls}) Fin.elim0))
      (den E M H ν0 .nil (.const η ls) Fin.elim0) (Ep.cst η (zpat ls))

/-- **A constant with `CstReal` satisfies the field `const` of `HeadCases`.** -/
theorem hcConst_of_comp (hE : EnvWF E) (HS : HeadSound E M H ν0) {kind : ConstKind} {nl : Nat}
    {η : Head ζ (.const kind nl)} (hD : CstReal E H S Ep η) : HCConst E H S Ep η := by
  intro n Γ P hP hΓ ls T hty
  obtain ⟨u, hT⟩ := (hE.entryWF η).type
  have hTls : E[.nil] ⊢ (E.get η).constType{ls} : .sort (u{ls}) := by
    simpa using hT.instLevel ls
  have hTΓ : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort (u{ls}) := by
    simpa using hTls.wkClosed (Γ := Γ)
  refine realP_typeEq S hE HS hP hΓ (Defeq.uniqTy hE hΓ (.constDF hTΓ) hty) ?_
  intro γ σ _
  obtain ⟨hcl, C⟩ := hD ls
  rw [substl_closed _ _ hcl, den_wkClosed hE hTls hΓ γ]
  rw [den_const] at C ⊢
  exact C

/-- **A definition** whose erasure computes a realizer of the value of its body. -/
theorem hcConst_of_value (hE : EnvWF E) (HS : HeadSound E M H ν0) {nl : Nat}
    {η : Head ζ (.const .def nl)} (hcl : ∀ p, closedn 0 (Ep.cst η p) = true)
    (hD : ∀ ls : Fin nl → Level 0,
      Comp S (M.decode (den E M H ν0 .nil ((E.get η).constType{ls}) Fin.elim0))
        (den E M H ν0 .nil ((E.get η).defValue{ls}) Fin.elim0) (Ep.cst η (zpat ls))) :
    HCConst E H S Ep η := by
  refine hcConst_of_comp hE HS fun ls => ⟨hcl _, ?_⟩
  obtain ⟨u, hT⟩ := (hE.entryWF η).type
  have hTls := hT.instLevel ls
  obtain ⟨_, hT'⟩ := EntryWF.constType (Γ := .nil) (hE.entryWF η) ls
  have hd : E[.nil] ⊢ .const η ls ≡ (E.get η).defValue{ls}.wkClosed :
      (E.get η).constType{ls}.wkClosed := Defeq.delta hT' (EntryWF.defValue (hE.entryWF η) ls)
  have hV := ((hE.entryWF η).value).instLevel ls
  rw [(snd hE HS .nil hd (γ := Fin.elim0) trivial).1, den_wkClosed hE hV .nil Fin.elim0]
  exact hD ls

/-- **A definition** whose erasure is an erasure of its body: `HeadCases` for the heads `A'` that
the erasure keeps gives the realizer. -/
theorem hcConst_of_er (hE : EnvWF E) (HS : HeadSound E M H ν0) {pf ty : ProofOracle ζ}
    (hpf : OracleOK E pf) (hty : TyOK E H ty) (hc : Ep.Closed) {A' : Allow ζ}
    (HC : HeadCases E H S Ep A') {nl : Nat} {η : Head ζ (.const .def nl)}
    (her : ∀ ls : Fin nl → Level 0,
      Er Ep pf ty A' (CvE E) Ctx.nil Subst.id ((E.get η).defValue{ls}) (Ep.cst η (zpat ls))) :
    HCConst E H S Ep η := by
  refine hcConst_of_value hE HS (fun p => hc.cst η p) fun ls => ?_
  exact er_closed S hE HS hpf hty hc HC (her ls) (((hE.entryWF η).value).instLevel ls)

/-- Where the type of the constant is a proposition, the premise of `CstReal` only says that the
erasure halts with closed final values. -/
theorem comp_of_prop (hE : EnvWF E) (HS : HeadSound E M H ν0) {kind : ConstKind} {nl : Nat}
    {η : Head ζ (.const kind nl)} {ls : Fin nl → Level 0} {l : Level 0}
    (hT : E[.nil] ⊢ (E.get η).constType{ls} : .sort l) (hl : l.eval ν0 = 0) {w : LBTerm}
    (hh : (∃ v, Ev ρ w v) ∧ ∀ v, Ev ρ w v → Val ρ v) :
    Comp S (M.decode (den E M H ν0 .nil ((E.get η).constType{ls}) Fin.elim0))
      (den E M H ν0 .nil (.const η ls) Fin.elim0) w := by
  have hc : E[.nil] ⊢ .const η ls : (E.get η).constType{ls}.wkClosed :=
    .constDF (by simpa using hT.wkClosed (Γ := .nil))
  have hm := (snd hE HS .nil hc (γ := Fin.elim0) trivial).2
  rw [den_wkClosed hE hT .nil Fin.elim0] at hm
  refine ⟨hh.1, fun v hv => ⟨hh.2 v hv, (S.relO_zero ?_ _).2 hm⟩⟩
  rw [decode_of_typ hE HS .nil hT trivial]
  exact hl

end NaturalModel.E4
