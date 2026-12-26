import NaturalModel.Struct3.Defs
import NaturalModel.Struct3.DefSnoc

/-!
# Definitions realised by a chosen term

A definition whose erasure `Ep.cst η` is a chosen closed λ□ term, not the erasure of its body (as
for `WellFounded.fix`, which the compiler replaces by a fixpoint): the constant is realised when
the chosen term computes a realizer of the value of the body at the value of the type.

* `real_const_chosen`: in every context where the oracle keeps the constant;
* `DefRealC η`: at every universe argument where the type of `η` is no proposition, `Ep.cst η`
  computes a realizer of the body's value;
* `real_const_defC`: from `DefRealC η`, `η` at any `ls` is realised in every context.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams substl_closed)

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)} {Ep : ErParams ζ} {pf : ProofOracle ζ}

/-- **A constant is realised by a chosen closed term** that computes a realizer of the value of
its body. -/
theorem real_const_chosen (hE : EnvWF E) (HS : HeadSound E M H ν0) {nl : Nat}
    {η : Head ζ (.const .def nl)} {ls : Fin nl → Level 0} (hcl : closedn 0 (Ep.cst η) = true)
    (hC : Comp S (M.decode (den E M H ν0 .nil ((E.get η).constType{ls}) Fin.elim0))
      (den E M H ν0 .nil ((E.get η).defValue{ls}) Fin.elim0) (Ep.cst η))
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) (hnp : pf Γ (.const η ls) = false) :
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
  exact hC

variable (E H S Ep) in
/-- At every universe argument where the type of the definition `η` is no proposition, the chosen
term `Ep.cst η` computes a realizer of the value of its body. -/
def DefRealC {nl : Nat} (η : Head ζ (.const .def nl)) : Prop :=
  ∀ (ls : Fin nl → Level 0) (u : Level 0), E[.nil] ⊢ (E.get η).constType{ls} : .sort u →
    u.eval ν0 ≠ 0 →
    Comp S (M.decode (den E M H ν0 .nil ((E.get η).constType{ls}) Fin.elim0))
      (den E M H ν0 .nil ((E.get η).defValue{ls}) Fin.elim0) (Ep.cst η)

/-- **A definition with `DefRealC` is realised** at every universe argument, in every context. -/
theorem real_const_defC (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
    {nl : Nat} {η : Head ζ (.const .def nl)} (hcl : closedn 0 (Ep.cst η) = true)
    (hD : DefRealC E H S Ep η) (ls : Fin nl → Level 0) {n : Nat} {Γ : Ctx ζ 0 0 n}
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
    exact real_const_chosen hE HS hcl (hD ls _ (by simpa using hTls) hu) hΓ hp
  · exact real_pf hE HS hpf hΓ (.constDF hTΓ) hp

/-- A body realised in the empty context gives `DefRealC` when its erasure is the chosen term:
`DefReal` is the special case. -/
theorem defRealC_of_defReal {nl : Nat} {η : Head ζ (.const .def nl)}
    (hD : DefReal E H S Ep pf η) : DefRealC E H S Ep η := by
  intro ls u hT hu
  obtain ⟨her, hb⟩ := hD ls u hT hu
  have C := hb Fin.elim0 List.nil rfl
  rw [her] at C
  exact C

section Snoc

variable {nl : Nat} {T b : Expr ζ nl 0}
  {Ep' : ErParams (ζ.snoc (.const .def nl))} {pf' : ProofOracle (ζ.snoc (.const .def nl))}

/-- **The constant of a universe-polymorphic definition appended to `E`, realised by a chosen
closed term**: at every universe argument where the type is no proposition, the chosen term
computes, in the prefix, a realizer of the value of the instantiated body; elsewhere the constant
is a proof. -/
theorem real_const_snocLC (hE' : EnvWF (E.snoc (.def T b)))
    (HS' : HeadSound (E.snoc (.def T b)) M (H.snoc (defSem E M H b)) ν0)
    (hpf' : OracleOK (E.snoc (.def T b)) pf') (hcl : closedn 0 (Ep'.cst .here) = true)
    (hb : ∀ (ls : Fin nl → Level 0) (u : Level 0), E[.nil] ⊢ T{ls} : .sort u → u.eval ν0 ≠ 0 →
      CompR ρ (S.RelO (M.decode (den E M H ν0 .nil (T{ls}) Fin.elim0))
        (den E M H ν0 .nil (b{ls}) Fin.elim0)) (Ep'.cst .here))
    (ls : Fin nl → Level 0) {n : Nat} {Γ : Ctx (ζ.snoc (.const .def nl)) 0 0 n}
    (hΓ : (E.snoc (.def T b))[Γ] ⊢ ok) :
    Real (E.snoc (.def T b)) (H.snoc (defSem E M H b)) S Ep' pf' Γ (.const .here ls)
      (((E.snoc (.def T b)).get .here).constType{ls}.wkClosed) := by
  have hE := envWF_of_snoc hE'
  have hEW := entryWF_of_snoc hE'
  obtain ⟨u, hTb⟩ := hEW.type
  replace hTb : E[.nil] ⊢ T : .sort u := hTb
  have hbb : E[.nil] ⊢ b : T := hEW.value
  have hTls : E[.nil] ⊢ T{ls} : .sort (u{ls}) := by simpa using hTb.instLevel ls
  have hTm : (E.snoc (.def T b))[.nil] ⊢ (T{ls}).map stepP : .sort (u{ls}) :=
    hTls.map (stepE E (.def T b))
  have hct : ((E.snoc (.def T b)).get .here).constType{ls} = (T{ls}).map stepP := by
    change ((Entry.def T b).map stepP).constType{ls} = _
    rw [Entry.constType_map', Expr.map_instL]
    rfl
  have hTΓ : (E.snoc (.def T b))[Γ] ⊢ ((E.snoc (.def T b)).get .here).constType{ls}.wkClosed :
      .sort (u{ls}) := by
    rw [hct]; simpa using hTm.wkClosed (Γ := Γ)
  cases hp : pf' Γ (.const .here ls)
  · have hu : (u{ls}).eval ν0 ≠ 0 := fun h0 => by
      have : pf' Γ (.const .here ls) = true := (hpf' _ _ _ _ hΓ (.constDF hTΓ) hTΓ).2 h0
      rw [hp] at this
      exact absurd this (by simp)
    have C := hb ls _ hTls hu
    intro γ σ hσ
    rw [erS, boxIf_of_not hp, substl_closed _ _ hcl]
    have hv : den (E.snoc (.def T b)) M (H.snoc (defSem E M H b)) ν0 Γ (.const .here ls) γ =
        den E M H ν0 .nil (b{ls}) Fin.elim0 := by
      rw [den_const]
      show den E M H _ .nil b Fin.elim0 = _
      have e := den_instLevel M H ls ν0 hE (Γ := .nil) .nil hbb Fin.elim0
      exact e.symm
    have hty : den (E.snoc (.def T b)) M (H.snoc (defSem E M H b)) ν0 Γ
        (((E.snoc (.def T b)).get .here).constType{ls}.wkClosed) γ =
        den E M H ν0 .nil (T{ls}) Fin.elim0 := by
      rw [hct, den_wkClosed hE' hTm hΓ γ, den_snoc_closed hE' (H.extends_snoc _) hTls]
    rw [hv, hty]
    exact C
  · exact real_pf hE' HS' hpf' (S := S) (Ep := Ep') hΓ (.constDF hTΓ) hp

end Snoc

end NaturalModel.Struct3
