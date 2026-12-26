import NaturalModel.Struct3.FundThm

/-!
# The constant of a definition at the end of the environment

For a monomorphic definition `c : T := b` appended to `E`, with head values
`H.snoc (defSem E M H b)`: if the erasure of `c` is the erasure of `b` in `E`, and `b` is realised
in `E` (for instance by the fundamental theorem over `E`), then `c` is realised in `E.snoc (.def T
b)` in every context (`real_const_snoc`). Values and types move along the extension by
`den_snoc_closed`. `real_const_snocL`: the same for a universe-polymorphic definition, at every
universe argument where the type is no proposition, with the instantiated body (Metalean's
`den_instLevel`); at the other arguments the constant is a proof.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams substl_closed)

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)} {Ep : ErParams ζ} {pf : ProofOracle ζ}

section Mono

variable {T b : Expr ζ 0 0}
  {Ep' : ErParams (ζ.snoc (.const .def 0))} {pf' : ProofOracle (ζ.snoc (.const .def 0))}

/-- **The constant of a definition** is realised by the erasure of its body, computed in the
prefix. -/
theorem real_const_snoc (hE' : EnvWF (E.snoc (.def T b)))
    (HS' : HeadSound (E.snoc (.def T b)) M (H.snoc (defSem E M H b)) ν0)
    (hpf' : OracleOK (E.snoc (.def T b)) pf')
    (hcst : Ep'.cst .here = erS Ep pf .nil b) (hcl : closedn 0 (erS Ep pf .nil b) = true)
    (hb : Real E H S Ep pf .nil b T) {n : Nat} {Γ : Ctx (ζ.snoc (.const .def 0)) 0 0 n}
    (hΓ : (E.snoc (.def T b))[Γ] ⊢ ok) (ls : Fin 0 → Level 0) :
    Real (E.snoc (.def T b)) (H.snoc (defSem E M H b)) S Ep' pf' Γ (.const .here ls)
      (((E.snoc (.def T b)).get .here).constType{ls}.wkClosed) := by
  have ⟨_, hT⟩ := EntryWF.constType (Γ := Γ) (hE'.entryWF .here) ls
  have ⟨_, hT0⟩ := EntryWF.constType (Γ := .nil) (hE'.entryWF .here) ls
  replace hT0 : (E.snoc (.def T b))[.nil] ⊢ ((E.snoc (.def T b)).get .here).constType{ls} : _ :=
    hT0
  obtain ⟨_, hTb⟩ := (entryWF_of_snoc hE').type
  intro γ σ hσ
  cases hp : pf' Γ (.const .here ls)
  · rw [erS, boxIf_of_not hp, hcst, substl_closed _ _ hcl]
    have C := hb Fin.elim0 List.nil rfl
    rw [substl_closed _ _ hcl] at C
    obtain rfl : ls = (fun p : Fin 0 => (Level.param p : Level 0)) := funext fun i => i.elim0
    have hv : den (E.snoc (.def T b)) M (H.snoc (defSem E M H b)) ν0 Γ (.const .here
        (fun p : Fin 0 => (Level.param p : Level 0))) γ = den E M H ν0 .nil b Fin.elim0 := by
      rw [den_const]
      show den E M H _ .nil b Fin.elim0 = _
      congr 1
    have hty : den (E.snoc (.def T b)) M (H.snoc (defSem E M H b)) ν0 Γ
        (((E.snoc (.def T b)).get .here).constType{fun p : Fin 0 =>
          (Level.param p : Level 0)}.wkClosed) γ =
        den E M H ν0 .nil T Fin.elim0 := by
      rw [den_wkClosed hE' hT0 hΓ γ, Expr.instL_param]
      change den (E.snoc (.def T b)) M (H.snoc (defSem E M H b)) ν0 .nil
        ((Entry.def T b).map stepP).constType Fin.elim0 = _
      rw [Entry.constType_map', den_snoc_closed hE' (H.extends_snoc _) hTb]
      rfl
    rw [hv, hty]
    exact C
  · exact real_pf hE' HS' hpf' (S := S) (Ep := Ep') hΓ (.constDF hT) hp γ σ hσ

end Mono

section Poly

variable {nl : Nat} {T b : Expr ζ nl 0}
  {Ep' : ErParams (ζ.snoc (.const .def nl))} {pf' : ProofOracle (ζ.snoc (.const .def nl))}

/-- **The constant of a universe-polymorphic definition** is realised at every universe argument:
where its type is no proposition, by the erasure of the instantiated body, computed in the
prefix; elsewhere it is a proof. -/
theorem real_const_snocL (hE' : EnvWF (E.snoc (.def T b)))
    (HS' : HeadSound (E.snoc (.def T b)) M (H.snoc (defSem E M H b)) ν0)
    (hpf' : OracleOK (E.snoc (.def T b)) pf') (hcl : closedn 0 (Ep'.cst .here) = true)
    (hb : ∀ (ls : Fin nl → Level 0) (u : Level 0), E[.nil] ⊢ T{ls} : .sort u → u.eval ν0 ≠ 0 →
      erS Ep pf .nil (b{ls}) = Ep'.cst .here ∧ Real E H S Ep pf .nil (b{ls}) (T{ls}))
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
    obtain ⟨her, hR⟩ := hb ls _ hTls hu
    intro γ σ hσ
    rw [erS, boxIf_of_not hp, substl_closed _ _ hcl]
    have C := hR Fin.elim0 List.nil rfl
    rw [her, substl_closed _ _ hcl] at C
    have hbls : E[.nil] ⊢ b{ls} : T{ls} := by simpa using hbb.instLevel ls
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

end Poly

end NaturalModel.Struct3
