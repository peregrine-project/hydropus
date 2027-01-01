import NaturalModel.Er.FundEr

/-!
# The premise `Ep.Closed` of the fundamental theorem is needed

`er_fundamental` without the premise `Ep.Closed` is false. The environment has one definition
`c : Type := Prop`. The erasure of `c` is `badBox`, the application of `λ x. □` to a `λ` with a free
index. It evaluates to `□`, so it realises `c` (`headCases_bad`), but it is not closed. The erasure
`λ x. badBox` of `λ (x : Prop). c` is then no closed value, and no realizer (`not_real_bad`).

`er_fundamental_unclosed_false`: this refutes the statement without the premise, for every structure
`S` over a model of the environment.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Unclosed

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev ev_app_lambda final_lambda final_box substl_box
  substl_app substl_lambda substl1)
open NaturalModel.Struct3

universe u

/-- One definition, `c : Type := Prop`. -/
abbrev ζ₁ : Sigs := Sigs.nil.snoc (.const .def 0)
abbrev E₁ : Env ζ₁ := Env.nil.snoc (.def (.sort (.succ .zero)) (.sort .zero))

theorem wf₁ : EnvWF E₁ := .snoc .nil (.def ⟨_, .sortDF⟩ .sortDF)

abbrev c₁ : Head ζ₁ (.const .def 0) := .here

/-- A term that evaluates to `□` and has a free index. -/
def badBox : LBTerm := .app (.lambda .anon .box) (.lambda .anon (.bvar 5))

theorem substl1_box : ∀ σ : List LBTerm, substl1 σ .box = .box
  | [] => rfl
  | _ :: σ => substl1_box σ

theorem badBox_ev {ρ : RParams} (σ : List LBTerm) (w : LBTerm) :
    Ev ρ (substl σ badBox) w ↔ w = .box := by
  unfold badBox
  rw [substl_app, substl_lambda, substl_lambda, substl1_box,
    ev_app_lambda ρ (final_lambda ρ _ _)]
  exact ⟨fun h => (final_box ρ).2 w h, fun h => by subst h; exact (final_box ρ).1⟩

/-- The erasures of the heads: `badBox` for the constant. -/
def Ep₁ : ErParamsZ ζ₁ := ⟨fun _ _ => badBox, fun _ _ _ _ => .box, fun _ _ _ _ => .box⟩

/-- Only the constant is allowed. -/
def A₁ : Allow ζ₁ := ⟨fun _ => True, fun _ => False, fun _ => False, fun _ => False⟩

theorem const_typed {n : Nat} {Γ : Ctx ζ₁ 0 0 n} (ls : Fin 0 → Level 0) :
    E₁[Γ] ⊢ .const c₁ ls : .sort (.succ .zero) := by
  have e : (E₁.get c₁).constType{ls}.wkClosed = (.sort (.succ .zero) : Expr ζ₁ 0 n) := by
    simp! [Env.get, Entry.constType]
  exact e ▸ Defeq.constDF (η := c₁) (ls := ls) (l := .succ (.succ .zero)) (e ▸ .sortDF)

section

variable {M : StructModel.{u}} {H : HeadSem ζ₁ M} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ))

/-- The constant is realised by `badBox`: all premises on the heads hold. -/
theorem headCases_bad (HS : HeadSound E₁ M H ν0) : HeadCases E₁ H S Ep₁ A₁ where
  const {n Γ P} hP hΓ {kind nl} η ls T _ ht := by
    cases η with
    | here =>
      have h1 : E₁[Γ] ⊢ .const c₁ ls : .sort (.succ .zero) := const_typed ls
      have hb := realP_typeEq S wf₁ HS hP hΓ (Defeq.uniqTy wf₁ hΓ h1 ht)
        (realP_type wf₁ HS hP hΓ h1)
      intro γ σ hσ
      have C := hb γ σ hσ
      rw [substl_box] at C
      exact ⟨⟨.box, (badBox_ev σ _).2 rfl⟩, fun w hw => by
        rw [(badBox_ev σ w).1 hw]; exact C.2 _ (final_box ρ).1⟩
    | there η => cases η
  ctor := by intros; rename_i hA _ _ _; exact hA.elim
  recr := by intros; rename_i hA _ _ _ _; exact hA.elim
  quotMk := by intros; rename_i hA _ _; exact hA.elim
  quotLift := by intros; rename_i hA _ _ _ _; exact hA.elim

/-- `λ (x : Prop). c`. -/
def e₁ : Expr ζ₁ 0 0 := .lam .prop (.const c₁ Fin.elim0)

abbrev T₁ : Expr ζ₁ 0 0 := .forallE .prop (.sort (.succ .zero))

theorem e₁_typed : E₁[.nil] ⊢ e₁ : T₁ :=
  .lamDF .sortDF .sortDF .sortDF (const_typed _) (const_typed _)

/-- `λ x. badBox` is an erasure of `λ (x : Prop). c`. -/
theorem er_bad : Er Ep₁ (canonPf E₁) (fun _ _ => false) A₁ (CvE E₁) Ctx.nil Subst.id e₁
    (.lambda .anon badBox) := by
  have hΓ : E₁[(Ctx.nil.snoc .prop : Ctx ζ₁ 0 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  refine .lam ?_ (.const c₁ Fin.elim0 ?_ trivial)
  · have h := (canonPf_ok wf₁ Ctx.nil e₁ _ _ .nil e₁_typed (.forallEDF .sortDF .sortDF .sortDF)).not.2
      (by simp [Level.eval_imax, Nat.imax])
    exact Bool.eq_false_iff.2 h
  · have h := (canonPf_ok wf₁ (Ctx.nil.snoc .prop) (.const c₁ Fin.elim0) _ _ hΓ (const_typed _)
      .sortDF).not.2 (by simp)
    exact Bool.eq_false_iff.2 h

/-- `λ x. badBox` is no realizer: it is not closed. -/
theorem not_real_bad :
    ¬ RealP E₁ H S (RSub E₁ H S Ctx.nil Subst.id) Ctx.nil e₁ T₁ (.lambda .anon badBox) := by
  intro h
  have C := h Fin.elim0 List.nil ⟨trivial, rfl, by simp, fun v => Fin.elim0 v⟩
  have hv := (C.2 (.lambda .anon badBox) (final_lambda ρ _ _).1).1.2
  exact absurd hv (by decide)

/-- **The fundamental theorem without `Ep.Closed` is false**, for every structure over a model of the
environment `E₁`. -/
theorem er_fundamental_unclosed_false (HS : HeadSound E₁ M H ν0) :
    ¬ ∀ {Ep : ErParamsZ ζ₁} {pf ty : ProofOracle ζ₁} {A : Allow ζ₁}, OracleOK E₁ pf → TyOK E₁ H ty →
      HeadCases E₁ H S Ep A → ∀ {m n : Nat} {Γ : Ctx ζ₁ 0 0 n} {s : Subst ζ₁ 0 m n}
      {e : Expr ζ₁ 0 m} {tb : LBTerm}, Er Ep pf ty A (CvE E₁) Γ s e tb → E₁[Γ] ⊢ ok →
      (∀ v, ∃ T, E₁[Γ] ⊢ (s v) : T) → ∀ {T : Expr ζ₁ 0 n}, E₁[Γ] ⊢ e.subst s : T →
      RealP E₁ H S (RSub E₁ H S Γ s) Γ (e.subst s) T tb := by
  intro h
  have hsub : e₁.subst Subst.id = e₁ := Expr.subst_id e₁
  have R := h (canonPf_ok wf₁) (fun _ _ _ h => by cases h) (headCases_bad S HS) er_bad .nil
    (fun v => Fin.elim0 v) (hsub.symm ▸ e₁_typed)
  rw [hsub] at R
  exact not_real_bad S R

end

end NaturalModel.E4.Unclosed
