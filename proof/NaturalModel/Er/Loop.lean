import NaturalModel.Er.Unclosed
import NaturalModel.Er.Value

/-!
# Why `SrcTied` needs older constants

`SrcTied0` is `SrcTied` without the order on the constants. The conversion clause of `Er` then accepts
the declaration `c := c` for the definition `c : Type := Prop`, because `c` is convertible to its
value (`srcTied0_loop`). The constant has no value in λ□ (`ev_loop`), so the case of the constants of
`HeadCases` is false.

`certZ_unordered_false`: the certificate does not follow from `SrcTied0`. The set `A` of allowed heads
has no constructor and no recursor, and no constant is given. So a premise on the declarations of the
inductives and of the recursors does not repair the statement. `SrcTied` rejects this declaration
(`srcTied_loop_false`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Loop

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3
open NaturalModel.E4.Unclosed

universe u

/-- `SrcTied` without the order on the constants. -/
structure SrcTied0 {ζ : Sigs} (E : Env ζ) (lenv : GlobalDeclarations) (N : Names ζ)
    (pf ty : ProofOracle ζ) (A : Allow ζ)
    (G : ∀ {kind : ConstKind} {nl : Nat}, Head ζ (.const kind nl) → Prop) : Prop where
  kinds : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)), A.const η →
    kind = .def ∨ G η
  bodies : ∀ {nl : Nat} (η : Head ζ (.const .def nl)) (ls : Fin nl → Level 0), A.const η → ¬ G η →
    ∃ cb body, lookupConst lenv (N.cst η (zpat ls)) = some cb ∧ cb.cst_body = some body ∧
      Er (epOf N) pf ty A (CvE E) Ctx.nil Subst.id ((E.get η).defValue{ls}) body

/-- The λ□ name of the constant. -/
def kc : Kername := toKername `c

/-- The declaration `c := c`. -/
def lenvL : GlobalDeclarations := List.cons (kc, .constantDecl ⟨some (.const kc)⟩) List.nil

def ρL : RParams := ⟨defaultFlags, lenvL, fun _ _ => .box, fun _ _ => .box⟩

theorem lookup_loop : lookupConst lenvL kc = some ⟨some (.const kc)⟩ := by
  simp [lookupConst, lenvL]

theorem lbEval_loop {t w : LBTerm} (h : LBEval defaultFlags lenvL t w) : t ≠ .const kc := by
  induction h using LBEval.ind with
  | delta h1 h2 _ ih =>
    intro ht
    cases ht
    rw [lookup_loop] at h1
    cases h1
    cases h2
    exact ih rfl
  | atom h => intro ht; subst ht; simp [lbAtom] at h
  | _ => intro ht; cases ht

/-- **The constant has no value.** -/
theorem ev_loop (w : LBTerm) : ¬ Ev ρL (.const kc) w := fun h => lbEval_loop h rfl

/-- Every constant has the name `c`. -/
def N₁ : Names ζ₁ := ⟨fun _ _ => kc, fun _ _ _ => ⟨⟨kc, 0⟩, 0, 0, List.nil⟩, fun _ _ => (kc, 0)⟩

/-- No constant is given. -/
def G₁ : ∀ {kind : ConstKind} {nl : Nat}, Head ζ₁ (.const kind nl) → Prop := fun _ => False

theorem pf_c (ls : Fin 0 → Level 0) : canonPf E₁ Ctx.nil (.const c₁ ls) = false :=
  Bool.eq_false_iff.2 ((canonPf_ok wf₁ Ctx.nil (.const c₁ ls) _ _ .nil (const_typed _)
    .sortDF).not.2 (by simp))

theorem c_value (ls : Fin 0 → Level 0) :
    CvE E₁ Ctx.nil ((E₁.get c₁).defValue{ls} : Expr ζ₁ 0 0) (.const c₁ ls) := by
  have hv0 : ((E₁.get c₁).defValue{ls} : Expr ζ₁ 0 0) = .sort .zero := by
    simp! [Env.get, Entry.defValue]
  have hT : (E₁.get c₁).constType{ls}.wkClosed = (.sort (.succ .zero) : Expr ζ₁ 0 0) := by
    simp! [Env.get, Entry.constType]
  have hv : (E₁.get c₁).defValue{ls}.wkClosed = (.sort .zero : Expr ζ₁ 0 0) := by
    simp! [Env.get, Entry.defValue]
  have h := Defeq.delta (E := E₁) (Γ := Ctx.nil) (η := c₁) (ls := ls) (u := .succ (.succ .zero))
    (by rw [hT]; exact .sortDF) (by rw [hT, hv]; exact .sortDF)
  rw [hv] at h
  rw [hv0]
  exact ⟨_, h.symm⟩

/-- The declaration `c := c` is accepted without the order. -/
theorem srcTied0_loop : SrcTied0 E₁ ρL.lenv N₁ (canonPf E₁) (fun _ _ => false) A₁ G₁ where
  kinds {kind nl} η _ := by
    cases η with
    | here => exact .inl rfl
    | there η => cases η
  bodies {nl} η ls _ _ := by
    cases η with
    | here =>
      refine ⟨_, _, lookup_loop, rfl, .conv (e' := .const c₁ ls) ?_ ?_⟩
      · rw [Expr.subst_id, Expr.subst_id]; exact c_value ls
      · exact .const c₁ ls (pf_c ls) trivial
    | there η => cases η

/-- With no allowed head no erasure is a constant. -/
theorem er_ne_const {ζ : Sigs} {Ep : ErParamsZ ζ} {pf ty : ProofOracle ζ} {A : Allow ζ}
    {Cv : ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop}
    (h1 : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)), ¬ A.const η)
    (h2 : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), ¬ A.ctor η)
    (h3 : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), ¬ A.recr η) (h4 : ∀ η, ¬ A.quot η)
    {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n} {e : Expr ζ 0 m} {tb : LBTerm}
    (h : Er Ep pf ty A Cv Γ s e tb) (k : Kername) : tb ≠ .const k := by
  induction h with
  | conv _ _ ih => exact ih
  | const η _ _ hA => exact absurd hA (h1 η)
  | ctor η _ _ _ _ _ _ _ _ hA => exact absurd hA (h2 η)
  | recr η _ _ _ _ _ _ _ _ _ _ _ hA => exact absurd hA (h3 η)
  | quotMk η _ _ _ _ hA => exact absurd hA (h4 η)
  | quotLift η _ _ _ _ _ _ _ _ _ hA => exact absurd hA (h4 η)
  | _ => intro ht; cases ht

/-- **The order rejects the declaration `c := c`.** -/
theorem srcTied_loop_false :
    ¬ SrcTied E₁ ρL.lenv N₁ (canonPf E₁) (fun _ _ => false) A₁ G₁ := by
  intro h
  obtain ⟨cb, body, hl, hb, he⟩ := h.bodies c₁ Fin.elim0 trivial (fun h => h)
  have hl' : some (⟨some (.const kc)⟩ : ConstantBody) = some cb := lookup_loop.symm.trans hl
  cases hl'
  cases hb
  refine er_ne_const ?_ (fun _ h => h) (fun _ h => h) (fun _ h => h) he kc rfl
  intro kind nl η hA
  cases η with
  | here => exact absurd hA.2 (Nat.lt_irrefl _)
  | there η => cases η

section

variable {M : StructModel.{u}} {H : HeadSem ζ₁ M} (S : AsmStruct M (kleene.{u} ρL))

theorem not_headCases : ¬ HeadCases E₁ H S (epOf N₁) A₁ := by
  intro HC
  have R := HC.const (P := RSub E₁ H S Ctx.nil Subst.id) (envOK_rsub S Ctx.nil Subst.id) .nil c₁
    Fin.elim0 _ trivial (const_typed _)
  obtain ⟨⟨w, hw⟩, -⟩ := R Fin.elim0 List.nil ⟨trivial, rfl, by simp, fun v => Fin.elim0 v⟩
  exact ev_loop w hw

/-- **The certificate does not follow without the order**, for every structure over a model of the
environment `E₁`. -/
theorem certZ_unordered_false (HS : HeadSound E₁ M H ν0) :
    ¬ ∀ {N : Names ζ₁} {pf ty : ProofOracle ζ₁} {A : Allow ζ₁}
      {G : ∀ {kind : ConstKind} {nl : Nat}, Head ζ₁ (.const kind nl) → Prop}, EnvWF E₁ →
      HeadSound E₁ M H ν0 → OracleOK E₁ pf → TyOK E₁ H ty → SrcTied0 E₁ ρL.lenv N pf ty A G →
      HeadCases E₁ H S (epOf N) A := fun h =>
  not_headCases S (h wf₁ HS (canonPf_ok wf₁) (fun _ _ _ h => by cases h) srcTied0_loop)

end

section inhabited

open NaturalModel.Struct3.SK NaturalModel.Struct3.BlockKB

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- The premise `HS` of `certZ_unordered_false` holds in the concrete tower. -/
theorem model_exists : ∃ H : HeadSem ζ₁ (MR hm hi ρL), HeadSound E₁ (MR hm hi ρL) H ν0 := by
  have hM := (Models.nil (M := MR hm hi ρL) (Q := Multi.QL hm hi ρL)
    (Ind := IndU hm hi (ρ := ρL) (fun {_} _ {_} _ => ⟨kc, 0⟩))).defn
    (nl := 0) (t := .sort (.succ .zero)) (e := .sort .zero)
  exact ⟨_, headSound_of_ok wf₁ (hM.ok wf₁) ν0⟩

/-- **The refutation in the concrete tower**: all premises hold and the certificate fails. -/
theorem certZ_unordered_false_tower : ∃ H : HeadSem ζ₁ (MR hm hi ρL),
    EnvWF E₁ ∧ HeadSound E₁ (MR hm hi ρL) H ν0 ∧ OracleOK E₁ (canonPf E₁) ∧
    TyOK E₁ H (fun _ _ => false) ∧
    SrcTied0 E₁ ρL.lenv N₁ (canonPf E₁) (fun _ _ => false) A₁ G₁ ∧
    ¬ HeadCases E₁ H (SR hm hi ρL) (epOf N₁) A₁ := by
  obtain ⟨H, HS⟩ := model_exists hm hi
  exact ⟨H, wf₁, HS, canonPf_ok wf₁, fun _ _ _ h => (by cases h), srcTied0_loop, not_headCases _⟩

end inhabited

end NaturalModel.E4.Loop
