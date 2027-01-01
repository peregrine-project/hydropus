import NaturalModel.Er.Arity
import NaturalModel.Er.Rel
import NaturalModel.Er.FundEr

/-!
# The old erasure function is one erasure

`erS_er`: at a typed term, `erS` gives a term that the relation `Er` accepts, with the old parameters
and the oracle `canonTy E`. So the results about `erS` are about one point of the relation.

`erS` maps every type to `□`. So the statement with no boxed types (`fun _ _ => false` in the place of
`canonTy E`) is false: `erS_er_noTypes_false`, at the term `Prop` in the empty environment.
-/

set_option autoImplicit false

namespace NaturalModel.E4

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (ErParams)
open NaturalModel.Struct3

variable {ζ : Sigs} {E : Env ζ}

/-- A term whose type is a sort is boxed by `canonTy`. -/
theorem canonTy_of_sort {n : Nat} {Γ : Ctx ζ 0 0 n} {e T : Expr ζ 0 n} {l : Level 0}
    (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ e : T) (h : E[Γ] ⊢ T ≡ .sort l typ) : canonTy E Γ e = true :=
  canonTy_iff.2 ⟨hΓ, T, ht, 0, .nil, l, h⟩

/-- An erasure behind `boxIf` is an erasure. -/
theorem er_boxIf {Ep : ErParamsZ ζ} {pf ty : ProofOracle ζ} {A : Allow ζ}
    {Cv : ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop} {n : Nat} {Γ : Ctx ζ 0 0 n}
    {e : Expr ζ 0 n} {w : LBTerm}
    (h : pf Γ e = false → Er Ep pf ty A Cv Γ Subst.id e w) :
    Er Ep pf ty A Cv Γ Subst.id e (boxIf pf Γ e w) := by
  cases hp : pf Γ e with
  | true => rw [boxIf_of_pf hp]; exact .box (by rw [Expr.subst_id, hp, Bool.true_or])
  | false => rw [boxIf_of_not hp]; exact h hp

/-- **`erS` is one erasure** at every typed term that uses allowed heads. -/
theorem erS_er {Ep : ErParams ζ} {pf : ProofOracle ζ} {A : Allow ζ}
    (hpf : OracleOK E pf) {n : Nat} {Γ : Ctx ζ 0 0 n} {e T : Expr ζ 0 n} (hΓ : E[Γ] ⊢ ok)
    (ht : E[Γ] ⊢ e : T) (hu : Uses pf A Γ e) :
    Er (ofErParams Ep) pf (canonTy E) A (CvE E) Γ Subst.id e (erS Ep pf Γ e) := by
  have hor : ∀ {q r : Prop}, (q ∨ r) → ¬ q → r := fun h hq => h.resolve_left hq
  induction n, Γ, e using erS.induct with
  | case1 n v Γ => rw [erS]; exact er_boxIf fun _ => .var v
  | case2 n l Γ =>
    rw [erS]
    exact .box (by rw [Expr.subst_id, canonTy_of_sort hΓ ht ht.sort_inv, Bool.or_true])
  | case3 n kind nl η ls Γ =>
    rw [erS]; rw [Uses] at hu
    exact er_boxIf fun hp => .const η ls hp (hor hu (by simp [hp]))
  | case4 n ι η s ls Γ ps is =>
    rw [erS]
    obtain ⟨_, _, _, _, h⟩ := ht.ind_inv
    exact .box (by rw [Expr.subst_id, canonTy_of_sort hΓ ht h, Bool.or_true])
  | case5 n ι η s c ls Γ ps fds recFds ihf ihr =>
    rw [erS]; rw [Uses] at hu
    refine er_boxIf fun hp => ?_
    obtain ⟨hA, hf, hr⟩ := hor hu (by simp [hp])
    obtain ⟨_, _, _, _, h1, h2, _, _⟩ := ht.ctor_inv
    exact .ctor η s c ls ps fds recFds _ _ hA (fun f => ihf f hΓ (h1 f).right (hf f))
      fun f => ihr f hΓ (h2 f).right (hr f)
  | case6 n ι η s ls l Γ ps ms mins is maj ihm ihmaj =>
    rw [erS]; rw [Uses] at hu
    refine er_boxIf fun hp => ?_
    obtain ⟨hA, hm, hmaj⟩ := hor hu (by simp [hp])
    obtain ⟨_, _, _, _, _, _, _, _, h1, _, h2, _, _⟩ := ht.recr_inv
    exact .recr η s ls l ps ms mins is maj _ _ (by rw [Expr.subst_id]; exact hp) hA
      (fun s' c => ihm s' c hΓ (h1 s' c).right (hm s' c)) (ihmaj hΓ h2.right hmaj)
  | case7 n η l Γ α r =>
    rw [erS]
    exact .box (by rw [Expr.subst_id, canonTy_of_sort hΓ ht ht.quot_inv, Bool.or_true])
  | case8 n η l Γ α r a ih =>
    rw [erS]; rw [Uses] at hu
    refine er_boxIf fun hp => ?_
    obtain ⟨hA, ha⟩ := hor hu (by simp [hp])
    cases ht.generation with
    | quotMk _ _ _ h => exact .quotMk η l α r a hA (ih hΓ h.right ha)
  | case9 n η l₁ l₂ Γ α r β f h a ihf iha =>
    rw [erS]; rw [Uses] at hu
    refine er_boxIf fun hp => ?_
    obtain ⟨hA, hf, ha⟩ := hor hu (by simp [hp])
    cases ht.generation with
    | quotLift _ _ _ _ h1 h2 h3 =>
      exact .quotLift η l₁ l₂ α r β f h a (by rw [Expr.subst_id]; exact hp) hA
        (ihf hΓ h1.right hf) (iha hΓ h3.right ha)
  | case10 n η l Γ α r β f a ihf iha =>
    cases ht.generation with
    | quotInd hT _ _ _ _ _ h =>
      have hp : pf Γ (.quotInd η l α r β f a) = true :=
        (hpf _ _ _ _ hΓ (hT.conv ht) h.left).2 (by simp)
      rw [erS_of_pf hp]
      exact .box (by rw [Expr.subst_id, hp, Bool.true_or])
  | case11 n Γ f a ihf iha =>
    rw [erS]; rw [Uses] at hu
    refine er_boxIf fun hp => ?_
    obtain ⟨hf, ha⟩ := hor hu (by simp [hp])
    obtain ⟨_, _, h1, h2, _⟩ := ht.app_inv
    exact .app (by rw [Expr.subst_id]; exact hp) (ihf hΓ h1 hf) (iha hΓ h2 ha)
  | case12 n Γ t b ih =>
    rw [erS]; rw [Uses] at hu
    refine er_boxIf fun hp => ?_
    obtain ⟨_, h1, h2, _⟩ := ht.lam_inv
    refine .lam (by rw [Expr.subst_id]; exact hp) ?_
    rw [Subst.lift_id, Expr.subst_id]
    exact ih (hΓ.snoc h1) h2 (hor hu (by simp [hp]))
  | case13 n Γ a b =>
    rw [erS]
    cases ht.generation with
    | forallE hT => exact .box (by rw [Expr.subst_id, canonTy_of_sort hΓ ht hT, Bool.or_true])
  | case14 n Γ t v b ih =>
    rw [erS]; rw [Uses] at hu
    refine er_boxIf fun hp => ?_
    obtain ⟨r, ⟨_, h1⟩, h2, h3, _⟩ := ht.letE_inv
    obtain ⟨_, h4⟩ := h3.regular
    exact .conv ⟨r, by rw [Expr.subst_id, Expr.subst_id]; exact .zeta h1 h2 h4 h3⟩
      (ih hΓ h3 (hor hu (by simp [hp])))

/-! ## Boxed types are needed -/

/-- Without boxed types and without heads, only proofs are erased to `□`. -/
theorem pf_of_er_box {Ep : ErParamsZ ζ} {pf : ProofOracle ζ} {A : Allow ζ}
    (hpf : OracleOK E pf) (h1 : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)), ¬ A.const η)
    (h2 : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), ¬ A.ctor η)
    (h3 : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), ¬ A.recr η) (h4 : ∀ η, ¬ A.quot η)
    {m n : Nat} {Γ : Ctx ζ 0 0 n} {s : Subst ζ 0 m n} {e : Expr ζ 0 m} {tb : LBTerm}
    (h : Er Ep pf (fun _ _ => false) A (CvE E) Γ s e tb) (hΓ : E[Γ] ⊢ ok) (hb : tb = .box) :
    pf Γ (e.subst s) = true := by
  induction h with
  | box h => simpa using h
  | conv hcv _ ih =>
    obtain ⟨T, hcv⟩ := hcv
    obtain ⟨l, hT⟩ := hcv.left.regular
    exact (hpf _ _ _ _ hΓ hcv.left hT).2 ((hpf _ _ _ _ hΓ hcv.right hT).1 (ih hΓ hb))
  | const η _ _ hA => exact absurd hA (h1 η)
  | ctor η _ _ _ _ _ _ _ _ hA => exact absurd hA (h2 η)
  | recr η _ _ _ _ _ _ _ _ _ _ _ hA => exact absurd hA (h3 η)
  | quotMk η _ _ _ _ hA => exact absurd hA (h4 η)
  | quotLift η _ _ _ _ _ _ _ _ _ hA => exact absurd hA (h4 η)
  | _ => cases hb

/-- **`erS_er` with no boxed types is false**, at the term `Prop` in the empty environment. -/
theorem erS_er_noTypes_false (Ep : ErParams Sigs.nil) :
    ¬ ∀ {pf : ProofOracle Sigs.nil} {A : Allow Sigs.nil}, OracleOK Env.nil pf →
      ∀ {n : Nat} {Γ : Ctx Sigs.nil 0 0 n} {e T : Expr Sigs.nil 0 n}, Env.nil[Γ] ⊢ ok →
      Env.nil[Γ] ⊢ e : T → Uses pf A Γ e →
      Er (ofErParams Ep) pf (fun _ _ => false) A (CvE Env.nil) Γ Subst.id e (erS Ep pf Γ e) := by
  intro h
  have ht : Env.nil[(.nil : Ctx Sigs.nil 0 0 0)] ⊢ .sort .zero : .sort (.succ .zero) := .sortDF
  have H := h (A := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩)
    (canonPf_ok .nil) .nil ht (by rw [Uses]; trivial)
  have hp := pf_of_er_box (canonPf_ok .nil) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ h => h) H .nil (erS_sort _)
  rw [Expr.subst_id] at hp
  have := (canonPf_ok .nil _ _ _ _ .nil ht .sortDF).1 hp
  simp at this

end NaturalModel.E4
