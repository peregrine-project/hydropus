module

public import MetaleanExt.StructSemantics.Soundness
public import MetaleanExt.StructSemantics.Existence

/-!
# Acceptance: consistency, non-vacuity, and `Π` at an empty domain

* `falseTy_empty`: the value of `∀ p : Sort 0, p` denotes an empty semantic type.
* `consistency`: in every structural set model, no closed term has type `∀ p : Sort 0, p` in the
  empty environment; `consistency_of_tower` takes a tower of universes, and
  `consistency_of_inaccessibles` a strictly increasing sequence of inaccessibles.
* `polyId_den_prop`, `polyId_app_app`: the polymorphic identity `fun (α : Sort u) (x : α) => x`
  is the proof `none` at `u = 0` and the identity function at every level `u = k + 1`.
* `den_arrow_type_ne_arrow_prop`: at the empty domain `D = ∀ p : Sort 0, p`, the values of
  `D → Type` and of `D → D` differ, since the first is a `Π`-type of level `2` and the second a
  proposition.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {ℓ : Nat} (M : StructModel.{w}) (H : HeadSem .nil M) (ν : Param ℓ → Nat)

/-- The empty context. -/
abbrev Γ₀ : Ctx .nil ℓ 0 0 := .nil

theorem ok_nil : E₀[(Γ₀ : Ctx .nil ℓ 0 0)] ⊢ ok := .nil

theorem ok_prop : E₀[(Γ₀ : Ctx .nil ℓ 0 0).snoc .prop] ⊢ ok := ok_nil.snoc ⟨_, .sortDF⟩

theorem var_prop :
    E₀[(Γ₀ : Ctx .nil ℓ 0 0).snoc .prop] ⊢ .var (Fin.last 0) : .sort .zero := .var .sortDF

theorem falseTy_typed :
    E₀[(Γ₀ : Ctx .nil ℓ 0 0)] ⊢ (.falseTy : Expr .nil ℓ 0) : .sort (Level.imax (.succ .zero) .zero) :=
  .forallEDF .sortDF (.var .sortDF) (.var .sortDF)

/-- The value of `∀ p : Sort 0, p` is an empty semantic type. -/
theorem falseTy_empty :
    IsEmpty (M.Elt (M.decode (den E₀ M H ν Γ₀ (.falseTy : Expr .nil ℓ 0) Fin.elim0))) := by
  rw [Expr.falseTy, den_forallE_eq envWF_nil ok_prop var_prop, M.decode_tyVal]
  simp only [den_var, Fin.snoc_last, Expr.prop]
  rw [den_sort, decode_sortVal]
  show IsEmpty (M.Elt (M.piTy ⟨0 + 1, M.univ 0⟩ 0 fun x => M.decodeAt 0 (M.enc ⟨0 + 1, M.univ 0⟩ x)))
  refine ⟨fun y => ?_⟩
  let c : M.U 0 := M.propEquiv.symm ⟨False⟩
  have h := M.piEquiv _ _ y ((M.univEquiv 0).symm c)
  have hc : M.decodeAt 0 (M.enc ⟨0 + 1, M.univ 0⟩ ((M.univEquiv 0).symm c)) = c :=
    M.decodeAt_tyVal' 0 c
  rw [hc] at h
  have := (M.prop_nonempty_iff c).1 ⟨h⟩
  simp [c] at this

/-- **Consistency**: no closed term has type `∀ p : Sort 0, p` in the empty environment. -/
theorem consistency (M : StructModel.{w}) (e : Expr .nil ℓ 0) : ¬ E₀[(Γ₀ : Ctx .nil ℓ 0 0)] ⊢ e : .falseTy := by
  intro h
  obtain ⟨-, x, -⟩ := soundness M (HeadSem.trivial .nil M) (fun _ => 0) h ok_nil Fin.elim0 trivial
  exact (falseTy_empty M (HeadSem.trivial .nil M) (fun _ => 0)).false x

theorem consistency_of_tower (T : Nonempty StructuralSet.Tower.{w}) (e : Expr .nil ℓ 0) :
    ¬ E₀[(Γ₀ : Ctx .nil ℓ 0 0)] ⊢ e : .falseTy :=
  consistency (exists_model_of_tower T).some e

theorem consistency_of_inaccessibles (κ : ℕ → Cardinal.{w}) (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) (e : Expr .nil ℓ 0) :
    ¬ E₀[(Γ₀ : Ctx .nil ℓ 0 0)] ⊢ e : .falseTy :=
  consistency (exists_model κ hm hi).some e

/-! ## `Π` at an empty domain -/

/-- `D → Type` for the empty domain `D = ∀ p : Sort 0, p`. -/
def arrowType : Expr .nil ℓ 0 := .forallE .falseTy (.sort (.succ .zero))

/-- `D → D` for the empty domain `D = ∀ p : Sort 0, p`: its body is a proposition. -/
def arrowProp : Expr .nil ℓ 0 := .forallE .falseTy Expr.falseTy.wk

theorem ok_falseTy : E₀[(Γ₀ : Ctx .nil ℓ 0 0).snoc .falseTy] ⊢ ok := ok_nil.snoc ⟨_, falseTy_typed⟩

/-- The values of `D → Type` and `D → D` differ, at the empty domain `D`. -/
theorem den_arrow_type_ne_arrow_prop :
    den E₀ M H ν Γ₀ (arrowType : Expr .nil ℓ 0) Fin.elim0 ≠
      den E₀ M H ν Γ₀ (arrowProp : Expr .nil ℓ 0) Fin.elim0 := by
  intro h
  rw [arrowType, arrowProp, den_forallE_eq envWF_nil ok_falseTy .sortDF,
    den_forallE_eq envWF_nil ok_falseTy (falseTy_typed.wk _)] at h
  have h1 := congrArg Sigma.fst (M.tyVal_inj h)
  simp only [ModelCore.piTy, Level.eval_succ, Level.eval_zero, Level.eval_imax] at h1
  rw [Nat.imax_zero_right] at h1
  exact ModelCore.imax_ne_zero (by omega) h1

/-! ## The polymorphic identity -/

section polyId

/-- The level parameter `u`. -/
abbrev u₀ : Level 1 := .param 0

/-- `∀ (α : Sort u), α → α`. -/
def polyIdTy : Expr .nil 1 0 :=
  .forallE (.sort u₀) (.forallE (.var (Fin.last 0)) (.var (Fin.last 0).castSucc))

/-- `fun (α : Sort u) (x : α) => x`. -/
def polyId : Expr .nil 1 0 := .lam (.sort u₀) (.lam (.var (Fin.last 0)) (.var (Fin.last 1)))

/-- `[α : Sort u]`. -/
abbrev Γ₁ : Ctx .nil 1 0 1 := (Γ₀ : Ctx .nil 1 0 0).snoc (.sort u₀)

/-- `[α : Sort u, x : α]`. -/
abbrev Γ₂ : Ctx .nil 1 0 2 := Γ₁.snoc (.var (Fin.last 0))

theorem polyId_h0 : E₀[Γ₁] ⊢ .var (Fin.last 0) : .sort u₀ := .var .sortDF
theorem polyId_h1 : E₀[Γ₂] ⊢ .var (Fin.last 0).castSucc : .sort u₀ := .var .sortDF
theorem polyId_hx : E₀[Γ₂] ⊢ .var (Fin.last 1) : .var (Fin.last 0).castSucc := .var polyId_h1
theorem polyId_hT :
    E₀[Γ₁] ⊢ .forallE (.var (Fin.last 0)) (.var (Fin.last 0).castSucc) : .sort (u₀.imax u₀) :=
  .forallEDF polyId_h0 polyId_h1 polyId_h1
theorem polyId_hinner :
    E₀[Γ₁] ⊢ .lam (.var (Fin.last 0)) (.var (Fin.last 1)) :
      .forallE (.var (Fin.last 0)) (.var (Fin.last 0).castSucc) :=
  .lamDF polyId_h0 polyId_h1 polyId_h1 polyId_hx polyId_hx

theorem polyId_typed : E₀[(Γ₀ : Ctx .nil 1 0 0)] ⊢ polyId : polyIdTy :=
  .lamDF .sortDF polyId_hT polyId_hT polyId_hinner polyId_hinner

theorem ok₁ : E₀[Γ₁] ⊢ ok := ok_nil.snoc ⟨_, .sortDF⟩
theorem ok₂ : E₀[Γ₂] ⊢ ok := ok₁.snoc ⟨_, polyId_h0⟩

variable (ν : Param 1 → Nat)

/-- The value of the polymorphic identity is a member of the value of its type. -/
theorem polyId_mem :
    M.Mem (den E₀ M H ν Γ₀ polyId Fin.elim0) (M.decode (den E₀ M H ν Γ₀ polyIdTy Fin.elim0)) :=
  (soundness M H ν polyId_typed ok_nil Fin.elim0 trivial).2

/-- At `u = 0` the polymorphic identity is a proof. -/
theorem polyId_den_prop (hν : ν 0 = 0) : den E₀ M H ν Γ₀ polyId Fin.elim0 = none := by
  rw [polyId, den_lam_eq envWF_nil ok₁ polyId_hinner polyId_hT]
  have h : (u₀.imax u₀).eval ν = 0 := by simp [hν]
  rw [h, M.lam_zero]

/-- At every level the polymorphic identity, applied to a type and an element, returns the
element. -/
theorem polyId_app_app (c : M.U (ν 0)) (x : M.El c) :
    M.app (M.app (den E₀ M H ν Γ₀ polyId Fin.elim0) (M.tyVal ⟨ν 0, c⟩)) (M.enc ⟨ν 0, c⟩ x) =
      M.enc ⟨ν 0, c⟩ x := by
  have hm : M.Mem (M.tyVal ⟨ν 0, c⟩) (M.decode (den E₀ M H ν Γ₀ (.sort u₀) Fin.elim0)) := by
    rw [den_sort]; exact mem_sortVal_iff.2 ⟨c, rfl⟩
  obtain ⟨a, ha⟩ := hm
  rw [polyId, den_lam_eq envWF_nil ok₁ polyId_hinner polyId_hT, ← ha,
    M.beta _ _ a (body_mem (M := M) (ν := ν) (Γ := Γ₀) (γ := Fin.elim0) trivial (sound_aux envWF_nil (headSound_nil M H ν) polyId_hT ok₁)
      (sound_aux envWF_nil (headSound_nil M H ν) polyId_hinner ok₁)),
    ha, den_lam_eq envWF_nil ok₂ polyId_hx polyId_h1]
  simp only [den_var, Fin.snoc_last]
  rw [M.decode_tyVal]
  exact M.beta ⟨ν 0, c⟩ (fun _ => c) x fun y => ⟨y, rfl⟩

/-- The polymorphic identity at `u = 1` (`Type`) and at `u = 2` (`Type 1`) is the identity on
relevant values. -/
theorem polyId_two_levels (c₁ : M.U 1) (x₁ : M.El c₁) (c₂ : M.U 2) (x₂ : M.El c₂) :
    M.app (M.app (den E₀ M H (fun _ => 1) Γ₀ polyId Fin.elim0) (M.tyVal ⟨1, c₁⟩)) (M.enc ⟨1, c₁⟩ x₁) =
        some ⟨1, c₁, x₁⟩ ∧
      M.app (M.app (den E₀ M H (fun _ => 2) Γ₀ polyId Fin.elim0) (M.tyVal ⟨2, c₂⟩))
          (M.enc ⟨2, c₂⟩ x₂) = some ⟨2, c₂, x₂⟩ :=
  ⟨(polyId_app_app M H (fun _ => 1) c₁ x₁).trans (M.enc_ne_zero (A := ⟨1, c₁⟩) one_ne_zero x₁),
    (polyId_app_app M H (fun _ => 2) c₂ x₂).trans (M.enc_ne_zero (A := ⟨2, c₂⟩) two_ne_zero x₂)⟩

end polyId

end Metalean.StructSemantics
