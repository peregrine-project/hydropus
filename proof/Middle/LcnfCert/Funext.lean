import NaturalModel.Struct3.PropAx
import NaturalModel.HRelStruct.PropextAtom

/-!
# `funext` holds in the set models

Lean proves `funext` with `Quot`. The typed environment cannot hold Lean 4.37's constant `Quot` (`EraseProof.not_constTyped_quot`: its sort
is `Sort u`, and Metalean's quotient type has the sort `max 1 u`), so it cannot hold that proof. Here: the statement of `funext`, exactly as
in Lean, is true in every `StructModel` (`funext_valid`). So an environment can have `funext` as an axiom and still have a model.
-/

namespace LcnfGen

open Metalean Metalean.StructSemantics NaturalModel.HRelStruct

universe w

/-- `funext.{u, v}`: `∀ (α : Sort u) (β : α → Sort v) (f g : ∀ x, β x), (∀ x, f x = g x) → f = g`. -/
def funextType {ζ : Sigs} (ηe : Head ζ (.inductive Metalean.Eq.sig)) : Metalean.Expr ζ 2 0 :=
  .forallE (.sort (.param 0)) (.forallE (.forallE (#0) (.sort (.param 1)))
    (.forallE (.forallE (#0) (.app (#1) (#2))) (.forallE (.forallE (#0) (.app (#1) (#3)))
      (.forallE (.forallE (#0) (Quot.eqApp ηe (.param 1) (.app (#1) (#4)) (.app (#2) (#4)) (.app (#3) (#4))))
        (Quot.eqApp ηe (.imax (.param 0) (.param 1)) (.forallE (#0) (.app (#1) (#5))) (#2) (#3))))))

/-- Members of a product are equal if they are equal at every argument. -/
theorem mem_piTy_ext {M : StructModel.{w}} {A : M.Ty} {l : Nat} {B : M.Elt A → M.U l} {f g : M.Obj}
    (hf : M.Mem f (M.piTy A l B)) (hg : M.Mem g (M.piTy A l B)) (h : ∀ x, M.app f (M.enc A x) = M.app g (M.enc A x)) : f = g := by
  rw [← M.eta hf, ← M.eta hg]
  exact M.lam_congr A l h

section
variable {ζ : Sigs} {E : Env ζ} {ηe : Head ζ (.inductive Metalean.Eq.sig)}

/-- An equation is a proposition. -/
theorem eqApp_ty (he : (E.get ηe).block = Metalean.Eq.block) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {l : Metalean.Level ℓ}
    {α a b : Metalean.Expr ζ ℓ n} (h0 : E[Γ] ⊢ α : .sort l) (h1 : E[Γ] ⊢ a : α) (h2 : E[Γ] ⊢ b : α) :
    E[Γ] ⊢ Quot.eqApp ηe l α a b : .prop := by
  suffices h : E[Γ] ⊢ Quot.eqApp ηe l α a b : .sort (E.get ηe).block.level{![l]} by
    simpa [he, Metalean.Eq.block] using h
  apply Defeq.indDF
  · intro p
    fin_cases p
    · rw [he]; exact h0
    · rw [he]; exact h1
  · intro i
    fin_cases i
    rw [he]; exact h2

/-- The value of an equation: true exactly if the two sides have the same value. -/
theorem den_eqApp {M : StructModel.{w}} {H : HeadSem ζ M} (hEq : EqValid H ηe) {ℓ n : Nat} {ν : Param ℓ → Nat} {Γ : Ctx ζ ℓ 0 n}
    {l : Metalean.Level ℓ} {α a b : Metalean.Expr ζ ℓ n} {γ : Fin n → M.Obj} {A : M.U (l.eval ν)}
    (h0 : den E M H ν Γ α γ = M.tyVal ⟨_, A⟩) (h1 : M.Mem (den E M H ν Γ a γ) ⟨_, A⟩) (h2 : M.Mem (den E M H ν Γ b γ) ⟨_, A⟩) :
    ∃ c : M.U 0, den E M H ν Γ (Quot.eqApp ηe l α a b) γ = M.tyVal ⟨0, c⟩ ∧
      (Nonempty (M.El c) ↔ den E M H ν Γ a γ = den E M H ν Γ b γ) := by
  have h := hEq (fun i => (![l] i).eval ν) (fun q => den E M H ν Γ (![α, a] q) γ) (fun i => den E M H ν Γ (![b] i) γ)
    ⟨A, h0⟩ (by show M.Mem (den E M H ν Γ a γ) (M.decode (den E M H ν Γ α γ)); rw [h0, M.decode_tyVal]; exact h1)
    (by show M.Mem (den E M H ν Γ b γ) (M.decode (den E M H ν Γ α γ)); rw [h0, M.decode_tyVal]; exact h2)
  rw [Quot.eqApp, den_ind]
  exact h

/-- The value of a product over a type with the value `A`. -/
theorem den_pi {M : StructModel.{w}} {H : HeadSem ζ M} (hE : EnvWF E) {ℓ n : Nat} {ν : Param ℓ → Nat} {Γ : Ctx ζ ℓ 0 n}
    {t : Metalean.Expr ζ ℓ n} {t' : Metalean.Expr ζ ℓ (n + 1)} {l : Metalean.Level ℓ} (o : E[Γ.snoc t] ⊢ ok) (h : E[Γ.snoc t] ⊢ t' : .sort l)
    (γ : Fin n → M.Obj) {A : M.Ty} (hA : M.decode (den E M H ν Γ t γ) = A) :
    den E M H ν Γ (.forallE t t') γ = M.tyVal (M.piTy A (l.eval ν) fun x =>
      M.decodeAt (l.eval ν) (den E M H ν (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.Obj) γ (M.enc A x)))) := by
  subst hA
  exact den_forallE_eq hE o h γ

/-- **`funext` is true in every set model where `Eq` is equality.** -/
theorem funext_valid {M : StructModel.{w}} {H : HeadSem ζ M} (hE : EnvWF E) (he : (E.get ηe).block = Metalean.Eq.block)
    (hEq : EqValid H ηe) (us : Param 2 → Nat) : IsTrue M (den E M H us .nil (funextType ηe) Fin.elim0) := by
  let u : Metalean.Level 2 := .param 0
  let v : Metalean.Level 2 := .param 1
  -- the contexts and the typings
  let Γ₁ : Ctx ζ 2 0 1 := (Ctx.nil : Ctx ζ 2 0 0).snoc (.sort u)
  have o₀ : E[(Ctx.nil : Ctx ζ 2 0 0)] ⊢ ok := .nil
  have o₁ : E[Γ₁] ⊢ ok := o₀.snoc ⟨_, .sortDF⟩
  have a₁ : E[Γ₁] ⊢ #0 : .sort u := .var .sortDF
  have tB : E[Γ₁] ⊢ .forallE (#0) (.sort v) : .sort (.imax u v.succ) := .forallEDF a₁ .sortDF .sortDF
  let Γ₂ := Γ₁.snoc (.forallE (#0) (.sort v))
  have o₂ : E[Γ₂] ⊢ ok := o₁.snoc ⟨_, tB⟩
  have ap : ∀ {n : Nat} {Γ : Ctx ζ 2 0 n} {a b x : Metalean.Expr ζ 2 n}, E[Γ] ⊢ a : .sort u → E[Γ] ⊢ b : .forallE a (.sort v) →
      E[Γ] ⊢ x : a → E[Γ] ⊢ .app b x : .sort v := fun ha hb hx => .appDF (t' := .sort v) ha .sortDF hb hx .sortDF
  have a₂ : E[Γ₂] ⊢ #0 : .sort u := .var .sortDF
  have b₂ : E[Γ₂.snoc (#0)] ⊢ .app (#1) (#2) : .sort v := ap (.var .sortDF) (.var (.forallEDF (.var .sortDF) .sortDF .sortDF))
    (.var (.var .sortDF))
  have tF : E[Γ₂] ⊢ .forallE (#0) (.app (#1) (#2)) : .sort (.imax u v) := .forallEDF a₂ b₂ b₂
  let Γ₃ := Γ₂.snoc (.forallE (#0) (.app (#1) (#2)))
  have o₃ : E[Γ₃] ⊢ ok := o₂.snoc ⟨_, tF⟩
  have a₃ : E[Γ₃] ⊢ #0 : .sort u := .var .sortDF
  have b₃ : E[Γ₃.snoc (#0)] ⊢ .app (#1) (#3) : .sort v := ap (.var .sortDF) (.var (.forallEDF (.var .sortDF) .sortDF .sortDF))
    (.var (.var .sortDF))
  have tG : E[Γ₃] ⊢ .forallE (#0) (.app (#1) (#3)) : .sort (.imax u v) := .forallEDF a₃ b₃ b₃
  let Γ₄ := Γ₃.snoc (.forallE (#0) (.app (#1) (#3)))
  have o₄ : E[Γ₄] ⊢ ok := o₃.snoc ⟨_, tG⟩
  have a₄ : E[Γ₄] ⊢ #0 : .sort u := .var .sortDF
  have b₄ : E[Γ₄.snoc (#0)] ⊢ .app (#1) (#4) : .sort v := ap (.var .sortDF) (.var (.forallEDF (.var .sortDF) .sortDF .sortDF))
    (.var (.var .sortDF))
  have pF : ∀ {n : Nat} {Γ : Ctx ζ 2 0 n} {a : Metalean.Expr ζ 2 n} {t' : Metalean.Expr ζ 2 (n + 1)} {f x t : Metalean.Expr ζ 2 n},
      E[Γ] ⊢ a : .sort u → E[Γ.snoc a] ⊢ t' : .sort v → E[Γ] ⊢ f : .forallE a t' → E[Γ] ⊢ x : a → E[Γ] ⊢ t : .sort v →
      t'.inst x = t → E[Γ] ⊢ .app f x : t := fun ha hb hf hx hi h => by
    subst h; exact .appDF ha hb hf hx hi
  have hi : (Metalean.Expr.app (#1) (#5) : Metalean.Expr ζ 2 6).inst (#4) = .app (#1) (#4) := by
    simp only [Metalean.Expr.inst, Metalean.Expr.subst]
    exact congrArg₂ _ rfl rfl
  have b₄' : E[(Γ₄.snoc (#0)).snoc (#0)] ⊢ .app (#1) (#5) : .sort v :=
    ap (.var .sortDF) (.var (.forallEDF (.var .sortDF) .sortDF .sortDF)) (.var (.var .sortDF))
  have x₄ : E[Γ₄.snoc (#0)] ⊢ #4 : #0 := .var (.var .sortDF)
  have f₄ : E[Γ₄.snoc (#0)] ⊢ .app (#2) (#4) : .app (#1) (#4) :=
    pF (t' := .app (#1) (#5)) (.var .sortDF) b₄' (.var (.forallEDF (.var .sortDF) b₄' b₄')) x₄ b₄ hi
  have g₄ : E[Γ₄.snoc (#0)] ⊢ .app (#3) (#4) : .app (#1) (#4) :=
    pF (t' := .app (#1) (#5)) (.var .sortDF) b₄' (.var (.forallEDF (.var .sortDF) b₄' b₄')) x₄ b₄ hi
  have e₄ : E[Γ₄.snoc (#0)] ⊢ Quot.eqApp ηe v (.app (#1) (#4)) (.app (#2) (#4)) (.app (#3) (#4)) : .prop := eqApp_ty he b₄ f₄ g₄
  have tH : E[Γ₄] ⊢ .forallE (#0) (Quot.eqApp ηe v (.app (#1) (#4)) (.app (#2) (#4)) (.app (#3) (#4))) : .sort (.imax u .zero) :=
    .forallEDF a₄ e₄ e₄
  let Γ₅ := Γ₄.snoc (.forallE (#0) (Quot.eqApp ηe v (.app (#1) (#4)) (.app (#2) (#4)) (.app (#3) (#4))))
  have o₅ : E[Γ₅] ⊢ ok := o₄.snoc ⟨_, tH⟩
  have a₅ : E[Γ₅] ⊢ #0 : .sort u := .var .sortDF
  have b₅ : E[Γ₅.snoc (#0)] ⊢ .app (#1) (#5) : .sort v := ap (.var .sortDF) (.var (.forallEDF (.var .sortDF) .sortDF .sortDF))
    (.var (.var .sortDF))
  have tP : E[Γ₅] ⊢ .forallE (#0) (.app (#1) (#5)) : .sort (.imax u v) := .forallEDF a₅ b₅ b₅
  have e₅ : E[Γ₅] ⊢ Quot.eqApp ηe (.imax u v) (.forallE (#0) (.app (#1) (#5))) (#2) (#3) : .prop := eqApp_ty he tP (.var tP) (.var tP)
  have c₄ := Defeq.forallEDF tH e₅ e₅
  have c₃ := Defeq.forallEDF tG c₄ c₄
  have c₂ := Defeq.forallEDF tF c₃ c₃
  have c₁ := Defeq.forallEDF tB c₂ c₂
  -- the values
  refine isTrue_forallE hE o₁ c₁ (by simp) _ fun x₁ => ?_
  have m₁ := (⟨x₁, rfl⟩ : M.Mem (M.enc _ x₁) _)
  generalize M.enc _ x₁ = α at m₁ ⊢
  rw [den_sort] at m₁
  obtain ⟨A, rfl⟩ := mem_sortVal_iff.1 m₁
  refine isTrue_forallE hE o₂ c₂ (by simp) _ fun x₂ => ?_
  have m₂ := (⟨x₂, rfl⟩ : M.Mem (M.enc _ x₂) _)
  generalize M.enc _ x₂ = β at m₂ ⊢
  refine isTrue_forallE hE o₃ c₃ (by simp) _ fun x₃ => ?_
  have m₃ := (⟨x₃, rfl⟩ : M.Mem (M.enc _ x₃) _)
  generalize M.enc _ x₃ = f at m₃ ⊢
  refine isTrue_forallE hE o₄ c₄ (by simp) _ fun x₄ => ?_
  have m₄ := (⟨x₄, rfl⟩ : M.Mem (M.enc _ x₄) _)
  generalize M.enc _ x₄ = g at m₄ ⊢
  refine isTrue_forallE hE o₅ e₅ (by simp) _ fun x₅ => ?_
  have m₅ := (⟨x₅, rfl⟩ : M.Mem (M.enc _ x₅) _)
  generalize M.enc _ x₅ = h at m₅ ⊢
  let T : M.Ty := ⟨u.eval us, A⟩
  let B : M.Elt T → M.U (v.eval us) := fun x => M.decodeAt (v.eval us) (M.app β (M.enc T x))
  have d₀ : ∀ {n : Nat} {Γ : Ctx ζ 2 0 n} {γ : Fin n → M.Obj} {i : Var n}, γ i = M.tyVal T → M.decode (den E M H us Γ (.var i) γ) = T :=
    fun h => by rw [den_var, h, M.decode_tyVal]
  rw [den_pi hE (o₁.snoc ⟨_, a₁⟩) .sortDF _ (d₀ rfl), M.decode_tyVal] at m₂
  have r₃ : den E M H us Γ₂ (.forallE (#0) (.app (#1) (#2))) (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj)
      Fin.elim0 (M.tyVal T)) β) = M.tyVal (M.piTy T (v.eval us) B) := by
    rw [den_pi hE (o₂.snoc ⟨_, a₂⟩) b₂ _ (d₀ rfl)]
    simp only [den_app, den_var]
    rfl
  have r₄ : den E M H us Γ₃ (.forallE (#0) (.app (#1) (#3))) (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj)
      (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (M.tyVal T)) β) f) = M.tyVal (M.piTy T (v.eval us) B) := by
    rw [den_pi hE (o₃.snoc ⟨_, a₃⟩) b₃ _ (d₀ rfl)]
    simp only [den_app, den_var]
    rfl
  rw [r₃, M.decode_tyVal] at m₃
  rw [r₄, M.decode_tyVal] at m₄
  rw [den_pi hE (o₄.snoc ⟨_, a₄⟩) e₄ _ (d₀ rfl), M.decode_tyVal] at m₅
  have hB : ∀ x, M.app β (M.enc T x) = M.tyVal ⟨v.eval us, B x⟩ := fun x => by
    have h := M.app_mem x m₂
    rw [den_sort] at h
    have h' : M.Mem (M.app β (M.enc T x)) ⟨v.eval us + 1, M.decodeAt (v.eval us + 1) (M.tyVal ⟨v.eval us + 1, M.univ (v.eval us)⟩)⟩ := h
    rw [M.decodeAt_tyVal'] at h'
    obtain ⟨c, hc⟩ := M.mem_univ_iff.1 h'
    show _ = M.tyVal ⟨_, M.decodeAt _ (M.app β (M.enc T x))⟩
    rw [hc, M.decodeAt_tyVal']
  have key : f = g := mem_piTy_ext m₃ m₄ fun x => by
    have k := M.app_mem x m₅
    obtain ⟨c, h1, h2⟩ := den_eqApp (E := E) (M := M) (H := H) (ν := us) (Γ := Γ₄.snoc (#0)) (l := v) (α := .app (#1) (#4)) (a := .app (#2) (#4))
      (b := .app (#3) (#4)) hEq (γ := Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj)
        (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (M.tyVal T)) β) f) g) (M.enc T x)) (A := B x)
      (by rw [den_app, den_var, den_var]; exact hB x)
      (by rw [den_app, den_var, den_var]; exact M.app_mem x m₃)
      (by rw [den_app, den_var, den_var]; exact M.app_mem x m₄)
    rw [den_app, den_app, den_var, den_var, den_var] at h2
    refine h2.1 ?_
    obtain ⟨y, -⟩ := k
    have hc : M.decodeAt 0 (M.tyVal ⟨0, c⟩) = c := M.decodeAt_tyVal' 0 c
    rw [← hc, ← h1]
    exact ⟨y⟩
  subst key
  have hP : den E M H us Γ₅ (.forallE (#0) (.app (#1) (#5))) (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj)
      (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (M.tyVal T)) β) f) f) h) =
      M.tyVal (M.piTy T (v.eval us) B) := by
    rw [den_pi hE (o₅.snoc ⟨_, a₅⟩) b₅ _ (d₀ rfl)]
    simp only [den_app, den_var]
    rfl
  obtain ⟨c, h1, h2⟩ := den_eqApp (E := E) (M := M) (H := H) (ν := us) (Γ := Γ₅) (l := .imax u v) (a := #2) (b := #3) hEq (A := M.pi A B) hP
    (by rw [den_var]; exact m₃) (by rw [den_var]; exact m₃)
  exact ⟨c, h1, h2.2 (by rw [den_var, den_var]; rfl)⟩

end

end LcnfGen
