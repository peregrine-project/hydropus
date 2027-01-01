import NaturalModel.Er.Gen.Oracles
import EraseProof.Core.RegisterInd

/-!
# Induction along a relation, as a closed term

`indW` is the principle of induction along `r` into propositions, in the context `α, C, r` of `indTy`. It is its own proof of `indTy` (`indT`), so a proof of `indW` for a
relation is all that `DcG.wf` needs to know of the relation. `wfW` is the same principle as a Lean term, a function of `α`, `r` and an element of `α`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open EraseProof
open Metalean
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.WfFix (Γ3 indTy stepTy)
open EraseProof.Test.NV1 (app_typed var_of_get)

variable {ζ : Sigs} {E : Env ζ}

/-- `∀ P : α → Prop, (∀ x, (∀ y, r y x → P y) → P x) → ∀ x, P x`, for `α, C, r` the variables `0, 1, 2`. -/
abbrev indW {ℓ : Nat} : Metalean.Expr ζ ℓ 3 :=
  .forallE (.forallE #0 (.sort .zero)) (.forallE
    (.forallE #0 (.forallE (.forallE #0 (.forallE (.app (.app #2 #5) #4) (.app #3 #5))) (.app #3 #4)))
    (.forallE #0 (.app #3 #5)))

/-- The same for `α, r, a` the variables `0, 1, 2`. -/
abbrev indB {ℓ : Nat} : Metalean.Expr ζ ℓ 3 :=
  .forallE (.forallE #0 (.sort .zero)) (.forallE
    (.forallE #0 (.forallE (.forallE #0 (.forallE (.app (.app #1 #5) #4) (.app #3 #5))) (.app #3 #4)))
    (.forallE #0 (.app #3 #5)))

theorem Γ3_wf (u v : Metalean.Level 0) : E[Γ3 u v] ⊢ ok := by
  have h1 : E[(Ctx.nil.snoc (.sort u) : Ctx ζ 0 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  have a1 : E[(Ctx.nil.snoc (.sort u) : Ctx ζ 0 0 1)] ⊢ #0 : .sort u := var_of_get h1 0 rfl
  have h2 := h1.snoc ⟨_, Defeq.forallEDF a1 (Defeq.sortDF (Γ := (Ctx.nil.snoc (.sort u) : Ctx ζ 0 0 1).snoc #0) (l := v)) .sortDF⟩
  have a2 : E[((Ctx.nil.snoc (.sort u) : Ctx ζ 0 0 1).snoc (.forallE #0 (.sort v)))] ⊢ #0 : .sort u := var_of_get h2 0 rfl
  have h3 := h2.snoc ⟨_, a2⟩
  have a3 := var_of_get (T := .sort u) h3 0 rfl
  exact h2.snoc ⟨_, .forallEDF a2 (.forallEDF a3 .sortDF .sortDF) (.forallEDF a3 .sortDF .sortDF)⟩

/-- The context `α, r, a`. -/
abbrev ΓW {ℓ : Nat} (u : Metalean.Level ℓ) : Ctx ζ ℓ 0 3 :=
  ((Ctx.nil.snoc (.sort u)).snoc (.forallE #0 (.forallE #0 (.sort .zero)))).snoc #0

theorem ΓW_wf {ℓ : Nat} (u : Metalean.Level ℓ) : E[ΓW u] ⊢ ok := by
  have h1 : E[(Ctx.nil.snoc (.sort u) : Ctx ζ ℓ 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  have a1 : E[(Ctx.nil.snoc (.sort u) : Ctx ζ ℓ 0 1)] ⊢ #0 : .sort u := var_of_get h1 0 rfl
  have h2 := h1.snoc ⟨_, a1⟩
  have a2 := var_of_get (T := .sort u) h2 0 rfl
  have h3 : E[((Ctx.nil.snoc (.sort u) : Ctx ζ ℓ 0 1).snoc (.forallE #0 (.forallE #0 (.sort .zero))))] ⊢ ok :=
    h1.snoc ⟨_, .forallEDF a1 (.forallEDF a2 .sortDF .sortDF) (.forallEDF a2 .sortDF .sortDF)⟩
  exact h3.snoc ⟨_, var_of_get (T := .sort u) h3 0 rfl⟩

/-- An implication. -/
theorem arr_typed {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {A B : Metalean.Expr ζ ℓ n} {l₁ l₂ : Metalean.Level ℓ} (hA : E[Γ] ⊢ A : .sort l₁)
    (hB : E[Γ] ⊢ B : .sort l₂) : E[Γ] ⊢ .forallE A B.wk : .sort (.imax l₁ l₂) :=
  .forallEDF hA (hB.wk A) (hB.wk A)

/-- Both principles are typed: `r` is the variable `i`. -/
theorem ind_typed {ℓ : Nat} {Γ : Ctx ζ ℓ 0 3} (hΓ : E[Γ] ⊢ ok) {u : Metalean.Level ℓ} (i : Fin 3) (h0 : Γ.get 0 = .sort u)
    (hi : Γ.get i = .forallE #0 (.forallE #0 (.sort .zero))) :
    E[Γ] ⊢ .forallE (.forallE #0 (.sort .zero)) (.forallE
      (.forallE #0 (.forallE (.forallE #0 (.forallE (.app (.app (.var (i.castLE (by omega))) #5) #4) (.app #3 #5))) (.app #3 #4)))
      (.forallE #0 (.app #3 #5))) typ := by
  have s0 : E[Γ] ⊢ #0 : .sort u := var_of_get hΓ 0 h0
  have r0 := var_of_get hΓ i hi
  clear h0 hi
  obtain rfl | rfl | rfl : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by fin_cases i <;> simp
  all_goals
  have pT : E[Γ] ⊢ .forallE #0 (.sort .zero) : .sort (.imax u (.succ .zero)) := .forallEDF s0 .sortDF .sortDF
  have g2 := hΓ.snoc ⟨_, pT⟩
  -- under `P`
  have s1 := s0.wk (.forallE #0 (.sort .zero))
  have r1 := r0.wk (.forallE #0 (.sort .zero))
  have p1 := var_of_get g2 (Fin.last 3) rfl
  have g3 := g2.snoc ⟨_, s1⟩
  -- under `P, x`
  have s2 := s1.wk #0
  have r2 := r1.wk #0
  have p2 := p1.wk #0
  have x2 := var_of_get g3 (Fin.last 4) rfl
  have g4 := g3.snoc ⟨_, s2⟩
  have r3 := r2.wk #0
  have p3 := p2.wk #0
  have x3 := x2.wk #0
  have y3 := var_of_get g4 (Fin.last 5) rfl
  have ryx := app_typed (app_typed r3 y3) x3
  have py := arr_typed (l₂ := .zero) ryx (app_typed p3 y3)
  have ih := Defeq.forallEDF s2 py py
  have px := arr_typed (l₂ := .zero) ih (app_typed p2 x2)
  have st := Defeq.forallEDF s1 px px
  have c := app_typed p2 x2
  have cc := Defeq.forallEDF s1 c c
  have cs := arr_typed (l₂ := .imax u .zero) st cc
  exact ⟨_, .forallEDF pT cs cs⟩

theorem indW_typed (u v : Metalean.Level 0) : E[Γ3 u v] ⊢ indW typ := ind_typed (Γ3_wf u v) 2 rfl rfl

theorem indB_typed {ℓ : Nat} (u : Metalean.Level ℓ) : E[ΓW u] ⊢ indB typ := ind_typed (ΓW_wf u) 1 rfl rfl

/-- The identity proves `indTy` from `indW`. -/
theorem indT (u v : Metalean.Level 0) : ∃ t : Metalean.Expr ζ 0 0, E[.nil] ⊢ t : indTy u v indW := by
  have h := (Γ3_wf (E := E) u v).snoc (indW_typed u v)
  exact ⟨_, RegisterInd.lam_typed ((Γ3 u v).snoc indW) h (var_of_get h (Fin.last 3) rfl)⟩

/-! ## The Lean term -/

/-- `fun (α : Sort u) (r : α → α → Prop) (_ : α) => ∀ P : α → Prop, (∀ x, (∀ y, r y x → P y) → P x) → ∀ x, P x`. -/
def wfW (u : Lean.Level) : Lean.Expr :=
  .lam `α (.sort u) (.lam `r (.forallE `a (.bvar 0) (.forallE `a (.bvar 1) (.sort .zero) .default) .default) (.lam `a (.bvar 1)
    (.forallE `P (.forallE `a (.bvar 2) (.sort .zero) .default)
      (.forallE `h (.forallE `x (.bvar 3) (.forallE `h (.forallE `y (.bvar 4)
          (.forallE `h (.app (.app (.bvar 4) (.bvar 0)) (.bvar 1)) (.app (.bvar 3) (.bvar 1)) .default) .default)
          (.app (.bvar 2) (.bvar 1)) .default) .default)
        (.forallE `x (.bvar 4) (.app (.bvar 2) (.bvar 0)) .default) .default) .default) .default) .default) .default

theorem nsb {B : Binds ζ} {f : Lean.Expr} (h : ∀ c us, f.getAppFn ≠ .const c us) : ¬ SpecialHead B f :=
  fun ⟨c, us, _, hc, _, _⟩ => h c us hc

theorem wfW_tr {B : Binds ζ} {lps : List Lean.Name} {u : Lean.Level} {l : Metalean.Level lps.length} (hl : TrLevel lps u = some l) :
    TrM E B lps .nil .nil (wfW u) ((ΓW l).lam indB) := by
  have z : TrLevel lps .zero = some .zero := rfl
  refine .lam (.sort hl) (.lam (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort z))) (.lam (.bvar rfl)
    (.forallE (.forallE (.bvar rfl) (.sort z)) (.forallE (.forallE (.bvar rfl) (.forallE (.forallE (.bvar rfl)
      (.forallE (.app (nsb nofun) (.app (nsb nofun) (.bvar rfl) (.bvar rfl)) (.bvar rfl)) (.app (nsb nofun) (.bvar rfl) (.bvar rfl))))
      (.app (nsb nofun) (.bvar rfl) (.bvar rfl)))) (.forallE (.bvar rfl) (.app (nsb nofun) (.bvar rfl) (.bvar rfl)))))))

/-- The principle at `α, r, a` is the principle at `α, C, r`. -/
theorem indB_subst {n : Nat} (a C r x : Metalean.Expr ζ 0 n) :
    indB.subst (Fin.snoc (α := fun _ => Metalean.Expr ζ 0 n) (Fin.snoc (α := fun _ => Metalean.Expr ζ 0 n)
      (Fin.snoc (α := fun _ => Metalean.Expr ζ 0 n) Fin.elim0 a) r) x) =
    indW.subst (Fin.snoc (α := fun _ => Metalean.Expr ζ 0 n) (Fin.snoc (α := fun _ => Metalean.Expr ζ 0 n)
      (Fin.snoc (α := fun _ => Metalean.Expr ζ 0 n) Fin.elim0 a) C) r) := rfl

end NaturalModel.E4.Gen
