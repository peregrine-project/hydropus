import NaturalModel.HRelStruct.Sound
import NaturalModel.RelSound

/-!
# The parametric pair of `StructModel`s and its laws

A witness tower `T : WTower` is a sequence of sets `T.W l` with `T.W 0 = {∅, {∅}}`,
`T.W l ∈ T.W (l + 1)` and closure under Aczel's `Π` into `Nat.imax`; Metalean's `S_` is one
(`sTower`). `parS T M₁ M₂ code₁ code₂`: the pair whose admissible relations at level `l` between
codes `c₁`, `c₂` are all relations between the codes of their members with witness sets in
`T.W l` (`relSet`, `parH`). Its laws `HLawsS` hold when the codes of the
members of every code of level `l` form an element of `T.W l` (`SmallS`, `Small`):
`parS_laws`. At level `0` the witness sets are `∅` or `{∅}`, so the admissible relations at
propositions are proof-irrelevant with the canonical witness
`∅`.
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics ZFSet NaturalModel.SetModel

attribute [local instance 2000] Classical.allZFSetDefinable

universe w

/-- A tower of witness sets: truth values at level `0`, each level a member of the next, closed
under Aczel's `Π` into `Nat.imax`. -/
structure WTower where
  W : Nat → ZFSet.{w}
  zero : W 0 = truth
  mem_succ : ∀ l, W l ∈ W (l + 1)
  pi : ∀ {lA lB : Nat} {a : ZFSet.{w}} {fn : ZFSet.{w} → ZFSet.{w}}, a ∈ W lA →
    (∀ x ∈ a, fn x ∈ W lB) → Aczel.pi a fn ∈ W (Nat.imax lA lB)

theorem sort_zero_eq : (S_ 0 : ZFSet.{w}) = truth := by
  rw [ZFSet.sort]

/-- Metalean's tower `S_` (the stages of its inaccessibles). -/
noncomputable def sTower : WTower.{w} where
  W := ZFSet.sort
  zero := sort_zero_eq
  mem_succ := sort_mem_succ
  pi := aczel_pi_mem_sort

/-- All relations between `a₁` and `a₂` with witness sets in `T.W l`. -/
noncomputable def relSetW (T : WTower.{w}) (l : Nat) (a₁ a₂ : ZFSet.{w}) : ZFSet.{w} :=
  Aczel.pi a₁ fun _ => Aczel.pi a₂ fun _ => T.W l

theorem relSetW_mem (T : WTower.{w}) (l : Nat) {a₁ a₂ : ZFSet.{w}} (h₁ : a₁ ∈ T.W l)
    (h₂ : a₂ ∈ T.W l) : relSetW T l a₁ a₂ ∈ T.W (l + 1) := by
  have h := T.pi h₁ fun _ _ => T.pi h₂ fun _ _ => T.mem_succ l
  have e : Nat.imax l (Nat.imax l (l + 1)) = l + 1 := by
    simp only [Nat.imax, Nat.max_def]; split_ifs <;> omega
  rwa [e] at h

theorem app_app_mem_relSetW {T : WTower.{w}} {l : Nat} {a₁ a₂ R x₁ x₂ : ZFSet.{w}}
    (hR : R ∈ relSetW T l a₁ a₂) (hx₁ : x₁ ∈ a₁) (hx₂ : x₂ ∈ a₂) :
    Aczel.app (Aczel.app R x₁) x₂ ∈ T.W l := by
  unfold relSetW at hR
  have h1 : Aczel.app R x₁ ∈ Aczel.pi a₂ (fun _ => T.W l) := aczel_app_mem_pi hR hx₁
  exact aczel_app_mem_pi h1 hx₂

/-- The codes of the members of each code of level `l` form an element of `T.W l`. -/
def SmallS (T : WTower.{w}) (M : StructModel.{w}) (code : M.Obj → ZFSet.{w}) : Prop :=
  ∀ (l : Nat) (c : M.U l), codesOf M code ⟨l, c⟩ ∈ T.W l

/-- **The parametric pair**: all relations between the codes of the members, with witness sets
in `T.W l`. -/
noncomputable def parS (T : WTower.{w}) (M₁ M₂ : StructModel.{w}) (code₁ : M₁.Obj → ZFSet.{w})
    (code₂ : M₂.Obj → ZFSet.{w})
    (inj₁ : ∀ (A : M₁.Ty) (x y : M₁.Elt A), code₁ (M₁.enc A x) = code₁ (M₁.enc A y) → x = y)
    (inj₂ : ∀ (A : M₂.Ty) (x y : M₂.Elt A), code₂ (M₂.enc A x) = code₂ (M₂.enc A y) → x = y) :
    HModelS.{w} where
  M₁ := M₁
  M₂ := M₂
  code₁ := code₁
  code₂ := code₂
  code₁_inj := inj₁
  code₂_inj := inj₂
  U l c₁ c₂ := relSetW T l (codesOf M₁ code₁ ⟨l, c₁⟩) (codesOf M₂ code₂ ⟨l, c₂⟩)

theorem aczel_app_not_mem {a R x : ZFSet.{w}} {F : ZFSet.{w} → ZFSet.{w}}
    (hR : R ∈ Aczel.pi a F) (hx : x ∉ a) : Aczel.app R x = ∅ := by
  rw [← aczel_lam_app_pi hR]
  refine (ZFSet.eq_empty _).2 fun z hz => ?_
  obtain ⟨p, hp, hfst, -⟩ := Aczel.mem_app.1 hz
  obtain ⟨x', hx', y, -, rfl⟩ := Aczel.mem_lam.1 hp
  rw [ZFSet.fst_pair] at hfst
  exact hx (hfst ▸ hx')

theorem eq_empty_of_mem_truth {p z : ZFSet.{w}} (hp : p ∈ truth) (hz : z ∈ p) : z = ∅ := by
  rcases mem_truth.1 hp with rfl | rfl
  · exact absurd hz (ZFSet.notMem_empty z)
  · exact mem_verum.1 hz

theorem trunc_mem_truth (S : ZFSet.{w}) : trunc S ∈ truth := by
  classical
  unfold trunc
  split
  · exact falsum_mem_truth
  · exact mem_truth.2 (Or.inr rfl)

variable {T : WTower.{w}} {M₁ M₂ : StructModel.{w}} {code₁ : M₁.Obj → ZFSet.{w}} {code₂ : M₂.Obj → ZFSet.{w}}
  {inj₁ : ∀ (A : M₁.Ty) (x y : M₁.Elt A), code₁ (M₁.enc A x) = code₁ (M₁.enc A y) → x = y}
  {inj₂ : ∀ (A : M₂.Ty) (x y : M₂.Elt A), code₂ (M₂.enc A x) = code₂ (M₂.enc A y) → x = y}

theorem parS_inner {l₁ l₂ : Nat} {A₁ : M₁.U l₁} {A₂ : M₂.U l₁} {B₁ : M₁.El A₁ → M₁.U l₂}
    {B₂ : M₂.El A₂ → M₂.U l₂} {RA : ZFSet.{w}} {RF : M₁.Obj → M₂.Obj → ZFSet.{w} → ZFSet.{w}}
    (hRF : ∀ (y₁ : M₁.El A₁) (y₂ : M₂.El A₂),
      ∀ r ∈ Aczel.app (Aczel.app RA (code₁ (M₁.enc ⟨l₁, A₁⟩ y₁))) (code₂ (M₂.enc ⟨l₁, A₂⟩ y₂)),
        RF (M₁.enc ⟨l₁, A₁⟩ y₁) (M₂.enc ⟨l₁, A₂⟩ y₂) r ∈
          relSetW T l₂ (codesOf M₁ code₁ ⟨l₂, B₁ y₁⟩) (codesOf M₂ code₂ ⟨l₂, B₂ y₂⟩))
    {x₁ : M₁.Obj} {x₂ : M₂.Obj} {f₁ : M₁.Obj} {f₂ : M₂.Obj} {r : ZFSet.{w}}
    (hx₁ : M₁.Mem x₁ ⟨l₁, A₁⟩) (hx₂ : M₂.Mem x₂ ⟨l₁, A₂⟩)
    (hf₁ : M₁.Mem f₁ (M₁.piTy ⟨l₁, A₁⟩ l₂ B₁)) (hf₂ : M₂.Mem f₂ (M₂.piTy ⟨l₁, A₂⟩ l₂ B₂))
    (hr : r ∈ Aczel.app (Aczel.app RA (code₁ x₁)) (code₂ x₂)) :
    Aczel.app (Aczel.app (RF x₁ x₂ r) (code₁ (M₁.app f₁ x₁))) (code₂ (M₂.app f₂ x₂)) ∈ T.W l₂ := by
  obtain ⟨y₁, rfl⟩ := hx₁
  obtain ⟨y₂, rfl⟩ := hx₂
  exact app_app_mem_relSetW (hRF y₁ y₂ r hr) (code_mem_codesOf (M₁.app_mem y₁ hf₁))
    (code_mem_codesOf (M₂.app_mem y₂ hf₂))

/-- **The laws of the parametric pair**, from `SmallS` in both models. -/
theorem parS_laws (h₁ : SmallS T M₁ code₁) (h₂ : SmallS T M₂ code₂) :
    HLawsS (parS T M₁ M₂ code₁ code₂ inj₁ inj₂) where
  sort l := by
    dsimp only [parS, HModelS.uR]
    exact aczel_lam_mem_pi fun a₁ _ => aczel_lam_mem_pi fun a₂ _ =>
      relSetW_mem T l (h₁ l _) (h₂ l _)
  prop p₁ p₂ R hR x₁ x₂ z hz := by
    dsimp only [parS] at hR
    unfold relSetW at hR
    change z ∈ Aczel.app (Aczel.app R (code₁ x₁)) (code₂ x₂) at hz
    by_cases hx₁ : code₁ x₁ ∈ codesOf M₁ code₁ ⟨0, p₁⟩
    · have k := aczel_app_mem_pi hR hx₁
      by_cases hx₂ : code₂ x₂ ∈ codesOf M₂ code₂ ⟨0, p₂⟩
      · have k2 := aczel_app_mem_pi k hx₂
        rw [T.zero] at k2
        exact eq_empty_of_mem_truth k2 hz
      · rw [aczel_app_not_mem k hx₂] at hz
        exact absurd hz (ZFSet.notMem_empty z)
    · rw [aczel_app_not_mem hR hx₁, Aczel.app_empty] at hz
      exact absurd hz (ZFSet.notMem_empty z)
  pi l₁ l₂ A₁ A₂ B₁ B₂ RA RF hRA hRF := by
    classical
    dsimp only [parS] at hRA hRF ⊢
    unfold HModelS.piWS relSetW
    refine aczel_lam_mem_pi fun f₁ hf₁ => aczel_lam_mem_pi fun f₂ hf₂ => ?_
    by_cases hl : l₂ = 0
    · subst hl
      simp only [ite_true]
      rw [Nat.imax_zero_right, T.zero]
      exact trunc_mem_truth _
    · simp only [hl, ite_false, id]
      rw [← imax_three l₁ l₂]
      refine T.pi (h₁ l₁ A₁) fun a₁ ha₁ => T.pi (h₂ l₁ A₂) fun a₂ ha₂ =>
        T.pi (app_app_mem_relSetW hRA ?_ ?_) fun r hr => ?_
      · exact code_mem_codesOf (decIn_mem ha₁).1
      · exact code_mem_codesOf (decIn_mem ha₂).1
      exact parS_inner hRF (decIn_mem ha₁).1 (decIn_mem ha₂).1 (decIn_mem hf₁).1
        (decIn_mem hf₂).1 hr

end NaturalModel.HRelStruct
