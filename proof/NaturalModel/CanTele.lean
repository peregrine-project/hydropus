import NaturalModel.CanFund

open Metalean.OldSet

/-!
# Realizers through a `∀` over a telescope

`cr_teleApps`: a realizer of the code of `Δ.pi B` (at values `γ`, the realizer's type `≡` the
substitution of `Δ.pi B` by `σ`), applied to realizers of the entries of `Δ` (`GArgs`), realises
the code of `B` at the appended values, at a type `≡ B[σ, xs]`. The proof iterates application,
by `TypeEq.forallE_inj` and saturation of the argument codes. Only the argument codes are required to be saturated; the result type is returned up to
`≡`, so that the intermediate codes need no saturation.
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{u})

theorem append_snoc_val {a k : Nat} {X : Type*} (γ : Fin a → X) (vs : Fin k → X) (x : X) :
    Fin.append γ (Fin.snoc vs x : Fin (k + 1) → X) = Fin.snoc (Fin.append γ vs) x := by
  funext v
  refine Fin.lastCases ?_ (fun v => ?_) v
  · rw [Fin.snoc_last]
    show Fin.append γ (Fin.snoc vs x) (Fin.natAdd a (Fin.last k)) = x
    rw [Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) v
    · have : (Fin.castAdd k i).castSucc = (Fin.castAdd (k + 1) i : Fin (a + (k + 1))) :=
        Fin.ext rfl
      rw [this, Fin.append_left, Fin.append_left]
    · have : (Fin.natAdd a i).castSucc = (Fin.natAdd a i.castSucc : Fin (a + (k + 1))) :=
        Fin.ext rfl
      rw [this, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

variable {a : Nat} (γ : Fin a → ZFSet.{u}) (σ : Subst ζ 0 a 0)

/-- **Realizers of the arguments of a telescope** at base values `γ` and base substitution `σ`:
each argument value realises the (saturated) code of its entry at the previous values, at the
entry substituted by the previous arguments. -/
inductive GArgs : {k : Nat} → Ctx ζ 0 a (a + k) → (Fin k → ZFSet.{u}) → (Fin k → Expr ζ 0 0) → Prop
  | nil (vs : Fin 0 → ZFSet.{u}) (xs : Fin 0 → Expr ζ 0 0) : GArgs .nil vs xs
  | snoc {k : Nat} {Δ : Ctx ζ 0 a (a + k)} {A : Expr ζ 0 (a + k)} {vs : Fin k → ZFSet.{u}}
      {xs : Fin k → Expr ζ 0 0} {x : ZFSet.{u}} {w : Expr ζ 0 0} :
      GArgs Δ vs xs → (∃ l, cden E ε (Fin.append γ vs) A ∈ VC E l) →
      RelC (cden E ε (Fin.append γ vs) A) x (A.subst (Fin.append σ xs), w) →
      GArgs (Δ.snoc A) (Fin.snoc vs x) (Fin.snoc xs w)

variable {E ε γ σ}

/-- **Realizers through a `∀` over a telescope.** -/
theorem cr_teleApps (hE : EnvWF E) {k : Nat} {Δ : Ctx ζ 0 a (a + k)} {vs : Fin k → ZFSet.{u}}
    {xs : Fin k → Expr ζ 0 0} (hargs : GArgs E ε γ σ Δ vs xs) :
    ∀ (B : Expr ζ 0 (a + k)) (f : ZFSet.{u}) (T t : Expr ζ 0 0),
      E[.nil] ⊢ T ≡ (Ctx.pi B Δ).subst σ typ →
      RelC (cden E ε γ (Ctx.pi B Δ)) f (T, t) →
      ∃ T', E[.nil] ⊢ T' ≡ B.subst (Fin.append σ xs) typ ∧
        RelC (cden E ε (Fin.append γ vs) B) (Aczel.apps f vs) (T', t.apps xs) := by
  induction hargs with
  | nil vs xs =>
    intro B f T t hT hr
    have e1 : (Fin.append γ vs : Fin (a + 0) → ZFSet.{u}) = γ := by
      funext v; exact Fin.append_left γ vs v
    have e2 : (Fin.append σ xs : Fin (a + 0) → Expr ζ 0 0) = σ := by
      funext v; exact Fin.append_left σ xs v
    refine ⟨T, ?_, ?_⟩
    · rw [e2]; exact hT
    · rw [e1, Aczel.apps_of_zero rfl, Expr.apps_zero]; exact hr
  | @snoc k Δ A vs xs x w _ hV hx ih =>
    intro B f T t hT hr
    obtain ⟨T', hT', hr'⟩ := ih (.forallE A B) f T t hT hr
    change RelC (cpi E _ _) _ _ at hr'
    rw [cpi, relC_mkCodeC] at hr'
    obtain ⟨-, -, A₀, B₀, k₁, k₂, hA₀, hB₀, hTf, hrel⟩ := hr'
    have hT'' : E[.nil] ⊢ .forallE (A.subst (Fin.append σ xs)) (B.subst (Subst.lift (Fin.append σ xs))) ≡
        .forallE A₀ B₀ typ := by
      have := hT'.symm.trans hTf
      simpa only [Expr.subst] using this
    obtain ⟨hAA, hBB, -⟩ := TypeEq.forallE_inj hE ctxWF_nil hT''
    obtain ⟨l, hVA⟩ := hV
    obtain ⟨hty, hcl⟩ := (sat_of_mem_VC E hVA) _ _ _ hx
    have hx' := hcl _ _ hAA hty
    have hmem := mem_of_relC E hVA hx
    have r := hrel _ hmem _ hx'
    have hinst := TypeEq.substitution (SubstWF.inst ctxWF_nil hty) hBB
    refine ⟨B₀.inst w, ?_, ?_⟩
    · have e : Subst.extend (Fin.append σ xs) w = Fin.append σ (Fin.snoc xs w) := by
        rw [Subst.extend, append_snoc_val]
      have e2 : (B.subst (Subst.lift (Fin.append σ xs))).inst w =
          B.subst (Fin.append σ (Fin.snoc xs w)) := by rw [Expr.inst_subst_lift, e]
      rw [← e2]
      exact hinst.symm
    · rw [append_snoc_val, Aczel.apps_snoc, Expr.apps_last]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact r

end NaturalModel.Can
