import NaturalModel.Struct3.PropTele

open Metalean.OldSet

/-!
# Realizers of a `Π` over a non-dependent telescope, applied to realizers

`ndTele A`: the telescope `x₀ : A 0, x₁ : A 1, …` whose entries are weakenings of types of `Γ`.
`comp_appWsND`: if `W` computes a realizer of `(ndTele A).pi e` (`e` of nonzero level) and `ws i`
realises `fv i` at `⟦A i⟧`, then `W ws₀ ⋯ ws_{k-1}` (`appWs`) computes a realizer of `e` at the
extended valuation, of the value applied to `fv`. `comp_appBoxes` is the analogue for boxes at
propositions.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Ev)

universe u

/-- `W w₀ ⋯ w_{k-1}`. -/
def appWs : (k : Nat) → (Fin k → LBTerm) → LBTerm → LBTerm
  | 0, _, w => w
  | k + 1, ws, w => .app (appWs k (Fin.init ws) w) (ws (Fin.last k))

variable {ζ : Sigs}

/-- The non-dependent telescope `x₀ : A 0, …, x_{k-1} : A (k-1)` over a context of length `n`. -/
def ndTele {n : Nat} : (k : Nat) → (Fin k → Expr ζ 0 n) → Ctx ζ 0 n (n + k)
  | 0, _ => .nil
  | k + 1, A => (ndTele k (Fin.init A)).snoc ((A (Fin.last k)).wkN k)

variable {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)}

/-- **A realizer of a `Π` over a non-dependent telescope, applied to realizers of a valuation.** -/
theorem comp_appWsND (hE : EnvWF E) (HS : HeadSound E M H ν0) {n : Nat} {Γ : Ctx ζ 0 0 n} :
    ∀ {k : Nat} (A : Fin k → Expr ζ 0 n) {lA : Fin k → Level 0},
      (∀ i, E[Γ] ⊢ A i : .sort (lA i)) →
      ∀ {e : Expr ζ 0 (n + k)} {l : Level 0},
      E[Γ ++ ndTele k A] ⊢ ok → E[Γ ++ ndTele k A] ⊢ e : .sort l → l.eval ν0 ≠ 0 →
      ∀ {γ : Fin n → M.Obj} {fv : Fin k → M.Obj} {F : M.Obj} {W : LBTerm} {ws : Fin k → LBTerm},
      CtxVal E M H ν0 (Γ ++ ndTele k A) (Fin.append γ fv) →
      (∀ i, Val ρ (ws i)) →
      (∀ i, S.RelO (M.decode (den E M H ν0 Γ (A i) γ)) (fv i) (ws i)) →
      CompR ρ (S.RelO (M.decode (den E M H ν0 Γ ((ndTele k A).pi e) γ)) F) W →
      CompR ρ (S.RelO (M.decode (den E M H ν0 (Γ ++ ndTele k A) e (Fin.append γ fv)))
        (appChain F fv)) (appWs k ws W) := by
  intro k
  induction k with
  | zero =>
    intro A lA hA e l _ _ _ γ fv F W ws _ _ _ hW
    have h : Fin.append γ fv = γ := funext fun i => Fin.append_left γ fv i
    rw [h]
    exact hW
  | succ k ih =>
    intro A lA hA e l hΓΔ he hl γ fv F W ws hγ hws hr hW
    have hΓΔ' : E[Γ ++ ndTele k (Fin.init A)] ⊢ ok := by cases hΓΔ; assumption
    have hfv : fv = Fin.snoc (Fin.init fv) (fv (Fin.last k)) := (Fin.snoc_init_self fv).symm
    have hsplit : Fin.append γ fv =
        Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init fv)) (fv (Fin.last k)) := by
      conv_lhs => rw [hfv]
      exact Fin.append_snoc γ (Fin.init fv) (fv (Fin.last k))
    rw [hsplit] at hγ ⊢
    have hγ' : CtxVal E M H ν0 (Γ ++ ndTele k (Fin.init A)) (Fin.append γ (Fin.init fv)) := by
      have h := hγ.1; simp only [Fin.init_snoc] at h; exact h
    have ht : E[Γ ++ ndTele k (Fin.init A)] ⊢ (A (Fin.last k)).wkN k : .sort (lA (Fin.last k)) := by
      simpa using Defeq.wkN (Δ := ndTele k (Fin.init A)) (hA (Fin.last k))
    have hP' : E[Γ ++ ndTele k (Fin.init A)] ⊢ .forallE ((A (Fin.last k)).wkN k) e :
        .sort (.imax (lA (Fin.last k)) l) := .forallEDF ht he he
    have hl' : (Level.imax (lA (Fin.last k)) l).eval ν0 ≠ 0 := by
      simp only [Level.eval_imax, Nat.imax, hl, ↓reduceIte]
      show max _ _ ≠ 0
      omega
    have C := ih (Fin.init A) (lA := Fin.init lA) (fun i => hA i.castSucc) hΓΔ' hP' hl' hγ'
      (ws := Fin.init ws) (fun i => hws i.castSucc) (fun i => hr i.castSucc) hW
    have hrx : S.RelO (M.decode (den E M H ν0 (Γ ++ ndTele k (Fin.init A)) ((A (Fin.last k)).wkN k)
        (Fin.append γ (Fin.init fv)))) (fv (Fin.last k)) (ws (Fin.last k)) := by
      rw [den_wkN hE (hA (Fin.last k)) γ _ hΓΔ']
      exact hr (Fin.last k)
    exact compR_app ρ C.1 ⟨_, (hws (Fin.last k)).1.1⟩ fun wf wa hwf hwa => by
      obtain rfl : wa = ws (Fin.last k) := NaturalModel.SetModel.Real.Ev.det hwa (hws (Fin.last k)).1.1
      exact comp_app_val hE HS hΓΔ' ht he hl hγ' (C.2 wf hwf).2 (hws (Fin.last k)) hrx

end NaturalModel.Struct3
