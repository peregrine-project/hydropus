import NaturalModel.Struct3.NatRec

/-!
# Realizers of `Π` over propositions

`comp_appBoxes`: if `W` computes a realizer of `Δ.pi e`, where every entry of the telescope `Δ`
is a proposition (`PropTele`) and `e` has nonzero level, then `W □ ⋯ □` (`appBoxes`) computes a
realizer of `e` at every valuation of `Γ ++ Δ`, of the value applied to the valuation of `Δ`
(`appChain`). By induction on `Δ`, one `comp_app_val` per entry. This is the step that the
large eliminations from `Iff` and `And` make twice.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Ev final_box)

universe u

/-- `w □ ⋯ □` with `k` boxes. -/
def appBoxes : Nat → LBTerm → LBTerm
  | 0, w => w
  | k + 1, w => .app (appBoxes k w) .box

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)}

variable (E) in
/-- Every entry of `Δ` is a proposition, read after `Γ`. -/
def PropTele {n : Nat} (Γ : Ctx ζ 0 0 n) : {m : Nat} → Ctx ζ 0 n m → Prop
  | _, .nil => True
  | _, .snoc Δ t => PropTele Γ Δ ∧ E[Γ ++ Δ] ⊢ t : .sort .zero

/-- **A realizer of a `Π` over propositions, applied to boxes**: if `W` computes a realizer of
`Δ.pi e` (all entries of `Δ` propositions, `e` of nonzero level), then `W □ ⋯ □` computes a
realizer of `e` at every valuation of `Γ ++ Δ`, of the value applied to the valuation of `Δ`. -/
theorem comp_appBoxes (hE : EnvWF E) (HS : HeadSound E M H ν0) {n : Nat} {Γ : Ctx ζ 0 0 n} :
    ∀ {k : Nat} (Δ : Ctx ζ 0 n (n + k)) {e : Expr ζ 0 (n + k)} {l : Level 0},
      E[Γ ++ Δ] ⊢ ok → E[Γ ++ Δ] ⊢ e : .sort l → l.eval ν0 ≠ 0 → PropTele E Γ Δ →
      ∀ {γ : Fin n → M.Obj} {fv : Fin k → M.Obj} {F : M.Obj} {W : LBTerm},
      CtxVal E M H ν0 (Γ ++ Δ) (Fin.append γ fv) →
      CompR ρ (S.RelO (M.decode (den E M H ν0 Γ (Δ.pi e) γ)) F) W →
      CompR ρ (S.RelO (M.decode (den E M H ν0 (Γ ++ Δ) e (Fin.append γ fv))) (appChain F fv))
        (appBoxes k W) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil =>
    intro e l _ _ _ _ γ fv F W _ hW
    have h : Fin.append γ fv = γ := funext fun i => Fin.append_left γ fv i
    rw [h]
    exact hW
  | snoc k Δ t ih =>
    intro e l hΓΔ he hl hP γ fv F W hγ hW
    obtain ⟨hP, ht⟩ := hP
    have hΓΔ' : E[Γ ++ Δ] ⊢ ok := by cases hΓΔ; assumption
    have hfv : fv = Fin.snoc (Fin.init fv) (fv (Fin.last k)) := (Fin.snoc_init_self fv).symm
    have hsplit : Fin.append γ fv =
        Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init fv)) (fv (Fin.last k)) := by
      conv_lhs => rw [hfv]
      exact Fin.append_snoc γ (Fin.init fv) (fv (Fin.last k))
    rw [hsplit] at hγ ⊢
    have hγ' : CtxVal E M H ν0 (Γ ++ Δ) (Fin.append γ (Fin.init fv)) := by
      have h := hγ.1; simp only [Fin.init_snoc] at h; exact h
    have hx : M.Mem (fv (Fin.last k))
        (M.decode (den E M H ν0 (Γ ++ Δ) t (Fin.append γ (Fin.init fv)))) := by
      have h := hγ.2; simp only [Fin.init_snoc, Fin.snoc_last] at h; exact h
    have hP' : E[Γ ++ Δ] ⊢ .forallE t e : .sort (.imax .zero l) := .forallEDF ht he he
    have hl' : (Level.imax .zero l).eval ν0 ≠ 0 := by
      simp only [Level.eval_imax, Nat.imax, hl, ↓reduceIte]; exact hl
    have C := ih hΓΔ' hP' hl' hP hγ' hW
    have hrx : S.RelO (M.decode (den E M H ν0 (Γ ++ Δ) t (Fin.append γ (Fin.init fv))))
        (fv (Fin.last k)) .box :=
      (S.relO_zero (by rw [decode_of_typ hE HS hΓΔ' ht hγ']; rfl) _).2 hx
    have hbox : ∀ w, Ev ρ .box w → w = .box := (final_box ρ).2
    exact compR_app ρ C.1 ⟨_, (final_box ρ).1⟩ fun wf wa hwf hwa => by
      rw [hbox wa hwa]
      exact comp_app_val hE HS hΓΔ' ht he hl hγ' (C.2 wf hwf).2 (val_box ρ) hrx

/-- A type with the member `none` is a proposition. -/
theorem level_of_mem_none {A : M.Ty} (h : M.Mem none A) : A.1 = 0 := by
  by_contra hA
  obtain ⟨x, hx⟩ := h
  rw [M.enc_ne_zero hA] at hx
  cases hx

/-- **`comp_appBoxes` at proofs**: the same conclusion when the values of `Δ` are proofs
(`none`), with no typing of the entries of `Δ`. -/
theorem comp_appBoxes_none (hE : EnvWF E) (HS : HeadSound E M H ν0) {n : Nat} {Γ : Ctx ζ 0 0 n} :
    ∀ {k : Nat} (Δ : Ctx ζ 0 n (n + k)) {e : Expr ζ 0 (n + k)} {l : Level 0},
      E[Γ ++ Δ] ⊢ ok → E[Γ ++ Δ] ⊢ e : .sort l → l.eval ν0 ≠ 0 →
      ∀ {γ : Fin n → M.Obj} {fv : Fin k → M.Obj} {F : M.Obj} {W : LBTerm}, (∀ i, fv i = none) →
      CtxVal E M H ν0 (Γ ++ Δ) (Fin.append γ fv) →
      CompR ρ (S.RelO (M.decode (den E M H ν0 Γ (Δ.pi e) γ)) F) W →
      CompR ρ (S.RelO (M.decode (den E M H ν0 (Γ ++ Δ) e (Fin.append γ fv))) (appChain F fv))
        (appBoxes k W) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil =>
    intro e l _ _ _ γ fv F W _ _ hW
    have h : Fin.append γ fv = γ := funext fun i => Fin.append_left γ fv i
    rw [h]
    exact hW
  | snoc k Δ t ih =>
    intro e l hΓΔ he hl γ fv F W hnone hγ hW
    have hΓΔ' : E[Γ ++ Δ] ⊢ ok := by cases hΓΔ; assumption
    obtain ⟨u0, ht⟩ : E[Γ ++ Δ] ⊢ t typ := by cases hΓΔ; assumption
    have hfv : fv = Fin.snoc (Fin.init fv) (fv (Fin.last k)) := (Fin.snoc_init_self fv).symm
    have hsplit : Fin.append γ fv =
        Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init fv)) (fv (Fin.last k)) := by
      conv_lhs => rw [hfv]
      exact Fin.append_snoc γ (Fin.init fv) (fv (Fin.last k))
    rw [hsplit] at hγ ⊢
    have hγ' : CtxVal E M H ν0 (Γ ++ Δ) (Fin.append γ (Fin.init fv)) := by
      have h := hγ.1; simp only [Fin.init_snoc] at h; exact h
    have hx : M.Mem (fv (Fin.last k))
        (M.decode (den E M H ν0 (Γ ++ Δ) t (Fin.append γ (Fin.init fv)))) := by
      have h := hγ.2; simp only [Fin.init_snoc, Fin.snoc_last] at h; exact h
    have hP' : E[Γ ++ Δ] ⊢ .forallE t e : .sort (.imax u0 l) := .forallEDF ht he he
    have hl' : (Level.imax u0 l).eval ν0 ≠ 0 := by
      simp only [Level.eval_imax, Nat.imax, hl, ↓reduceIte]
      exact Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero hl) (le_max_right _ _))
    have C := ih hΓΔ' hP' hl' (fun i => hnone _) hγ' hW
    have hz : (M.decode (den E M H ν0 (Γ ++ Δ) t (Fin.append γ (Fin.init fv)))).1 = 0 :=
      level_of_mem_none (hnone (Fin.last k) ▸ hx)
    have hrx : S.RelO (M.decode (den E M H ν0 (Γ ++ Δ) t (Fin.append γ (Fin.init fv))))
        (fv (Fin.last k)) .box := (S.relO_zero hz _).2 hx
    have hbox : ∀ w, Ev ρ .box w → w = .box := (final_box ρ).2
    exact compR_app ρ C.1 ⟨_, (final_box ρ).1⟩ fun wf wa hwf hwa => by
      rw [hbox wa hwa]
      exact comp_app_val hE HS hΓΔ' ht he hl hγ' (C.2 wf hwf).2 (val_box ρ) hrx

end NaturalModel.Struct3
