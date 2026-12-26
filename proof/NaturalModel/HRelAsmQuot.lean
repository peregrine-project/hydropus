import NaturalModel.HRelAsmEq
import NaturalModel.HRelQuot

open Metalean.OldSet

/-!
# The quotient in the model of relational assemblies

`HRelQuot.lean` with the assembly quotient (`AsmQuotAtoms`) on both sides. The
relation of `Quot α r` (`rqR`) is `qR` with the carriers and the set-level relations of
both sides read through `fst` and `qrel`; the relational atoms of `Quot.mk`, `Quot.lift`,
`Quot.ind` are the assembly model with inductive types's (`qmkR`, `qliftR`). The rules hold (`relAsmQuotRulesS_of`), given that
the equality atoms of both sides separate (part of `AsmQuotAtoms`).
-/

namespace NaturalModel.SetModel

open Metalean ZFSet NaturalModel.ZSem NaturalModel.Asm NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} {rp₁ rp₂ : RParams}

/-- The relation of `Quot α r` from the triples of `α` and `r` (two assembly codes and a
witness). -/
noncomputable def rqR (n : Nat) (Ta Tr : ZFSet.{u}) : ZFSet.{u} :=
  if n = 0 then snd Ta else
    Aczel.lam (quotientCarrier n (fst (fst (fst Ta))) (qrel (fst (fst Ta)) (fst (fst Tr))))
      fun c₁ => Aczel.lam (quotientCarrier n (fst (snd (fst Ta))) (qrel (snd (fst Ta)) (snd (fst Tr))))
        fun c₂ => qWit n (fst (fst (fst Ta))) (fst (snd (fst Ta))) (snd Ta)
          (qrel (fst (fst Ta)) (fst (fst Tr))) (qrel (snd (fst Ta)) (snd (fst Tr))) c₁ c₂

/-- The relational atoms of a quotient head for the model of relational assemblies. -/
structure RAQuotAtoms (εR : Atom ζ 0 → ZFSet.{u}) (η : Head ζ .quot) : Prop where
  quot : ∀ (l : Level 0) (Ta Tr : ZFSet.{u}), εR (.quot η l Ta Tr) = rqR (l.eval ![]) Ta Tr
  quotMk : ∀ (l : Level 0) (Ta Tr Tx : ZFSet.{u}), εR (.quotMk η l Ta Tr Tx) = qmkR (l.eval ![]) Tx
  quotLift : ∀ (l₁ l₂ : Level 0) (Ta Tr Tb Tf Th Tc : ZFSet.{u}),
    εR (.quotLift η l₁ l₂ Ta Tr Tb Tf Th Tc) = qliftR (l₁.eval ![]) Tf Tc
  quotInd : ∀ (l : Level 0) (Ta Tr Tm Tf Tc : ZFSet.{u}),
    εR (.quotInd η l Ta Tr Tm Tf Tc) = qliftR (l.eval ![]) Tf Tc

variable {ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}} {η : Head ζ .quot} {eqHead : Head ζ (.inductive Eq.sig)}

theorem rwitH_forallE_app {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {α : Expr ζ 0 n}
    {b : Expr ζ 0 (n + 1)} {f₁ f₂ x : ZFSet.{u}}
    (h₁ : f₁ ∈ (relAsmH rp₁ rp₂).Z₁.car (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (.forallE α b)))
    (h₂ : f₂ ∈ (relAsmH rp₁ rp₂).Z₂.car (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (.forallE α b)))
    (hx : x ∈ witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.forallE α b) f₁ f₂)
    {a₁ a₂ w : ZFSet.{u}} (ha₁ : a₁ ∈ (relAsmH rp₁ rp₂).Z₁.car (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ α))
    (ha₂ : a₂ ∈ (relAsmH rp₁ rp₂).Z₂.car (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ α))
    (hw : w ∈ witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ α a₁ a₂) :
    Aczel.app (Aczel.app (Aczel.app x a₁) a₂) w ∈
      witH (relAsmH rp₁ rp₂) ε₁ ε₂ εR (Fin.snoc γ₁ a₁) (Fin.snoc γ₂ a₂) (Fin.snoc ρ w) b
        (Aczel.app f₁ a₁) (Aczel.app f₂ a₂) := by
  rw [witH_forallE (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ α b h₁ h₂] at hx
  have k1 := aczel_app_mem_pi hx ha₁
  beta_reduce at k1
  have k2 := aczel_app_mem_pi k1 ha₂
  beta_reduce at k2
  exact aczel_app_mem_pi k2 hw

theorem rcar₁_sort {n : Nat} {γ : Fin n → ZFSet.{u}} {l : Level 0} {x : ZFSet.{u}} :
    x ∈ (relAsmH rp₁ rp₂).Z₁.car (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ (.sort l)) ↔
      x ∈ NaturalModel.Asm.V.{u} (l.eval ![]) :=
  mem_car_sort (ρ := rp₁)

theorem rcar₂_sort {n : Nat} {γ : Fin n → ZFSet.{u}} {l : Level 0} {x : ZFSet.{u}} :
    x ∈ (relAsmH rp₁ rp₂).Z₂.car (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ (.sort l)) ↔
      x ∈ NaturalModel.Asm.V.{u} (l.eval ![]) :=
  mem_car_sort (ρ := rp₂)

theorem ra_quot (A₁ : AsmQuotAtoms ε₁ η eqHead) (A₂ : AsmQuotAtoms ε₂ η eqHead)
    (R : RAQuotAtoms εR η)
    {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l : Level 0} {α₁ α₂ r₁ r₂ : Expr ζ 0 n}
    (hα : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ α₁ α₂ (.sort l))
    (hr : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ r₁ r₂ (Quot.relType α₁)) :
    HRSem (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.quot η l α₁ r₁) (.quot η l α₂ r₂)
      (.sort (.max .one l)) := by
  refine ⟨?_, ?_⟩
  · simp only [tmH, hα.1.1, hα.2.1.eq, hα.2.2.eq, hr.1.1, hr.2.1.eq, hr.2.2.eq]
  · have hA := hα.1.2
    have hA1 : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ α₁ ∈ NaturalModel.Asm.V.{u} (l.eval ![]) := rcar₁_sort.mp hα.2.1.mem
    have hA2 : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ α₁ ∈ NaturalModel.Asm.V.{u} (l.eval ![]) := rcar₂_sort.mp hα.2.2.mem
    have hF1 := fst_mem_of_mem_V hA1
    have hF2 := fst_mem_of_mem_V hA2
    unfold witH at hA ⊢
    simp only [tmH, zden] at hA ⊢
    rw [relAsmH_app_uR hA1 hA2] at hA
    have he : (Level.max .one l).eval ![] = max 1 (l.eval ![]) := by
      rw [Level.eval_max]; rfl
    rw [he, A₁.quot, A₂.quot, R.quot, relAsmH_app_uR (qcode_mem_max hA1) (qcode_mem_max hA2),
      fst_qcode, fst_qcode]
    refine relSet_max_one ?_
    unfold rqR
    simp only [fst_pair, snd_pair]
    split_ifs with h0
    · rw [h0] at hF1 hF2 hA ⊢
      rw [quotientCarrier_zero hF1, quotientCarrier_zero hF2]
      exact hA
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hk] at hF1 hF2 hA ⊢
      exact aczel_lam_mem_pi fun c₁ _ => aczel_lam_mem_pi fun c₂ _ => qWit_mem hF1 hF2 hA

theorem ra_quotMk (A₁ : AsmQuotAtoms ε₁ η eqHead) (A₂ : AsmQuotAtoms ε₂ η eqHead)
    (R : RAQuotAtoms εR η)
    {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l : Level 0} {α₁ α₂ r₁ r₂ a₁ a₂ : Expr ζ 0 n}
    (hα : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ α₁ α₂ (.sort l))
    (hr : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ r₁ r₂ (Quot.relType α₁))
    (ha : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ a₁ a₂ α₁) :
    HRSem (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.quotMk η l α₁ r₁ a₁) (.quotMk η l α₂ r₂ a₂)
      (.quot η l α₁ r₁) := by
  refine ⟨?_, ?_⟩
  · simp only [tmH, hα.1.1, hα.2.1.eq, hα.2.2.eq, hr.1.1, hr.2.1.eq, hr.2.2.eq, ha.1.1,
      ha.2.1.eq, ha.2.2.eq]
  · have hA1 : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ α₁ ∈ NaturalModel.Asm.V.{u} (l.eval ![]) := rcar₁_sort.mp hα.2.1.mem
    have hA2 : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ α₁ ∈ NaturalModel.Asm.V.{u} (l.eval ![]) := rcar₂_sort.mp hα.2.2.mem
    have hF1 := fst_mem_of_mem_V hA1
    have hF2 := fst_mem_of_mem_V hA2
    have hx := ha.1.2
    have hx1 : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ a₁ ∈ fst (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ α₁) :=
      ha.2.1.mem
    have hx2 : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ a₁ ∈ fst (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ α₁) :=
      ha.2.2.mem
    unfold witH at hx ⊢
    simp only [tmH, zden, A₁.quot, A₂.quot, A₁.quotMk, A₂.quotMk, R.quot, R.quotMk]
    unfold rqR qmkR Asm.qmk
    simp only [fst_pair, snd_pair]
    split_ifs with h0
    · rw [h0] at hF1 hF2 ⊢
      rw [quotientMk_zero hF1 hx1, quotientMk_zero hF2 hx2]
      exact hx
    · rw [Aczel.app_lam (quotientMk_mem hx1), Aczel.app_lam (quotientMk_mem hx2)]
      exact mem_qWit hx1 hx2 hx

theorem ra_quotLift (A₁ : AsmQuotAtoms ε₁ η eqHead) (A₂ : AsmQuotAtoms ε₂ η eqHead)
    (R : RAQuotAtoms εR η)
    {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l₁ l₂ : Level 0}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ : Expr ζ 0 n}
    (hα : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ α₁ α₂ (.sort l₁))
    (hr : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ r₁ r₂ (Quot.relType α₁))
    (hβ : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ β₁ β₂ (.sort l₂))
    (hf : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ f₁ f₂ (.forallE α₁ β₁.wk))
    (hh : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ h₁ h₂ (Quot.compatType eqHead l₂ α₁ r₁ β₁ f₁))
    (ha : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ a₁ a₂ (.quot η l₁ α₁ r₁)) :
    HRSem (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁)
      (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂) β₁ := by
  refine ⟨?_, ?_⟩
  · simp only [tmH, hα.1.1, hα.2.1.eq, hα.2.2.eq, hr.1.1, hr.2.1.eq, hr.2.2.eq, hβ.1.1,
      hβ.2.1.eq, hβ.2.2.eq, hf.1.1, hf.2.1.eq, hf.2.2.eq, hh.1.1, hh.2.1.eq, hh.2.2.eq, ha.1.1,
      ha.2.1.eq, ha.2.2.eq]
  · have hA1 : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ α₁ ∈ NaturalModel.Asm.V.{u} (l₁.eval ![]) := rcar₁_sort.mp hα.2.1.mem
    have hA2 : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ α₁ ∈ NaturalModel.Asm.V.{u} (l₁.eval ![]) := rcar₂_sort.mp hα.2.2.mem
    have hB1 : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ β₁ ∈ NaturalModel.Asm.V.{u} (l₂.eval ![]) := rcar₁_sort.mp hβ.2.1.mem
    have hB2 : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ β₁ ∈ NaturalModel.Asm.V.{u} (l₂.eval ![]) := rcar₂_sort.mp hβ.2.2.mem
    have hF1 := fst_mem_of_mem_V hA1
    have hF2 := fst_mem_of_mem_V hA2
    have hG1 := fst_mem_of_mem_V hB1
    have hG2 := fst_mem_of_mem_V hB2
    have hf1 := hf.2.1.mem
    have hf2 := hf.2.2.mem
    have hcR := ha.1.2
    have hfR := hf.1.2
    have hf1p : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ f₁ ∈
        Aczel.pi (fst (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ α₁))
          fun _ => fst (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ β₁) := by
      have k := hf1
      rw [show (relAsmH rp₁ rp₂).Z₁.car (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (.forallE α₁ β₁.wk)) = _
        from car_forallE_wk rp₁] at k
      exact k
    have hf2p : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ f₁ ∈
        Aczel.pi (fst (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ α₁))
          fun _ => fst (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ β₁) := by
      have k := hf2
      rw [show (relAsmH rp₁ rp₂).Z₂.car (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (.forallE α₁ β₁.wk)) = _
        from car_forallE_wk rp₂] at k
      exact k
    have hf1' := arrow_of_forallE_wk rp₁ hf1
    have hf2' := arrow_of_forallE_wk rp₂ hf2
    have hcomp1 := compat_respects rp₁ (A₁.eqSep l₂) hB1 hf1p hh.2.1.mem
    have hcomp2 := compat_respects rp₂ (A₂.eqSep l₂) hB2 hf2p hh.2.2.mem
    have hc1 := ha.2.1.mem
    have hc2 := ha.2.2.mem
    simp only [zden, A₁.quot] at hc1
    simp only [zden, A₂.quot] at hc2
    change _ ∈ fst (qcode _ _ _) at hc1 hc2
    rw [fst_qcode] at hc1 hc2
    unfold witH at hcR ⊢
    simp only [tmH, R.quot] at hcR
    simp only [tmH, zden, A₁.quotLift, A₂.quotLift, R.quotLift]
    unfold rqR at hcR
    unfold qliftR
    simp only [fst_pair, snd_pair] at hcR ⊢
    split_ifs at hcR ⊢ with h0
    · rw [h0] at hF1 hF2 hc1 hc2 ⊢
      rw [quotientCarrier_zero hF1] at hc1
      rw [quotientCarrier_zero hF2] at hc2
      have e1 := liftResult_mk hF1 hG1 hf1' hcomp1 hc1
      have e2 := liftResult_mk hF2 hG2 hf2' hcomp2 hc2
      rw [quotientMk_zero hF1 hc1] at e1
      rw [quotientMk_zero hF2 hc2] at e2
      rw [e1, e2]
      have := rwitH_forallE_app hf1 hf2 hfR hc1 hc2 hcR
      simpa [witH, tmH_wk] using this
    · rw [Aczel.app_lam hc1, Aczel.app_lam hc2] at hcR
      obtain ⟨b₁, hb₁, b₂, hb₂, w, hw, hcRe, hcb₁, hcb₂⟩ := of_mem_qWit hcR
      rw [hcRe, fst_pair, fst_pair, snd_pair, snd_pair, hcb₁, hcb₂,
        liftResult_mk (r := qrel (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ α₁)
          (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ r₁)) hF1 hG1 hf1' hcomp1 hb₁,
        liftResult_mk (r := qrel (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ α₁)
          (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ r₁)) hF2 hG2 hf2' hcomp2 hb₂]
      have := rwitH_forallE_app hf1 hf2 hfR hb₁ hb₂ hw
      simpa [witH, tmH_wk] using this

theorem ra_quotInd (A₁ : AsmQuotAtoms ε₁ η eqHead) (A₂ : AsmQuotAtoms ε₂ η eqHead)
    (R : RAQuotAtoms εR η)
    {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l : Level 0}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ : Expr ζ 0 n}
    (hα : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ α₁ α₂ (.sort l))
    (hr : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ r₁ r₂ (Quot.relType α₁))
    (hβ : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ β₁ β₂ (Quot.motiveType η l α₁ r₁))
    (hf : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ f₁ f₂ (Quot.minorType η l α₁ r₁ β₁))
    (ha : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ a₁ a₂ (.quot η l α₁ r₁)) :
    HRSem (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.quotInd η l α₁ r₁ β₁ f₁ a₁)
      (.quotInd η l α₂ r₂ β₂ f₂ a₂) (.app β₁ a₁) := by
  refine ⟨?_, ?_⟩
  · simp only [tmH, hα.1.1, hα.2.1.eq, hα.2.2.eq, hr.1.1, hr.2.1.eq, hr.2.2.eq, hβ.1.1,
      hβ.2.1.eq, hβ.2.2.eq, hf.1.1, hf.2.1.eq, hf.2.2.eq, ha.1.1, ha.2.1.eq, ha.2.2.eq]
  · have hA1 : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ α₁ ∈ NaturalModel.Asm.V.{u} (l.eval ![]) := rcar₁_sort.mp hα.2.1.mem
    have hA2 : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ α₁ ∈ NaturalModel.Asm.V.{u} (l.eval ![]) := rcar₂_sort.mp hα.2.2.mem
    have hF1 := fst_mem_of_mem_V hA1
    have hF2 := fst_mem_of_mem_V hA2
    have hf1 := hf.2.1.mem
    have hf2 := hf.2.2.mem
    have hcR := ha.1.2
    have hfR := hf.1.2
    have hval1 : ∀ b ∈ fst (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ α₁),
        Aczel.app (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ f₁) b = proof :=
      asm_minor_proof (rp := rp₁) A₁ hβ.2.1.mem hf.2.1.mem
    have hval2 : ∀ b ∈ fst (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ α₁),
        Aczel.app (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ f₁) b = proof :=
      asm_minor_proof (rp := rp₂) A₂ hβ.2.2.mem hf.2.2.mem
    have hc1 := ha.2.1.mem
    have hc2 := ha.2.2.mem
    simp only [zden, A₁.quot] at hc1
    simp only [zden, A₂.quot] at hc2
    change _ ∈ fst (qcode _ _ _) at hc1 hc2
    rw [fst_qcode] at hc1 hc2
    unfold witH at hcR ⊢
    simp only [tmH, R.quot] at hcR
    simp only [tmH, zden, A₁.quotInd, A₂.quotInd, R.quotInd]
    unfold rqR at hcR
    unfold qliftR
    simp only [fst_pair, snd_pair] at hcR ⊢
    split_ifs at hcR ⊢ with h0
    · rw [h0] at hF1 hF2 hc1 hc2
      rw [quotientCarrier_zero hF1] at hc1
      rw [quotientCarrier_zero hF2] at hc2
      have := rwitH_forallE_app hf1 hf2 hfR hc1 hc2 hcR
      simp only [witH, tmH, tmH_wk, zden, R.quotMk, A₁.quotMk, A₂.quotMk, qmkR, h0,
        Fin.snoc_last, fst_pair, snd_pair, if_true, zden_wk, hval1 _ hc1, hval2 _ hc2,
        Asm.qmk, quotientMk_zero hF1 hc1, quotientMk_zero hF2 hc2] at this
      exact this
    · rw [Aczel.app_lam hc1, Aczel.app_lam hc2] at hcR
      obtain ⟨b₁, hb₁, b₂, hb₂, w, hw, hcRe, hcb₁, hcb₂⟩ := of_mem_qWit hcR
      rw [hcRe, fst_pair, fst_pair, snd_pair, snd_pair, hcb₁, hcb₂]
      have := rwitH_forallE_app hf1 hf2 hfR hb₁ hb₂ hw
      simp only [witH, tmH, tmH_wk, zden, R.quotMk, A₁.quotMk, A₂.quotMk, qmkR, h0,
        Fin.snoc_last, if_false, zden_wk, hval1 _ hb₁, hval2 _ hb₂, Asm.qmk] at this
      exact this

theorem ra_quotIota (A₁ : AsmQuotAtoms ε₁ η eqHead) (A₂ : AsmQuotAtoms ε₂ η eqHead)
    (R : RAQuotAtoms εR η)
    {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l₁ l₂ : Level 0} {α r β f h a : Expr ζ 0 n}
    (hα : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ α α (.sort l₁))
    (ha : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ a a α)
    (hlift : HRSemS (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ
      (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a))
      (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) β) :
    HRSem (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a))
      (.app f a) β := by
  refine ⟨?_, hlift.1.2⟩
  have hA1 : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ α ∈ NaturalModel.Asm.V.{u} (l₁.eval ![]) := rcar₁_sort.mp hα.2.1.mem
  have hA2 : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ α ∈ NaturalModel.Asm.V.{u} (l₁.eval ![]) := rcar₂_sort.mp hα.2.2.mem
  have hF1 := fst_mem_of_mem_V hA1
  have hF2 := fst_mem_of_mem_V hA2
  have hx1 : zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ a ∈ fst (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ α) :=
    ha.2.1.mem
  have hx2 : zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ a ∈ fst (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ α) :=
    ha.2.2.mem
  simp only [tmH, zden, R.quotLift, R.quotMk, A₁.quotMk, A₂.quotMk]
  unfold qliftR qmkR
  split_ifs with h0
  · rw [h0] at hF1 hF2 ⊢
    simp only [fst_pair, snd_pair, Asm.qmk, quotientMk_zero hF1 hx1, quotientMk_zero hF2 hx2]
  · simp only [fst_pair, snd_pair]

theorem relAsmQuotRulesS_of (A₁ : AsmQuotAtoms ε₁ η eqHead) (A₂ : AsmQuotAtoms ε₂ η eqHead)
    (R : RAQuotAtoms εR η) :
    HRelQuotRulesS (relAsmH rp₁ rp₂) ε₁ ε₂ εR η eqHead where
  quot hα hr := ra_quot A₁ A₂ R hα hr
  quotMk hα hr ha := ra_quotMk A₁ A₂ R hα hr ha
  quotLift hα hr hβ hf hh ha := ra_quotLift A₁ A₂ R hα hr hβ hf hh ha
  quotInd hα hr hβ hf ha := ra_quotInd A₁ A₂ R hα hr hβ hf ha
  quotIota hα _ _ _ _ ha hlift _ := ra_quotIota A₁ A₂ R hα ha hlift

end NaturalModel.SetModel
