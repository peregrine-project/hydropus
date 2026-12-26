import NaturalModel.HRelEq
import NaturalModel.RelQuot
import NaturalModel.AsmQuotSem

open Metalean.OldSet

/-!
# The quotient in the heterogeneous relational model (assemblies, sets)

the relational quotient (`RelQuot.lean`) relates two set-model quotients. Here the first
side is the assembly quotient (`AsmQuotAtoms`: the code `qcode n A R`, whose carrier is
Metalean's `quotientCarrier n (fst A) (qrel A R)`, and `qmk`), the second Metalean's set quotient
(`SetQuotAtoms`). The relation of `Quot α r` (`hqR`) is `qR` with the carrier and the
set-level relation of the assembly side read through `fst` and `qrel`; the relational atoms of
`Quot.mk`, `Quot.lift`, `Quot.ind` are the assembly model with inductive types's (`qmkR`, `qliftR`). The rules hold
(`hrelQuotRulesS_of`), given that the assembly equality atoms separate (part of `AsmQuotAtoms`)
and the set equality atoms are those of `SetEqAtoms`.
-/

namespace NaturalModel.SetModel

open Metalean ZFSet NaturalModel.ZSem NaturalModel.Asm NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} {rp : RParams}

/-- The relation of `Quot α r` from the triples of `α` (assembly code, set, witness) and `r`. -/
noncomputable def hqR (n : Nat) (Ta Tr : ZFSet.{u}) : ZFSet.{u} :=
  if n = 0 then snd Ta else
    Aczel.lam (quotientCarrier n (fst (fst (fst Ta))) (qrel (fst (fst Ta)) (fst (fst Tr))))
      fun c₁ => Aczel.lam (quotientCarrier n (snd (fst Ta)) (snd (fst Tr))) fun c₂ =>
        qWit n (fst (fst (fst Ta))) (snd (fst Ta)) (snd Ta) (qrel (fst (fst Ta)) (fst (fst Tr)))
          (snd (fst Tr)) c₁ c₂

/-- The relational atoms of a quotient head for the pair (assemblies, sets). -/
structure HRelQuotAtoms (εR : Atom ζ 0 → ZFSet.{u}) (η : Head ζ .quot) : Prop where
  quot : ∀ (l : Level 0) (Ta Tr : ZFSet.{u}), εR (.quot η l Ta Tr) = hqR (l.eval ![]) Ta Tr
  quotMk : ∀ (l : Level 0) (Ta Tr Tx : ZFSet.{u}), εR (.quotMk η l Ta Tr Tx) = qmkR (l.eval ![]) Tx
  quotLift : ∀ (l₁ l₂ : Level 0) (Ta Tr Tb Tf Th Tc : ZFSet.{u}),
    εR (.quotLift η l₁ l₂ Ta Tr Tb Tf Th Tc) = qliftR (l₁.eval ![]) Tf Tc
  quotInd : ∀ (l : Level 0) (Ta Tr Tm Tf Tc : ZFSet.{u}),
    εR (.quotInd η l Ta Tr Tm Tf Tc) = qliftR (l.eval ![]) Tf Tc

variable {ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}} {η : Head ζ .quot} {eqHead : Head ζ (.inductive Eq.sig)}

theorem car₁_sort {n : Nat} {γ : Fin n → ZFSet.{u}} {l : Level 0} {x : ZFSet.{u}} :
    x ∈ (asmSetH rp).Z₁.car (zden (asmSetH rp).Z₁ ε₁ ![] γ (.sort l)) ↔
      x ∈ V.{u} (l.eval ![]) :=
  mem_car_sort (ρ := rp)

theorem car₁_qcode (n : Nat) (A R : ZFSet.{u}) :
    (asmSetH rp).Z₁.car (qcode n A R) = quotientCarrier n (fst A) (qrel A R) :=
  fst_qcode n A R

theorem hrel_quot (A₁ : AsmQuotAtoms ε₁ η eqHead) (S₂ : SetQuotAtoms ε₂ η)
    (R : HRelQuotAtoms εR η)
    {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l : Level 0} {α₁ α₂ r₁ r₂ : Expr ζ 0 n}
    (hα : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ α₁ α₂ (.sort l))
    (hr : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ r₁ r₂ (Quot.relType α₁)) :
    HRSem (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ (.quot η l α₁ r₁) (.quot η l α₂ r₂)
      (.sort (.max .one l)) := by
  refine ⟨?_, ?_⟩
  · simp only [tmH, hα.1.1, hα.2.1.eq, hα.2.2.eq, hr.1.1, hr.2.1.eq, hr.2.2.eq]
  · have hA := hα.1.2
    have hA1 : zden (asmSetH rp).Z₁ ε₁ ![] γ₁ α₁ ∈ V.{u} (l.eval ![]) := car₁_sort.mp hα.2.1.mem
    have hA2 : zden (asmSetH rp).Z₂ ε₂ ![] γ₂ α₁ ∈ S_ (l.eval ![]) := hα.2.2.mem
    have hF1 := fst_mem_of_mem_V hA1
    unfold witH at hA ⊢
    simp only [tmH, zden] at hA ⊢
    rw [asmSetH_app_uR hA1 hA2] at hA
    have he : (Level.max .one l).eval ![] = max 1 (l.eval ![]) := by
      rw [Level.eval_max]; rfl
    rw [he, A₁.quot, S₂.quot, R.quot, asmSetH_app_uR (qcode_mem_max hA1)
      (mem_sort_max_one (quotientCarrier_mem_sort hA2)), fst_qcode]
    refine relSet_max_one ?_
    unfold hqR
    simp only [fst_pair, snd_pair]
    split_ifs with h0
    · rw [h0] at hF1 hA2 hA ⊢
      rw [quotientCarrier_zero hF1, quotientCarrier_zero hA2]
      exact hA
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hk] at hF1 hA2 hA ⊢
      exact aczel_lam_mem_pi fun c₁ _ => aczel_lam_mem_pi fun c₂ _ => qWit_mem hF1 hA2 hA

theorem hrel_quotMk (A₁ : AsmQuotAtoms ε₁ η eqHead) (S₂ : SetQuotAtoms ε₂ η)
    (R : HRelQuotAtoms εR η)
    {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l : Level 0} {α₁ α₂ r₁ r₂ a₁ a₂ : Expr ζ 0 n}
    (hα : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ α₁ α₂ (.sort l))
    (hr : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ r₁ r₂ (Quot.relType α₁))
    (ha : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ a₁ a₂ α₁) :
    HRSem (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ (.quotMk η l α₁ r₁ a₁) (.quotMk η l α₂ r₂ a₂)
      (.quot η l α₁ r₁) := by
  refine ⟨?_, ?_⟩
  · simp only [tmH, hα.1.1, hα.2.1.eq, hα.2.2.eq, hr.1.1, hr.2.1.eq, hr.2.2.eq, ha.1.1,
      ha.2.1.eq, ha.2.2.eq]
  · have hA1 : zden (asmSetH rp).Z₁ ε₁ ![] γ₁ α₁ ∈ V.{u} (l.eval ![]) := car₁_sort.mp hα.2.1.mem
    have hA2 : zden (asmSetH rp).Z₂ ε₂ ![] γ₂ α₁ ∈ S_ (l.eval ![]) := hα.2.2.mem
    have hF1 := fst_mem_of_mem_V hA1
    have hx := ha.1.2
    have hx1 : zden (asmSetH rp).Z₁ ε₁ ![] γ₁ a₁ ∈ fst (zden (asmSetH rp).Z₁ ε₁ ![] γ₁ α₁) :=
      ha.2.1.mem
    have hx2 : zden (asmSetH rp).Z₂ ε₂ ![] γ₂ a₁ ∈ zden (asmSetH rp).Z₂ ε₂ ![] γ₂ α₁ :=
      ha.2.2.mem
    unfold witH at hx ⊢
    simp only [tmH, zden, A₁.quot, S₂.quot, A₁.quotMk, S₂.quotMk, R.quot, R.quotMk]
    unfold hqR qmkR Asm.qmk
    simp only [fst_pair, snd_pair]
    split_ifs with h0
    · rw [h0] at hF1 hA2 ⊢
      rw [quotientMk_zero hF1 hx1, quotientMk_zero hA2 hx2]
      exact hx
    · rw [Aczel.app_lam (quotientMk_mem hx1), Aczel.app_lam (quotientMk_mem hx2)]
      exact mem_qWit hx1 hx2 hx

theorem witH_forallE_app {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {α : Expr ζ 0 n}
    {b : Expr ζ 0 (n + 1)} {f₁ f₂ x : ZFSet.{u}}
    (h₁ : f₁ ∈ (asmSetH rp).Z₁.car (zden (asmSetH rp).Z₁ ε₁ ![] γ₁ (.forallE α b)))
    (h₂ : f₂ ∈ (asmSetH rp).Z₂.car (zden (asmSetH rp).Z₂ ε₂ ![] γ₂ (.forallE α b)))
    (hx : x ∈ witH (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ (.forallE α b) f₁ f₂)
    {a₁ a₂ w : ZFSet.{u}} (ha₁ : a₁ ∈ (asmSetH rp).Z₁.car (zden (asmSetH rp).Z₁ ε₁ ![] γ₁ α))
    (ha₂ : a₂ ∈ (asmSetH rp).Z₂.car (zden (asmSetH rp).Z₂ ε₂ ![] γ₂ α))
    (hw : w ∈ witH (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ α a₁ a₂) :
    Aczel.app (Aczel.app (Aczel.app x a₁) a₂) w ∈
      witH (asmSetH rp) ε₁ ε₂ εR (Fin.snoc γ₁ a₁) (Fin.snoc γ₂ a₂) (Fin.snoc ρ w) b
        (Aczel.app f₁ a₁) (Aczel.app f₂ a₂) := by
  rw [witH_forallE (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ α b h₁ h₂] at hx
  have k1 := aczel_app_mem_pi hx ha₁
  beta_reduce at k1
  have k2 := aczel_app_mem_pi k1 ha₂
  beta_reduce at k2
  exact aczel_app_mem_pi k2 hw

/-- Compatibility at the set level, for `zden setZ`. -/
theorem set_compat' {ε : Atom ζ 0 → ZFSet.{u}} (S : SetEqAtoms ε eqHead) {n : Nat}
    (γ : Fin n → ZFSet.{u}) (l : Level 0) (α r β f : Expr ζ 0 n) {h : ZFSet.{u}}
    (hh : h ∈ zden setZ ε ![] γ (Quot.compatType eqHead l α r β f)) :
    ∀ a₁ ∈ zden setZ ε ![] γ α, ∀ a₂ ∈ zden setZ ε ![] γ α,
      Aczel.app (Aczel.app (zden setZ ε ![] γ r) a₁) a₂ = verum →
      Aczel.app (zden setZ ε ![] γ f) a₁ = Aczel.app (zden setZ ε ![] γ f) a₂ := by
  simp only [zden_setZ] at hh ⊢
  exact set_compat S γ l α r β f hh

theorem hrel_quotLift (A₁ : AsmQuotAtoms ε₁ η eqHead) (S₂ : SetQuotAtoms ε₂ η)
    (R : HRelQuotAtoms εR η) (E₂ : SetEqAtoms ε₂ eqHead)
    {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l₁ l₂ : Level 0}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ : Expr ζ 0 n}
    (hα : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ α₁ α₂ (.sort l₁))
    (hr : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ r₁ r₂ (Quot.relType α₁))
    (hβ : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ β₁ β₂ (.sort l₂))
    (hf : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ f₁ f₂ (.forallE α₁ β₁.wk))
    (hh : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ h₁ h₂ (Quot.compatType eqHead l₂ α₁ r₁ β₁ f₁))
    (ha : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ a₁ a₂ (.quot η l₁ α₁ r₁)) :
    HRSem (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁)
      (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂) β₁ := by
  refine ⟨?_, ?_⟩
  · simp only [tmH, hα.1.1, hα.2.1.eq, hα.2.2.eq, hr.1.1, hr.2.1.eq, hr.2.2.eq, hβ.1.1,
      hβ.2.1.eq, hβ.2.2.eq, hf.1.1, hf.2.1.eq, hf.2.2.eq, hh.1.1, hh.2.1.eq, hh.2.2.eq, ha.1.1,
      ha.2.1.eq, ha.2.2.eq]
  · have hA1 : zden (asmSetH rp).Z₁ ε₁ ![] γ₁ α₁ ∈ V.{u} (l₁.eval ![]) := car₁_sort.mp hα.2.1.mem
    have hA2 : zden (asmSetH rp).Z₂ ε₂ ![] γ₂ α₁ ∈ S_ (l₁.eval ![]) := hα.2.2.mem
    have hB1 : zden (asmSetH rp).Z₁ ε₁ ![] γ₁ β₁ ∈ V.{u} (l₂.eval ![]) := car₁_sort.mp hβ.2.1.mem
    have hB2 : zden (asmSetH rp).Z₂ ε₂ ![] γ₂ β₁ ∈ S_ (l₂.eval ![]) := hβ.2.2.mem
    have hF1 := fst_mem_of_mem_V hA1
    have hG1 := fst_mem_of_mem_V hB1
    have hf1 := hf.2.1.mem
    have hf2 := hf.2.2.mem
    have hcR := ha.1.2
    have hfR := hf.1.2
    have hf1p : zden (asmSetH rp).Z₁ ε₁ ![] γ₁ f₁ ∈ Aczel.pi (fst (zden (asmSetH rp).Z₁ ε₁ ![] γ₁ α₁))
        fun _ => fst (zden (asmSetH rp).Z₁ ε₁ ![] γ₁ β₁) := by
      have k := hf1
      rw [show (asmSetH rp).Z₁.car (zden (asmSetH rp).Z₁ ε₁ ![] γ₁ (.forallE α₁ β₁.wk)) = _ from
        car_forallE_wk rp] at k
      exact k
    have hf1' := arrow_of_forallE_wk rp hf1
    have hcomp1 := compat_respects rp (A₁.eqSep l₂) hB1 hf1p hh.2.1.mem
    have hcomp2 := set_compat' E₂ γ₂ l₂ α₁ r₁ β₁ f₁ hh.2.2.mem
    have hf2' : zden (asmSetH rp).Z₂ ε₂ ![] γ₂ f₁ ∈ quotientArrow
        (zden (asmSetH rp).Z₂ ε₂ ![] γ₂ α₁) (zden (asmSetH rp).Z₂ ε₂ ![] γ₂ β₁) := by
      have k := hf2
      change _ ∈ Aczel.pi _ _ at k
      simpa! [quotientArrow] using k
    have hc1 := ha.2.1.mem
    have hc2 := ha.2.2.mem
    simp only [zden, A₁.quot, car₁_qcode] at hc1
    simp only [zden, S₂.quot] at hc2
    change _ ∈ quotientCarrier _ _ _ at hc2
    unfold witH at hcR ⊢
    simp only [tmH, R.quot] at hcR
    simp only [tmH, zden, A₁.quotLift, S₂.quotLift, R.quotLift]
    unfold hqR at hcR
    unfold qliftR
    simp only [fst_pair, snd_pair] at hcR ⊢
    split_ifs at hcR ⊢ with h0
    · rw [h0] at hF1 hA2 hc1 hc2 ⊢
      rw [quotientCarrier_zero hF1] at hc1
      have hc2' : zden (asmSetH rp).Z₂ ε₂ ![] γ₂ a₁ ∈ zden (asmSetH rp).Z₂ ε₂ ![] γ₂ α₁ := by
        have k := hc2
        rwa [quotientCarrier_zero hA2] at k
      have e1 := liftResult_mk hF1 hG1 hf1' hcomp1 hc1
      have e2 := liftResult_mk hA2 hB2 hf2' hcomp2 hc2'
      rw [quotientMk_zero hF1 hc1] at e1
      rw [quotientMk_zero hA2 hc2'] at e2
      rw [e1, e2]
      have := witH_forallE_app hf1 hf2 hfR hc1 hc2' hcR
      simpa [witH, tmH_wk] using this
    · rw [Aczel.app_lam hc1, Aczel.app_lam hc2] at hcR
      obtain ⟨b₁, hb₁, b₂, hb₂, w, hw, hcRe, hcb₁, hcb₂⟩ := of_mem_qWit hcR
      rw [hcRe, fst_pair, fst_pair, snd_pair, snd_pair, hcb₁, hcb₂,
        liftResult_mk (r := qrel (zden (asmSetH rp).Z₁ ε₁ ![] γ₁ α₁) (zden (asmSetH rp).Z₁ ε₁ ![] γ₁ r₁))
          hF1 hG1 hf1' hcomp1 hb₁,
        liftResult_mk (r := zden (asmSetH rp).Z₂ ε₂ ![] γ₂ r₁) hA2 hB2 hf2' hcomp2 hb₂]
      have := witH_forallE_app hf1 hf2 hfR hb₁ hb₂ hw
      simpa [witH, tmH_wk] using this

/-- On the assembly side the values of the minor premise of `Quot.ind` are proofs. -/
theorem asm_minor_proof (A₁ : AsmQuotAtoms ε₁ η eqHead) {n : Nat} {γ : Fin n → ZFSet.{u}}
    {l : Level 0} {α r β f : Expr ζ 0 n}
    (hm : zden (asmZ rp) ε₁ ![] γ β ∈
      (asmZ rp).car (zden (asmZ rp) ε₁ ![] γ (Quot.motiveType η l α r)))
    (hmin : zden (asmZ rp) ε₁ ![] γ f ∈
      (asmZ rp).car (zden (asmZ rp) ε₁ ![] γ (Quot.minorType η l α r β))) :
    ∀ b ∈ fst (zden (asmZ rp) ε₁ ![] γ α), Aczel.app (zden (asmZ rp) ε₁ ![] γ f) b = proof := by
  intro a hx
  have hmin' : Aczel.app (zden (asmZ rp) ε₁ ![] γ f) a ∈
      fst (Aczel.app (zden (asmZ rp) ε₁ ![] γ β) (qmk (l.eval ![]) (zden (asmZ rp) ε₁ ![] γ α)
        (zden (asmZ rp) ε₁ ![] γ r) a)) := by
    change _ ∈ fst (zpi rp _ _) at hmin
    rw [zpi, fst_mkCode] at hmin
    have := aczel_app_mem_pi' hmin hx
    simpa [zden, A₁.quotMk] using this
  have hm' : Aczel.app (zden (asmZ rp) ε₁ ![] γ β) (qmk (l.eval ![]) (zden (asmZ rp) ε₁ ![] γ α)
        (zden (asmZ rp) ε₁ ![] γ r) a) ∈ V.{u} 0 := by
    change _ ∈ fst (zpi rp _ _) at hm
    rw [zpi, fst_mkCode] at hm
    have := aczel_app_mem_pi' hm (by
      rw [zden, A₁.quot, fst_qcode]; exact quotientMk_mem hx)
    simp only [zden] at this ⊢
    change _ ∈ fst (zsort _) at this
    rwa [zsort, fst_mkCode] at this
  have k := hmin'
  rw [eq_verum_of_mem (fst_mem_of_mem_V hm') hmin'] at k
  exact mem_verum.mp k

/-- On the set side the values of the minor premise of `Quot.ind` are proofs. -/
theorem set_minor_proof (S₂ : SetQuotAtoms ε₂ η) {n : Nat} {γ : Fin n → ZFSet.{u}}
    {l : Level 0} {α r β f : Expr ζ 0 n}
    (hm : zden setZ ε₂ ![] γ β ∈ zden setZ ε₂ ![] γ (Quot.motiveType η l α r))
    (hmin : zden setZ ε₂ ![] γ f ∈ zden setZ ε₂ ![] γ (Quot.minorType η l α r β)) :
    ∀ b ∈ zden setZ ε₂ ![] γ α, Aczel.app (zden setZ ε₂ ![] γ f) b = proof := by
  simp only [zden_setZ] at hm hmin ⊢
  intro b hb
  have k := aczel_app_mem_pi (by simpa! [S₂.quotMk] using hmin) hb
  have km := aczel_app_mem_pi (by simpa! [S₂.quot] using hm) (quotientMk_mem (r :=
    ε₂[![]; γ]⟦r⟧) (n := l.eval ![]) hb)
  exact mem_verum.mp (eq_verum_of_mem km k ▸ k)

theorem hrel_quotInd (A₁ : AsmQuotAtoms ε₁ η eqHead) (S₂ : SetQuotAtoms ε₂ η)
    (R : HRelQuotAtoms εR η)
    {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l : Level 0}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ : Expr ζ 0 n}
    (hα : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ α₁ α₂ (.sort l))
    (hr : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ r₁ r₂ (Quot.relType α₁))
    (hβ : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ β₁ β₂ (Quot.motiveType η l α₁ r₁))
    (hf : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ f₁ f₂ (Quot.minorType η l α₁ r₁ β₁))
    (ha : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ a₁ a₂ (.quot η l α₁ r₁)) :
    HRSem (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ (.quotInd η l α₁ r₁ β₁ f₁ a₁)
      (.quotInd η l α₂ r₂ β₂ f₂ a₂) (.app β₁ a₁) := by
  refine ⟨?_, ?_⟩
  · simp only [tmH, hα.1.1, hα.2.1.eq, hα.2.2.eq, hr.1.1, hr.2.1.eq, hr.2.2.eq, hβ.1.1,
      hβ.2.1.eq, hβ.2.2.eq, hf.1.1, hf.2.1.eq, hf.2.2.eq, ha.1.1, ha.2.1.eq, ha.2.2.eq]
  · have hA1 : zden (asmSetH rp).Z₁ ε₁ ![] γ₁ α₁ ∈ V.{u} (l.eval ![]) := car₁_sort.mp hα.2.1.mem
    have hA2 : zden (asmSetH rp).Z₂ ε₂ ![] γ₂ α₁ ∈ S_ (l.eval ![]) := hα.2.2.mem
    have hF1 := fst_mem_of_mem_V hA1
    have hf1 := hf.2.1.mem
    have hf2 := hf.2.2.mem
    have hcR := ha.1.2
    have hfR := hf.1.2
    have hval1 : ∀ b ∈ fst (zden (asmSetH rp).Z₁ ε₁ ![] γ₁ α₁),
        Aczel.app (zden (asmSetH rp).Z₁ ε₁ ![] γ₁ f₁) b = proof :=
      asm_minor_proof (rp := rp) A₁ hβ.2.1.mem hf.2.1.mem
    have hval2 : ∀ b ∈ zden (asmSetH rp).Z₂ ε₂ ![] γ₂ α₁,
        Aczel.app (zden (asmSetH rp).Z₂ ε₂ ![] γ₂ f₁) b = proof :=
      set_minor_proof S₂ hβ.2.2.mem hf.2.2.mem
    have hc1 := ha.2.1.mem
    have hc2 := ha.2.2.mem
    simp only [zden, A₁.quot, car₁_qcode] at hc1
    simp only [zden, S₂.quot] at hc2
    change _ ∈ quotientCarrier _ _ _ at hc2
    unfold witH at hcR ⊢
    simp only [tmH, R.quot] at hcR
    simp only [tmH, zden, A₁.quotInd, S₂.quotInd, R.quotInd]
    unfold hqR at hcR
    unfold qliftR
    simp only [fst_pair, snd_pair] at hcR ⊢
    split_ifs at hcR ⊢ with h0
    · rw [h0] at hF1 hA2 hc1 hc2
      rw [quotientCarrier_zero hF1] at hc1
      rw [quotientCarrier_zero hA2] at hc2
      have := witH_forallE_app hf1 hf2 hfR hc1 hc2 hcR
      simp only [witH, tmH, tmH_wk, zden, R.quotMk, A₁.quotMk, S₂.quotMk, qmkR, h0,
        Fin.snoc_last, fst_pair, snd_pair, if_true, zden_wk, hval1 _ hc1, hval2 _ hc2,
        Asm.qmk, quotientMk_zero hF1 hc1, quotientMk_zero hA2 hc2] at this
      exact this
    · rw [Aczel.app_lam hc1, Aczel.app_lam hc2] at hcR
      obtain ⟨b₁, hb₁, b₂, hb₂, w, hw, hcRe, hcb₁, hcb₂⟩ := of_mem_qWit hcR
      rw [hcRe, fst_pair, fst_pair, snd_pair, snd_pair, hcb₁, hcb₂]
      have := witH_forallE_app hf1 hf2 hfR hb₁ hb₂ hw
      simp only [witH, tmH, tmH_wk, zden, R.quotMk, A₁.quotMk, S₂.quotMk, qmkR, h0,
        Fin.snoc_last, if_false, zden_wk, hval1 _ hb₁, hval2 _ hb₂, Asm.qmk] at this
      exact this

theorem hrel_quotIota (A₁ : AsmQuotAtoms ε₁ η eqHead) (S₂ : SetQuotAtoms ε₂ η)
    (R : HRelQuotAtoms εR η)
    {n : Nat} {γ₁ γ₂ ρ : Fin n → ZFSet.{u}} {l₁ l₂ : Level 0} {α r β f h a : Expr ζ 0 n}
    (hα : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ α α (.sort l₁))
    (ha : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ a a α)
    (hlift : HRSemS (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ
      (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a))
      (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) β) :
    HRSem (asmSetH rp) ε₁ ε₂ εR γ₁ γ₂ ρ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a))
      (.app f a) β := by
  refine ⟨?_, hlift.1.2⟩
  have hA1 : zden (asmSetH rp).Z₁ ε₁ ![] γ₁ α ∈ V.{u} (l₁.eval ![]) := car₁_sort.mp hα.2.1.mem
  have hA2 : zden (asmSetH rp).Z₂ ε₂ ![] γ₂ α ∈ S_ (l₁.eval ![]) := hα.2.2.mem
  have hF1 := fst_mem_of_mem_V hA1
  have hx1 : zden (asmSetH rp).Z₁ ε₁ ![] γ₁ a ∈ fst (zden (asmSetH rp).Z₁ ε₁ ![] γ₁ α) :=
    ha.2.1.mem
  have hx2 : zden (asmSetH rp).Z₂ ε₂ ![] γ₂ a ∈ zden (asmSetH rp).Z₂ ε₂ ![] γ₂ α := ha.2.2.mem
  simp only [tmH, zden, R.quotLift, R.quotMk, A₁.quotMk, S₂.quotMk]
  unfold qliftR qmkR
  split_ifs with h0
  · rw [h0] at hF1 hA2 ⊢
    simp only [fst_pair, snd_pair, Asm.qmk, quotientMk_zero hF1 hx1, quotientMk_zero hA2 hx2]
  · simp only [fst_pair, snd_pair]

theorem hrelQuotRulesS_of (A₁ : AsmQuotAtoms ε₁ η eqHead) (S₂ : SetQuotAtoms ε₂ η)
    (R : HRelQuotAtoms εR η) (E₂ : SetEqAtoms ε₂ eqHead) :
    HRelQuotRulesS (asmSetH rp) ε₁ ε₂ εR η eqHead where
  quot hα hr := hrel_quot A₁ S₂ R hα hr
  quotMk hα hr ha := hrel_quotMk A₁ S₂ R hα hr ha
  quotLift hα hr hβ hf hh ha := hrel_quotLift A₁ S₂ R E₂ hα hr hβ hf hh ha
  quotInd hα hr hβ hf ha := hrel_quotInd A₁ S₂ R hα hr hβ hf ha
  quotIota hα _ _ _ _ ha hlift _ := hrel_quotIota A₁ S₂ R hα ha hlift

end NaturalModel.SetModel
