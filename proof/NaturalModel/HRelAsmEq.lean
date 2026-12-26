import NaturalModel.RelAsm
import NaturalModel.RelEq
import NaturalModel.AsmEq

open Metalean.OldSet

/-!
# `Eq` in the model of relational assemblies

`hrelIndRulesS_eq` with the assembly atoms `AsmEqAtoms` on both sides: the relational
atoms `RelEqAtoms` satisfy the relational rules of `Eq.block` for `relAsmH rp₁ rp₂`
(`relAsmIndRulesS_eq`).
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.ZSem NaturalModel.SetModel NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} {rp₁ rp₂ : RParams} {ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}} {η : Head ζ (.inductive Eq.sig)}

theorem rcar₁_eqCode (x y : ZFSet.{u}) : (relAsmH rp₁ rp₂).Z₁.car (eqCode x y) = eqCar x y :=
  fst_mkCode _ _

theorem rcar₂_eqCode (x y : ZFSet.{u}) : (relAsmH rp₁ rp₂).Z₂.car (eqCode x y) = eqCar x y :=
  fst_mkCode _ _

theorem relAsmH_app_uR {l : Nat} {a₁ a₂ : ZFSet.{u}} (h₁ : a₁ ∈ V.{u} l) (h₂ : a₂ ∈ V.{u} l) :
    Aczel.app (Aczel.app ((relAsmH rp₁ rp₂).uR l) a₁) a₂ = SetModel.relSet l (fst a₁) (fst a₂) := by
  have h₁' : a₁ ∈ (relAsmH rp₁ rp₂).Z₁.car ((relAsmH rp₁ rp₂).Z₁.sort l) := by
    show a₁ ∈ fst (zsort l)
    rw [zsort, fst_mkCode]; exact h₁
  have h₂' : a₂ ∈ (relAsmH rp₁ rp₂).Z₂.car ((relAsmH rp₁ rp₂).Z₂.sort l) := by
    show a₂ ∈ fst (zsort l)
    rw [zsort, fst_mkCode]; exact h₂
  rw [HModel.uR, Aczel.app_lam h₁', Aczel.app_lam h₂']
  rfl

theorem relAsmIndRulesS_eq (S₁ : AsmEqAtoms ε₁ η) (S₂ : AsmEqAtoms ε₂ η) (R : RelEqAtoms εR η)
    (ls : Fin 1 → Level 0) : HRelInductiveRulesS (relAsmH rp₁ rp₂) ε₁ ε₂ εR (Eq.block (ζ := ζ)) η ls where
  ind := by
    intro n γ₁ γ₂ ρ s ps₁ ps₂ is₁ is₂ hps his
    refine ⟨?_, ?_⟩
    · have e1 : (fun p => ZFSet.pair (ZFSet.pair (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps₁ p)) (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps₁ p)))
          (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ p))) = (fun p => ZFSet.pair (ZFSet.pair (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (ps₂ p))
          (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (ps₂ p))) (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (ps₂ p))) := by
        funext p; rw [(hps p).1.1, (hps p).2.1.eq, (hps p).2.2.eq]
      have e2 : (fun i => ZFSet.pair (ZFSet.pair (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (is₁ i)) (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (is₁ i)))
          (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (is₁ i))) = (fun i => ZFSet.pair (ZFSet.pair (zden (relAsmH rp₁ rp₂).Z₁ ε₁ ![] γ₁ (is₂ i))
          (zden (relAsmH rp₁ rp₂).Z₂ ε₂ ![] γ₂ (is₂ i))) (tmH (relAsmH rp₁ rp₂) ε₁ ε₂ εR γ₁ γ₂ ρ (is₂ i))) := by
        funext i; rw [(his i).1.1, (his i).2.1.eq, (his i).2.2.eq]
      simp only [tmH, e1, e2]
    · simp only [witH, tmH, zden, S₁.ind, S₂.ind, R.ind, fst_pair, snd_pair]
      rw [show Level.eval ![] (InstLevel.inst ls (Level.zero : Level 1)) = 0 from rfl,
        relAsmH_app_uR (eqCode_mem _ _) (eqCode_mem _ _)]
      simp only [eqCode, fst_mkCode]
      exact eqRelC_mem _ _ _ _ _ _
  ctor := by
    intro n γ₁ γ₂ ρ s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ hps hfds hrec
    obtain rfl := Fin.eq_zero s
    obtain rfl := Fin.eq_zero c
    refine ⟨?_, ?_⟩
    · simp only [tmH, R.ctor]
    · simp only [witH, tmH, zden, R.ind, R.ctor, S₁.ctor, S₂.ctor,
        fst_pair, snd_pair]
      simp! [Ctor.targetIndex, Eq.ctorDecl]
      rw [eqRelC_app (by simp [eqCar]) (by simp [eqCar])]
      simp [eqCar]
  recr := by
    intro n γ₁ γ₂ ρ s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hall hps hms hmins his hmaj
    obtain rfl := Fin.eq_zero s
    refine ⟨?_, ?_⟩
    · simp only [tmH, R.recr, snd_pair, (hmins 0 0).1.1]
    · have hm := (hmins 0 0).1.2
      have hj := hmaj.1.2
      have hj1 := hmaj.2.1.mem
      have hj2 := hmaj.2.2.mem
      simp only [zden, S₁.ind, rcar₁_eqCode] at hj1
      simp only [zden, S₂.ind, rcar₂_eqCode] at hj2
      simp only [witH, tmH, R.ind, fst_pair, snd_pair] at hj
      rw [eqRelC_app hj1 hj2, mem_eqCar] at hj
      obtain ⟨hxR, hpR⟩ := hj
      obtain ⟨hx1, hp1⟩ := mem_eqCar.mp hj1
      obtain ⟨hx2, hp2⟩ := mem_eqCar.mp hj2
      simp! [witH, Inductive.caseFnType, Inductive.caseTele, Inductive.caseType,
        Inductive.motiveResult, CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive,
        Ctor.targetIndex, Eq.ctorDecl, Ctor.fieldTele, Ctor.ihTele, Ctor.ordinaryFieldTele,
        Ctor.ordinaryFieldTeleAux, Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last,
        CtorSig.fieldParams, S₁.ctor, S₂.ctor, R.ctor] at hm
      simp! [witH, Inductive.motiveResult, Expr.apps_last, S₁.recr, S₂.recr, R.recr]
      rw [← hx1, ← hx2, ← hxR, hp1, hp2, hpR]
      exact hm
  iota := by
    intro n γ₁ γ₂ ρ l ps ms mins s c fds recFds hall hps hms hmins hfds hrec
    obtain rfl := Fin.eq_zero s
    obtain rfl := Fin.eq_zero c
    have hm := (hmins 0 0).1.2
    simp! [witH, Inductive.caseFnType, Inductive.caseTele, Inductive.caseType,
      Inductive.motiveResult, CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive,
      Ctor.targetIndex, Eq.ctorDecl, Ctor.fieldTele, Ctor.ihTele, Ctor.ordinaryFieldTele,
      Ctor.ordinaryFieldTeleAux, Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last,
      CtorSig.fieldParams, S₁.ctor, S₂.ctor, R.ctor] at hm
    refine ⟨?_, ?_⟩
    · simp! [Inductive.iotaLhs, Inductive.iotaRhs, R.recr]
    · simp! [witH, Inductive.iotaLhs, Inductive.iotaType, Inductive.motiveResult, Expr.apps_last,
        S₁.recr, S₂.recr, R.recr, S₁.ctor, S₂.ctor, R.ctor, Ctor.targetIndex, Eq.ctorDecl]
      exact hm
  etaStruct := by
    intro n γ₁ γ₂ ρ s c ps is maj h
    exact (h.no_indices.false (0 : Fin 1)).elim

end NaturalModel.Asm
