import NaturalModel.RelIndS
import NaturalModel.AsmEq

open Metalean.OldSet

/-!
# `Eq` in the relational model

The set atoms of an `Eq` head (`SetEqAtoms`: `Eq B x y` denotes `eqCar x y`, `refl` denotes
`proof`, the recursor its minor premise), and the relational atoms (`RelEqAtoms`): the relation of
`Eq B x y` relates the two proofs (when they exist) by the truth value of the equality of the
relational witnesses of `x` and `y`,
  `eqRelC x₁ x₂ xR y₁ y₂ yR = λ (_ : eqCar x₁ y₁) (_ : eqCar x₂ y₂). eqCar xR yR`,
`refl` has the witness `proof`, and the recursor the witness of its minor premise. The rules of the
block with set-level premises hold (`relIndRulesS_eq`).
-/

namespace NaturalModel.SetModel

open Metalean ZFSet NaturalModel.Asm

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

/-- The relation of `Eq B x y`. -/
noncomputable def eqRelC (x₁ x₂ xR y₁ y₂ yR : ZFSet.{u}) : ZFSet.{u} :=
  Aczel.lam (eqCar x₁ y₁) fun _ => Aczel.lam (eqCar x₂ y₂) fun _ => eqCar xR yR

/-- The set atoms of an `Eq` head. -/
structure SetEqAtoms (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive Eq.sig)) : Prop where
  ind : ∀ (s : Fin 1) (ls : Fin 1 → Level 0) (vps : Fin 2 → ZFSet.{u}) (vis : Fin 1 → ZFSet.{u}),
    ε (.ind η s ls vps vis) = eqCar (vps 1) (vis 0)
  ctor : ∀ (s : Fin 1) (c : Fin 1) (ls : Fin 1 → Level 0) (vps : Fin 2 → ZFSet.{u}) vfds vrec,
    ε (.ctor η s c ls vps vfds vrec) = proof
  recr : ∀ (s : Fin 1) (ls : Fin 1 → Level 0) (l : Level 0) (vps : Fin 2 → ZFSet.{u}) vms
    (vmins : (s : Fin 1) → Fin 1 → ZFSet.{u}) vis vmaj,
    ε (.recr η s ls l vps vms vmins vis vmaj) = vmins s 0

/-- The relational atoms of an `Eq` head (arguments are triples `((x₁, x₂), xR)`). -/
structure RelEqAtoms (εR : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive Eq.sig)) : Prop where
  ind : ∀ (s : Fin 1) (ls : Fin 1 → Level 0) (ps : Fin 2 → ZFSet.{u}) (is : Fin 1 → ZFSet.{u}),
    εR (.ind η s ls ps is) = eqRelC (fst (fst (ps 1))) (snd (fst (ps 1))) (snd (ps 1))
      (fst (fst (is 0))) (snd (fst (is 0))) (snd (is 0))
  ctor : ∀ (s : Fin 1) (c : Fin 1) (ls : Fin 1 → Level 0) (ps : Fin 2 → ZFSet.{u}) fds recs,
    εR (.ctor η s c ls ps fds recs) = proof
  recr : ∀ (s : Fin 1) (ls : Fin 1 → Level 0) (l : Level 0) (ps : Fin 2 → ZFSet.{u}) ms
    (mins : (s : Fin 1) → Fin 1 → ZFSet.{u}) is maj,
    εR (.recr η s ls l ps ms mins is maj) = snd (mins s 0)

theorem eqRelC_mem (x₁ x₂ xR y₁ y₂ yR : ZFSet.{u}) :
    eqRelC x₁ x₂ xR y₁ y₂ yR ∈ relSet 0 (eqCar x₁ y₁) (eqCar x₂ y₂) :=
  aczel_lam_mem_pi fun _ _ => aczel_lam_mem_pi fun _ _ => eqCar_mem_sort xR yR

theorem eqRelC_app {x₁ x₂ xR y₁ y₂ yR h₁ h₂ : ZFSet.{u}} (h1 : h₁ ∈ eqCar x₁ y₁)
    (h2 : h₂ ∈ eqCar x₂ y₂) :
    Aczel.app (Aczel.app (eqRelC x₁ x₂ xR y₁ y₂ yR) h₁) h₂ = eqCar xR yR := by
  rw [eqRelC, Aczel.app_lam h1, Aczel.app_lam h2]

variable {ε₁ ε₂ εR : Atom ζ 0 → ZFSet.{u}} {η : Head ζ (.inductive Eq.sig)}

theorem relIndRulesS_eq (S₁ : SetEqAtoms ε₁ η) (S₂ : SetEqAtoms ε₂ η) (R : RelEqAtoms εR η)
    (ls : Fin 1 → Level 0) : RelInductiveRulesS ε₁ ε₂ εR (Eq.block (ζ := ζ)) η ls where
  ind := by
    intro n γ₁ γ₂ ρ s ps₁ ps₂ is₁ is₂ hps his
    refine ⟨?_, ?_⟩
    · have e1 : (fun p => ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦ps₁ p⟧ ε₂[![]; γ₂]⟦ps₁ p⟧)
          (tmR ε₁ ε₂ εR γ₁ γ₂ ρ (ps₁ p))) = (fun p => ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦ps₂ p⟧
          ε₂[![]; γ₂]⟦ps₂ p⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ (ps₂ p))) := by
        funext p; rw [(hps p).1.1, (hps p).2.1.eq, (hps p).2.2.eq]
      have e2 : (fun i => ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦is₁ i⟧ ε₂[![]; γ₂]⟦is₁ i⟧)
          (tmR ε₁ ε₂ εR γ₁ γ₂ ρ (is₁ i))) = (fun i => ZFSet.pair (ZFSet.pair ε₁[![]; γ₁]⟦is₂ i⟧
          ε₂[![]; γ₂]⟦is₂ i⟧) (tmR ε₁ ε₂ εR γ₁ γ₂ ρ (is₂ i))) := by
        funext i; rw [(his i).1.1, (his i).2.1.eq, (his i).2.2.eq]
      simp only [tmR, e1, e2]
    · simp only [wit, tmR, Expr.denote, S₁.ind, S₂.ind, R.ind, fst_pair, snd_pair]
      rw [show Level.eval ![] (InstLevel.inst ls (Level.zero : Level 1)) = 0 from rfl,
        app_relU (eqCar_mem_sort _ _) (eqCar_mem_sort _ _)]
      exact eqRelC_mem _ _ _ _ _ _
  ctor := by
    intro n γ₁ γ₂ ρ s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ hps hfds hrec
    obtain rfl := Fin.eq_zero s
    obtain rfl := Fin.eq_zero c
    refine ⟨?_, ?_⟩
    · simp only [tmR, R.ctor]
    · simp only [wit, tmR, Expr.denote, R.ind, R.ctor, S₁.ctor, S₂.ctor,
        fst_pair, snd_pair]
      simp! [Ctor.targetIndex, Eq.ctorDecl]
      rw [eqRelC_app (by simp [eqCar]) (by simp [eqCar])]
      simp [eqCar]
  recr := by
    intro n γ₁ γ₂ ρ s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hall hps hms hmins his hmaj
    obtain rfl := Fin.eq_zero s
    refine ⟨?_, ?_⟩
    · simp only [tmR, R.recr, snd_pair, (hmins 0 0).1.1]
    · have hm := (hmins 0 0).1.2
      have hj := hmaj.1.2
      have hj1 := hmaj.2.1.mem
      have hj2 := hmaj.2.2.mem
      simp only [Expr.denote, S₁.ind] at hj1
      simp only [Expr.denote, S₂.ind] at hj2
      simp only [wit, tmR, R.ind, fst_pair, snd_pair] at hj
      rw [eqRelC_app hj1 hj2, mem_eqCar] at hj
      obtain ⟨hxR, hpR⟩ := hj
      obtain ⟨hx1, hp1⟩ := mem_eqCar.mp hj1
      obtain ⟨hx2, hp2⟩ := mem_eqCar.mp hj2
      simp! [wit, Inductive.caseFnType, Inductive.caseTele, Inductive.caseType,
        Inductive.motiveResult, CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive,
        Ctor.targetIndex, Eq.ctorDecl, Ctor.fieldTele, Ctor.ihTele, Ctor.ordinaryFieldTele,
        Ctor.ordinaryFieldTeleAux, Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last,
        CtorSig.fieldParams, S₁.ctor, S₂.ctor, R.ctor] at hm
      simp! [wit, Inductive.motiveResult, Expr.apps_last, S₁.recr, S₂.recr, R.recr]
      rw [← hx1, ← hx2, ← hxR, hp1, hp2, hpR]
      exact hm
  iota := by
    intro n γ₁ γ₂ ρ l ps ms mins s c fds recFds hall hps hms hmins hfds hrec
    obtain rfl := Fin.eq_zero s
    obtain rfl := Fin.eq_zero c
    have hm := (hmins 0 0).1.2
    simp! [wit, Inductive.caseFnType, Inductive.caseTele, Inductive.caseType,
      Inductive.motiveResult, CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive,
      Ctor.targetIndex, Eq.ctorDecl, Ctor.fieldTele, Ctor.ihTele, Ctor.ordinaryFieldTele,
      Ctor.ordinaryFieldTeleAux, Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last,
      CtorSig.fieldParams, S₁.ctor, S₂.ctor, R.ctor] at hm
    refine ⟨?_, ?_⟩
    · simp! [Inductive.iotaLhs, Inductive.iotaRhs, R.recr]
    · simp! [wit, Inductive.iotaLhs, Inductive.iotaType, Inductive.motiveResult, Expr.apps_last,
        S₁.recr, S₂.recr, R.recr, S₁.ctor, S₂.ctor, R.ctor, Ctor.targetIndex, Eq.ctorDecl]
      exact hm
  etaStruct := by
    intro n γ₁ γ₂ ρ s c ps is maj h
    exact (h.no_indices.false (0 : Fin 1)).elim

end NaturalModel.SetModel
