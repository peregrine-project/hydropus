import NaturalModel.AsmQuotSem

open Metalean.OldSet

/-!
# Equality in the assembly model

An interpretation of Metalean's builtin inductive block `Eq.block` (`Eq.{u} (α : Sort u) (a : α) :
α → Prop`, one constructor `refl` without fields) in the ZF-presented assembly model `asmZ ρ`:

* `Eq B x y` denotes the proposition code `eqCode x y`, with carrier `verum` if `x = y` and
  `falsum` otherwise, every term a realizer (as `aeq` in `asmModel`);
* `refl` denotes `proof`;
* the recursor denotes its minor premise.

`AsmEqAtoms ε η` says that the atoms of the head `η` are these. Under it the rules of the block
hold in `asmZ ρ` (`zindRules_eq`: formation, introduction, elimination, ι; η for structures is
vacuous since `Eq` has an index), and the equality atoms separate (`AsmEqAtoms.sep`), which is the
hypothesis `AsmQuotAtoms.eqSep` of the quotient.
-/

namespace NaturalModel.Asm

open Metalean NaturalModel.ZSem ZFSet EraseProof NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable (ρ : RParams) {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}}

open Classical in
/-- The carrier of `x = y`. -/
noncomputable def eqCar (x y : ZFSet.{u}) : ZFSet.{u} := if x = y then verum else falsum

/-- The proposition code of `x = y`: every term realises it. -/
noncomputable def eqCode (x y : ZFSet.{u}) : ZFSet.{u} := mkCode (eqCar x y) fun _ _ => True

theorem eqCar_mem_sort (x y : ZFSet.{u}) : eqCar x y ∈ S_ 0 := by
  show eqCar x y ∈ truth
  unfold eqCar
  split_ifs
  · exact mem_truth.mpr (Or.inr rfl)
  · exact falsum_mem_truth

theorem eqCode_mem (x y : ZFSet.{u}) : eqCode x y ∈ V.{u} 0 := mkCode_mem (eqCar_mem_sort x y) _

theorem mem_eqCar {x y w : ZFSet.{u}} : w ∈ eqCar x y ↔ x = y ∧ w = proof := by
  unfold eqCar
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The atoms of an `Eq` head. -/
structure AsmEqAtoms (ε : Atom ζ 0 → ZFSet.{u}) (η : Head ζ (.inductive Eq.sig)) : Prop where
  ind : ∀ (s : Fin 1) (ls : Fin 1 → Level 0) (vps : Fin 2 → ZFSet.{u}) (vis : Fin 1 → ZFSet.{u}),
    ε (.ind η s ls vps vis) = eqCode (vps 1) (vis 0)
  ctor : ∀ (s : Fin 1) (c : Fin 1) (ls : Fin 1 → Level 0) (vps : Fin 2 → ZFSet.{u}) vfds vrec,
    ε (.ctor η s c ls vps vfds vrec) = proof
  recr : ∀ (s : Fin 1) (ls : Fin 1 → Level 0) (l : Level 0) (vps : Fin 2 → ZFSet.{u}) vms
    (vmins : (s : Fin 1) → Fin 1 → ZFSet.{u}) vis vmaj,
    ε (.recr η s ls l vps vms vmins vis vmaj) = vmins s 0

namespace AsmEqAtoms

variable {η : Head ζ (.inductive Eq.sig)}

/-- **The equality atoms separate.** -/
theorem sep (A : AsmEqAtoms ε η) (l : Level 0) (B x y w : ZFSet.{u}) (_ : B ∈ V.{u} (l.eval ![]))
    (_ : x ∈ fst B) (_ : y ∈ fst B) (hw : w ∈ fst (ε (.ind η 0 ![l] ![B, x] ![y]))) : x = y := by
  rw [A.ind, eqCode, fst_mkCode] at hw
  exact (mem_eqCar.mp hw).1

end AsmEqAtoms

@[simp] theorem asmZ_car (X : ZFSet.{u}) : (asmZ ρ).car X = fst X := rfl

variable {ρ}

/-- **The rules of `Eq` hold in the assembly model** for the atoms `AsmEqAtoms`. -/
theorem zindRules_eq (A : AsmEqAtoms ε η) (ls : Fin 1 → Level 0) :
    ZIndRules (asmZ ρ) ε ![] (Eq.block (ζ := ζ)) η ls where
  ind := by
    intro n γ s ps₁ ps₂ is₁ is₂ hps his
    refine ⟨?_, ?_⟩
    · have e1 : (fun x => zden (asmZ ρ) ε ![] γ (ps₁ x)) = fun x => zden (asmZ ρ) ε ![] γ (ps₂ x) :=
        funext fun p => (hps p).eq
      have e2 : (fun x => zden (asmZ ρ) ε ![] γ (is₁ x)) = fun x => zden (asmZ ρ) ε ![] γ (is₂ x) :=
        funext fun i => (his i).eq
      simp only [zden, e1, e2]
    · show _ ∈ fst (zsort _)
      rw [zsort, fst_mkCode]
      simp only [zden, A.ind]
      exact eqCode_mem _ _
  ctor := by
    intro n γ s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ hps hfds hrec
    obtain rfl := Fin.eq_zero s
    obtain rfl := Fin.eq_zero c
    refine ⟨?_, ?_⟩
    · simp only [zden, A.ctor]
    · simp only [asmZ_car, zden, A.ctor, A.ind, eqCode, fst_mkCode, mem_eqCar]
      simp! [Ctor.targetIndex, Eq.ctorDecl]
  recr := by
    intro n γ s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hall hps hms hmins his hmaj
    obtain rfl := Fin.eq_zero s
    refine ⟨?_, ?_⟩
    · simp only [zden, A.recr, (hmins 0 0).eq]
    · have hm := (hmins 0 0).mem
      simp! [Inductive.caseFnType, Inductive.caseTele, Inductive.caseType, Inductive.motiveResult,
        CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive, Ctor.targetIndex,
        Eq.ctorDecl, Ctor.fieldTele, Ctor.ihTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
        Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last, CtorSig.fieldParams, A.ctor] at hm
      have hj := hmaj.mem
      simp only [asmZ_car, zden, A.ind, eqCode, fst_mkCode, mem_eqCar] at hj
      obtain ⟨hxy, hpf⟩ := hj
      simp! [Inductive.motiveResult, Expr.apps_last, A.recr]
      rw [← hxy, hpf]
      exact hm
  iota := by
    intro n γ l ps ms mins s c fds recFds hall hps hms hmins hfds hrec
    obtain rfl := Fin.eq_zero s
    obtain rfl := Fin.eq_zero c
    have hm := (hmins 0 0).mem
    simp! [Inductive.caseFnType, Inductive.caseTele, Inductive.caseType, Inductive.motiveResult,
      CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive, Ctor.targetIndex,
      Eq.ctorDecl, Ctor.fieldTele, Ctor.ihTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
      Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last, CtorSig.fieldParams, A.ctor] at hm
    have e : zden (asmZ ρ) ε ![] γ ((Eq.block (ζ := ζ)).iotaLhs η ls l ps ms mins 0 0 fds recFds) =
        zden (asmZ ρ) ε ![] γ ((Eq.block (ζ := ζ)).iotaRhs η ls l ps ms mins 0 0 fds recFds) := by
      simp! [Inductive.iotaLhs, Inductive.iotaRhs, A.recr]
    refine ⟨e, ?_⟩
    simp! [Inductive.iotaLhs, Inductive.iotaType, Inductive.motiveResult, Expr.apps_last, A.recr,
      A.ctor, Ctor.targetIndex, Eq.ctorDecl]
    exact hm
  etaStruct := by
    intro n γ s c ps is maj h
    exact (h.no_indices.false (0 : Fin 1)).elim

end NaturalModel.Asm
