import NaturalModel.CanFund
import MetaleanExt.Compat.Metatheory.Unique
import Metalean.Typing.Inversion
import NaturalModel.AsmEq

open Metalean.OldSet

/-!
# Equality in the glued model

`Eq B x y` denotes the proposition code `eqCodeC E η x y`: carrier `eqCar x y` (`verum` if
`x = y`, `falsum` otherwise, as in `AsmEq`), and relation (D2): a realizer `(T, h)` is a
typed proof whose type is `≡` to some `@Eq B₀ a₀ b₀` with `a₀ ≡ b₀ : B₀`. The relation is
saturated. `CanEqAtoms ε η` says that the atoms of the head `η` are these, the constructor denotes
`proof` and the recursor its minor premise; under it the rules of the block hold in `canZ E`
(`zindRules_eqC`).

`can_eq_reflect`: a closed `h : @Eq A a b` gives `a ≡ b : A`, from `can_closed` and
`Defeq.ind_inj`.
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} (E : Env ζ)

/-- `@Eq.{l} B a b` as an expression over the head `η`. -/
abbrev eqTy (η : Head ζ (.inductive Eq.sig)) (l : Level 0) (B a b : Expr ζ 0 0) : Expr ζ 0 0 :=
  .ind η 0 ![l] ![B, a] ![b]

/-- The relation of `Eq` (D2). -/
def eqRelC (η : Head ζ (.inductive Eq.sig)) (_ : ZFSet.{u}) (r : CR ζ) : Prop :=
  E[.nil] ⊢ r.2 : r.1 ∧ ∃ (l : Level 0) (B₀ a₀ b₀ : Expr ζ 0 0),
    E[.nil] ⊢ r.1 ≡ eqTy η l B₀ a₀ b₀ typ ∧ E[.nil] ⊢ a₀ ≡ b₀ : B₀

theorem sat_eqRelC (η : Head ζ (.inductive Eq.sig)) : SatP.{u} E (eqRelC E η) := by
  intro x T t ⟨ht, l, B₀, a₀, b₀, hT, hab⟩
  exact ⟨ht, fun T' t' hTT' htt' =>
    ⟨TypeEq.conv hTT' htt'.right, l, B₀, a₀, b₀, hTT'.symm.trans hT, hab⟩⟩

/-- The proposition code of `x = y` in the glued model. -/
noncomputable def eqCodeC (η : Head ζ (.inductive Eq.sig)) (x y : ZFSet.{u}) : ZFSet.{u} :=
  mkCodeC (eqCar x y) (eqRelC E η)

theorem eqCodeC_mem (η : Head ζ (.inductive Eq.sig)) (x y : ZFSet.{u}) :
    eqCodeC E η x y ∈ VC.{u} E 0 :=
  mkCodeC_mem E (eqCar_mem_sort x y) (sat_eqRelC E η)

/-- The atoms of an `Eq` head in the glued model. -/
structure CanEqAtoms {ζ₁ : Sigs} (ε : Atom ζ₁ 0 → ZFSet.{u}) (η : Head ζ₁ (.inductive Eq.sig))
    (ηr : Head ζ (.inductive Eq.sig)) : Prop where
  ind : ∀ (s : Fin 1) (ls : Fin 1 → Level 0) (vps : Fin 2 → ZFSet.{u}) (vis : Fin 1 → ZFSet.{u}),
    ε (.ind η s ls vps vis) = eqCodeC E ηr (vps 1) (vis 0)
  ctor : ∀ (s : Fin 1) (c : Fin 1) (ls : Fin 1 → Level 0) (vps : Fin 2 → ZFSet.{u}) vfds vrec,
    ε (.ctor η s c ls vps vfds vrec) = proof
  recr : ∀ (s : Fin 1) (ls : Fin 1 → Level 0) (l : Level 0) (vps : Fin 2 → ZFSet.{u}) vms
    (vmins : (s : Fin 1) → Fin 1 → ZFSet.{u}) vis vmaj,
    ε (.recr η s ls l vps vms vmins vis vmaj) = vmins s 0

variable {E}

@[simp] theorem canZ_car' (X : ZFSet.{u}) : (canZ E).car X = fst X := rfl

section Gen

variable {ζ₁ : Sigs} {ε : Atom ζ₁ 0 → ZFSet.{u}} {η : Head ζ₁ (.inductive Eq.sig)}
  {ηr : Head ζ (.inductive Eq.sig)}

/-- **The equality atoms separate.** -/
theorem CanEqAtoms.sep (A : CanEqAtoms E ε η ηr) (l : Level 0) (B x y w : ZFSet.{u})
    (hw : w ∈ fst (ε (.ind η 0 ![l] ![B, x] ![y]))) : x = y := by
  rw [A.ind, eqCodeC, fst_mkCodeC] at hw
  exact (mem_eqCar.mp hw).1

/-- **The rules of `Eq` hold in the glued model** for the atoms `CanEqAtoms`. -/
theorem zindRules_eqC (A : CanEqAtoms E ε η ηr) (ls : Fin 1 → Level 0) :
    ZIndRules (canZ E) ε ![] (Eq.block (ζ := ζ₁)) η ls where
  ind := by
    intro n γ s ps₁ ps₂ is₁ is₂ hps his
    refine ⟨?_, ?_⟩
    · have e1 : (fun x => zden (canZ E) ε ![] γ (ps₁ x)) = fun x => zden (canZ E) ε ![] γ (ps₂ x) :=
        funext fun p => (hps p).eq
      have e2 : (fun x => zden (canZ E) ε ![] γ (is₁ x)) = fun x => zden (canZ E) ε ![] γ (is₂ x) :=
        funext fun i => (his i).eq
      simp only [zden, e1, e2]
    · show _ ∈ fst (csort E _)
      rw [csort, fst_mkCodeC]
      simp only [zden, A.ind]
      exact eqCodeC_mem E ηr _ _
  ctor := by
    intro n γ s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ hps hfds hrec
    obtain rfl := Fin.eq_zero s
    obtain rfl := Fin.eq_zero c
    refine ⟨?_, ?_⟩
    · simp only [zden, A.ctor]
    · simp only [canZ_car', zden, A.ctor, A.ind, eqCodeC, fst_mkCodeC, mem_eqCar]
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
      simp only [canZ_car', zden, A.ind, eqCodeC, fst_mkCodeC, mem_eqCar] at hj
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
    have e : zden (canZ E) ε ![] γ ((Eq.block (ζ := ζ₁)).iotaLhs η ls l ps ms mins 0 0 fds recFds) =
        zden (canZ E) ε ![] γ ((Eq.block (ζ := ζ₁)).iotaRhs η ls l ps ms mins 0 0 fds recFds) := by
      simp! [Inductive.iotaLhs, Inductive.iotaRhs, A.recr]
    refine ⟨e, ?_⟩
    simp! [Inductive.iotaLhs, Inductive.iotaType, Inductive.motiveResult, Expr.apps_last, A.recr,
      A.ctor, Ctor.targetIndex, Eq.ctorDecl]
    exact hm
  etaStruct := by
    intro n γ s c ps is maj h
    exact (h.no_indices.false (0 : Fin 1)).elim

end Gen

variable {ε : Atom ζ 0 → ZFSet.{u}} {η : Head ζ (.inductive Eq.sig)}

/-- A chain of type equalities between closed types is one definitional equality at the sort of
its source. -/
theorem typeEq_defeq (hE : EnvWF E) {T T' : Expr ζ 0 0} {l : Level 0}
    (h : E[.nil] ⊢ T ≡ T' typ) (hT : E[.nil] ⊢ T : .sort l) : E[.nil] ⊢ T ≡ T' : .sort l := by
  induction h with
  | single h =>
    obtain ⟨u, d⟩ := h
    exact TypeEq.conv (Defeq.uniqTy hE ctxWF_nil d.left hT) d
  | tail _ h ih =>
    obtain ⟨u, d⟩ := h
    exact ih.trans (TypeEq.conv (Defeq.uniqTy hE ctxWF_nil d.left ih.right) d)

/-- **Reflection of closed equality proofs**, with the environment's rules as
hypotheses: a closed `h : @Eq A a b` gives `a ≡ b : A`. -/
theorem can_eq_reflect (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E) (O : COpen E ε)
    (A : CanEqAtoms E ε η η) {l : Level 0} {B a b h : Expr ζ 0 0}
    (hh : E[.nil] ⊢ h : eqTy η l B a b) (ha : E[.nil] ⊢ a : B) : E[.nil] ⊢ a ≡ b : B := by
  have r := can_closed hrule hE O hh
  change RelC (ε (.ind η 0 ![l] _ _)) _ _ at r
  rw [A.ind, eqCodeC, relC_mkCodeC] at r
  obtain ⟨-, -, l₀, B₀, a₀, b₀, hT, hab⟩ := r
  obtain ⟨k, hk⟩ := hh.regular
  have hT' := typeEq_defeq hE hT hk
  obtain ⟨_, _, _, _, hsk⟩ := Metalean.Defeq.ind_inv hT'.left
  obtain ⟨-, hps, his⟩ := Defeq.ind_inj hE ctxWF_nil (TypeEq.conv hsk hT')
  obtain ⟨t₁, h1⟩ : ∃ t₁, _ := ⟨_, hps 1⟩
  obtain ⟨t₂, h2⟩ : ∃ t₂, _ := ⟨_, his 0⟩
  change E[.nil] ⊢ a ≡ a₀ : t₁ at h1
  change E[.nil] ⊢ b ≡ b₀ : t₂ at h2
  have h1' : E[.nil] ⊢ a ≡ a₀ : B := TypeEq.conv (Defeq.uniqTy hE ctxWF_nil h1.left ha) h1
  have hab' : E[.nil] ⊢ a₀ ≡ b₀ : B :=
    TypeEq.conv (Defeq.uniqTy hE ctxWF_nil hab.left h1'.right) hab
  have h2' : E[.nil] ⊢ b ≡ b₀ : B :=
    TypeEq.conv (Defeq.uniqTy hE ctxWF_nil h2.right hab'.right) h2
  exact (h1'.trans hab').trans h2'.symm

end NaturalModel.Can
