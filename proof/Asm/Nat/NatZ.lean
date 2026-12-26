import Asm.Nat.ZConst
import NaturalModel.RelAsmAtomsInst

open Metalean.OldSet

/-!
# The rules of Metalean's `Nat` block in `asmZR ρ R`

the model of relational assemblies (`NaturalModel/RelAsmNatInd.lean`) interprets Metalean's `Nat` block (`natBlock`) by the
atoms `AsmNatAtoms ε η enc`: carrier the numerals (`natSet`), `numeral n` realised by `enc n`
(`natCode enc`), `succ` as `succZ`, the recursor as `natRecZ`; `natEps η enc` is such a valuation.
It proves the relational rules of the block for two assembly models over `LBEval`.

`zindRules_natR`: the (single-sided) rules of the block, `ZIndRules (asmZR ρ R) ε ![] natBlock η
ls`, for every such valuation and every realizer `R`; at `enc := AsmNat.enc` the code of `Nat` is
`natZ` (`natCode_enc`), the code of the `Nat` block of `ZConst.lean`. The carriers of `asmZR` do
not depend on `R` or on `enc`: the rules are statements about carriers and denotations.
-/

namespace AsmNat

open Metalean ZFSet NaturalModel.SetModel NaturalModel.ZSem NaturalModel.Asm
open NaturalModel.SetModel.Real
open LcnfProof.Sim (Realizer)

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} {ρ : RParams} {R : Realizer} {ε : Atom ζ 0 → ZFSet.{u}}
  {η : Head ζ (.inductive Nat.sig)} {enc' : ℕ → LBTerm}

/-- At `AsmNat.enc` the code of `Nat` is `natZ`. -/
theorem natCode_enc : natCode.{u} enc = natZ.{u} := by
  unfold natCode natZ
  congr 1

@[simp] theorem asmZR_car (X : ZFSet.{u}) : (asmZR ρ R).car X = fst X := rfl

theorem car_app_forallER {n : Nat} {γ : Fin n → ZFSet.{u}} {A : Expr ζ 0 n}
    {B : Expr ζ 0 (n + 1)} {f x : ZFSet.{u}}
    (hf : f ∈ (asmZR ρ R).car (zden (asmZR ρ R) ε ![] γ (.forallE A B)))
    (hx : x ∈ (asmZR ρ R).car (zden (asmZR ρ R) ε ![] γ A)) :
    Aczel.app f x ∈ (asmZR ρ R).car (zden (asmZR ρ R) ε ![] (Fin.snoc γ x) B) := by
  change f ∈ fst (zpiR ρ R _ _) at hf
  rw [zpiR, fst_mkCode] at hf
  exact aczel_app_mem_pi' hf hx

/-- The minor premises of `Nat.rec` type the set-level recursor at every numeral. -/
theorem nat_minors_keyR (S : AsmNatAtoms ε η enc') {ls : Fin 0 → Level 0} {n : Nat}
    {γ : Fin n → ZFSet.{u}} {ps : Fin Nat.sig.nparams → Expr ζ 0 n}
    {ms : Fin Nat.sig.nsorts → Expr ζ 0 n}
    {mins : (s : Fin Nat.sig.nsorts) → Fin (Nat.sig.nctors s) → Expr ζ 0 n}
    (hmins : ∀ s c, ZDefeq (asmZR ρ R) ε ![] γ (mins s c) (mins s c)
      ((natBlock (ζ := ζ)).caseFnType η ls ps ms s c)) :
    ∀ m, natRecZ (zden (asmZR ρ R) ε ![] γ (mins 0 0)) (zden (asmZR ρ R) ε ![] γ (mins 0 1)) m ∈
      fst (Aczel.app (zden (asmZR ρ R) ε ![] γ (ms 0)) (NaturalModel.SetModel.numeral m)) := by
  have hm0t := (hmins 0 0).mem
  have hm1t : zden (asmZR ρ R) ε ![] γ (mins 0 1) ∈
      (asmZR ρ R).car (zden (asmZR ρ R) ε ![] γ (.forallE _ _)) := (hmins 0 1).mem
  simp! [Inductive.caseFnType, Inductive.caseTele, Inductive.caseType,
    Inductive.motiveResult, CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive,
    Ctor.targetIndex, natZeroCtor, natSuccCtor, Ctor.fieldTele, Ctor.ihTele,
    Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux, Ctor.recursiveFieldTeleAux, Ctx.ofTypes,
    Expr.apps_last, CtorSig.fieldParams, RecField.instantiatedType, Ctor.ihType,
    RecField.ihType, Ctx.pi, RecField.instantiatedIndices, RecField.instantiatedTelescope,
    Ctor.ihTypeWith, CtorSig.fieldOrdinary, CtorSig.fieldRecursive, S.zero] at hm0t
  have h1 : ∀ k y, y ∈ fst (Aczel.app (zden (asmZR ρ R) ε ![] γ (ms 0))
      (NaturalModel.SetModel.numeral k)) →
      Aczel.app (Aczel.app (zden (asmZR ρ R) ε ![] γ (mins 0 1))
        (NaturalModel.SetModel.numeral k)) y ∈
        fst (Aczel.app (zden (asmZR ρ R) ε ![] γ (ms 0))
          (NaturalModel.SetModel.numeral (k + 1))) := by
    intro k y hy
    have a := car_app_forallER hm1t (x := NaturalModel.SetModel.numeral k) (by
      natsimp
      rw [S.ind, natCode, fst_mkCode]
      exact numeral_mem_natSet k)
    have b := car_app_forallER a (x := y) (by natsimp; simpa [asmZR_car] using hy)
    natsimp at b
    simpa [S.succ, succZ, natOf_numeral, asmZR_car] using b
  intro m
  induction m with
  | zero => exact hm0t
  | succ k ih => exact h1 k _ ih

/-- **The rules of Metalean's `Nat` block hold in `asmZR ρ R`** for the atoms. -/
theorem zindRules_natR (S : AsmNatAtoms ε η enc') (ls : Fin 0 → Level 0) :
    ZIndRules (asmZR ρ R) ε ![] (natBlock (ζ := ζ)) η ls where
  ind := by
    intro n γ s ps₁ ps₂ is₁ is₂ hps his
    refine ⟨?_, ?_⟩
    · simp only [zden, S.ind]
    · show _ ∈ fst (zsort _)
      rw [zsort, fst_mkCode]
      simp only [zden, S.ind]
      exact natCode_mem _
  ctor := by
    intro n γ s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ hps hfds hrec
    obtain rfl := Fin.eq_zero s
    match c with
    | ⟨0, _⟩ =>
      have e₁ := S.zero 0 ls (fun p => zden (asmZR ρ R) ε ![] γ (ps₁ p))
        (fun f => zden (asmZR ρ R) ε ![] γ (fds₁ f)) (fun f => zden (asmZR ρ R) ε ![] γ (recFds₁ f))
      have e₂ := S.zero 0 ls (fun p => zden (asmZR ρ R) ε ![] γ (ps₂ p))
        (fun f => zden (asmZR ρ R) ε ![] γ (fds₂ f)) (fun f => zden (asmZR ρ R) ε ![] γ (recFds₂ f))
      refine ⟨?_, ?_⟩
      · simp only [zden]
        erw [e₁, e₂]
      · simp only [zden]
        erw [e₁]
        change _ ∈ fst (ε _)
        rw [S.ind, natCode, fst_mkCode]
        exact numeral_mem_natSet 0
    | ⟨1, _⟩ =>
      have hr := hrec ⟨0, Nat.zero_lt_one⟩
      have hr1 := hr.mem
      have he := hr.eq
      simp! [RecField.instantiatedType, RecField.instantiatedIndices,
        RecField.instantiatedTelescope, Ctx.pi, natSuccCtor, S.ind, natCode, fst_mkCode] at hr1
      have e₁ := S.succ 0 ls (fun p => zden (asmZR ρ R) ε ![] γ (ps₁ p))
        (fun f => zden (asmZR ρ R) ε ![] γ (fds₁ f)) (fun f => zden (asmZR ρ R) ε ![] γ (recFds₁ f))
      have e₂ := S.succ 0 ls (fun p => zden (asmZR ρ R) ε ![] γ (ps₂ p))
        (fun f => zden (asmZR ρ R) ε ![] γ (fds₂ f)) (fun f => zden (asmZR ρ R) ε ![] γ (recFds₂ f))
      refine ⟨?_, ?_⟩
      · simp only [zden]
        erw [e₁, e₂]
        simp only [he]
      · simp only [zden]
        erw [e₁]
        change _ ∈ fst (ε _)
        rw [S.ind, natCode, fst_mkCode]
        exact numeral_mem_natSet _
  recr := by
    intro n γ s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hall hps hms hmins his hmaj
    obtain rfl := Fin.eq_zero s
    have hj1 := hmaj.mem
    change zden _ ε ![] γ maj₁ ∈ fst (ε _) at hj1
    rw [S.ind, natCode, fst_mkCode] at hj1
    obtain ⟨m, hm⟩ := mem_natSet.mp hj1
    have h1 : zden (asmZR ρ R) ε ![] γ maj₁ = NaturalModel.SetModel.numeral m := hm.symm
    have e₁ : zden (asmZR ρ R) ε ![] γ maj₂ = NaturalModel.SetModel.numeral m := hmaj.eq.symm.trans h1
    have key := nat_minors_keyR S (fun s c => (hmins s c).trans (hmins s c).symm) m
    refine ⟨?_, ?_⟩
    · simp only [zden]
      rw [h1, e₁]
      erw [S.recr, S.recr]
      simp only [(hmins 0 0).eq, (hmins 0 1).eq]
    · simp only [zden]
      rw [h1]
      erw [S.recr]
      natsimp
      exact key
  iota := by
    intro n γ l ps ms mins s c fds recFds hall hps hms hmins hfds hrec
    obtain rfl := Fin.eq_zero s
    have key := nat_minors_keyR S hmins
    match c with
    | ⟨0, _⟩ =>
      refine ⟨?_, ?_⟩
      · simp only [Inductive.iotaLhs, Inductive.iotaRhs]
        natsimp
        erw [S.zero, S.recr]
        rfl
      · simp only [Inductive.iotaLhs, Inductive.iotaType]
        natsimp
        erw [S.zero, S.recr]
        exact key 0
    | ⟨1, _⟩ =>
      have hr := hrec ⟨0, Nat.zero_lt_one⟩
      have hr1 := hr.mem
      simp! [Ctor.recursiveFieldExpr, RecField.instantiatedType, RecField.instantiatedIndices,
        RecField.instantiatedTelescope, Ctx.pi, natSuccCtor, S.ind, natCode, fst_mkCode] at hr1
      obtain ⟨k, hk⟩ := mem_natSet.mp hr1
      have hk₁ : zden (asmZR ρ R) ε ![] γ (recFds ⟨0, Nat.zero_lt_one⟩) =
          NaturalModel.SetModel.numeral k := hk.symm
      have hc₁ : ∀ vps vfds, ε (.ctor η 0 1 ls vps vfds
          (fun x => zden (asmZR ρ R) ε ![] γ (recFds x))) =
            NaturalModel.SetModel.numeral (k + 1) := by
        intro vps vfds
        erw [S.succ]
        rw [succZ, hk₁, natOf_numeral]
      refine ⟨?_, ?_⟩
      · simp only [Inductive.iotaLhs, Inductive.iotaRhs]
        natsimp
        rw [hc₁]
        erw [S.recr]
        simp! [Inductive.iotaIHs, Ctor.iotaIH, RecField.iotaIH, Ctx.lam, Expr.applyBound,
          natSuccCtor_recursive]
        natsimp
        erw [hk₁, S.recr]
      · simp only [Inductive.iotaLhs, Inductive.iotaType]
        natsimp
        rw [hc₁]
        erw [S.recr]
        exact key (k + 1)
  etaStruct := by
    intro n γ s c ps is maj h
    have e := congrArg Fin.val ((h.ctor_unique ⟨0, Nat.zero_lt_two⟩).trans
      (h.ctor_unique ⟨1, Nat.one_lt_two⟩).symm)
    exact absurd e (by simp)

end AsmNat
