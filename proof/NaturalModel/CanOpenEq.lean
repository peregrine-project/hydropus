import NaturalModel.CanOpenQ
import Mathlib.Tactic.FinCases

open Metalean.OldSet

/-!
# `Eq.refl` and `Eq.rec` satisfy the gluing judgement

For an `Eq` head whose atoms are `CanEqAtoms`: the constructor `refl a : @Eq B a a` is realised
by the relation D2 (`a ≡ a : B`), `cr_eqCtor`. For the recursor (`cr_eqRecr`), the major premise
`h : @Eq B a b` is realised, which gives `a ≡ b : B` (`Defeq.ind_inj`); proof irrelevance rewrites
`h` to `refl a`, ι reduces the recursor to its minor premise, whose denotation is the
recursor's.
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} {η : Head ζ (.inductive Eq.sig)}

section NormalForms

variable {n : Nat} (η : Head ζ (.inductive Eq.sig)) (ls : Fin 1 → Level 0) (l : Level 0)
  (P : Fin 2 → Expr ζ 0 n) (M : Fin 1 → Expr ζ 0 n) (N : (s : Fin 1) → Fin 1 → Expr ζ 0 n)
  (I : Fin 1 → Expr ζ 0 n) (H : Expr ζ 0 n)

theorem eqB_paramType0 : (Eq.block (ζ := ζ)).paramType ls P 0 = .sort (ls 0) := by
  simp! [Inductive.paramType]

theorem eqB_paramType1 : (Eq.block (ζ := ζ)).paramType ls P 1 = P 0 := by
  simp! [Inductive.paramType]

theorem eqB_indexType : (Eq.block (ζ := ζ)).indexType ls 0 P I 0 = P 0 := by
  simp! [Inductive.indexType]
  rfl

theorem eqB_motiveType : (Eq.block (ζ := ζ)).motiveType η ls P l 0 =
    .forallE (P 0) (.forallE (.ind η 0 ls (fun i => (P i).wk) ![.var (Fin.last n)]) (.sort l)) := by
  simp! [Inductive.motiveType, Inductive.motiveTele, Inductive.indexTele, Ctx.substN, Tele.foldr]
  funext i; fin_cases i; rfl

/-- `Eq.refl` over the parameters `P`. -/
abbrev eqRefl : Expr ζ 0 n := .ctor η 0 0 ls P (fun i => i.elim0) (fun i => i.elim0)

theorem eqB_caseFnType : (Eq.block (ζ := ζ)).caseFnType η ls P M 0 0 =
    .app (.app (M 0) (P 1)) (eqRefl η ls P) := by
  simp! [Inductive.caseFnType, Inductive.caseTele, Inductive.caseType, Inductive.motiveResult,
        CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive, Ctor.targetIndex,
        Eq.ctorDecl, Ctor.fieldTele, Ctor.ihTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
        Ctor.recursiveFieldTeleAux, Ctx.ofTypes, Expr.apps_last, CtorSig.fieldParams]
  refine ⟨?_, ?_, ?_⟩
  · funext i; simp [CtorSig.caseParams, CtorSig.fieldParams]; rfl
  · funext i; exact i.elim0
  · funext i; exact i.elim0

theorem eqB_motiveResult (m : Expr ζ 0 n) :
    Inductive.motiveResult m I H = .app (.app m (I 0)) H := by
  simp! [Inductive.motiveResult, Expr.apps_last]

theorem eqB_targetIndex (fds : Fin (Eq.sig.ctors 0 0).nfields → Expr ζ 0 n) :
    ((Eq.block (ζ := ζ)).ctors 0 0).targetIndex ls P fds = ![P 1] := by
  funext i; fin_cases i; simp! [Ctor.targetIndex, Eq.ctorDecl]

theorem eqB_iotaType (fds : Fin (Eq.sig.ctors 0 0).nfields → Expr ζ 0 n)
    (rfds : Fin (Eq.sig.ctors 0 0).nrecFields → Expr ζ 0 n) :
    (Eq.block (ζ := ζ)).iotaType η ls P M 0 0 fds rfds =
      .app (.app (M 0) (P 1)) (.ctor η 0 0 ls P fds rfds) := by
  simp! [Inductive.iotaType, Inductive.motiveResult, Expr.apps_last, Ctor.targetIndex, Eq.ctorDecl]

theorem eqB_iotaLhs (u : Level 0) (fds : Fin (Eq.sig.ctors 0 0).nfields → Expr ζ 0 n)
    (rfds : Fin (Eq.sig.ctors 0 0).nrecFields → Expr ζ 0 n) :
    (Eq.block (ζ := ζ)).iotaLhs η ls u P M N 0 0 fds rfds =
      .recr η 0 ls u P M N ![P 1] (.ctor η 0 0 ls P fds rfds) := by
  simp! [Inductive.iotaLhs, Ctor.targetIndex, Eq.ctorDecl]
  funext i; fin_cases i; rfl

theorem eqB_iotaRhs (u : Level 0) (fds : Fin (Eq.sig.ctors 0 0).nfields → Expr ζ 0 n)
    (rfds : Fin (Eq.sig.ctors 0 0).nrecFields → Expr ζ 0 n) :
    (Eq.block (ζ := ζ)).iotaRhs η ls u P M N 0 0 fds rfds = N 0 0 := by
  simp! [Inductive.iotaRhs]

end NormalForms

theorem eqB_motiveBody_inst (η : Head ζ (.inductive Eq.sig)) (ls : Fin 1 → Level 0) (l : Level 0)
    (P : Fin 2 → Expr ζ 0 0) (x : Expr ζ 0 0) :
    (Expr.forallE (Expr.ind η 0 ls (fun i => (P i).wk) ![Expr.var (Fin.last 0)])
      (Expr.sort l)).inst x = .forallE (.ind η 0 ls P ![x]) (.sort l) := by
  simp [Expr.inst]
  constructor
  · funext i; rw [Expr.wk_subst_extend, Expr.subst_id]
  · funext i; fin_cases i; rfl

section Sound

variable (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E)
include hrule hE

/-- **`Eq.refl`.** -/
theorem cr_eqCtor (A : CanEqAtoms E ε η η) {n : Nat} {Γ : Ctx ζ 0 0 n} {ls : Fin 1 → Level 0}
    {ps₁ : Fin 2 → Expr ζ 0 n} {fds₁ recFds₁} {e₂ : Expr ζ 0 n}
    (D : E[Γ] ⊢ .ctor η 0 0 ls ps₁ fds₁ recFds₁ ≡ e₂ : .ind η 0 ls ps₁ ![ps₁ 1])
    (dp : E[Γ] ⊢ ps₁ 1 : ps₁ 0) :
    CJ E ε Γ (.ctor η 0 0 ls ps₁ fds₁ recFds₁) (.ind η 0 ls ps₁ ![ps₁ 1]) ∧
      CJ E ε Γ e₂ (.ind η 0 ls ps₁ ![ps₁ 1]) := by
  have left : CJ E ε Γ (.ctor η 0 0 ls ps₁ fds₁ recFds₁) (.ind η 0 ls ps₁ ![ps₁ 1]) := by
    intro γ σ hγ hσ hC
    have Ds := Defeq.substitution hσ D
    have hmem := cmem hrule hE D.left γ hγ
    change _ ∈ fst (ε (.ind η 0 ls _ _)) at hmem
    change RelC (ε (.ind η 0 ls _ _)) _ _
    rw [A.ind, eqCodeC, fst_mkCodeC] at hmem
    rw [A.ind, eqCodeC, relC_mkCodeC]
    obtain ⟨u, hu⟩ := Ds.regular
    have heq : (Expr.ind η 0 ls ps₁ ![ps₁ 1]).subst σ =
        eqTy η (ls 0) ((ps₁ 0).subst σ) ((ps₁ 1).subst σ) ((ps₁ 1).subst σ) := by
      simp only [Expr.subst, eqTy]
      congr 1
      · funext i; fin_cases i; rfl
      · funext i; fin_cases i <;> rfl
      · funext i; fin_cases i; rfl
    refine ⟨hmem, Ds.left, ls 0, _, _, _, ?_, Defeq.substitution hσ dp⟩
    rw [← heq]
    exact TypeEq.ofDefEq hu
  exact ⟨left, cr_expand hrule hE D.symm left⟩

omit hrule in
/-- From a realizer of `@Eq` at a closed type `≡ @Eq B₀ a₀ b₀` with `a₀ ≡ b₀`: the arguments
are `≡`. -/
theorem eq_reflect_core {ls : Fin 1 → Level 0} {P : Fin 2 → Expr ζ 0 0} {I : Fin 1 → Expr ζ 0 0}
    {l' : Level 0} {B₀ a₀ b₀ : Expr ζ 0 0} {k : Level 0}
    (hInd : E[.nil] ⊢ Expr.ind η 0 ls P I : .sort k)
    (hT : E[.nil] ⊢ Expr.ind η 0 ls P I ≡ eqTy η l' B₀ a₀ b₀ typ) (hab : E[.nil] ⊢ a₀ ≡ b₀ : B₀)
    (ha : E[.nil] ⊢ P 1 : P 0) : E[.nil] ⊢ P 1 ≡ I 0 : P 0 := by
  have hT' := typeEq_defeq hE hT hInd
  obtain ⟨_, _, _, _, hsk⟩ := Metalean.Defeq.ind_inv hT'.left
  obtain ⟨-, hps, his⟩ := Defeq.ind_inj hE ctxWF_nil (TypeEq.conv hsk hT')
  have h1 := hps 1
  have h2 := his 0
  change E[.nil] ⊢ P 1 ≡ a₀ : _ at h1
  change E[.nil] ⊢ I 0 ≡ b₀ : _ at h2
  have h1' : E[.nil] ⊢ P 1 ≡ a₀ : P 0 := TypeEq.conv (Defeq.uniqTy hE ctxWF_nil h1.left ha) h1
  have hab' : E[.nil] ⊢ a₀ ≡ b₀ : P 0 :=
    TypeEq.conv (Defeq.uniqTy hE ctxWF_nil hab.left h1'.right) hab
  have h2' : E[.nil] ⊢ I 0 ≡ b₀ : P 0 :=
    TypeEq.conv (Defeq.uniqTy hE ctxWF_nil h2.right hab'.right) h2
  exact (h1'.trans hab').trans h2'.symm

/-- **`Eq.rec`** (D7). -/
theorem cr_eqRecr (A : CanEqAtoms E ε η η) (hB : (E.get η).block = Eq.block) {n : Nat}
    {Γ : Ctx ζ 0 0 n} {ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂}
    (hall : (E.get η).block.RecAllowed l)
    (dps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (dms : ∀ s, E[Γ] ⊢ ms₁ s ≡ ms₂ s : (E.get η).block.motiveType η ls ps₁ l s)
    (dmins : ∀ s c, E[Γ] ⊢ mins₁ s c ≡ mins₂ s c : (E.get η).block.caseFnType η ls ps₁ ms₁ s c)
    (dis : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls 0 ps₁ is₁ i)
    (dmaj : E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η 0 ls ps₁ is₁)
    (dres : E[Γ] ⊢ Inductive.motiveResult (ms₁ 0) is₁ maj₁ ≡
      Inductive.motiveResult (ms₂ 0) is₂ maj₂ : .sort l)
    (imins : CJ E ε Γ (mins₁ 0 0) ((E.get η).block.caseFnType η ls ps₁ ms₁ 0 0))
    (imaj : CJ E ε Γ maj₁ (.ind η 0 ls ps₁ is₁)) :
    CJ E ε Γ (.recr η 0 ls l ps₁ ms₁ mins₁ is₁ maj₁) (Inductive.motiveResult (ms₁ 0) is₁ maj₁) ∧
      CJ E ε Γ (.recr η 0 ls l ps₂ ms₂ mins₂ is₂ maj₂)
        (Inductive.motiveResult (ms₁ 0) is₁ maj₁) := by
  have D := Defeq.recrDF hall dps dms dmins dis dmaj dres
  have left : CJ E ε Γ (.recr η 0 ls l ps₁ ms₁ mins₁ is₁ maj₁)
      (Inductive.motiveResult (ms₁ 0) is₁ maj₁) := by
    intro γ σ hγ hσ hC
    -- closed premises
    have cps : ∀ p, E[.nil] ⊢ (ps₁ p).subst σ :
        (E.get η).block.paramType ls (fun i => (ps₁ i).subst σ) p := fun p => by
      have := (Defeq.substitution hσ (dps p)).left
      rwa [Inductive.paramType_subst] at this
    have cms : ∀ s, E[.nil] ⊢ (ms₁ s).subst σ :
        (E.get η).block.motiveType η ls (fun i => (ps₁ i).subst σ) l s := fun s => by
      have := (Defeq.substitution hσ (dms s)).left
      rwa [Inductive.motiveType_subst] at this
    have cmins : ∀ s c, E[.nil] ⊢ (mins₁ s c).subst σ :
        (E.get η).block.caseFnType η ls (fun i => (ps₁ i).subst σ)
          (fun s => (ms₁ s).subst σ) s c := fun s c => by
      have := (Defeq.substitution hσ (dmins s c)).left
      rwa [Inductive.caseFnType_subst] at this
    have cmaj : E[.nil] ⊢ maj₁.subst σ :
        .ind η 0 ls (fun i => (ps₁ i).subst σ) (fun i => (is₁ i).subst σ) :=
      (Defeq.substitution hσ dmaj).left
    have hP1 : E[.nil] ⊢ (ps₁ 1).subst σ : (ps₁ 0).subst σ := by
      have := cps 1; rwa [hB, eqB_paramType1] at this
    -- the major premise is realised
    have rmaj := imaj γ σ hγ hσ hC
    change RelC (ε (.ind η 0 ls _ _)) _ _ at rmaj
    rw [A.ind, eqCodeC, relC_mkCodeC] at rmaj
    obtain ⟨hmem, -, l', B₀, a₀, b₀, hT, hab⟩ := rmaj
    obtain ⟨hxy, hpf⟩ := mem_eqCar.mp hmem
    obtain ⟨k, hk⟩ := cmaj.regular
    have hPI : E[.nil] ⊢ (ps₁ 1).subst σ ≡ (is₁ 0).subst σ : (ps₁ 0).subst σ :=
      eq_reflect_core hE hk hT hab hP1
    -- `Eq.refl` at the parameters
    have hrefl : E[.nil] ⊢ eqRefl η ls (fun i => (ps₁ i).subst σ) :
        .ind η 0 ls (fun i => (ps₁ i).subst σ) ![(ps₁ 1).subst σ] := by
      have hind : E[.nil] ⊢ Expr.ind η 0 ls (fun i => (ps₁ i).subst σ)
          (((E.get η).block.ctors 0 0).targetIndex ls (fun i => (ps₁ i).subst σ)
            (fun i => i.elim0)) : .sort (E.get η).block.level{ls} := by
        refine Defeq.indDF cps (fun i => ?_)
        rw [hB, eqB_targetIndex]
        obtain rfl := Fin.eq_zero i
        rw [eqB_indexType]
        exact hP1
      have d := Defeq.ctorDF (η := η) (s := 0) (c := 0) (fds₁ := fun i => i.elim0)
        (fds₂ := fun i => i.elim0) (recFds₁ := fun i => i.elim0) (recFds₂ := fun i => i.elim0)
        (fieldLevels := fun i => i.elim0) (recFieldLevels := fun i => i.elim0)
        cps (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0) hind
      rw [hB, eqB_targetIndex] at d
      exact d
    have hI : (fun i => (is₁ i).subst σ) = ![(is₁ 0).subst σ] := by
      funext i; obtain rfl := Fin.eq_zero i; rfl
    have hIdx : E[.nil] ⊢ Expr.ind η 0 ls (fun i => (ps₁ i).subst σ) ![(ps₁ 1).subst σ] ≡
        .ind η 0 ls (fun i => (ps₁ i).subst σ) (fun i => (is₁ i).subst σ) :
          .sort (E.get η).block.level{ls} := by
      refine Defeq.indDF cps (fun i => ?_)
      rw [hB]
      obtain rfl := Fin.eq_zero i
      rw [eqB_indexType]
      exact hPI
    have hreflI := TypeEq.conv (TypeEq.ofDefEq hIdx) hrefl
    have hprop : E[.nil] ⊢ Expr.ind η 0 ls (fun i => (ps₁ i).subst σ)
        (fun i => (is₁ i).subst σ) : .prop := by
      have := hIdx.right
      rw [hB] at this
      simpa! using this
    have hHr := Defeq.proofIrrel hprop cmaj hreflI
    -- congruence of the motive
    have hM0 := cms 0
    rw [hB, eqB_motiveType] at hM0
    obtain ⟨u, hu⟩ := hM0.regular
    obtain ⟨⟨u₁, hP0⟩, ⟨u₂, ht'⟩⟩ := Defeq.forallE_inv hu
    have A1 := Defeq.appDF hP0 ht' hM0 hPI.symm (Defeq.inst_congr ht' hPI.symm)
    rw [eqB_motiveBody_inst] at A1
    rw [hI] at hprop hHr
    have A2 := Defeq.appDF hprop .sortDF A1 hHr .sortDF
    change E[.nil] ⊢ _ ≡ _ : .sort l at A2
    -- the major premise rewritten to `refl`, then ι
    have Dr := Defeq.recrDF (η := η) (s := 0) (is₁ := ![(is₁ 0).subst σ])
      (is₂ := ![(ps₁ 1).subst σ]) hall cps cms cmins
      (fun i => by
        rw [hB]
        obtain rfl := Fin.eq_zero i
        rw [eqB_indexType]
        exact hPI.symm) hHr
      (by rw [eqB_motiveResult, eqB_motiveResult]; exact A2)
    rw [eqB_motiveResult] at Dr
    have hN := cmins 0 0
    rw [hB, eqB_caseFnType] at hN
    have Diota := Defeq.iota (η := η) (s := 0) (c := 0) (fds := fun i => i.elim0)
      (recFds := fun i => i.elim0)
      (by rw [hB]; exact Or.inl ⟨rfl, fun _ _ _ => Subsingleton.elim _ _, fun _ _ => rfl,
        fun _ _ => .inr ⟨rfl, rfl⟩, fun _ _ f => Fin.elim0 f⟩)
      cps cms cmins (fun f => f.elim0) (fun f => f.elim0)
      (by rw [hB, eqB_iotaType]; exact A2.right)
      (by rw [hB, eqB_iotaLhs, eqB_iotaType]; exact TypeEq.conv (TypeEq.ofDefEq A2) Dr.right)
      (by rw [hB, eqB_iotaRhs, eqB_iotaType]; exact hN)
    rw [hB, eqB_iotaLhs, eqB_iotaRhs, eqB_iotaType] at Diota
    have chain := (TypeEq.conv (TypeEq.ofDefEq A2) Dr).trans Diota
    -- the denotation
    have hsem1 : cden E ε γ (.recr η 0 ls l ps₁ ms₁ mins₁ is₁ maj₁) = cden E ε γ (mins₁ 0 0) := by
      change ε (.recr η 0 ls l _ _ _ _ _) = _
      rw [A.recr]
    have hsem2 : cden E ε γ ((E.get η).block.caseFnType η ls ps₁ ms₁ 0 0) =
        cden E ε γ (Inductive.motiveResult (ms₁ 0) is₁ maj₁) := by
      rw [hB, eqB_caseFnType, eqB_motiveResult]
      change Aczel.app (Aczel.app (cden E ε γ (ms₁ 0)) (cden E ε γ (ps₁ 1)))
          (ε (.ctor η 0 0 ls _ _ _)) =
        Aczel.app (Aczel.app (cden E ε γ (ms₁ 0)) (cden E ε γ (is₁ 0))) (cden E ε γ maj₁)
      rw [A.ctor, hpf]
      exact congrArg (fun x => Aczel.app (Aczel.app (cden E ε γ (ms₁ 0)) x) proof) hxy
    have rm := imins γ σ hγ hσ hC
    obtain ⟨u0, hu0⟩ := (dmins 0 0).regular
    have hVC := den_mem_VC hrule hE hu0 hγ
    rw [hsem1, ← hsem2]
    obtain ⟨-, hcl⟩ := (sat_of_mem_VC E hVC) _ _ _ rm
    refine hcl _ _ ?_ ?_
    · rw [Inductive.caseFnType_subst, Inductive.motiveResult_subst, hB, eqB_caseFnType,
        eqB_motiveResult]
      exact TypeEq.ofDefEq A2.symm
    · rw [Inductive.caseFnType_subst, hB, eqB_caseFnType]
      change E[.nil] ⊢ (mins₁ 0 0).subst σ ≡ Expr.recr η 0 ls l (fun i => (ps₁ i).subst σ)
        (fun s => (ms₁ s).subst σ) (fun s c => (mins₁ s c).subst σ) (fun i => (is₁ i).subst σ)
        (maj₁.subst σ) : _
      rw [hI]
      exact chain.symm
  exact ⟨left, cr_expand hrule hE D.symm left⟩

end Sound

end NaturalModel.Can
