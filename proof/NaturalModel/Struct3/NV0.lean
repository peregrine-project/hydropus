import NaturalModel.Struct3.FundOpen
import NaturalModel.Struct3.AsmInst
import EraseProof.Test.NV1Model
import EraseProof.Test.NV1Run

open Metalean.OldSet

/-!
# The λ□ environment of the block `inductive B | f | t`

`lenvB`: the λ□ global environment that declares the one inductive `B`, with the body `bodyB` of
`EraseProof.Test.NV1`.
-/

namespace NaturalModel.Struct3.NV0

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)

universe u

/-- The λ□ environment with the block `B`. -/
def lenvB : GlobalDeclarations := [(mutualBlockKername [`B], .inductiveDecl ⟨.finite, 0, [bodyB]⟩)]

/-- The evaluation parameters of NV-0. -/
def ρB : RParams := ⟨defaultFlags, lenvB, fun _ _ => .box, fun _ _ => .box⟩

theorem final_ctorB (c : Nat) (hc : c = 0 ∨ c = 1) : Final ρB (.construct iidB c List.nil) := by
  have ha : LBEval ρB.fl ρB.lenv (.construct iidB c List.nil) (.construct iidB c List.nil) := by
    rcases hc with rfl | rfl <;> exact .atom rfl
  exact ⟨ha, fun w hw => Test.LBEval.deterministic hw ha⟩

/-- The erasure of the heads of `E1`: constructors become `construct`. -/
def Ep1 : ErParams ζ1 where
  cst _ := .box
  ctor _ _ c args := .construct iidB c args
  recr _ _ _ _ := .box

theorem closednL_of {k : Nat} : ∀ args : List LBTerm, (∀ a ∈ args, closedn k a = true) →
    closednL k args = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [closednL, Bool.and_eq_true]
    exact ⟨h a List.mem_cons_self, closednL_of as fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem hc1 : Ep1.Closed where
  cst _ := rfl
  ctor _ _ _ _ args h := closednL_of args h
  recr _ _ _ _ _ _ _ := rfl

/-- Only constructors may be used outside proofs. -/
def A1 : Allow ζ1 := ⟨fun _ => False, fun _ => True, fun _ => False, fun _ => False⟩

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  (hΛ : Cardinal.lift.{u} (Cardinal.mk LBTerm) < κ 0)

/-- The model. -/
noncomputable abbrev MB : StructModel.{u} := asmTower κ hm hi hΛ (kleene.{u} ρB)

/-- Its assembly structure. -/
noncomputable abbrev SB : AsmStruct (MB hm hi hΛ) (kleene.{u} ρB) :=
  asmTowerStruct hm hi hΛ (kleene.{u} ρB)

/-- The interpretation of blocks: codes of small types have the relation `Val ρB`. -/
noncomputable abbrev IndB : IndInterp (MB hm hi hΛ) := asmInd hm hi hΛ (kleene.{u} ρB) (Val ρB)

/-- The head values of `E1`. -/
noncomputable def H1 : HeadSem ζ1 (MB hm hi hΛ) :=
  (HeadSem.trivial .nil (MB hm hi hΛ)).snoc (sig := .inductive bSig)
    ((IndB hm hi hΛ).sem Env.nil (HeadSem.trivial .nil (MB hm hi hΛ)) bBlock)

theorem hM1 : Models (asmQuot hm hi hΛ (kleene.{u} ρB)) (IndB hm hi hΛ) E1 (H1 hm hi hΛ) :=
  Models.nil.ind

theorem HS1 : HeadSound E1 (MB hm hi hΛ) (H1 hm hi hΛ) ν0 :=
  headSound_of_ok wf1 ((hM1 hm hi hΛ).ok wf1) ν0

/-- The code of `B` is a code of a small type, with the relation `Val ρB`. -/
theorem decode_indB {n : Nat} {Γ : Ctx ζ1 0 0 n} (hΓ : E1[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin bSig.nlevels → Level 0} {ps : Fin bSig.nparams → Expr ζ1 0 n}
    {is : Fin (bSig.nindices s) → Expr ζ1 0 n} {γ : Fin n → (MB hm hi hΛ).Obj}
    (hγ : CtxVal E1 (MB hm hi hΛ) (H1 hm hi hΛ) ν0 Γ γ) :
    ∃ c : (MB hm hi hΛ).U 1,
      (MB hm hi hΛ).decode (den E1 (MB hm hi hΛ) (H1 hm hi hΛ) ν0 Γ (.ind ηB1 s ls ps is) γ) =
        ⟨1, c⟩ ∧ ∀ y w, (SB hm hi hΛ).Rel c y w ↔ Val ρB w := by
  have hind : E1[Γ] ⊢ .ind ηB1 s ls ps is : .sort (.succ .zero) := indB_typed hb1
  have m := (snd wf1 (HS1 hm hi hΛ) hΓ hind hγ).2
  rw [den_sort, mem_sortVal_iff] at m
  obtain ⟨c0, hc0⟩ := m
  have e : den E1 (MB hm hi hΛ) (H1 hm hi hΛ) ν0 Γ (.ind ηB1 s ls ps is) γ =
      Block.indVal Env.nil (MB hm hi hΛ) (HeadSem.trivial .nil (MB hm hi hΛ)) bBlock
        (fun i => (ls i).eval ν0) (fun p => den E1 (MB hm hi hΛ) (H1 hm hi hΛ) ν0 Γ (ps p) γ)
        (asmSmall hm hi hΛ (kleene.{u} ρB) (Val ρB)) s
        (fun i => den E1 (MB hm hi hΛ) (H1 hm hi hΛ) ν0 Γ (is i) γ) := by
    rw [den_ind]; rfl
  rw [e] at hc0 ⊢
  unfold Block.indVal at hc0 ⊢
  simp only [bBlock, Level.eval_succ, Level.eval_zero] at hc0 ⊢
  split_ifs at hc0 ⊢ with h
  · exact ⟨_, StructModel.decode_tyVal _ _, rel_code hm hi hΛ (kleene.{u} ρB) (Val ρB) h⟩
  · rw [ModelCore.tyVal_eq] at hc0
    cases hc0

theorem erS_ctorB {n : Nat} {Γ : Ctx ζ1 0 0 n} (hΓ : E1[Γ] ⊢ ok) {s : Fin 1}
    {c : Fin (bSig.nctors s)} {ls : Fin bSig.nlevels → Level 0}
    {ps : Fin bSig.nparams → Expr ζ1 0 n} {fds : Fin (bSig.ctors s c).nfields → Expr ζ1 0 n}
    {recFds : Fin (bSig.ctors s c).nrecFields → Expr ζ1 0 n} :
    erS Ep1 (canonPf E1) Γ (.ctor ηB1 s c ls ps fds recFds) = .construct iidB c.val List.nil := by
  have hty : E1[Γ] ⊢ .ctor ηB1 s c ls ps fds recFds : .ind ηB1 s ls ps Fin.elim0 :=
    ctorB_typed hb1
  have hp : canonPf E1 Γ (.ctor ηB1 s c ls ps fds recFds) = false := by
    have := ((canonPf_ok wf1) Γ _ _ _ hΓ hty (indB_typed hb1)).not.2 (by simp)
    simpa using this
  rw [erS, boxIf_of_not hp]
  simp [Ep1]

/-- A constructor of `B` is realised by its erasure. -/
theorem real_ctorB {n : Nat} {Γ : Ctx ζ1 0 0 n} (hΓ : E1[Γ] ⊢ ok) {s : Fin 1}
    {c : Fin (bSig.nctors s)} {ls : Fin bSig.nlevels → Level 0}
    {ps : Fin bSig.nparams → Expr ζ1 0 n} {fds : Fin (bSig.ctors s c).nfields → Expr ζ1 0 n}
    {recFds : Fin (bSig.ctors s c).nrecFields → Expr ζ1 0 n}
    {is : Fin (bSig.nindices s) → Expr ζ1 0 n} :
    Real E1 (H1 hm hi hΛ) (SB hm hi hΛ) Ep1 (canonPf E1) Γ (.ctor ηB1 s c ls ps fds recFds)
      (.ind ηB1 s ls ps is) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hty : E1[Γ] ⊢ .ctor ηB1 s c ls ps fds recFds : .ind ηB1 s ls ps is := ctorB_typed hb1
  have hc : c.val = 0 ∨ c.val = 1 := by
    have h := c.isLt; simp only [bSig] at h; omega
  have hv : Val ρB (.construct iidB c.val List.nil) := ⟨final_ctorB c.val hc, rfl⟩
  rw [erS_ctorB hΓ, substl_closed _ _ rfl]
  obtain ⟨c', hdec, hrel⟩ := decode_indB hm hi hΛ hΓ (is := is) (ls := ls) (ps := ps) hγ
  refine compR_val ρB hv ?_
  have hmem := (snd wf1 (HS1 hm hi hΛ) hΓ hty hγ).2
  rw [hdec] at hmem ⊢
  obtain ⟨x, hx⟩ := hmem
  exact ⟨x, hx, (hrel x _).2 hv⟩

theorem oc_ctor_B {n : Nat} {Γ : Ctx ζ1 0 0 n} {ι : IndSig} {η : Head ζ1 (.inductive ι)}
    {s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂}
    (_ : E1[Γ] ⊢ .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ :
      .ind η s ls ps₁ (((E1.get η).block.ctors s c).targetIndex ls ps₁ fds₁)) :
    FT E1 (H1 hm hi hΛ) (SB hm hi hΛ) Ep1 (canonPf E1) A1 Γ (.ctor η s c ls ps₁ fds₁ recFds₁)
      (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (((E1.get η).block.ctors s c).targetIndex ls ps₁ fds₁)) := by
  intro hΓ
  cases η with
  | here =>
    obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
    exact ⟨fun _ => real_ctorB hm hi hΛ hΓ, fun _ => real_ctorB hm hi hΛ hΓ⟩
  | there η => nomatch η

/-- **`OpenCases` on NV-0.** -/
theorem OC1 : OpenCases E1 (H1 hm hi hΛ) (SB hm hi hΛ) Ep1 (canonPf E1) A1 :=
  openCases_restricted (fun _ h => h) (fun _ h => h) (fun _ h => h) wf1 (HS1 hm hi hΛ)
    (canonPf_ok wf1) (fun hd _ _ _ _ _ => oc_ctor_B hm hi hΛ hd)

theorem uses_mT : Uses (canonPf E1) A1 Ctx.nil (mT ηB1 : Expr ζ1 0 0) := by
  unfold mT
  rw [Uses]
  exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

/-- **The fundamental theorem on NV-0**, all its hypotheses discharged: the erasure of `B.t`
realises `⟦B.t⟧` at `⟦B⟧`. -/
theorem nv0_real : Real E1 (H1 hm hi hΛ) (SB hm hi hΛ) Ep1 (canonPf E1) Ctx.nil
    (mT ηB1) (mB ηB1) :=
  ((real_fundamental wf1 (HS1 hm hi hΛ) (canonPf_ok wf1) hc1 (OC1 hm hi hΛ)
    (ctorB_typed hb1)) .nil).1 uses_mT

/-- The erasure of `B.t` is `construct iidB 1 []`. -/
theorem nv0_erase : erS Ep1 (canonPf E1) Ctx.nil (mT ηB1 : Expr ζ1 0 0) = .construct iidB 1 List.nil :=
  erS_ctorB .nil

/-- **NV-0 in total correctness**: the erasure of `B.t` evaluates, and every result is a closed
final value realising the value of `B.t` in the assembly tower. -/
theorem nv0_eval :
    (∃ w, Ev ρB (erS Ep1 (canonPf E1) Ctx.nil (mT ηB1 : Expr ζ1 0 0)) w) ∧
      ∀ w, Ev ρB (erS Ep1 (canonPf E1) Ctx.nil (mT ηB1 : Expr ζ1 0 0)) w → Val ρB w ∧
        (SB hm hi hΛ).RelO ((MB hm hi hΛ).decode
          (den E1 (MB hm hi hΛ) (H1 hm hi hΛ) ν0 Ctx.nil (mB ηB1) Fin.elim0))
          (den E1 (MB hm hi hΛ) (H1 hm hi hΛ) ν0 Ctx.nil (mT ηB1) Fin.elim0) w :=
  nv0_real hm hi hΛ Fin.elim0 List.nil rfl

end NaturalModel.Struct3.NV0
