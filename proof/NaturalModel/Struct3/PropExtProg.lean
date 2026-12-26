import NaturalModel.Struct3.BlockB

/-!
# Non-vacuity with `propext` in an erased position

The environment `EQ`: `Eq`, `Iff`, the axiom `propext`, and the block `B`. The program
`tP := (fun (h : propextType) => B.t) propext`: its closure declares `propext`, which occurs as
the argument of the application, a proof, hence erased. In the assembly tower:

* `mQ`: a model of `EQ` (the rules, `propext_valid` for the axiom), `HSQ : HeadSound`;
* `A2`: only `B`'s constructors outside proofs; the constant `propext` is used only where the
  oracle erases it (`uses_tP`);
* `prog_real`: the erasure of `tP` realises its value at `B`; `prog_erase`: the erasure is
  `(λ. construct iidB 1 []) □`; `prog_eval`: it evaluates to `construct iidB 1 []`.

No realizer of `propext` is needed. Hypotheses left: the tower and `hΛ`.
-/

namespace NaturalModel.Struct3.PropExtProg

open Metalean Metalean.StructSemantics Metalean.ClassicalEnv EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed ev_app_lambda final_box)
open NaturalModel.Struct3.NV0 (ρB final_ctorB MB SB IndB)
open NaturalModel.Struct3.BlockB (HB hbB)

universe u

abbrev ζQ1 : Sigs := Sigs.nil.snoc (.inductive Eq.sig)
abbrev ζQ2 : Sigs := ζQ1.snoc (.inductive Iff.sig)
abbrev ζQ3 : Sigs := ζQ2.snoc (.const .axiom 0)
abbrev ζQ : Sigs := ζQ3.snoc (.inductive bSig)
abbrev EQ1 : Env ζQ1 := Env.nil.snoc (.inductive Eq.block)
abbrev EQ2 : Env ζQ2 := EQ1.snoc (.inductive Iff.block)
abbrev EQ3 : Env ζQ3 := EQ2.snoc (.axiom (propextType Head.here.there Head.here))
abbrev EQ : Env ζQ := EQ3.snoc (.inductive bBlock)

abbrev ηpe : Head ζQ (.const .axiom 0) := Head.here.there
abbrev ηeqQ : Head ζQ (.inductive Eq.sig) := Head.here.there.there.there
abbrev ηiffQ : Head ζQ (.inductive Iff.sig) := Head.here.there.there
abbrev ηBQ : Head ζQ (.inductive bSig) := Head.here

theorem heq2 : (EQ2.get Head.here.there).block = Eq.block := by simp! [Env.get, Entry.block]
theorem hiff2 : (EQ2.get Head.here).block = Iff.block := by simp! [Env.get, Entry.block]
theorem heqQ : (EQ.get ηeqQ).block = Eq.block := by simp! [Env.get, Entry.block]
theorem hiffQ : (EQ.get ηiffQ).block = Iff.block := by simp! [Env.get, Entry.block]

theorem wfQ2 : EnvWF EQ2 := .snoc (.snoc .nil (.inductive (Eq.wf _))) (.inductive (Iff.wf _))
theorem wfQ3 : EnvWF EQ3 := .snoc wfQ2 (.axiom (propextType_isType heq2 hiff2))
theorem wfQ : EnvWF EQ := .snoc wfQ3 (.inductive (bBlock_wf _))

theorem constType_pe : (EQ.get ηpe).constType = propextType ηeqQ ηiffQ := by
  simp! [Env.get, Entry.constType, propextType, Expr.map, Head.map]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

/-- `propext`'s type is a proposition: a typing at an explicit level. -/
theorem propextType_typed :
    EQ[.nil] ⊢ propextType ηeqQ ηiffQ : .sort (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax .zero .zero))) := by
  let Γ₁ : Ctx ζQ 0 0 2 := #t[.prop, .prop]
  have hi : EQ[Γ₁] ⊢ .ind ηiffQ 0 ![] ![#0, #1] ![] : .prop := by
    suffices h : EQ[Γ₁] ⊢ .ind ηiffQ 0 ![] ![#0, #1] ![] :
        .sort (EQ.get ηiffQ).block.level{(![] : Fin 0 → Level 0)} by
      simpa [hiffQ, Iff.block] using h
    apply Defeq.indDF
    · intro p
      fin_cases p
      · rw [hiffQ]
        exact .var .sortDF
      · rw [hiffQ]
        exact .var .sortDF
    · exact fun i => Fin.elim0 i
  let Γ₂ := Γ₁.snoc (.ind ηiffQ 0 ![] ![#0, #1] ![])
  have he : EQ[Γ₂] ⊢ .ind ηeqQ 0 (fun _ => .succ .zero) ![.prop, #0] ![#1] : .prop := by
    suffices h : EQ[Γ₂] ⊢ .ind ηeqQ 0 (fun _ => .succ .zero) ![.prop, #0] ![#1] :
        .sort (EQ.get ηeqQ).block.level{fun _ : Fin 1 => (Level.succ .zero : Level 0)} by
      simpa [heqQ, Eq.block] using h
    apply Defeq.indDF
    · intro p
      fin_cases p
      · rw [heqQ]
        exact .sortDF
      · rw [heqQ]
        exact .var .sortDF
    · intro i
      fin_cases i
      rw [heqQ]
      exact .var .sortDF
  exact .forallEDF .sortDF
    (.forallEDF .sortDF (.forallEDF hi he he) (.forallEDF hi he he))
    (.forallEDF .sortDF (.forallEDF hi he he) (.forallEDF hi he he))

/-- The program's type: `propext`'s type. -/
abbrev PT : Expr ζQ 0 0 := propextType ηeqQ ηiffQ

/-- **The program**: `(fun (h : PT) => B.t) propext`. -/
def tP : Expr ζQ 0 0 := .app (.lam PT (mT ηBQ)) (.const ηpe Fin.elim0)

theorem constType_pe' :
    ((EQ.get ηpe).constType{(Fin.elim0 : Fin 0 → Level 0)}.wkClosed : Expr ζQ 0 0) = PT := by
  have e0 : (Fin.elim0 : Param 0 → Level 0) = Level.param := funext fun i => i.elim0
  rw [e0, Expr.instL_param, constType_pe]
  rfl

theorem const_typed : EQ[.nil] ⊢ .const ηpe Fin.elim0 : PT := by
  obtain ⟨l, h⟩ := EntryWF.constType (Γ := (Ctx.nil : Ctx ζQ 0 0 0)) (wfQ.entryWF ηpe)
    (Fin.elim0 : Fin 0 → Level 0)
  have h' := Defeq.constDF (Γ := (Ctx.nil : Ctx ζQ 0 0 0)) (ls := Fin.elim0) h
  rwa [constType_pe'] at h'

theorem mB_inst (a : Expr ζQ 0 0) :
    (Expr.ind ηBQ 0 Fin.elim0 Fin.elim0 Fin.elim0 : Expr ζQ 0 1).inst a = mB ηBQ := by
  simp [mB, Expr.inst, Expr.subst]

theorem hbQ : (EQ.get ηBQ).block = bBlock := hbB EQ3

theorem lam_typed : EQ[.nil] ⊢ .lam PT (mT ηBQ) : .forallE PT (mB ηBQ) :=
  .lamDF propextType_typed (indB_typed hbQ) (indB_typed hbQ) (ctorB_typed hbQ) (ctorB_typed hbQ)

theorem tP_typed : EQ[.nil] ⊢ tP : mB ηBQ := by
  have h := Defeq.appDF propextType_typed (indB_typed hbQ) lam_typed const_typed
    (by rw [mB_inst]; exact indB_typed hbQ)
  rwa [mB_inst] at h

/-! ## The model -/

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  (hΛ : Cardinal.lift.{u} (Cardinal.mk LBTerm) < κ 0)

noncomputable def HQ1 : HeadSem ζQ1 (MB hm hi hΛ) :=
  (HeadSem.trivial .nil (MB hm hi hΛ)).snoc (sig := .inductive Eq.sig)
    ((IndB hm hi hΛ).sem Env.nil (HeadSem.trivial .nil (MB hm hi hΛ)) Eq.block)

noncomputable def HQ2 : HeadSem ζQ2 (MB hm hi hΛ) :=
  (HQ1 hm hi hΛ).snoc (sig := .inductive Iff.sig) ((IndB hm hi hΛ).sem EQ1 (HQ1 hm hi hΛ) Iff.block)

noncomputable def HQ3 : HeadSem ζQ3 (MB hm hi hΛ) :=
  (HQ2 hm hi hΛ).snoc (sig := .const .axiom 0) (fun _ => none)

/-- The head values of `EQ`. -/
noncomputable abbrev HQ : HeadSem ζQ (MB hm hi hΛ) := HB hm hi hΛ EQ3 (HQ3 hm hi hΛ)

theorem mQ2 : Models (asmQuot hm hi hΛ (kleene.{u} ρB)) (IndB hm hi hΛ) EQ2 (HQ2 hm hi hΛ) :=
  Models.nil.ind.ind

theorem mQ3 : Models (asmQuot hm hi hΛ (kleene.{u} ρB)) (IndB hm hi hΛ) EQ3 (HQ3 hm hi hΛ) :=
  (mQ2 hm hi hΛ).val (entry := .axiom (propextType Head.here.there Head.here)) (fun _ => none)
    (by decide) fun us =>
      (propext_valid wfQ2 heq2 hiff2
        ((IndB hm hi hΛ).eqValid _ wfQ2 (((mQ2 hm hi hΛ).ok wfQ2).ind _) heq2)
        ((asmInd_classical hm hi hΛ (kleene.{u} ρB) (Val ρB)).iffValid _ wfQ2
          (((mQ2 hm hi hΛ).ok wfQ2).ind _) hiff2) us).mem_none

/-- **A model of `EQ`** in the assembly tower. -/
theorem mQ : Models (asmQuot hm hi hΛ (kleene.{u} ρB)) (IndB hm hi hΛ) EQ (HQ hm hi hΛ) :=
  (mQ3 hm hi hΛ).ind

theorem HSQ : HeadSound EQ (MB hm hi hΛ) (HQ hm hi hΛ) ν0 :=
  headSound_of_ok wfQ ((mQ hm hi hΛ).ok wfQ) ν0

/-- The erasure of the heads: constructors become `construct iidB c args`. -/
def EpQ : ErParams ζQ where
  cst _ := .box
  ctor _ _ c args := .construct iidB c args
  recr _ _ _ _ := .box

theorem hcQ : EpQ.Closed where
  cst _ := rfl
  ctor _ _ _ _ args h := NV0.closednL_of args h
  recr _ _ _ _ _ _ _ := rfl

/-- Constructors allowed: those of `B`. -/
def ctorOK : ∀ {ι : IndSig}, Head ζQ (.inductive ι) → Prop
  | _, .here => True
  | _, .there _ => False

/-- Only `B`'s constructors outside proofs. -/
def A2 : Allow ζQ := ⟨fun _ => False, ctorOK, fun _ => False, fun _ => False⟩

/-- **`OpenCases` for the program.** -/
theorem OC2 : OpenCases EQ (HQ hm hi hΛ) (SB hm hi hΛ) EpQ (canonPf EQ) A2 := by
  refine openCases_restricted (fun _ h => h) (fun _ h => h) (fun _ h => h) wfQ (HSQ hm hi hΛ)
    (canonPf_ok wfQ) ?_
  intro n Γ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ _ _ _
  cases η with
  | here => exact BlockB.ft_ctorB hm hi hΛ wfQ (HSQ hm hi hΛ) (fun _ _ => rfl)
  | there η' => exact oc_ctor_none_at wfQ (HSQ hm hi hΛ) (canonPf_ok wfQ) (fun h => h) hd

/-- `propext` is erased: the oracle marks it as a proof. -/
theorem pf_const : canonPf EQ Ctx.nil (.const ηpe Fin.elim0) = true :=
  ((canonPf_ok wfQ) _ _ _ _ .nil const_typed propextType_typed).2 (by simp [Level.eval_imax])

theorem uses_tP : Uses (canonPf EQ) A2 Ctx.nil tP := by
  unfold tP
  rw [Uses]
  refine Or.inr ⟨?_, ?_⟩
  · rw [Uses]
    refine Or.inr ?_
    unfold mT
    rw [Uses]
    exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
  · rw [Uses]
    exact Or.inl pf_const

/-- **The program in total correctness**: its erasure realises its value at `B`. -/
theorem prog_real : Real EQ (HQ hm hi hΛ) (SB hm hi hΛ) EpQ (canonPf EQ) Ctx.nil tP (mB ηBQ) :=
  ((real_fundamental wfQ (HSQ hm hi hΛ) (canonPf_ok wfQ) hcQ (OC2 hm hi hΛ) tP_typed) .nil).1
    uses_tP

/-- The erasure of the program: `(λ. construct iidB 1 []) □`. -/
theorem prog_erase : erS EpQ (canonPf EQ) Ctx.nil tP =
    .app (.lambda .anon (.construct iidB 1 List.nil)) .box := by
  have hl : (0 : Nat) ≠ 0 + 1 := by omega
  have hpa : canonPf EQ Ctx.nil tP = false := by
    simpa using ((canonPf_ok wfQ) _ _ _ _ .nil tP_typed (indB_typed hbQ)).not.2 (by simp)
  have hpl : canonPf EQ Ctx.nil (.lam PT (mT ηBQ)) = false := by
    simpa using ((canonPf_ok wfQ) _ _ _ _ .nil lam_typed
      (.forallEDF propextType_typed (indB_typed hbQ) (indB_typed hbQ))).not.2
        (by simp [Level.eval_imax])
  have hΓ0 : EQ[(Ctx.nil : Ctx ζQ 0 0 0)] ⊢ ok := .nil
  have hΓ : EQ[(Ctx.nil : Ctx ζQ 0 0 0).snoc PT] ⊢ ok := hΓ0.snoc ⟨_, propextType_typed⟩
  unfold tP at hpa ⊢
  rw [erS_app, boxIf_of_not hpa, erS_lam, boxIf_of_not hpl, erS_of_pf pf_const]
  unfold mT
  rw [BlockB.erS_ctorB (E₀ := EQ3) wfQ (fun _ _ => rfl) hΓ]
  rfl

/-- **The program evaluates to a constructor**: its erasure evaluates to `construct iidB 1 []`,
and every result is a closed final value realising the value of `tP` at `B`. -/
theorem prog_eval :
    Ev ρB (erS EpQ (canonPf EQ) Ctx.nil tP) (.construct iidB 1 List.nil) ∧
      ∀ w, Ev ρB (erS EpQ (canonPf EQ) Ctx.nil tP) w → Val ρB w ∧
        (SB hm hi hΛ).RelO ((MB hm hi hΛ).decode
          (den EQ (MB hm hi hΛ) (HQ hm hi hΛ) ν0 Ctx.nil (mB ηBQ) Fin.elim0))
          (den EQ (MB hm hi hΛ) (HQ hm hi hΛ) ν0 Ctx.nil tP Fin.elim0) w := by
  refine ⟨?_, (prog_real hm hi hΛ Fin.elim0 List.nil rfl).2⟩
  rw [prog_erase]
  exact (ev_app_lambda ρB (final_box ρB)).2 (final_ctorB 1 (Or.inr rfl)).1

end NaturalModel.Struct3.PropExtProg
