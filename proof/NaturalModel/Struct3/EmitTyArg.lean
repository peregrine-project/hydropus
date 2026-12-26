import NaturalModel.Struct3.EmitMixRec
import NaturalModel.Struct3.TyArgRun.Run

open Metalean.OldSet

set_option autoImplicit false

/-!
# A type-valued variable passed as an argument

`#erase ((fun (α : Type) => (fun (_ : Type) (y : B) => y) α B.t) B : B)` emits
`tbTy = (λ _. (λ x y. y) □ B.t) □` (transcribed):
the type variable `α` in argument position is erased to `□`. The erasure `erS` keeps a variable
that is not a proof (`erS` at `.var`), so its program is `(λ. (λ λ. bvar 0) (bvar 0) B.t) □`
(`erS_tTy`, by the equations of `erS`: the kernel does not reduce `pfL` here); the two differ at
that variable (`alpha_failsTy`). Both programs evaluate to `B.t`; the bridge is the forward
direction from the two kernel runs: `vdecide_tyArg_emitted`; with the kernel-checked run of
`#erase`'s entry point (`TyArgRun.hrun`), `vdecide_tyArg_joint`.
-/

namespace NaturalModel.Struct3.EmitTyArg

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS erSS_eq pfL pfL_ok InFrag Uses boxIf_of_not)
open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.DefPolyInst (Ep0 EpB1)
open NaturalModel.Struct3.EmitFwd (EmitFwd vdecide_asm_fwd)
open NaturalModel.Struct3.EmitMixRec (ρX lokX bEnvX HX1 asmX HSX AX)
open NaturalModel.Struct3.BlockKB (MR SR)

/-! ## The typed term -/

abbrev ty1 {n : Nat} : Expr ζ1 0 n := .sort (.succ .zero)

/-- `fun (_ : Type) (y : B) => y` under the binder `α`. -/
def innerT : Expr ζ1 0 1 := .lam ty1 (.lam (mB ηB1) #2)

/-- `(fun (_ : Type) (y : B) => y) α B.t` under the binder `α`. -/
def bodyT : Expr ζ1 0 1 := .app (.app innerT #0) (mT ηB1)

/-- The program `(fun (α : Type) => (fun (_ : Type) (y : B) => y) α B.t) B`. -/
def tTy : Expr ζ1 0 0 := .app (.lam ty1 bodyT) (mB ηB1)

theorem mB_subst {n m : Nat} (σ : Subst ζ1 0 n m) : (mB ηB1 : Expr ζ1 0 n).subst σ = mB ηB1 := by
  unfold mB; simp only [Expr.subst]; congr 1 <;> funext i <;> exact i.elim0

theorem mT_subst {n m : Nat} (σ : Subst ζ1 0 n m) : (mT ηB1 : Expr ζ1 0 n).subst σ = mT ηB1 := by
  unfold mT; simp only [Expr.subst]; congr 1 <;> funext i <;> exact i.elim0

section typing

theorem hB {n : Nat} {Γ : Ctx ζ1 0 0 n} : E1[Γ] ⊢ mB ηB1 : .sort (.succ .zero) := indB_typed hb1
theorem hΓ1 : E1[(#t[ty1] : Ctx ζ1 0 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
theorem hΓ2 : E1[(#t[ty1, ty1] : Ctx ζ1 0 0 2)] ⊢ ok := .snoc hΓ1 ⟨_, .sortDF⟩
theorem hΓ3 : E1[(#t[ty1, ty1, mB ηB1] : Ctx ζ1 0 0 3)] ⊢ ok := .snoc hΓ2 ⟨_, hB⟩
theorem hy : E1[(#t[ty1, ty1, mB ηB1] : Ctx ζ1 0 0 3)] ⊢ (#2 : Expr ζ1 0 3) : mB ηB1 :=
  var_of_get hΓ3 ⟨2, by decide⟩ (by nvsimp [mB])
theorem hα : E1[(#t[ty1] : Ctx ζ1 0 0 1)] ⊢ (#0 : Expr ζ1 0 1) : ty1 :=
  var_of_get hΓ1 ⟨0, by decide⟩ (by nvsimp)
theorem hl1 : E1[(#t[ty1, ty1] : Ctx ζ1 0 0 2)] ⊢ .lam (mB ηB1) (#2 : Expr ζ1 0 3) :
    .forallE (mB ηB1) (mB ηB1) :=
  .lamDF hB hB hB hy hy
theorem hin : E1[(#t[ty1] : Ctx ζ1 0 0 1)] ⊢ innerT : .forallE ty1 (.forallE (mB ηB1) (mB ηB1)) :=
  .lamDF .sortDF (.forallEDF hB hB hB) (.forallEDF hB hB hB) hl1 hl1
theorem ha1 : E1[(#t[ty1] : Ctx ζ1 0 0 1)] ⊢ .app innerT #0 : .forallE (mB ηB1) (mB ηB1) :=
  typed_of_eq (app_typed hin hα) (by simp only [Expr.inst, Expr.subst, mB_subst])
theorem hT1 : E1[(#t[ty1] : Ctx ζ1 0 0 1)] ⊢ (mT ηB1 : Expr ζ1 0 1) : mB ηB1 :=
  ctorB_typed (s := 0) (c := 1) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
    (recFds := Fin.elim0) (is := Fin.elim0) hb1
theorem hbody : E1[(#t[ty1] : Ctx ζ1 0 0 1)] ⊢ bodyT : mB ηB1 :=
  typed_of_eq (app_typed ha1 hT1) (by simp only [Expr.inst, mB_subst])
theorem hlam : E1[(.nil : Ctx ζ1 0 0 0)] ⊢ .lam ty1 bodyT : .forallE ty1 (mB ηB1) :=
  .lamDF .sortDF hB hB hbody hbody

theorem tTy_typed : E1[.nil] ⊢ tTy : mB ηB1 :=
  typed_of_eq (app_typed hlam (hB (Γ := .nil))) (by simp only [Expr.inst, mB_subst])

end typing

theorem tTy_frag : InFrag tTy :=
  ⟨⟨⟨trivial, trivial⟩, ⟨fun f => f.elim0, fun f => f.elim0⟩⟩, trivial⟩

/-! ## The emitted program -/

/-- **The main term `#erase` prints** (transcribed). -/
def tbTy : LBTerm :=
  .app (.lambda .anon (.app (.app (.lambda (.named "x._@._stdin.957378997._hygCtx._hyg.17")
    (.lambda (.named "y") (.bvar 0))) .box) (.construct iidB 1 List.nil))) .box

/-- The erasure `erS` keeps the type variable in argument position. -/
theorem erS_tTy : erS EpB1 (pfL E1) Ctx.nil tTy =
    .app (.lambda .anon (.app (.app (.lambda .anon (.lambda .anon (.bvar 0))) (.bvar 0))
      (.construct iidB 1 List.nil))) .box := by
  open NaturalModel.Struct3.EmitNegRec (pf_false1) in
  have p0 := pf_false1 .nil tTy_typed hB (by simp)
  have p1 := pf_false1 .nil hlam (.forallEDF .sortDF hB hB) (by simp [Level.eval_imax, Nat.imax])
  have p2 := pf_false1 hΓ1 hbody hB (by simp)
  have p3 := pf_false1 hΓ1 ha1 (.forallEDF hB hB hB) (by simp [Level.eval_imax, Nat.imax])
  have p4 := pf_false1 hΓ1 hin (.forallEDF .sortDF (.forallEDF hB hB hB) (.forallEDF hB hB hB))
    (by simp [Level.eval_imax, Nat.imax])
  have p5 := pf_false1 hΓ1 hα .sortDF (by simp)
  have p6 := pf_false1 hΓ2 hl1 (.forallEDF hB hB hB) (by simp [Level.eval_imax, Nat.imax])
  have p7 := pf_false1 hΓ3 hy hB (by simp)
  have p8 := pf_false1 hΓ1 hT1 hB (by simp)
  unfold tTy at p0 ⊢
  rw [NaturalModel.Struct3.erS_app, boxIf_of_not p0, NaturalModel.Struct3.erS_lam,
    boxIf_of_not p1]
  unfold bodyT at p2 p3 ⊢
  rw [NaturalModel.Struct3.erS_app, boxIf_of_not p2, NaturalModel.Struct3.erS_app,
    boxIf_of_not p3]
  unfold innerT at p4 ⊢
  rw [NaturalModel.Struct3.erS_lam, boxIf_of_not p4, NaturalModel.Struct3.erS_lam,
    boxIf_of_not p6, NaturalModel.Struct3.erS_var, boxIf_of_not p7,
    NaturalModel.Struct3.erS_var, boxIf_of_not p5]
  have eT : erS EpB1 (pfL E1) (#t[ty1] : Ctx ζ1 0 0 1) (mT ηB1) = .construct iidB 1 List.nil := by
    unfold mT at p8 ⊢; rw [NaturalModel.Struct3.erS, boxIf_of_not p8]; rfl
  have eB : erS EpB1 (pfL E1) (Ctx.nil : Ctx ζ1 0 0 0) (mB ηB1) = .box := by
    unfold mB; rw [NaturalModel.Struct3.erS]
  rw [eT, eB]
  rfl

/-- The two programs differ at the type variable: `□` against `bvar 0`. -/
theorem alpha_failsTy : Anon.an tbTy ≠ Anon.an (erS EpB1 (pfL E1) Ctx.nil tTy) := by
  rw [erS_tTy]
  intro h
  simp only [Anon.an, tbTy, LBTerm.app.injEq, LBTerm.lambda.injEq] at h
  exact absurd h.1.2.1.2 (by simp)

/-- The run of the erasure `erS` (kernel, on the computed erasure). -/
theorem hsTy : Ev ρX (erS EpB1 (pfL E1) Ctx.nil tTy) (.construct iidB 1 List.nil) := by
  rw [erS_tTy]
  exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 100) rfl

/-- The run of the emitted main term (kernel). -/
theorem htbTy : Ev ρX tbTy (.construct iidB 1 List.nil) :=
  NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 100) rfl

theorem fwdTy : EmitFwd ρX (erS EpB1 (pfL E1) Ctx.nil tTy) tbTy := fun w hw => by
  obtain rfl := Test.LBEval.deterministic hw hsTy
  exact htbTy

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **The meta-theorem of the glued model at a type-valued variable in argument position**, over the declaration
`#erase` prints: the bridge is `EmitFwd` (`fwdTy`), the run is the emitted main term's (`htbTy`);
`⟦(fun α => (fun _ y => y) α B.t) B⟧ = ⟦B.t⟧`. -/
theorem vdecide_tyArg_emitted :
    den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil tTy Fin.elim0 =
      den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil (mT ηB1) Fin.elim0 :=
  vdecide_asm_fwd hm hi lokX bEnvX (asmX hm hi) AX tTy_typed tTy_frag
    (ListProp.uses_all _ AX (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρX wf1 (HSX hm hi) hb1
      (wL_B hm hi lokX _ _) (fun _ _ _ _ _ _ => rfl))
    fwdTy htbTy

/-- **The run of `#erase`'s entry point** on the program (`TyArgRun.hrun`). -/
theorem hrunTy : Erasure.eraseEntry TyArgRun.view TyArgRun.cfg TyArgRun.e =
    pure (.untyped ρX.lenv (some TyArgRun.eL), List.nil) :=
  TyArgRun.hrun

/-- The main term of the run is the printed one up to binder names (kernel). -/
theorem eL_tbTy : Anon.an TyArgRun.eL = Anon.an tbTy :=
  EmitTLP.lbEqB_sound (by decide +kernel)

/-- **The run of `#erase`'s entry point and the meta-theorem on the same program**. -/
theorem vdecide_tyArg_joint :
    Erasure.eraseEntry TyArgRun.view TyArgRun.cfg TyArgRun.e =
        pure (.untyped ρX.lenv (some TyArgRun.eL), List.nil) ∧
      Anon.an TyArgRun.eL = Anon.an tbTy ∧
      den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil tTy Fin.elim0 =
        den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil (mT ηB1) Fin.elim0 :=
  ⟨hrunTy, eL_tbTy, vdecide_tyArg_emitted hm hi⟩




/-- **`EntryCheck.vdecide_entry` on the type-argument program**: the run branch, with the
erasure `erS` given by its equations (`erS_tTy`; `pfL` does not reduce in the kernel at the type
variable), the run of the entry point and both runs in one kernel evaluation. -/
theorem vdecide_tyArg_entry :
    (∃ lenvE tb inl, Erasure.eraseEntry TyArgRun.view TyArgRun.cfg TyArgRun.e =
        pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρX.fl lenvE tb (.construct iidB 1 List.nil)) ∧
    den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil tTy Fin.elim0 =
      den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil (mT ηB1) Fin.elim0 :=
  EntryCheck.vdecide_entry hm hi lokX bEnvX (asmX hm hi) AX (fun _ => 0) tTy_typed tTy_frag
    (ListProp.uses_all _ AX (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρX wf1 (HSX hm hi) hb1
      (wL_B hm hi lokX _ _) (fun _ _ _ _ _ _ => rfl))
    erS_tTy 1000 (by decide +kernel)

end NaturalModel.Struct3.EmitTyArg
