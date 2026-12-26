import NaturalModel.Struct3.SK.GenParamProg
import NaturalModel.Struct3.SK.IndCtor

/-!
# The generic class with non-dependent field types

A generalisation of `GenParam.lean`: one sort, no indices, `N` constructors, no recursive fields,
and the type of field `f` of constructor `c` is an expression `F c f` over the parameters, weakened
past the earlier fields (`NDFields`). Parameter-typed fields are the case `F c f = .var p`
(`ndFields_of_paramFields`). Here: the case telescope of such a constructor is the non-dependent
telescope of the instantiated field types (`caseTele_eqND`).
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof

variable {nl np N : Nat} {k : Fin N → Nat}

/-- The type of field `f` of constructor `c` is `F c f`, an expression over the parameters,
weakened past the earlier fields. -/
def NDFields {ζ : Sigs} (I : Inductive ζ (genSig nl np N k))
    (F : (c : Fin N) → Fin (k c) → Expr ζ nl np) : Prop :=
  ∀ c f, ((I.ctors 0 c).ordinary f).type = (F c f).wkN f.val

/-- Parameter-typed fields are non-dependent. -/
theorem ndFields_of_paramFields {ζ : Sigs} {I : Inductive ζ (genSig nl np N k)}
    {fieldPar : (c : Fin N) → Fin (k c) → Fin np} (hP : ParamFields I fieldPar) :
    NDFields I (fun c f => .var (fieldPar c f)) := by
  intro c f
  rw [hP c f, Expr.var_wkN]
  rfl

/-- **The ordinary field telescope of a constructor with non-dependent field types.** -/
theorem ordinaryFieldTeleAux_eqND {ζ : Sigs} {I' : Inductive ζ (genSig nl np N k)}
    {F : (c : Fin N) → Fin (k c) → Expr ζ nl np} (hP : NDFields I' F)
    (η : Head ζ (.inductive (genSig nl np N k))) (c : Fin N) {n : Nat} (ls : Fin nl → Level 0)
    (ps : Fin np → Expr ζ 0 n) :
    ∀ (count : Nat) (h : count ≤ k c),
      (I'.ctors 0 c).ordinaryFieldTeleAux η ls ps count h =
        ndTele count (fun f : Fin count => (F c (f.castLE h)){ls}.subst ps)
  | 0, _ => rfl
  | count + 1, h => by
    have ih := ordinaryFieldTeleAux_eqND hP η c ls ps count (by omega)
    unfold Ctor.ordinaryFieldTeleAux at ih ⊢
    simp only [ndTele]
    rw [show ((I'.ctors 0 c).ordinaryTeleAux (count + 1) h){ls} =
        Ctx.snoc (((I'.ctors 0 c).ordinaryTeleAux count (by first | omega | (simp only [genSig] at *; omega))){ls})
          (((I'.ctors 0 c).ordinary ⟨count, by first | omega | (simp only [genSig] at *; omega)⟩).type{ls}) from rfl]
    simp only [Ctx.substN]
    rw [ih, hP c ⟨count, by first | omega | (simp only [genSig] at *; omega)⟩]
    congr 1
    rw [Expr.wkN_instL, Expr.wkN_subst]
    rfl

/-- **The case telescope of a constructor with non-dependent field types** is the non-dependent
telescope of its instantiated field types. -/
theorem caseTele_eqND {ζ : Sigs} {I' : Inductive ζ (genSig nl np N k)}
    {F : (c : Fin N) → Fin (k c) → Expr ζ nl np} (hP : NDFields I' F)
    (η : Head ζ (.inductive (genSig nl np N k))) (c : Fin N) {n : Nat} (ls : Fin nl → Level 0)
    (ps : Fin np → Expr ζ 0 n) (ms : Fin 1 → Expr ζ 0 n) :
    I'.caseTele η ls ps ms 0 c = ndTele (k c) (fun f => (F c f){ls}.subst ps) := by
  have h := ordinaryFieldTeleAux_eqND hP η c ls ps (k c) le_rfl
  simp only [Fin.castLE_rfl, id] at h
  rw [← h]
  rfl

/-! ## The value of an expression over the parameters -/

section transport

universe w

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ι : IndSig}
  {S : SmallModelK M} {R : RecrSem M} {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
  {I₀ : Inductive ζ₀ ι} (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive ι) (blockSem S R E₀ H₀ I₀)).ExtendsP pre.sigs H)
  (hE : EnvWF E) (hE₀ : EnvWF (E₀.snoc (.inductive I₀)))
include hX hE hE₀

/-- **An expression over the parameters of the block, instantiated at the arguments `ps`**, has
in `Γ` the value it has in the block at the values of `ps`. -/
theorem den_paramExpr {ν : Param 0 → Nat} {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    {e₀ t₀ : Expr ζ₀ ι.nlevels ι.nparams} (he₀ : E₀[I₀.params] ⊢ e₀ : t₀) (γ : Fin n → M.Obj) :
    den E M H ν Γ ((((e₀.map stepP).map pre.sigs){ls}).subst ps) γ =
      den E₀ M H₀ (Level.eval ν ∘ ls) I₀.params e₀ (fun p => den E M H ν Γ (ps p) γ) := by
  have hI₀ := inductiveWF_of_snoc hE₀
  have hpar₀ : E₀[I₀.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI₀.params .nil
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hpar : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hB.params .nil
  have he : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ (e₀.map stepP).map pre.sigs :
      (t₀.map stepP).map pre.sigs := by
    rw [block_of_pre pre]
    exact Defeq.map pre (Defeq.map (stepE E₀ (.inductive I₀)) he₀)
  rw [den_subst hE (CtxWF.instLevel ls hpar) hΓ (Inductive.paramSubstEq hps)
    (Defeq.instLevel ls he) γ, den_instLevel M H ls ν hE hpar he]
  have hbp : (E.get (Head.here.map pre.sigs)).block.params = (I₀.params.map stepP).map pre.sigs := by
    rw [block_of_pre pre]; rfl
  rw [hbp]
  exact den_block pre hX hE hE₀ hpar₀ he₀ _

end transport

end NaturalModel.Struct3.SK.GP
