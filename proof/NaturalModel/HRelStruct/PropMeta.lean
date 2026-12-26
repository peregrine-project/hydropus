import NaturalModel.HRelStruct.NatMeta

/-!
# The `Eq` and `Iff` hypotheses at Metalean's block interpretation

At a head of `Eq` interpreted by Metalean's `blockSem` with the recursor `recrVal` (`BlockOK`):
the value of `refl` is `none` (`eqCtor_of_blockOK`) and the recursor at a type, a member and an
equal index has the value of its minor premise (`eqRecValid_of_blockOK`). At a head of `Iff`: the
value of `intro` is `none` (`iffCtor_of_blockOK`) and the recursor at two propositions and a member
of the `Iff` type is the minor premise applied to the proofs `none` (`iffRecValid_of_blockOK`). The
steps follow Metalean's `eqValid_of_blockOK` and `iffValid_of_blockOK`.
-/

namespace NaturalModel.HRelStruct

open Metalean Metalean.StructSemantics

universe w

variable {ζ : Sigs} {M : StructModel.{w}}

/-- The value of `refl` at Metalean's block interpretation is `none`. -/
theorem eqCtor_of_blockOK (S : SmallModel M) {E : Env ζ} {H : HeadSem ζ M}
    {η : Head ζ (.inductive Eq.sig)} (hok : BlockOK S (recrVal S) E H η)
    (heq : (E.get η).block = Eq.block) :
    ∀ us ps fds recFds, H.ctor η 0 0 us ps fds recFds = none := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS⟩ := hok
  have hblock : (I₀.map stepP).map pre.sigs = Eq.block := (block_of_pre pre).symm.trans heq
  have hL : ∀ us, I₀.level.eval us = 0 := by
    intro us
    have h := congrArg Inductive.level hblock
    change I₀.level = .zero at h
    rw [h]; rfl
  intro us ps fds recFds
  have hctor : H.ctor (Head.here.map pre.sigs) = (blockSem S (recrVal S) E₀ H₀ I₀).ctor :=
    hX.ctor Head.here
  rw [hctor]
  show Block.ctorVal E₀ M H₀ I₀ us ps S 0 0 fds recFds = none
  unfold Block.ctorVal
  simp only [hL us]

/-- **`EqRecValid` at Metalean's block interpretation.** -/
theorem eqRecValid_of_blockOK (S : SmallModel M) {E : Env ζ} {H : HeadSem ζ M} (hE : EnvWF E)
    {η : Head ζ (.inductive Eq.sig)} (hok : BlockOK S (recrVal S) E H η)
    (heq : (E.get η).block = Eq.block) : EqRecValid H η := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS⟩ := hok
  have hI₀ := inductiveWF_of_snoc hE₀
  have hblock : (I₀.map stepP).map pre.sigs = Eq.block := (block_of_pre pre).symm.trans heq
  have hparams : (I₀.params.map stepP).map pre.sigs = Eq.block.params :=
    congrArg Inductive.params hblock
  have hctor : ((I₀.ctors 0 0).map stepP).map pre.sigs = Eq.block.ctors 0 0 :=
    congrFun (congrFun (congrArg Inductive.ctors hblock) 0) 0
  have hL : ∀ us, I₀.level.eval us = 0 := by
    intro us
    have h := congrArg Inductive.level hblock
    change I₀.level = .zero at h
    rw [h]; rfl
  intro us l ps ms mins is maj h0 h1 h2
  have hrecr : H.recr (Head.here.map pre.sigs) = (blockSem S (recrVal S) E₀ H₀ I₀).recr :=
    hX.recr Head.here
  -- the constructor `refl`, read in `E` (as in `eqValid_of_blockOK`)
  have hpar : E₀[I₀.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI₀.params .nil
  have hctx : E₀[I₀.params ++ (I₀.ctors 0 0).ordinaryTele] ⊢ ok :=
    TeleWF.appendCtxWF ((hI₀.ctors 0 0).ordinaryTeleAux _ _) hpar
  have e1 : ((I₀.params ++ (I₀.ctors 0 0).ordinaryTele).map stepP).map pre.sigs =
      (Eq.block (ζ := ζ)).params ++ ((Eq.block (ζ := ζ)).ctors 0 0).ordinaryTele := by
    simp only [Ctx.map_append, Ctor.ordinaryTeleAux_map]
    rw [hparams, hctor]
  have htgt : ∀ fv i, Block.tgt E₀ M H₀ I₀ us ps 0 0 fv i = ps 1 := by
    intro fv i
    unfold Block.tgt
    rw [← den_block pre hX hE hE₀ hctx ((hI₀.ctors 0 0).targetIndices i), e1]
    have e2 : (((I₀.ctors 0 0).targetIndices i).map stepP).map pre.sigs = #1 :=
      congrArg (fun c : Ctor _ _ _ _ => c.targetIndices i) hctor
    rw [e2, den_var]
    rfl
  have hF : ∀ fv, Block.FieldsOK E₀ M H₀ I₀ us ps 0 0 fv := by
    intro fv
    unfold Block.FieldsOK
    rw [← ctxVal_block pre hX hE hE₀ hctx, e1]
    obtain ⟨c0, hc0⟩ := h0
    refine ⟨⟨trivial, ?_⟩, ?_⟩
    · rw [den_sort]
      change M.Mem (ps 0) _
      rw [hc0]
      exact tyVal_mem_sortVal _ rfl
    · rw [den_var]
      exact h1
  have hne : Nonempty (Block.Tree E₀ M H₀ I₀ us ps ⟨0, is⟩) :=
    ⟨IW.sup _ ⟨0, Fin.elim0, hF _, funext fun i => by rw [htgt]; fin_cases i; exact h2⟩
      fun b => Fin.elim0 b.1⟩
  rw [hrecr]
  show recrVal S ζ₀ E₀ H₀ Eq.sig I₀ 0 us l ps ms mins is maj = _
  unfold recrVal
  simp only [hL us, dite_eq_left hne]
  generalize Classical.choice hne = t
  cases t with
  | sup x a ch =>
    obtain ⟨c, fv, hfv⟩ := a
    obtain rfl : c = 0 := Subsingleton.elim _ _
    rfl

theorem appChain_two_fields (g : M.Obj) (a : Fin 2 → M.Obj) (b c : Fin 0 → M.Obj) :
    appChain (m := 2 + 0 + 0) g (Fin.append (Fin.append a b) c) = M.app (M.app g (a 0)) (a 1) := by
  rfl

/-- The value of `Iff.intro` at Metalean's block interpretation is `none`. -/
theorem iffCtor_of_blockOK (S : SmallModel M) {E : Env ζ} {H : HeadSem ζ M}
    {η : Head ζ (.inductive Iff.sig)} (hok : BlockOK S (recrVal S) E H η)
    (hiff : (E.get η).block = Iff.block) :
    ∀ us ps fds recFds, H.ctor η 0 0 us ps fds recFds = none := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS⟩ := hok
  have hblock : (I₀.map stepP).map pre.sigs = Iff.block := (block_of_pre pre).symm.trans hiff
  have hL : ∀ us, I₀.level.eval us = 0 := by
    intro us
    have h := congrArg Inductive.level hblock
    change I₀.level = .zero at h
    rw [h]; rfl
  intro us ps fds recFds
  have hctor : H.ctor (Head.here.map pre.sigs) = (blockSem S (recrVal S) E₀ H₀ I₀).ctor :=
    hX.ctor Head.here
  rw [hctor]
  show Block.ctorVal E₀ M H₀ I₀ us ps S 0 0 fds recFds = none
  unfold Block.ctorVal
  simp only [hL us]

/-- **`IffRecValid` at Metalean's block interpretation.** -/
theorem iffRecValid_of_blockOK (S : SmallModel M) {E : Env ζ} {H : HeadSem ζ M} (hE : EnvWF E)
    {η : Head ζ (.inductive Iff.sig)} (hok : BlockOK S (recrVal S) E H η)
    (hiff : (E.get η).block = Iff.block) : IffRecValid H η := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS⟩ := hok
  have hI₀ := inductiveWF_of_snoc hE₀
  have hblock : (I₀.map stepP).map pre.sigs = Iff.block := (block_of_pre pre).symm.trans hiff
  have hparams : (I₀.params.map stepP).map pre.sigs = Iff.block.params :=
    congrArg Inductive.params hblock
  have hctor : ((I₀.ctors 0 0).map stepP).map pre.sigs = Iff.block.ctors 0 0 :=
    congrFun (congrFun (congrArg Inductive.ctors hblock) 0) 0
  have hL : ∀ us, I₀.level.eval us = 0 := by
    intro us
    have h := congrArg Inductive.level hblock
    change I₀.level = .zero at h
    rw [h]; rfl
  intro us l ps ms mins is maj h0 h1 hmaj
  obtain ⟨ca, hca⟩ := h0
  obtain ⟨cb, hcb⟩ := h1
  -- the fields of `intro` (as in `iffValid_of_blockOK`)
  have hpar : E₀[I₀.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI₀.params .nil
  have hctx : E₀[I₀.params ++ (I₀.ctors 0 0).ordinaryTele] ⊢ ok :=
    TeleWF.appendCtxWF ((hI₀.ctors 0 0).ordinaryTeleAux _ _) hpar
  let Γ₁ : Ctx ζ 0 0 2 := ((Ctx.nil : Ctx ζ 0 0 0).snoc .prop).snoc .prop
  let Γ₂ : Ctx ζ 0 0 3 := Γ₁.snoc (.forallE #0 #1)
  have e1 : ((I₀.params ++ (I₀.ctors 0 0).ordinaryTele).map stepP).map pre.sigs =
      Γ₂.snoc (.forallE #1 #0) := by
    simp only [Ctx.map_append, Ctor.ordinaryTeleAux_map]
    rw [hparams, hctor]
    rfl
  have hΓ₀ : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok := .nil
  have hΓ₁ : E[Γ₁] ⊢ ok := (hΓ₀.snoc ⟨_, .sortDF⟩).snoc ⟨_, .sortDF⟩
  have hf₀ : E[Γ₁] ⊢ Expr.forallE #0 #1 : .sort (.imax .zero .zero) :=
    .forallEDF (.var .sortDF) (.var .sortDF) (.var .sortDF)
  have hΓ₂ : E[Γ₂] ⊢ ok := hΓ₁.snoc ⟨_, hf₀⟩
  have hF : ∀ fv : Fin 2 → M.Obj, Block.FieldsOK E₀ M H₀ I₀ us ps 0 0 fv →
      fv 0 = none ∧ fv 1 = none := by
    intro fv hfv
    unfold Block.FieldsOK at hfv
    rw [← ctxVal_block pre hX hE hE₀ hctx, e1] at hfv
    have m3 := mem_den_imp (H := H) (ν := us) hE hΓ₁ (i := 0) (j := 1) (.var .sortDF)
      (.var .sortDF) (δ := Fin.init (Fin.init (Fin.append ps fv : Fin 4 → M.Obj))) (by exact hca)
      (by exact hcb) (Fin.init (Fin.append ps fv : Fin 4 → M.Obj) (Fin.last 2))
    have m4 := mem_den_imp (H := H) (ν := us) hE hΓ₂ (i := 1) (j := 0) (.var .sortDF)
      (.var .sortDF) (δ := Fin.init (Fin.append ps fv : Fin 4 → M.Obj)) (by exact hcb)
      (by exact hca) ((Fin.append ps fv : Fin 4 → M.Obj) (Fin.last 3))
    obtain ⟨⟨-, h3⟩, h4⟩ := hfv
    exact ⟨(m3.1 h3).1, (m4.1 h4).1⟩
  -- a tree exists: the major premise is a member of the type
  have hind : H.ind (Head.here.map pre.sigs) = (blockSem S (recrVal S) E₀ H₀ I₀).ind :=
    hX.ind Head.here
  have hrecr : H.recr (Head.here.map pre.sigs) = (blockSem S (recrVal S) E₀ H₀ I₀).recr :=
    hX.recr Head.here
  rw [hind] at hmaj
  change M.Mem maj (M.decode (Block.indVal E₀ M H₀ I₀ us ps S 0 is)) at hmaj
  rw [indVal_zero S (hL us), M.decode_tyVal] at hmaj
  obtain ⟨y, -⟩ := hmaj
  have hne : Nonempty (Block.Tree E₀ M H₀ I₀ us ps ⟨0, is⟩) := by
    have := (M.prop_nonempty_iff _).1 ⟨y⟩
    rwa [Equiv.apply_symm_apply] at this
  rw [hrecr]
  show recrVal S ζ₀ E₀ H₀ Iff.sig I₀ 0 us l ps ms mins is maj = _
  unfold recrVal
  simp only [hL us, dite_eq_left hne]
  generalize Classical.choice hne = t
  cases t with
  | sup x a ch =>
    obtain ⟨c, fv, hfv, -⟩ := a
    obtain rfl : c = 0 := Subsingleton.elim _ _
    obtain ⟨f0, f1⟩ := hF fv hfv
    erw [Block.recVal_sup, appChain_two_fields]
    show M.app (M.app (mins 0 0) (fv 0)) (fv 1) = _
    rw [f0, f1]

end NaturalModel.HRelStruct
