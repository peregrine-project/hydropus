
import NaturalModel.Struct3.SK.IndInterp
import MetaleanExt.StructSemantics.IndInterp
import MetaleanExt.StructSemantics.ClassicalModel
import Mathlib.Tactic.FinCases

/-!
# `Eq`, `Iff` and `Nonempty` in the interpretation of blocks

A block of level `0` is interpreted by the truth of `Nonempty` of its trees. For the blocks `Eq`,
`Iff`, `Nonempty` this is equality, equivalence and inhabitation (`eqValid_of_blockOK`, …). The
facts about the block in the prefix where it was added are read in the current environment
through `den_map` (`den_block`, `ctxVal_block`).
-/


namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics

universe w

variable {M : StructModel.{w}}

/-- Valuations of a context are invariant under extension of the environment along a prefix. -/
theorem ctxVal_map {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ} (pre : E₀.as ⟶ E.as)
    {H₀ : HeadSem ζ₀ M} {H : HeadSem ζ M} (hX : H₀.ExtendsP pre.sigs H) (hE : EnvWF E)
    {ℓ : Nat} {ν : Param ℓ → Nat} :
    ∀ {n : Nat} {Γ : Ctx ζ₀ ℓ 0 n}, E₀[Γ] ⊢ ok → ∀ δ : Fin n → M.Obj,
      CtxVal E M H ν (Γ.map pre.sigs) δ ↔ CtxVal E₀ M H₀ ν Γ δ
  | 0, .nil, _, _ => Iff.rfl
  | _ + 1, .snoc Γ t, .snoc hΓ ⟨_, ht⟩, δ => by
    change CtxVal E M H ν ((Γ.map pre.sigs).snoc (t.map pre.sigs)) δ ↔ _
    simp only [CtxVal]
    rw [ctxVal_map pre hX hE hΓ, den_map pre hX hE hΓ ht]

section block

variable {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ} {ι : IndSig} {I₀ : Inductive ζ₀ ι}
  {H₀ : HeadSem ζ₀ M} {H : HeadSem ζ M} {x : IndSem M ι}
  (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive ι) x).ExtendsP pre.sigs H) (hE : EnvWF E)
  (hE₀ : EnvWF (E₀.snoc (.inductive I₀)))
include hX hE hE₀

/-- A term typed in the prefix before a block has the same value in `E`. -/
theorem den_block {ℓ : Nat} {ν : Param ℓ → Nat} {n : Nat} {Γ : Ctx ζ₀ ℓ 0 n}
    (hΓ : E₀[Γ] ⊢ ok) {e t : Expr ζ₀ ℓ n} (he : E₀[Γ] ⊢ e : t) (γ : Fin n → M.Obj) :
    den E M H ν ((Γ.map stepP).map pre.sigs) ((e.map stepP).map pre.sigs) γ =
      den E₀ M H₀ ν Γ e γ :=
  (den_map pre hX hE (CtxWF.map (stepE E₀ _) hΓ) (Defeq.map (stepE E₀ _) he) γ).trans
    (den_snoc hE₀ (H₀.extends_snoc (sig := .inductive ι) x) hΓ he γ)

theorem ctxVal_block {ℓ : Nat} {ν : Param ℓ → Nat} {n : Nat} {Γ : Ctx ζ₀ ℓ 0 n}
    (hΓ : E₀[Γ] ⊢ ok) (δ : Fin n → M.Obj) :
    CtxVal E M H ν ((Γ.map stepP).map pre.sigs) δ ↔ CtxVal E₀ M H₀ ν Γ δ :=
  (ctxVal_map pre hX hE (CtxWF.map (stepE E₀ _) hΓ) δ).trans
    (ctxVal_map (stepE E₀ (.inductive I₀)) (HeadSem.ExtendsP.step (HeadSem.ExtendsP.refl H₀)
      (H₀.extends_snoc (sig := .inductive ι) x)) hE₀ hΓ δ)

end block

variable (S : SmallModelK M) (R : RecrSem M)

/-- The block of a valid head, read in the current environment. -/
theorem block_of_pre {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ} {ι : IndSig} {I₀ : Inductive ζ₀ ι}
    (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as) :
    (E.get (Head.here.map pre.sigs)).block = (I₀.map stepP).map pre.sigs := by
  rw [Env.get_map pre Head.here]
  simp only [Entry.block_map]
  rfl

/-- The truth value of a block of level `0`. -/
theorem indVal_zero {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ι : IndSig} {I : Inductive ζ ι}
    {us : Fin ι.nlevels → Nat} (hL : I.level.eval us = 0) (pv : Fin ι.nparams → M.Obj)
    (s : Fin ι.nsorts) (iv : Fin (ι.nindices s) → M.Obj) :
    Block.indVal E M H I us pv S s iv =
      M.tyVal ⟨0, M.propEquiv.symm ⟨Nonempty (Block.Tree E M H I us pv ⟨s, iv⟩)⟩⟩ := by
  unfold Block.indVal
  rw [hL]

/-- **`Eq` is equality** in the interpretation of blocks. -/
theorem eqValid_of_blockOK {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} (hE : EnvWF E)
    {η : Head ζ (.inductive Eq.sig)} (hok : BlockOK S R E H η)
    (heq : (E.get η).block = Eq.block) : EqValid H η := by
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
  intro us ps is h0 h1 h2
  have hind : H.ind (Head.here.map pre.sigs) = (blockSem S R E₀ H₀ I₀).ind := hX.ind Head.here
  rw [hind]
  change ∃ c, Block.indVal E₀ M H₀ I₀ us ps S 0 is = _ ∧ _
  rw [indVal_zero S (hL us)]
  refine ⟨_, rfl, ?_⟩
  rw [M.prop_nonempty_iff, Equiv.apply_symm_apply]
  -- the constructor `refl`, read in `E`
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
  constructor
  · rintro ⟨t⟩
    cases t with
    | sup x a g =>
      obtain ⟨c, fv, -, ht⟩ := a
      obtain rfl : c = 0 := Subsingleton.elim _ _
      have := congrFun ht 0
      rw [htgt] at this
      exact this
  · intro h
    exact ⟨IW.sup _ ⟨0, Fin.elim0, hF _, funext fun i => by
      rw [htgt]; fin_cases i; exact h⟩ fun b => Fin.elim0 b.1⟩

/-- **`Nonempty` is inhabitation** in the interpretation of blocks. -/
theorem nonemptyValid_of_blockOK {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} (hE : EnvWF E)
    {η : Head ζ (.inductive Nonempty.sig)} (hok : BlockOK S R E H η)
    (hne : (E.get η).block = Nonempty.block) : NonemptyValid H η := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS⟩ := hok
  have hI₀ := inductiveWF_of_snoc hE₀
  have hblock : (I₀.map stepP).map pre.sigs = Nonempty.block := (block_of_pre pre).symm.trans hne
  have hparams : (I₀.params.map stepP).map pre.sigs = Nonempty.block.params :=
    congrArg Inductive.params hblock
  have hctor : ((I₀.ctors 0 0).map stepP).map pre.sigs = Nonempty.block.ctors 0 0 :=
    congrFun (congrFun (congrArg Inductive.ctors hblock) 0) 0
  have hL : ∀ us, I₀.level.eval us = 0 := by
    intro us
    have h := congrArg Inductive.level hblock
    change I₀.level = .zero at h
    rw [h]; rfl
  intro us ps is h0
  have hind : H.ind (Head.here.map pre.sigs) = (blockSem S R E₀ H₀ I₀).ind := hX.ind Head.here
  rw [hind]
  change ∃ c, Block.indVal E₀ M H₀ I₀ us ps S 0 is = _ ∧ _
  rw [indVal_zero S (hL us)]
  refine ⟨_, rfl, ?_⟩
  rw [M.prop_nonempty_iff, Equiv.apply_symm_apply]
  have hpar : E₀[I₀.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI₀.params .nil
  have hctx : E₀[I₀.params ++ (I₀.ctors 0 0).ordinaryTele] ⊢ ok :=
    TeleWF.appendCtxWF ((hI₀.ctors 0 0).ordinaryTeleAux _ _) hpar
  have e1 : ((I₀.params ++ (I₀.ctors 0 0).ordinaryTele).map stepP).map pre.sigs =
      (Nonempty.block (ζ := ζ)).params ++ ((Nonempty.block (ζ := ζ)).ctors 0 0).ordinaryTele := by
    simp only [Ctx.map_append, Ctor.ordinaryTeleAux_map]
    rw [hparams, hctor]
  have hF : ∀ fv, Block.FieldsOK E₀ M H₀ I₀ us ps 0 0 fv ↔ M.Mem (fv 0) (M.decode (ps 0)) := by
    intro fv
    unfold Block.FieldsOK
    rw [← ctxVal_block pre hX hE hE₀ hctx, e1]
    obtain ⟨c0, hc0⟩ := h0
    have hm0 : M.Mem (ps 0) (M.decode (sortVal M us (.param 0 : Level 1))) := by
      rw [hc0]; exact tyVal_mem_sortVal _ rfl
    constructor
    · rintro ⟨-, h⟩
      rw [den_var] at h
      exact h
    · intro h
      refine ⟨⟨trivial, ?_⟩, ?_⟩
      · rw [den_sort]; exact hm0
      · rw [den_var]; exact h
  constructor
  · rintro ⟨t⟩
    cases t with
    | sup x a g =>
      obtain ⟨c, fv, hfv, -⟩ := a
      obtain rfl : c = 0 := Subsingleton.elim _ _
      obtain ⟨y, -⟩ := (hF fv).1 hfv
      exact ⟨y⟩
  · rintro ⟨y⟩
    exact ⟨IW.sup _ ⟨0, ![M.enc _ y], (hF _).2 ⟨y, rfl⟩, funext fun i => Fin.elim0 i⟩
      fun b => Fin.elim0 b.1⟩

/-- Membership in an implication between two propositional variables. -/
theorem mem_den_imp {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ℓ : Nat} {ν : Param ℓ → Nat}
    (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {i j : Fin n}
    (hi : E[Γ] ⊢ .var i : .prop) (hj : E[Γ.snoc (.var i)] ⊢ .var j.castSucc : .prop)
    {δ : Fin n → M.Obj} {ci cj : M.U 0} (hδi : δ i = M.tyVal ⟨0, ci⟩)
    (hδj : δ j = M.tyVal ⟨0, cj⟩) (v : M.Obj) :
    M.Mem v (M.decode (den E M H ν Γ (.forallE (.var i) (.var j.castSucc)) δ)) ↔
      v = none ∧ (Nonempty (M.El ci) → Nonempty (M.El cj)) := by
  have hΓi : E[Γ.snoc (.var i)] ⊢ ok := hΓ.snoc ⟨_, hi⟩
  rw [den_forallE_eq hE hΓi hj, M.decode_tyVal]
  have hA : M.decode (den E M H ν Γ (.var i) δ) = ⟨0, ci⟩ := by
    rw [den_var, hδi, M.decode_tyVal]
  have hB : ∀ x : M.Elt (M.decode (den E M H ν Γ (.var i) δ)),
      M.decodeAt (Level.eval ν .zero) (den E M H ν (Γ.snoc (.var i)) (.var j.castSucc)
        (Fin.snoc (α := fun _ => M.Obj) δ (M.enc _ x))) = cj := by
    intro x
    rw [den_var, Fin.snoc_castSucc, hδj]
    exact M.decodeAt_tyVal' 0 cj
  have hmem := M.mem_piTy_zero (o := v) (M.decode (den E M H ν Γ (.var i) δ))
    (fun x => M.decodeAt (Level.eval ν .zero) (den E M H ν (Γ.snoc (.var i)) (.var j.castSucc)
      (Fin.snoc (α := fun _ => M.Obj) δ (M.enc _ x))))
  refine hmem.trans (and_congr Iff.rfl ⟨fun h hci => ?_, fun h x => ?_⟩)
  · have hne : Nonempty (M.Elt (M.decode (den E M H ν Γ (.var i) δ))) := by
      rw [hA]; exact hci
    obtain ⟨x⟩ := hne
    have := h x
    rw [hB x] at this
    exact this
  · rw [hB x]
    have hx : Nonempty (M.El ci) := by
      have hne : Nonempty (M.Elt (M.decode (den E M H ν Γ (.var i) δ))) := ⟨x⟩
      rw [hA] at hne
      exact hne
    exact h hx

/-- **`Iff` is equivalence** in the interpretation of blocks. -/
theorem iffValid_of_blockOK {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} (hE : EnvWF E)
    {η : Head ζ (.inductive Iff.sig)} (hok : BlockOK S R E H η)
    (hiff : (E.get η).block = Iff.block) : IffValid H η := by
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
  intro us ps is h0 h1
  obtain ⟨ca, hca⟩ := h0
  obtain ⟨cb, hcb⟩ := h1
  have hind : H.ind (Head.here.map pre.sigs) = (blockSem S R E₀ H₀ I₀).ind := hX.ind Head.here
  rw [hind]
  change ∃ c, Block.indVal E₀ M H₀ I₀ us ps S 0 is = _ ∧ _
  rw [indVal_zero S (hL us)]
  refine ⟨_, rfl, ?_⟩
  rw [M.prop_nonempty_iff, Equiv.apply_symm_apply, hca, hcb, M.decodeAt_tyVal',
    M.decodeAt_tyVal']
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
  have hF : ∀ fv : Fin 2 → M.Obj, Block.FieldsOK E₀ M H₀ I₀ us ps 0 0 fv ↔
      (fv 0 = none ∧ (Nonempty (M.El ca) → Nonempty (M.El cb))) ∧
        (fv 1 = none ∧ (Nonempty (M.El cb) → Nonempty (M.El ca))) := by
    intro fv
    unfold Block.FieldsOK
    rw [← ctxVal_block pre hX hE hE₀ hctx, e1]
    have m3 := mem_den_imp (H := H) (ν := us) hE hΓ₁ (i := 0) (j := 1) (.var .sortDF)
      (.var .sortDF) (δ := Fin.init (Fin.init (Fin.append ps fv : Fin 4 → M.Obj))) (by exact hca) (by exact hcb)
      (Fin.init (Fin.append ps fv : Fin 4 → M.Obj) (Fin.last 2))
    have m4 := mem_den_imp (H := H) (ν := us) hE hΓ₂ (i := 1) (j := 0) (.var .sortDF)
      (.var .sortDF) (δ := Fin.init (Fin.append ps fv : Fin 4 → M.Obj)) (by exact hcb) (by exact hca)
      ((Fin.append ps fv : Fin 4 → M.Obj) (Fin.last 3))
    constructor
    · rintro ⟨⟨-, h3⟩, h4⟩
      exact ⟨m3.1 h3, m4.1 h4⟩
    · rintro ⟨h3, h4⟩
      refine ⟨⟨⟨⟨trivial, ?_⟩, ?_⟩, m3.2 h3⟩, m4.2 h4⟩
      · rw [den_sort]; change M.Mem (ps 0) _; rw [hca]; exact tyVal_mem_sortVal _ rfl
      · rw [den_sort]; change M.Mem (ps 1) _; rw [hcb]; exact tyVal_mem_sortVal _ rfl
  constructor
  · rintro ⟨t⟩
    cases t with
    | sup x a g =>
      obtain ⟨c, fv, hfv, -⟩ := a
      obtain rfl : c = 0 := Subsingleton.elim _ _
      obtain ⟨⟨-, h3⟩, ⟨-, h4⟩⟩ := (hF fv).1 hfv
      exact ⟨h3, h4⟩
  · rintro ⟨h3, h4⟩
    exact ⟨IW.sup _ ⟨0, ![none, none], (hF _).2 ⟨⟨rfl, h3⟩, ⟨rfl, h4⟩⟩,
      funext fun i => Fin.elim0 i⟩ fun b => Fin.elim0 b.1⟩

end NaturalModel.Struct3.SK
