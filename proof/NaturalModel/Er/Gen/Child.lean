import NaturalModel.Er.Gen.Blocks

/-!
# The structural order on the values of an inductive type

`Child E H η us pv y' y`: the value `y'` at an index is a recursive field of the constructor value `y`
at an index, applied to a valuation of the telescope of the field. `child_wf`: it is well founded, for
every valid block. The index belongs to the relation: in a model the types at two indices may have
one code, and then a value alone does not determine its tree.

It is the measure of the fixpoints that the kernel accepts by structural recursion.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics
open NaturalModel.Struct3
open NaturalModel.Struct3.SK (SmallModelK)

universe w

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ι : IndSig}

variable (E H) in
/-- **The immediate subterms of a value of an inductive type**, with their sorts and indices. -/
def Child (η : Head ζ (.inductive ι)) (us : Fin ι.nlevels → Nat) (pv : Fin ι.nparams → M.Obj)
    (y' y : IdxSet M ι × M.Obj) : Prop :=
  ∃ (c : Fin (ι.nctors y.1.1)) (fv : Fin (ι.ctors y.1.1 c).nfields → M.Obj)
    (rv : Fin (ι.ctors y.1.1 c).nrecFields → M.Obj) (f : Fin (ι.ctors y.1.1 c).nrecFields)
    (tv : Fin ((ι.ctors y.1.1 c).recursiveArity f) → M.Obj),
    y.2 = H.ctor η y.1.1 c us pv fv rv ∧ y.2 ≠ none ∧
    Block.tgt E M H (E.get η).block us pv y.1.1 c fv = y.1.2 ∧
    CtxVal E M H us ((E.get η).block.params ++ ((E.get η).block.ctors y.1.1 c).ordinaryTele ++
      (((E.get η).block.ctors y.1.1 c).recursive f).tele) (Fin.append (Fin.append pv fv) tv) ∧
    y'.1 = Block.srcIdx E M H (E.get η).block us pv y.1.1 c fv f tv ∧
    y'.2 = appChain (rv f) tv

section block

variable {S : SmallModelK M} {R : RecrSem M} {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
  {I₀ : Inductive ζ₀ ι} (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive ι) (SK.blockSem S R E₀ H₀ I₀)).ExtendsP pre.sigs H)
  (hE : EnvWF E) (hE₀ : EnvWF (E₀.snoc (.inductive I₀)))
include hX hE hE₀

theorem tgt_block (us : Fin ι.nlevels → Nat) (pv : Fin ι.nparams → M.Obj) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (fv : Fin (ι.ctors s c).nfields → M.Obj) :
    Block.tgt E M H (E.get (Head.here.map pre.sigs)).block us pv s c fv =
      Block.tgt E₀ M H₀ I₀ us pv s c fv := by
  have hI₀ := SK.inductiveWF_of_snoc hE₀
  have hpar : E₀[I₀.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI₀.params .nil
  have hctx : E₀[I₀.params ++ (I₀.ctors s c).ordinaryTele] ⊢ ok :=
    TeleWF.appendCtxWF ((hI₀.ctors s c).ordinaryTeleAux _ _) hpar
  funext i
  unfold Block.tgt
  rw [SK.block_of_pre pre, SK.ctx_map_eq pre hX hE hE₀]
  exact SK.den_block pre hX hE hE₀ hctx ((hI₀.ctors s c).targetIndices i) _

theorem recCtx_block (us : Fin ι.nlevels → Nat) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields)
    (δ : Fin (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f) → M.Obj) :
    CtxVal E M H us ((E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTele ++
        (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).tele) δ ↔
      CtxVal E₀ M H₀ us (I₀.params ++ (I₀.ctors s c).ordinaryTele ++
        ((I₀.ctors s c).recursive f).tele) δ := by
  have hI₀ := SK.inductiveWF_of_snoc hE₀
  rw [SK.block_of_pre pre, SK.ctx_map_eq pre hX hE hE₀]
  change CtxVal E M H us
    (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι))
      (I₀.params ++ (I₀.ctors s c).ordinaryTele)) ++
      Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) ((I₀.ctors s c).recursive f).tele)) _ ↔ _
  rw [← Ctx.map_append, ← Ctx.map_append]
  exact SK.ctxVal_block pre hX hE hE₀ (SK.Block.fieldTele_ok hI₀ s c f) _

theorem srcIdx_block (us : Fin ι.nlevels → Nat) (pv : Fin ι.nparams → M.Obj) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (fv : Fin (ι.ctors s c).nfields → M.Obj)
    (f : Fin (ι.ctors s c).nrecFields) (tv : Fin ((ι.ctors s c).recursiveArity f) → M.Obj) :
    Block.srcIdx E M H (E.get (Head.here.map pre.sigs)).block us pv s c fv f tv =
      Block.srcIdx E₀ M H₀ I₀ us pv s c fv f tv := by
  have hI₀ := SK.inductiveWF_of_snoc hE₀
  unfold Block.srcIdx
  congr 1
  funext i
  rw [SK.block_of_pre pre, SK.ctx_map_eq pre hX hE hE₀]
  change den E M H us
    (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι))
      (I₀.params ++ (I₀.ctors s c).ordinaryTele)) ++
      Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) ((I₀.ctors s c).recursive f).tele))
    (Expr.map pre.sigs (Expr.map (stepP (sig := .inductive ι))
      (((I₀.ctors s c).recursive f).indices i))) _ = _
  rw [← Ctx.map_append, ← Ctx.map_append]
  exact SK.den_block pre hX hE hE₀ (SK.Block.fieldTele_ok hI₀ s c f)
    ((((hI₀.ctors s c).recursive f).indices) i) _

end block

/-- **The structural order is well founded.** -/
theorem child_wf {S : SmallModelK M} {R : RecrSem M} (hE : EnvWF E)
    {η : Head ζ (.inductive ι)} (hok : SK.BlockOK S R E H η) (us : Fin ι.nlevels → Nat)
    (pv : Fin ι.nparams → M.Obj) : WellFounded (Child E H η us pv) := by
  obtain ⟨ζ₀, E₀, H₀, I, pre, rfl, hX, hE₀, HS₀⟩ := hok
  have hct : ∀ s c fv rv, H.ctor (Head.here.map pre.sigs) s c us pv fv rv =
      SK.Block.ctorVal E₀ M H₀ I us pv S s c fv rv := fun s c fv rv => by
    rw [hX.ctor Head.here]; rfl
  cases hL : I.level.eval us with
  | zero =>
    refine ⟨fun y => ⟨_, ?_⟩⟩
    rintro y' ⟨c, fv, rv, f, tv, h1, h2, -⟩
    refine absurd (h1.trans ((hct _ _ _ _).trans ?_)) h2
    unfold SK.Block.ctorVal
    rw [hL]
  | succ lev =>
    have hsm : ∀ x, S.Small lev (Block.Tree E₀ M H₀ I us pv x) := fun x =>
      SK.small_tree_of_wf S (envWF_of_snoc hE₀) (SK.inductiveWF_of_snoc hE₀) (HS₀ _) hL pv x
    -- a value with a predecessor is the value of a tree
    have key : ∀ y' y, Child E H (Head.here.map pre.sigs) us pv y' y →
        ∃ (c : Fin (ι.nctors y.1.1)) (fv : Fin (ι.ctors y.1.1 c).nfields → M.Obj)
          (hF : Block.FieldsOK E₀ M H₀ I us pv y.1.1 c fv)
          (ht : Block.tgt E₀ M H₀ I us pv y.1.1 c fv = y.1.2)
          (ch : (b : Block.Pos E₀ M H₀ I us pv y.1 ⟨c, fv, hF, ht⟩) →
            Block.Tree E₀ M H₀ I us pv (Block.src E₀ M H₀ I us pv _ _ b))
          (b : Block.Pos E₀ M H₀ I us pv y.1 ⟨c, fv, hF, ht⟩),
          y.2 = SK.Block.treeVal E₀ M H₀ I us pv S y.1 (.sup _ ⟨c, fv, hF, ht⟩ ch) ∧
          y' = (Block.src E₀ M H₀ I us pv _ _ b, SK.Block.treeVal E₀ M H₀ I us pv S _ (ch b)) := by
      rintro ⟨x', o'⟩ ⟨⟨s, iv⟩, o⟩ ⟨c, fv, rv, f, tv, h1, h2, h3, h4, h5, h6⟩
      dsimp only at c fv rv f tv h1 h2 h3 h4 h5 h6 ⊢
      rw [tgt_block pre hX hE hE₀] at h3
      rw [recCtx_block pre hX hE hE₀] at h4
      rw [srcIdx_block pre hX hE hE₀] at h5
      rw [hct] at h1
      subst h1 h3 h5 h6
      obtain ⟨hF, ch, ht, hch⟩ := ctorVal_specG hL hsm s c fv rv h2
      exact ⟨c, fv, hF, rfl, ch, ⟨f, tv, h4⟩, ht, Prod.ext rfl (hch ⟨f, tv, h4⟩).symm⟩
    have inj : ∀ {x : IdxSet M ι} {a a' : Block.Shape E₀ M H₀ I us pv x}
        {ch : (b : Block.Pos E₀ M H₀ I us pv x a) → Block.Tree E₀ M H₀ I us pv
          (Block.src E₀ M H₀ I us pv x a b)}
        {ch' : (b : Block.Pos E₀ M H₀ I us pv x a') → Block.Tree E₀ M H₀ I us pv
          (Block.src E₀ M H₀ I us pv x a' b)},
        (IW.sup x a ch : Block.Tree E₀ M H₀ I us pv x) = IW.sup x a' ch' →
        ∀ q, ∃ p, ((Block.src E₀ M H₀ I us pv x a p,
            SK.Block.treeVal E₀ M H₀ I us pv S _ (ch p)) : IdxSet M ι × M.Obj) =
          (Block.src E₀ M H₀ I us pv x a' q, SK.Block.treeVal E₀ M H₀ I us pv S _ (ch' q)) := by
      intro x a a' ch ch' h
      cases h
      exact fun q => ⟨q, rfl⟩
    have acc : ∀ x (t : Block.Tree E₀ M H₀ I us pv x),
        Acc (Child E H (Head.here.map pre.sigs) us pv)
          (x, SK.Block.treeVal E₀ M H₀ I us pv S x t) := by
      intro x t
      induction t with
      | sup x a ch ih =>
        refine ⟨_, fun y' h => ?_⟩
        obtain ⟨c, fv, hF, ht, ch', b, e, rfl⟩ := key _ _ h
        dsimp only at c fv hF ht ch' b e ⊢
        rw [treeVal_eqG hL hsm, treeVal_eqG hL hsm] at e
        have e' := (S.codeKEquiv (hsm x)).symm.injective (M.enc_inj _ e)
        obtain ⟨p, hp⟩ := inj e' b
        exact hp ▸ ih p
    refine ⟨fun y => ⟨_, fun y' h => ?_⟩⟩
    obtain ⟨c, fv, hF, ht, ch, b, -, rfl⟩ := key _ _ h
    exact acc _ _

end NaturalModel.E4.Gen
