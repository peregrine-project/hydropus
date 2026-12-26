module

public import MetaleanExt.StructSemantics.LamTele

/-!
# The values of the recursors

For a block `I` of `E` with head semantics `H`, at level values `us`, parameter values `pv`, the
level `u` of the motives and the values `mins` of the minor premises:

* `treeVal`: the encoded value of a tree (at block level `0` a proof, `none`);
* `recVal`: by recursion on trees, the minor premise of the constructor of the node applied to the
  field values, the values of the recursive fields and the induction hypotheses; the last two are
  abstractions over the telescopes of the recursive fields (`lamLv`), of the encoded subtrees and of
  the values of `recVal` at the subtrees;
* `recrVal`: the value of the recursor at a major premise: at block level `k + 1` the tree that the
  major premise encodes, at level `0` (large elimination from a proposition) any tree of the index.

The motives do not enter the value; they enter its type.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

namespace Block

variable {ζ : Sigs} (E : Env ζ) (M : StructModel.{w}) (H : HeadSem ζ M) {ι : IndSig}
  (I : Inductive ζ ι) (us : Fin ι.nlevels → Nat) (pv : Fin ι.nparams → M.Obj)
  (S : SmallModel M)

open Classical in
/-- The value of a tree. -/
noncomputable def treeVal (x : IdxSet M ι) (t : Tree E M H I us pv x) : M.Obj :=
  match I.level.eval us with
  | 0 => none
  | k + 1 =>
    if hs : ∀ x, S.Small k (Tree E M H I us pv x) then
      M.enc ⟨k + 1, S.code (hs x)⟩ ((S.codeEquiv (hs x)).symm t)
    else none

/-- The context of the fields of a constructor. -/
abbrev fieldCtx (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Ctx ζ ι.nlevels 0 (ι.nparams + (ι.ctors s c).nfields) :=
  I.params ++ (I.ctors s c).ordinaryTele

variable (u : Nat) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → M.Obj)

open Classical in
/-- The values of the recursive fields of a node. -/
noncomputable def recFieldVals (x : IdxSet M ι) (a : Shape E M H I us pv x)
    (ch : (b : Pos E M H I us pv x a) → Tree E M H I us pv (src E M H I us pv x a b)) :
    Fin (ι.ctors x.1 a.1).nrecFields → M.Obj := fun f =>
  lamLv E M H us (fieldCtx I x.1 a.1) ((I.ctors x.1 a.1).recursive f).tele (I.level.eval us)
    (Fin.append pv a.2.1) fun tv =>
      if h : CtxVal E M H us (fieldCtx I x.1 a.1 ++ ((I.ctors x.1 a.1).recursive f).tele)
          (Fin.append (Fin.append pv a.2.1) tv) then
        treeVal E M H I us pv S _ (ch ⟨f, tv, h⟩)
      else none

open Classical in
/-- The values of the induction hypotheses of a node. -/
noncomputable def ihVals (x : IdxSet M ι) (a : Shape E M H I us pv x)
    (ih : Pos E M H I us pv x a → M.Obj) :
    Fin (ι.ctors x.1 a.1).nrecFields → M.Obj := fun f =>
  lamLv E M H us (fieldCtx I x.1 a.1) ((I.ctors x.1 a.1).recursive f).tele u
    (Fin.append pv a.2.1) fun tv =>
      if h : CtxVal E M H us (fieldCtx I x.1 a.1 ++ ((I.ctors x.1 a.1).recursive f).tele)
          (Fin.append (Fin.append pv a.2.1) tv) then ih ⟨f, tv, h⟩
      else none

/-- The value of the recursor at a tree. -/
noncomputable def recVal : (x : IdxSet M ι) → Tree E M H I us pv x → M.Obj :=
  fun _ t => IW.rec (motive := fun _ _ => M.Obj)
    (fun x a ch ih => appChain (mins x.1 a.1)
      (Fin.append (Fin.append a.2.1 (recFieldVals E M H I us pv S x a ch))
        (ihVals E M H I us pv u x a ih)))
    t

theorem recVal_sup (x : IdxSet M ι) (a : Shape E M H I us pv x)
    (ch : (b : Pos E M H I us pv x a) → Tree E M H I us pv (src E M H I us pv x a b)) :
    recVal E M H I us pv S u mins x (.sup x a ch) = appChain (mins x.1 a.1)
      (Fin.append (Fin.append a.2.1 (recFieldVals E M H I us pv S x a ch))
        (ihVals E M H I us pv u x a fun b => recVal E M H I us pv S u mins _ (ch b))) := rfl

/-! ## The type of the values of the recursor at trees -/

section typing

variable {E M H I us pv S u mins}

variable (E M H I us pv S) in
/-- The type family of the trees, as codes of the level of the block. -/
noncomputable abbrev treeTy (x : IdxSet M ι) : M.U (I.level.eval us) :=
  M.decodeAt _ (indVal E M H I us pv S x.1 x.2)

variable (E M H I us pv S) in
/-- The type of a recursive field of a node. -/
noncomputable def recFieldTy (x : IdxSet M ι) (a : Shape E M H I us pv x)
    (f : Fin (ι.ctors x.1 a.1).nrecFields) : M.Ty :=
  piLv E M H us (fieldCtx I x.1 a.1) ((I.ctors x.1 a.1).recursive f).tele (I.level.eval us)
    (Fin.append pv a.2.1) fun tv => treeTy E M H I us pv S (srcIdx E M H I us pv x.1 a.1 a.2.1 f tv)

variable (E M H I us pv) in
/-- The type of an induction hypothesis of a node, for a motive family `P`. -/
noncomputable def ihTy (P : IdxSet M ι → M.Obj → M.U u) (x : IdxSet M ι)
    (a : Shape E M H I us pv x) (rv : Fin (ι.ctors x.1 a.1).nrecFields → M.Obj)
    (f : Fin (ι.ctors x.1 a.1).nrecFields) : M.Ty :=
  piLv E M H us (fieldCtx I x.1 a.1) ((I.ctors x.1 a.1).recursive f).tele u
    (Fin.append pv a.2.1) fun tv =>
      P (srcIdx E M H I us pv x.1 a.1 a.2.1 f tv) (appChain (rv f) tv)

variable (E M H I us pv S) in
/-- **The semantic typing of the minor premises** for a motive family `P`: applied to the fields of
a node, values of the recursive fields and induction hypotheses, a minor premise is a member of
the motive at the value of the constructor. -/
def CaseOK (P : IdxSet M ι → M.Obj → M.U u)
    (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → M.Obj) : Prop :=
  ∀ (x : IdxSet M ι) (a : Shape E M H I us pv x) (rv : Fin (ι.ctors x.1 a.1).nrecFields → M.Obj)
    (ihv : Fin (ι.ctors x.1 a.1).nrecFields → M.Obj),
    (∀ f, M.Mem (rv f) (recFieldTy E M H I us pv S x a f)) →
    (∀ f, M.Mem (ihv f) (ihTy E M H I us pv P x a rv f)) →
    M.Mem (appChain (mins x.1 a.1) (Fin.append (Fin.append a.2.1 rv) ihv))
      ⟨u, P x (ctorVal E M H I us pv S x.1 a.1 a.2.1 rv)⟩

/-- A tree is a member of the type of its index. -/
theorem treeVal_mem (hS : ∀ k, I.level.eval us = k + 1 → ∀ x, S.Small k (Tree E M H I us pv x))
    (x : IdxSet M ι) (t : Tree E M H I us pv x) :
    M.Mem (treeVal E M H I us pv S x t) ⟨I.level.eval us, treeTy E M H I us pv S x⟩ := by
  unfold treeTy treeVal indVal
  generalize hL : I.level.eval us = L at hS ⊢
  cases L with
  | zero =>
    rw [M.decodeAt_tyVal', M.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply]
    exact ⟨rfl, ⟨t⟩⟩
  | succ k =>
    have hs := hS k rfl
    simp only [dif_pos hs]
    rw [dif_pos (hs _), M.decodeAt_tyVal']
    exact ⟨_, rfl⟩

theorem ctorVal_recFieldVals_aux
    (hS : ∀ k, I.level.eval us = k + 1 → ∀ x, S.Small k (Tree E M H I us pv x))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (fv : Fin (ι.ctors s c).nfields → M.Obj)
    (hF : FieldsOK E M H I us pv s c fv) (iv : Fin (ι.nindices s) → M.Obj)
    (htgt : tgt E M H I us pv s c fv = iv)
    (ch : (b : Pos E M H I us pv ⟨s, iv⟩ ⟨c, fv, hF, htgt⟩) →
      Tree E M H I us pv (src E M H I us pv ⟨s, iv⟩ ⟨c, fv, hF, htgt⟩ b))
    (happ : ∀ b : Pos E M H I us pv ⟨s, iv⟩ ⟨c, fv, hF, htgt⟩,
      appChain (recFieldVals E M H I us pv S ⟨s, iv⟩ ⟨c, fv, hF, htgt⟩ ch b.1) b.2.1 =
        treeVal E M H I us pv S _ (ch b)) :
    ctorVal E M H I us pv S s c fv (recFieldVals E M H I us pv S ⟨s, iv⟩ ⟨c, fv, hF, htgt⟩ ch) =
      treeVal E M H I us pv S ⟨s, iv⟩ (IW.sup (⟨s, iv⟩ : IdxSet M ι)
        (⟨c, fv, hF, htgt⟩ : Shape E M H I us pv ⟨s, iv⟩) ch) := by
  subst htgt
  unfold ctorVal treeVal
  unfold treeVal at happ
  generalize hL : I.level.eval us = L at hS happ ⊢
  cases L with
  | zero => rfl
  | succ k =>
    have hs := hS k rfl
    simp only [dif_pos hs] at happ ⊢
    have hRec : RecOK E M H I us pv S k hs s c fv
        (recFieldVals E M H I us pv S (⟨s, tgt E M H I us pv s c fv⟩ : IdxSet M ι)
          (⟨c, fv, hF, rfl⟩ : Shape E M H I us pv ⟨s, tgt E M H I us pv s c fv⟩) ch) :=
      fun f tv htv => ⟨_, (happ ⟨f, tv, htv⟩).symm⟩
    rw [dif_pos (And.intro hF hRec)]
    congr 2
    congr 1
    funext b
    exact (Equiv.apply_eq_iff_eq_symm_apply _).2 (M.enc_inj _ ((M.enc_toElt _).trans (happ b)))

/-- The value of a constructor at the recursive fields rebuilt from the subtrees is the value of
the tree. -/
theorem ctorVal_recFieldVals
    (hS : ∀ k, I.level.eval us = k + 1 → ∀ x, S.Small k (Tree E M H I us pv x))
    (x : IdxSet M ι) (a : Shape E M H I us pv x)
    (ch : (b : Pos E M H I us pv x a) → Tree E M H I us pv (src E M H I us pv x a b))
    (happ : ∀ b : Pos E M H I us pv x a,
      appChain (recFieldVals E M H I us pv S x a ch b.1) b.2.1 =
        treeVal E M H I us pv S _ (ch b)) :
    ctorVal E M H I us pv S x.1 a.1 a.2.1 (recFieldVals E M H I us pv S x a ch) =
      treeVal E M H I us pv S x (.sup x a ch) := by
  obtain ⟨s, iv⟩ := x
  obtain ⟨c, fv, hF, htgt⟩ := a
  exact ctorVal_recFieldVals_aux hS s c fv hF iv htgt ch happ

variable (hE : EnvWF E) (hI : InductiveWF E I) (HS : HeadSound E M H us)
include hE hI HS

omit hE HS in
theorem fieldTele_ok (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields) :
    E[fieldCtx I s c ++ ((I.ctors s c).recursive f).tele] ⊢ ok := by
  have hpar : E[I.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI.params .nil
  have hctx : E[I.params ++ (I.ctors s c).ordinaryTele] ⊢ ok :=
    TeleWF.appendCtxWF ((hI.ctors s c).ordinaryTeleAux _ _) hpar
  exact TeleWF.appendCtxWF ((hI.ctors s c).recursive f).tele hctx

theorem fieldTele_sem (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields) :
    SemTele E M H us (fieldCtx I s c) ((I.ctors s c).recursive f).tele := by
  have hpar : E[I.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI.params .nil
  have hctx : E[I.params ++ (I.ctors s c).ordinaryTele] ⊢ ok :=
    TeleWF.appendCtxWF ((hI.ctors s c).ordinaryTeleAux _ _) hpar
  exact semTele_of_sound hE HS hctx ((hI.ctors s c).recursive f).tele

/-- The recursive fields rebuilt from the subtrees, applied to a valuation of their telescope. -/
theorem appChain_recFieldVals
    (hS : ∀ k, I.level.eval us = k + 1 → ∀ x, S.Small k (Tree E M H I us pv x))
    (x : IdxSet M ι) (a : Shape E M H I us pv x)
    (ch : (b : Pos E M H I us pv x a) → Tree E M H I us pv (src E M H I us pv x a b))
    (b : Pos E M H I us pv x a) :
    appChain (recFieldVals E M H I us pv S x a ch b.1) b.2.1 = treeVal E M H I us pv S _ (ch b) := by
  unfold recFieldVals
  rw [appChain_lamLv_sem hE _ (fieldTele_ok hI _ _ b.1) (fieldTele_sem hE hI HS _ _ b.1)
    (C := fun tv => treeTy E M H I us pv S (srcIdx E M H I us pv x.1 a.1 a.2.1 b.1 tv))
    (fun tv htv => by rw [dif_pos htv]; exact treeVal_mem hS _ _) b.2.1 b.2.2, dif_pos b.2.2]
  exact rfl

/-- The recursive fields rebuilt from the subtrees are members of their types. -/
theorem recFieldVals_mem
    (hS : ∀ k, I.level.eval us = k + 1 → ∀ x, S.Small k (Tree E M H I us pv x))
    (x : IdxSet M ι) (a : Shape E M H I us pv x)
    (ch : (b : Pos E M H I us pv x a) → Tree E M H I us pv (src E M H I us pv x a b))
    (f : Fin (ι.ctors x.1 a.1).nrecFields) :
    M.Mem (recFieldVals E M H I us pv S x a ch f) (recFieldTy E M H I us pv S x a f) := by
  refine mem_lamLv_piLv hE _ (fieldTele_ok hI _ _ f) (fieldTele_sem hE hI HS _ _ f)
    a.2.2.1 fun tv htv => ?_
  rw [dif_pos htv]
  exact treeVal_mem hS _ _

/-- **The value of the recursor at a tree is a member of the motive** at the value of the tree. -/
theorem recVal_mem (hS : ∀ k, I.level.eval us = k + 1 → ∀ x, S.Small k (Tree E M H I us pv x))
    {P : IdxSet M ι → M.Obj → M.U u} (hcase : CaseOK E M H I us pv S P mins)
    (x : IdxSet M ι) (t : Tree E M H I us pv x) :
    M.Mem (recVal E M H I us pv S u mins x t) ⟨u, P x (treeVal E M H I us pv S x t)⟩ := by
  induction t with
  | sup x a ch ih =>
    rw [recVal_sup, ← ctorVal_recFieldVals hS x a ch (appChain_recFieldVals hE hI HS hS x a ch)]
    refine hcase x a _ _ (recFieldVals_mem hE hI HS hS x a ch) fun f => ?_
    refine mem_lamLv_piLv hE _ (fieldTele_ok hI _ _ f) (fieldTele_sem hE hI HS _ _ f)
      a.2.2.1 fun tv htv => ?_
    rw [dif_pos htv]
    have h := ih ⟨f, tv, htv⟩
    rw [← appChain_recFieldVals hE hI HS hS x a ch ⟨f, tv, htv⟩] at h
    exact h

end typing

end Block

variable {M : StructModel.{w}} (S : SmallModel M)

open Classical in
/-- **The values of the recursors.** -/
noncomputable def recrVal : RecrSem M := fun _ E H _ I s us u pv _ mins iv maj =>
  match I.level.eval us with
  | 0 =>
    if h : Nonempty (Block.Tree E M H I us pv ⟨s, iv⟩) then
      Block.recVal E M H I us pv S u mins _ (Classical.choice h)
    else none
  | k + 1 =>
    if hs : ∀ x, S.Small k (Block.Tree E M H I us pv x) then
      if hm : M.Mem maj ⟨k + 1, S.code (hs ⟨s, iv⟩)⟩ then
        Block.recVal E M H I us pv S u mins _ ((S.codeEquiv (hs _)) (M.toElt hm))
      else none
    else none

open Classical in
/-- **The value of the recursor is a member of the motive at the major premise.** -/
theorem recrVal_mem {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ι : IndSig} {I : Inductive ζ ι}
    {us : Fin ι.nlevels → Nat} (hE : EnvWF E) (hI : InductiveWF E I) (HS : HeadSound E M H us)
    {pv : Fin ι.nparams → M.Obj} {u : Nat} (mv : Fin ι.nsorts → M.Obj)
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → M.Obj} {P : IdxSet M ι → M.Obj → M.U u}
    (hcase : Block.CaseOK E M H I us pv S P mins) (s : Fin ι.nsorts)
    (iv : Fin (ι.nindices s) → M.Obj) {maj : M.Obj}
    (hmaj : M.Mem maj (M.decode (Block.indVal E M H I us pv S s iv))) :
    M.Mem (recrVal S ζ E H ι I s us u pv mv mins iv maj) ⟨u, P ⟨s, iv⟩ maj⟩ := by
  have hS : ∀ k, I.level.eval us = k + 1 → ∀ x, S.Small k (Block.Tree E M H I us pv x) :=
    fun k hk x => small_tree_of_wf S hE hI HS hk pv x
  have hrec := Block.recVal_mem hE hI HS hS hcase
  unfold recrVal
  unfold Block.indVal at hmaj
  have htv : ∀ (x : IdxSet M ι) (t : Block.Tree E M H I us pv x),
      Block.treeVal E M H I us pv S x t = (match I.level.eval us with
        | 0 => none
        | k + 1 => if hs : ∀ x, S.Small k (Block.Tree E M H I us pv x) then
            M.enc ⟨k + 1, S.code (hs x)⟩ ((S.codeEquiv (hs x)).symm t) else none) := fun _ _ => rfl
  simp only [htv] at hrec
  generalize hL : I.level.eval us = L at hS hrec hmaj ⊢
  cases L with
  | zero =>
    rw [M.decode_tyVal, M.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply] at hmaj
    obtain ⟨rfl, hne⟩ := hmaj
    simp only [dif_pos hne]
    exact hrec _ _
  | succ k =>
    have hs := hS k rfl
    simp only [dif_pos hs] at hrec ⊢
    simp only [dif_pos (hs _)] at hmaj
    rw [M.decode_tyVal] at hmaj
    rw [dif_pos hmaj]
    have h := hrec ⟨s, iv⟩ ((S.codeEquiv (hs _)) (M.toElt hmaj))
    rwa [Equiv.symm_apply_apply, M.enc_toElt] at h

end Metalean.StructSemantics
