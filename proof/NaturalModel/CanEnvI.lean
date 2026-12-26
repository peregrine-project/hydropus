import NaturalModel.CanNatI

open Metalean.OldSet

/-!
# Environments with indexed families in `Type` — the glued model

`DEQI`: `DEQW` (`DEQL` with every propositional block without indices and recursive fields,
`PBlockW`) with `IBlock`s (indexed families in `Type` with polymorphic or first-order fields:
`Vector α n`; not `Fin n`, whose field `isLt` is a sort of the propositional indexed family
`Nat.le`). The fresh atoms of a block are the `IBlock` atoms if its level is never
`0` and it has indices (`HasIdx`), and the `DEQL` atoms otherwise. The ordinary fields of
`FBlock`s, `GBlock`s and `IBlock`s must not be sorts of blocks with parameter fields or indices
(`SideOKI`).
-/

namespace NaturalModel.Can

open CategoryTheory Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- Some sort has indices. -/
def HasIdx (ι : IndSig) : Prop := ∃ s, ι.nindices s ≠ 0

theorem noIdx_of_not {ι : IndSig} (h : ¬ HasIdx ι) : ∀ s, ι.nindices s = 0 :=
  fun s => by_contra fun hs => h ⟨s, hs⟩

theorem IBlock.map {ζ₁ ζ₂ : Sigs} {ι : IndSig} {I : Inductive ζ₁ ι} (h : IBlock I) (pre : ζ₁ ⟶ ζ₂) :
    IBlock (I.map pre) where
  arity0 := h.arity0
  large ls := h.large ls
  fieldKind s c f := by
    rcases h.fieldKind s c f with ⟨p, lp, hty, hpp, hle⟩ | ⟨ι', η', s', ls', ps', is', hne, hty⟩
    · refine .inl ⟨p, lp, ?_, ?_, hle⟩
      · show (((I.ctors s c).ordinary f).type).map pre = _
        rw [hty]
        rfl
      · show (I.params.map pre).entry _ _ = _
        rw [← Ctx.entry_map, hpp]
        rfl
    · refine .inr ⟨ι', η'.map pre, s', ls', fun p => (ps' p).map pre, fun i => (is' i).map pre, hne, ?_⟩
      show (((I.ctors s c).ordinary f).type).map pre = _
      rw [hty]
      rfl

/-- The ordinary fields that are sorts of blocks are sorts of blocks without parameter fields
and without indices. -/
def SideOKI {ζ : Sigs} (E : Env ζ) {ι : IndSig} (I : Inductive ζ ι) : Prop :=
  ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields) {ι' : IndSig}
    (η' : Head ζ (.inductive ι')) (s' : Fin ι'.nsorts) (ls' : Fin ι'.nlevels → Level ι.nlevels)
    (ps' : Fin ι'.nparams → Expr ζ ι.nlevels (ι.nparams + f.val))
    (is' : Fin (ι'.nindices s') → Expr ζ ι.nlevels (ι.nparams + f.val)),
    ((I.ctors s c).ordinary f).type = .ind η' s' ls' ps' is' → ¬ VarF (E.get η').block ∧ ¬ HasIdx ι'

theorem sideOKI_step {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} (entry : Entry ζ₀ sig) {ι : IndSig}
    {I : Inductive ζ₀ ι} (h : SideOKI E' I) : SideOKI (E'.snoc entry) (I.map (stepS ζ₀ sig)) := by
  intro s c f ι' η'' s' ls' ps' is' hty
  obtain ⟨η₀, ps₀, is₀, hty₀, hη⟩ := expr_map_ind_inv (stepS ζ₀ sig) _ η'' s' ls' ps' is' hty
  subst hη
  have := h s c f η₀ s' ls' ps₀ is₀ hty₀
  exact ⟨fun hv => this.1 ((varF_there entry η₀).mp hv), this.2⟩

theorem SideOKI.toSideOK {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (h : SideOKI E I) :
    SideOK E I :=
  fun s c f _ η' s' ls' ps' is' hty => (h s c f η' s' ls' ps' is' hty).1

/-- `DEQW` with indexed families in `Type`. -/
inductive DEQI : {ζ : Sigs} → Env ζ → Prop
  | nil : DEQI .nil
  | def {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t e : Expr ζ ℓ 0} : DEQI E → DEQI (E.snoc (.def t e))
  | eq {ζ : Sigs} {E : Env ζ} : DEQI E → DEQI (E.snoc (.inductive Eq.block))
  | quot {ζ : Sigs} {E : Env ζ} (η : Head ζ (.inductive Eq.sig)) : DEQI E → DEQI (E.snoc (.quot η))
  | enum {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hEn : EnumBlock I) : DEQI E → DEQI (E.snoc (.inductive I))
  | fblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hF : FBlock I) (hside : SideOKI E I) : DEQI E → DEQI (E.snoc (.inductive I))
  | gblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hG : GBlock I) (hside : SideOKI E I) : DEQI E → DEQI (E.snoc (.inductive I))
  | pblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hP : PBlockW I) : DEQI E → DEQI (E.snoc (.inductive I))
  | iblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hI : IBlock I) (hidx : HasIdx ι) (hside : SideOKI E I) : DEQI E → DEQI (E.snoc (.inductive I))

namespace DEQI

variable {ζ : Sigs} {E : Env ζ}

theorem toG (h : DEQI E) : DEQG E := by
  induction h with
  | nil => exact .nil
  | «def» _ ih => exact .def ih
  | eq _ ih => exact .eq ih
  | quot η _ ih => exact .quot η ih
  | enum hne hEn _ ih =>
    exact .glue hne (fun s c f => absurd (f.isLt.trans_eq (hEn.noRec s c)) (Nat.not_lt_zero _)) ih
  | fblock hne hF _ _ ih => exact .glue hne hF.arity0 ih
  | gblock hne hG _ _ ih => exact .glue hne hG.arity0 ih
  | pblock hne hP _ ih =>
    exact .glue hne (fun s c f => absurd (f.isLt.trans_eq (hP.noRec s c)) (Nat.not_lt_zero _)) ih
  | iblock hne hI _ _ _ ih => exact .glue hne hI.arity0 ih

/-- Every non-`Eq` block is an `FBlock`, a `GBlock`, an enumeration block, a `PBlock` or an
`IBlock` with indices. -/
theorem kindBlock (h : DEQI E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) :
    FBlock (E.get η).block ∨ GBlock (E.get η).block ∨ EnumBlock (E.get η).block ∨
      PBlockW (E.get η).block ∨ (IBlock (E.get η).block ∧ HasIdx ι) := by
  induction h with
  | nil => nomatch η
  | @«def» ζ' E' ℓ t e _ ih => cases η with
    | there η =>
      rw [DEQL.blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _)
        (Or.imp (·.map _) (fun h => ⟨h.1.map _, h.2⟩))))
  | @eq ζ' E' _ ih => cases η with
    | here => exact absurd rfl hne
    | there η =>
      rw [DEQL.blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _)
        (Or.imp (·.map _) (fun h => ⟨h.1.map _, h.2⟩))))
  | @quot ζ' E' η₀ _ ih => cases η with
    | there η =>
      rw [DEQL.blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _)
        (Or.imp (·.map _) (fun h => ⟨h.1.map _, h.2⟩))))
  | @enum ζ' E' ι' I' _ hEn _ ih => cases η with
    | here => rw [DEQL.blk_here]; exact .inr (.inr (.inl (hEn.map _)))
    | there η =>
      rw [DEQL.blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _)
        (Or.imp (·.map _) (fun h => ⟨h.1.map _, h.2⟩))))
  | @fblock ζ' E' ι' I' _ hF _ _ ih => cases η with
    | here => rw [DEQL.blk_here]; exact .inl (hF.map _)
    | there η =>
      rw [DEQL.blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _)
        (Or.imp (·.map _) (fun h => ⟨h.1.map _, h.2⟩))))
  | @gblock ζ' E' ι' I' _ hG _ _ ih => cases η with
    | here => rw [DEQL.blk_here]; exact .inr (.inl (hG.map _))
    | there η =>
      rw [DEQL.blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _)
        (Or.imp (·.map _) (fun h => ⟨h.1.map _, h.2⟩))))
  | @pblock ζ' E' ι' I' _ hP _ ih => cases η with
    | here => rw [DEQL.blk_here]; exact .inr (.inr (.inr (.inl (hP.map _))))
    | there η =>
      rw [DEQL.blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _)
        (Or.imp (·.map _) (fun h => ⟨h.1.map _, h.2⟩))))
  | @iblock ζ' E' ι' I' _ hI hidx _ _ ih => cases η with
    | here => rw [DEQL.blk_here]; exact .inr (.inr (.inr (.inr ⟨hI.map _, hidx⟩)))
    | there η =>
      rw [DEQL.blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _)
        (Or.imp (·.map _) (fun h => ⟨h.1.map _, h.2⟩))))

/-- The side condition of the blocks with numeral or tuple carriers. -/
theorem sideOKI (h : DEQI E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : LgB (E.get η).block) : SideOKI E (E.get η).block := by
  induction h with
  | nil => nomatch η
  | @«def» ζ' E' ℓ t e _ ih => cases η with
    | there η =>
      rw [DEQL.blk_there] at hl ⊢
      exact sideOKI_step _ (ih η hl)
  | @eq ζ' E' _ ih => cases η with
    | here => exact absurd rfl hne
    | there η =>
      rw [DEQL.blk_there] at hl ⊢
      exact sideOKI_step _ (ih η hl)
  | @quot ζ' E' η₀ _ ih => cases η with
    | there η =>
      rw [DEQL.blk_there] at hl ⊢
      exact sideOKI_step _ (ih η hl)
  | @enum ζ' E' ι' I' _ hEn _ ih => cases η with
    | here =>
      intro s c f
      exact absurd (f.isLt.trans_eq (hEn.noFields s c)) (Nat.not_lt_zero _)
    | there η =>
      rw [DEQL.blk_there] at hl ⊢
      exact sideOKI_step _ (ih η hl)
  | @fblock ζ' E' ι' I' _ _ hs _ ih => cases η with
    | here => rw [DEQL.blk_here]; exact sideOKI_step _ hs
    | there η =>
      rw [DEQL.blk_there] at hl ⊢
      exact sideOKI_step _ (ih η hl)
  | @gblock ζ' E' ι' I' _ _ hs _ ih => cases η with
    | here => rw [DEQL.blk_here]; exact sideOKI_step _ hs
    | there η =>
      rw [DEQL.blk_there] at hl ⊢
      exact sideOKI_step _ (ih η hl)
  | @pblock ζ' E' ι' I' _ hP _ ih => cases η with
    | here =>
      rw [DEQL.blk_here] at hl
      exact absurd hl (lg_not_of_zero hP.zero)
    | there η =>
      rw [DEQL.blk_there] at hl ⊢
      exact sideOKI_step _ (ih η hl)
  | @iblock ζ' E' ι' I' _ _ _ hs _ ih => cases η with
    | here => rw [DEQL.blk_here]; exact sideOKI_step _ hs
    | there η =>
      rw [DEQL.blk_there] at hl ⊢
      exact sideOKI_step _ (ih η hl)

theorem iblock_of (h : DEQI E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hi : HasIdx ι) : IBlock (E.get η).block := by
  obtain ⟨s, hs⟩ := hi
  rcases h.kindBlock η hne with hF | hG | hEn | hP | hI
  · exact absurd (hF.noIdx s) hs
  · exact absurd (hG.noIdx s) hs
  · exact absurd (hEn.noIdx s) hs
  · exact absurd (hP.noIdx s) hs
  · exact hI.1

theorem fblock_of (h : DEQI E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : LgB (E.get η).block) (hi : ¬ HasIdx ι) (hv : ¬ VarF (E.get η).block) :
    FBlock (E.get η).block := by
  rcases h.kindBlock η hne with hF | hG | hEn | hP | hI
  · exact hF
  · exact hG.toF hv
  · exact hEn.toF hl
  · exact absurd hl (lg_not_of_zero hP.zero)
  · exact absurd hI.2 hi

theorem gblock_of (h : DEQI E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : LgB (E.get η).block) (hi : ¬ HasIdx ι) (hv : VarF (E.get η).block) :
    GBlock (E.get η).block := by
  rcases h.kindBlock η hne with hF | hG | hEn | hP | hI
  · exact absurd hv hF.not_varF
  · exact hG
  · exact absurd hv hEn.not_varF
  · exact absurd hl (lg_not_of_zero hP.zero)
  · exact absurd hI.2 hi

theorem pblock_of (h : DEQI E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hz : ZeroB (E.get η).block) : PBlockW (E.get η).block := by
  rcases h.kindBlock η hne with hF | hG | hEn | hP | hI
  · exact absurd hF.large (lg_not_of_zero hz)
  · exact absurd hG.large (lg_not_of_zero hz)
  · exact hEn.toPW hz
  · exact hP
  · exact absurd hI.1.large (lg_not_of_zero hz)

theorem enumBlock_of (h : DEQI E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : ¬ LgB (E.get η).block) (hz : ¬ ZeroB (E.get η).block) : EnumBlock (E.get η).block := by
  rcases h.kindBlock η hne with hF | hG | hEn | hP | hI
  · exact absurd hF.large hl
  · exact absurd hG.large hl
  · exact hEn
  · exact absurd hP.zero hz
  · exact absurd hI.1.large hl

theorem lgB_of_idx (h : DEQI E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hi : HasIdx ι) : LgB (E.get η).block :=
  (h.iblock_of η hne hi).large

end DEQI

variable {ζ : Sigs} {E : Env ζ}

theorem tofB_map {ζ₁ ζ₂ : Sigs} {ι : IndSig} (I : Inductive ζ₁ ι) (pre : ζ₁ ⟶ ζ₂)
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}} (hmap : AtomsMap pre ε₁ ε₂)
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) :
    TofB E (I.map pre) ε₂ ls vps = TofB E I ε₁ ls vps := by
  funext s c vf i
  unfold TofB
  show zden (canZ E) ε₂ ![] _ ((((I.ctors s c).targetIndices i)).map pre){ls} = _
  rw [← Expr.map_instL, zden_map _ hmap]

theorem rofB_map {ζ₁ ζ₂ : Sigs} {ι : IndSig} (I : Inductive ζ₁ ι) (pre : ζ₁ ⟶ ζ₂)
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}} (hmap : AtomsMap pre ε₁ ε₂)
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) :
    RofB E (I.map pre) ε₂ ls vps = RofB E I ε₁ ls vps := by
  funext s c vf f i
  unfold RofB
  show zden (canZ E) ε₂ ![] _ ((((I.ctors s c).recursive f).indices i).map pre){ls} = _
  rw [← Expr.map_instL, zden_map _ hmap]

theorem poof_map {ζ₁ ζ₂ : Sigs} {ι : IndSig} (I : Inductive ζ₁ ι) (pre : ζ₁ ⟶ ζ₂)
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}} (hmap : AtomsMap pre ε₁ ε₂)
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) :
    POof E (I.map pre) ε₂ ls vps = POof E I ε₁ ls vps := by
  unfold POof
  refine propext (forall_congr' fun p => ?_)
  show vps p ∈ fst (zden (canZ E) ε₂ ![] _ (((I.params.map pre).entry _ _){ls})) ↔ _
  rw [← Ctx.entry_map, ← Expr.map_instL, zden_map _ hmap]

open Classical in
/-- The fresh atoms of a block: the `IBlock` atoms if `b₀`, the `DEQL` atoms otherwise. -/
noncomputable def freshIC {ζ₀ : Sigs} {ι : IndSig} (b₀ b₁ b₂ b₃ : Prop) (ε' : Atom ζ₀ 0 → ZFSet.{u})
    (I : Inductive ζ₀ ι) (P : ζ₀.snoc (.inductive ι) ⟶ ζ) :
    Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}
  | .ind .here s ls vps vis =>
    if b₀ then icode E (Head.here.map P) ls (KofB E I ε' ls vps) (TofB E I ε' ls vps)
      (RofB E I ε' ls vps) (XofB I vps) (POof E I ε' ls vps) s vis
    else freshLC (E := E) b₁ b₂ b₃ ε' I P (.ind .here s ls vps vis)
  | .ctor .here s c ls vps vfds vrec =>
    if b₀ then gnode c.val vfds vrec else freshLC (E := E) b₁ b₂ b₃ ε' I P (.ctor .here s c ls vps vfds vrec)
  | .recr .here s ls l vps vms vmins vis vmaj =>
    if b₀ then irecv (KofB E I ε' ls vps) (TofB E I ε' ls vps) (RofB E I ε' ls vps) vmins s vis vmaj
    else freshLC (E := E) b₁ b₂ b₃ ε' I P (.recr .here s ls l vps vms vmins vis vmaj)
  | a => freshLC (E := E) b₁ b₂ b₃ ε' I P a

theorem old_iAtomsC {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} {entry : Entry ζ₀ sig}
    {ε' : Atom ζ₀ 0 → ZFSet.{u}} {fresh : Atom (ζ₀.snoc sig) 0 → ZFSet.{u}} {ι : IndSig}
    {η : Head ζ₀ (.inductive ι)} {ηr : Head ζ (.inductive ι)} (A : CanIAtoms E E' ε' η ηr) :
    CanIAtoms E (E'.snoc entry) (atomBelow ε' fresh) (Head.there η) ηr where
  ind s ls vps vis := by
    rw [DEQL.blk_there, kofB_map _ _ (atomBelow.map ε' fresh), tofB_map _ _ (atomBelow.map ε' fresh),
      rofB_map _ _ (atomBelow.map ε' fresh), poof_map _ _ (atomBelow.map ε' fresh), xofB_map]
    exact (congrFun (atomBelow.map ε' fresh) (.ind η s ls vps vis)).trans (A.ind s ls vps vis)
  ctor s c ls vps vfds vrec :=
    (congrFun (atomBelow.map ε' fresh) (.ctor η s c ls vps vfds vrec)).trans
      (A.ctor s c ls vps vfds vrec)
  recr s ls l vps vms vmins vis vmaj := by
    rw [DEQL.blk_there, kofB_map _ _ (atomBelow.map ε' fresh), tofB_map _ _ (atomBelow.map ε' fresh),
      rofB_map _ _ (atomBelow.map ε' fresh)]
    exact (congrFun (atomBelow.map ε' fresh) (.recr η s ls l vps vms vmins vis vmaj)).trans
      (A.recr s ls l vps vms vmins vis vmaj)

variable (E) in
/-- The non-`Eq` heads of a prefix denote the atoms of their images. -/
def IAtomsAll {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) :
    Prop :=
  ∀ {ι : IndSig} (η : Head ζ₁ (.inductive ι)), ι ≠ Eq.sig →
    (LgB (E₁.get η).block ∧ HasIdx ι → CanIAtoms E E₁ ε₁ η (η.map pre.sigs)) ∧
    (LgB (E₁.get η).block ∧ ¬ HasIdx ι ∧ VarF (E₁.get η).block →
      CanGAtoms E E₁ ε₁ η (η.map pre.sigs)) ∧
    (LgB (E₁.get η).block ∧ ¬ HasIdx ι ∧ ¬ VarF (E₁.get η).block →
      CanFAtoms E E₁ ε₁ η (η.map pre.sigs)) ∧
    (ZeroB (E₁.get η).block → CanPAtoms E E₁ ε₁ η (η.map pre.sigs)) ∧
    (¬ LgB (E₁.get η).block → ¬ ZeroB (E₁.get η).block → CanEnumAtoms E ε₁ η (η.map pre.sigs))

theorem old_iAll {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} {entry : Entry ζ₀ sig}
    {ε' : Atom ζ₀ 0 → ZFSet.{u}} {fresh : Atom (ζ₀.snoc sig) 0 → ZFSet.{u}} {ι : IndSig}
    {η : Head ζ₀ (.inductive ι)} {ηr : Head ζ (.inductive ι)}
    (h : (LgB (E'.get η).block ∧ HasIdx ι → CanIAtoms E E' ε' η ηr) ∧
      (LgB (E'.get η).block ∧ ¬ HasIdx ι ∧ VarF (E'.get η).block → CanGAtoms E E' ε' η ηr) ∧
      (LgB (E'.get η).block ∧ ¬ HasIdx ι ∧ ¬ VarF (E'.get η).block → CanFAtoms E E' ε' η ηr) ∧
      (ZeroB (E'.get η).block → CanPAtoms E E' ε' η ηr) ∧
      (¬ LgB (E'.get η).block → ¬ ZeroB (E'.get η).block → CanEnumAtoms E ε' η ηr)) :
    (LgB ((E'.snoc entry).get (Head.there η)).block ∧ HasIdx ι →
        CanIAtoms E (E'.snoc entry) (atomBelow ε' fresh) (Head.there η) ηr) ∧
      (LgB ((E'.snoc entry).get (Head.there η)).block ∧ ¬ HasIdx ι ∧
          VarF ((E'.snoc entry).get (Head.there η)).block →
        CanGAtoms E (E'.snoc entry) (atomBelow ε' fresh) (Head.there η) ηr) ∧
      (LgB ((E'.snoc entry).get (Head.there η)).block ∧ ¬ HasIdx ι ∧
          ¬ VarF ((E'.snoc entry).get (Head.there η)).block →
        CanFAtoms E (E'.snoc entry) (atomBelow ε' fresh) (Head.there η) ηr) ∧
      (ZeroB ((E'.snoc entry).get (Head.there η)).block →
        CanPAtoms E (E'.snoc entry) (atomBelow ε' fresh) (Head.there η) ηr) ∧
      (¬ LgB ((E'.snoc entry).get (Head.there η)).block →
        ¬ ZeroB ((E'.snoc entry).get (Head.there η)).block →
        CanEnumAtoms E (atomBelow ε' fresh) (η.map (stepS ζ₀ sig)) ηr) :=
  ⟨fun h' => old_iAtomsC (h.1 ⟨(lgB_there entry η).mp h'.1, h'.2⟩),
    fun h' => old_gAtomsC (h.2.1 ⟨(lgB_there entry η).mp h'.1, h'.2.1, (varF_there entry η).mp h'.2.2⟩),
    fun h' => old_fAtomsC (h.2.2.1 ⟨(lgB_there entry η).mp h'.1, h'.2.1,
      fun x => h'.2.2 ((varF_there entry η).mpr x)⟩),
    fun h' => old_pAtomsC (h.2.2.2.1 ((zeroB_there entry η).mp h')),
    fun h' h'' => old_enumAtomsC (h.2.2.2.2 (fun x => h' ((lgB_there entry η).mpr x))
      (fun x => h'' ((zeroB_there entry η).mpr x)))⟩

/-- **One inductive entry**: the atoms of `E'.snoc (.inductive I')` from those of `E'`. -/
theorem ceq_step_ind {ζ' : Sigs} {E' : Env ζ'} {ι' : IndSig} {I' : Inductive ζ' ι'}
    (hne' : ι' ≠ Eq.sig) (pre : (E'.snoc (.inductive I')).as ⟶ E.as) {ε' : Atom ζ' 0 → ZFSet.{u}}
    (hM' : CEQModel E (stepE E' (.inductive I') ≫ pre) ε')
    (hN' : IAtomsAll E (stepE E' (.inductive I') ≫ pre) ε') :
    ∃ ε₁ : Atom (ζ'.snoc (.inductive ι')) 0 → ZFSet.{u}, CEQModel E pre ε₁ ∧ IAtomsAll E pre ε₁ := by
  let ε : Atom (ζ'.snoc (.inductive ι')) 0 → ZFSet.{u} := atomBelow ε' (freshIC (E := E) (LgB I' ∧ HasIdx ι') (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs)
  have hmap : AtomsMap (stepS _ _) ε' ε := atomBelow.map ε' _
  refine ⟨ε, ⟨fun η ls => ?_, fun η => ?_, fun η => ?_⟩, fun η hne => ?_⟩
  · cases η with
    | there η =>
      show ε' (.const η ls) =
        zden (canZ E) ε ![] ![] ((E'.get η).map (stepS _ _)).defValue{ls}
      rw [hM'.unfolds, defValue_map, ← Expr.map_instL, zden_map _ hmap]
  · cases η with
    | here => exact absurd rfl hne'
    | there η =>
      have := old_eqAtomsC (fresh := freshIC (E := E) (LgB I' ∧ HasIdx ι') (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.eqAtoms η)
      rwa [head_map_comp] at this
  · cases η with
    | there η =>
      have := old_quotAtomsC (fresh := freshIC (E := E) (LgB I' ∧ HasIdx ι') (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.quotAtoms η)
      rw [head_map_comp, ← eqHead_map] at this
      exact this
  · cases η with
    | here =>
      have hblk : ((E'.snoc (.inductive I')).get Head.here).block = I'.map (stepS _ _) := by
        show ((Entry.inductive _).map _).block = _
        rw [Entry.block_map]
        rfl
      have hL : LgB ((E'.snoc (.inductive I')).get Head.here).block ↔ LgB I' := lgB_here I'
      have hV : VarF ((E'.snoc (.inductive I')).get Head.here).block ↔ VarF I' := varF_here I'
      have hZ : ZeroB ((E'.snoc (.inductive I')).get Head.here).block ↔ ZeroB I' := zeroB_here I'
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h h2' => ?_⟩
      · have h0 : LgB I' ∧ HasIdx ι' := ⟨hL.mp h.1, h.2⟩
        refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => if_pos h0,
          fun s ls l vps vms vmins vis vmaj => ?_⟩
        · rw [hblk, kofB_map _ _ hmap, tofB_map _ _ hmap, rofB_map _ _ hmap, poof_map _ _ hmap,
            xofB_map]
          exact if_pos h0
        · rw [hblk, kofB_map _ _ hmap, tofB_map _ _ hmap, rofB_map _ _ hmap]
          exact if_pos h0
      · have h0 : ¬ (LgB I' ∧ HasIdx ι') := fun x => h.2.1 x.2
        have h' : LgB I' ∧ VarF I' := ⟨hL.mp h.1, hV.mp h.2.2⟩
        refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => (if_neg h0).trans (if_pos h'),
          fun s ls l vps vms vmins vis vmaj => ?_⟩
        · rw [hblk, kofB_map _ _ hmap, xofB_map]
          exact (if_neg h0).trans (if_pos h')
        · rw [hblk, kofB_map _ _ hmap]
          exact (if_neg h0).trans (if_pos h')
      · have h0 : ¬ (LgB I' ∧ HasIdx ι') := fun x => h.2.1 x.2
        have h1 : ¬ (LgB I' ∧ VarF I') := fun x => h.2.2 (hV.mpr x.2)
        have h2 : LgB I' := hL.mp h.1
        refine ⟨fun s ls vps vis => ?_,
          fun _ _ _ _ _ _ => (if_neg h0).trans ((if_neg h1).trans (if_pos h2)),
          fun s ls l vps vms vmins vis vmaj => ?_⟩
        · rw [hblk, kofB_map _ _ hmap]
          exact (if_neg h0).trans ((if_neg h1).trans (if_pos h2))
        · rw [hblk, kofB_map _ _ hmap]
          exact (if_neg h0).trans ((if_neg h1).trans (if_pos h2))
      · have h3 : ZeroB I' := hZ.mp h
        have h2 : ¬ LgB I' := lg_not_of_zero h3
        have h1 : ¬ (LgB I' ∧ VarF I') := fun x => h2 x.1
        have h0 : ¬ (LgB I' ∧ HasIdx ι') := fun x => h2 x.1
        refine ⟨fun s ls vps vis => ?_,
          fun _ _ _ _ _ _ => (if_neg h0).trans ((if_neg h1).trans ((if_neg h2).trans (if_pos h3))),
          fun s ls l vps vms vmins vis vmaj => ?_⟩
        · rw [hblk, kofB_map _ _ hmap]
          exact (if_neg h0).trans ((if_neg h1).trans ((if_neg h2).trans (if_pos h3)))
        · rw [hblk, kofB_map _ _ hmap]
          exact (if_neg h0).trans ((if_neg h1).trans ((if_neg h2).trans (if_pos h3)))
      · have h2 : ¬ LgB I' := fun x => h (hL.mpr x)
        have h3 : ¬ ZeroB I' := fun x => h2' (hZ.mpr x)
        have h1 : ¬ (LgB I' ∧ VarF I') := fun x => h2 x.1
        have h0 : ¬ (LgB I' ∧ HasIdx ι') := fun x => h2 x.1
        exact ⟨fun _ _ _ _ => (if_neg h0).trans ((if_neg h1).trans ((if_neg h2).trans (if_neg h3))),
          fun _ _ _ _ _ _ => (if_neg h0).trans ((if_neg h1).trans ((if_neg h2).trans (if_neg h3))),
          fun _ _ _ _ _ _ _ _ => (if_neg h0).trans ((if_neg h1).trans ((if_neg h2).trans (if_neg h3)))⟩
    | there η =>
      have := old_iAll (entry := (.inductive I')) (fresh := freshIC (E := E) (LgB I' ∧ HasIdx ι') (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs) (hN' η hne)
      rwa [head_map_comp] at this

/-- **The atoms of every prefix exist.** -/
theorem ceq_modelI {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQI E₁) :
    ∀ pre : E₁.as ⟶ E.as, ∃ ε₁ : Atom ζ₁ 0 → ZFSet.{u}, CEQModel E pre ε₁ ∧ IAtomsAll E pre ε₁ := by
  induction hD with
  | nil =>
    exact fun _ => ⟨fun _ => ∅, ⟨fun η => (nomatch η), fun η => (nomatch η), fun η => (nomatch η)⟩,
      fun η => (nomatch η)⟩
  | @«def» ζ' E' ℓ t e _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.def t e) ≫ pre)
    let F : (Fin ℓ → Level 0) → ZFSet.{u} := fun ls => zden (canZ E) ε' ![] ![] e{ls}
    let ε : Atom (ζ'.snoc (.const .def ℓ)) 0 → ZFSet.{u} := atomBelow ε' (freshDef F)
    have hmap : AtomsMap (stepS _ _) ε' ε := atomBelow.map ε' (freshDef F)
    refine ⟨ε, ⟨fun η ls => ?_, fun η => ?_, fun η => ?_⟩, fun η hne => ?_⟩
    · cases η with
      | here =>
        show F ls = zden (canZ E) ε ![] ![] (e.map (stepS _ _)){ls}
        rw [← Expr.map_instL, zden_map _ hmap]
      | there η =>
        show ε' (.const η ls) =
          zden (canZ E) ε ![] ![] ((E'.get η).map (stepS _ _)).defValue{ls}
        rw [hM'.unfolds, defValue_map, ← Expr.map_instL, zden_map _ hmap]
    · cases η with
      | there η =>
        have := old_eqAtomsC (fresh := freshDef F) (hM'.eqAtoms η)
        rwa [head_map_comp] at this
    · cases η with
      | there η =>
        have := old_quotAtomsC (fresh := freshDef F) (hM'.quotAtoms η)
        rw [head_map_comp, ← eqHead_map] at this
        exact this
    · cases η with
      | there η =>
        have := old_iAll (entry := (.def t e)) (fresh := freshDef F) (hN' η hne)
        rwa [head_map_comp] at this
  | @eq ζ' E' _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive Eq.block) ≫ pre)
    let ε : Atom (ζ'.snoc (.inductive Eq.sig)) 0 → ZFSet.{u} :=
      atomBelow ε' (freshEqC (E := E) pre.sigs)
    have hmap : AtomsMap (stepS _ _) ε' ε := atomBelow.map ε' _
    refine ⟨ε, ⟨fun η ls => ?_, fun η => ?_, fun η => ?_⟩, fun η hne => ?_⟩
    · cases η with
      | there η =>
        show ε' (.const η ls) =
          zden (canZ E) ε ![] ![] ((E'.get η).map (stepS _ _)).defValue{ls}
        rw [hM'.unfolds, defValue_map, ← Expr.map_instL, zden_map _ hmap]
    · cases η with
      | here => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
      | there η =>
        have := old_eqAtomsC (fresh := freshEqC (E := E) pre.sigs) (hM'.eqAtoms η)
        rwa [head_map_comp] at this
    · cases η with
      | there η =>
        have := old_quotAtomsC (fresh := freshEqC (E := E) pre.sigs) (hM'.quotAtoms η)
        rw [head_map_comp, ← eqHead_map] at this
        exact this
    · cases η with
      | here => exact absurd rfl hne
      | there η =>
        have := old_iAll (entry := (.inductive Eq.block)) (fresh := freshEqC (E := E) pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this
  | @quot ζ' E' η₀ _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.quot η₀) ≫ pre)
    let ε : Atom (ζ'.snoc .quot) 0 → ZFSet.{u} := atomBelow ε' (freshQuotC (E := E) pre.sigs)
    have hmap : AtomsMap (stepS _ _) ε' ε := atomBelow.map ε' _
    have hEq : ∀ η : Head (ζ'.snoc .quot) (.inductive Eq.sig), CanEqAtoms E ε η (η.map pre.sigs) :=
      fun η => by
        cases η with
        | there η =>
          have := old_eqAtomsC (fresh := freshQuotC (E := E) pre.sigs) (hM'.eqAtoms η)
          rwa [head_map_comp] at this
    refine ⟨ε, ⟨fun η ls => ?_, hEq, fun η => ?_⟩, fun η hne => ?_⟩
    · cases η with
      | there η =>
        show ε' (.const η ls) =
          zden (canZ E) ε ![] ![] ((E'.get η).map (stepS _ _)).defValue{ls}
        rw [hM'.unfolds, defValue_map, ← Expr.map_instL, zden_map _ hmap]
    · cases η with
      | here =>
        exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
          fun _ _ _ _ _ _ => rfl, (hEq (η₀.map (stepS _ _))).sep⟩
      | there η =>
        have := old_quotAtomsC (fresh := freshQuotC (E := E) pre.sigs) (hM'.quotAtoms η)
        rw [head_map_comp, ← eqHead_map] at this
        exact this
    · cases η with
      | there η =>
        have := old_iAll (entry := (.quot η₀)) (fresh := freshQuotC (E := E) pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this
  | @enum ζ' E' ι' I' hne' _ _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    exact ceq_step_ind hne' pre hM' hN'
  | @fblock ζ' E' ι' I' hne' _ _ _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    exact ceq_step_ind hne' pre hM' hN'
  | @gblock ζ' E' ι' I' hne' _ _ _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    exact ceq_step_ind hne' pre hM' hN'
  | @pblock ζ' E' ι' I' hne' _ _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    exact ceq_step_ind hne' pre hM' hN'
  | @iblock ζ' E' ι' I' hne' _ _ _ _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    exact ceq_step_ind hne' pre hM' hN'

theorem IAtomsAll.restrict {ε : Atom ζ 0 → ZFSet.{u}} (hN : IAtomsAll E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) :
    IAtomsAll E pre (ε ∘ Atom.map pre.sigs) := fun η hne => by
  have hb : LgB (E.get (η.map pre.sigs)).block ↔ LgB (E₁.get η).block := by
    rw [block_map_get pre η]
    exact Iff.rfl
  have hv : VarF (E.get (η.map pre.sigs)).block ↔ VarF (E₁.get η).block := by
    rw [block_map_get pre η]
    exact varF_map_iff _
  have hz : ZeroB (E.get (η.map pre.sigs)).block ↔ ZeroB (E₁.get η).block := by
    rw [block_map_get pre η]
    exact Iff.rfl
  have hmap : AtomsMap pre.sigs (ε ∘ Atom.map pre.sigs) ε := rfl
  have A := hN (η.map pre.sigs) hne
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h h2 => ?_⟩
  · have A := A.1 ⟨hb.mpr h.1, h.2⟩
    refine ⟨fun s ls vps vis => ?_, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => ?_⟩
    · have := A.ind s ls vps vis
      rw [block_map_get pre η, kofB_map _ _ hmap, tofB_map _ _ hmap, rofB_map _ _ hmap,
        poof_map _ _ hmap, xofB_map] at this
      exact this
    · have := A.recr s ls l vps vms vmins vis vmaj
      rw [block_map_get pre η, kofB_map _ _ hmap, tofB_map _ _ hmap, rofB_map _ _ hmap] at this
      exact this
  · have A := A.2.1 ⟨hb.mpr h.1, h.2.1, hv.mpr h.2.2⟩
    refine ⟨fun s ls vps vis => ?_, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => ?_⟩
    · have := A.ind s ls vps vis
      rw [block_map_get pre η, kofB_map _ _ hmap, xofB_map] at this
      exact this
    · have := A.recr s ls l vps vms vmins vis vmaj
      rw [block_map_get pre η, kofB_map _ _ hmap] at this
      exact this
  · have A := A.2.2.1 ⟨hb.mpr h.1, h.2.1, fun x => h.2.2 (hv.mp x)⟩
    refine ⟨fun s ls vps vis => ?_, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => ?_⟩
    · have := A.ind s ls vps vis
      rw [block_map_get pre η, kofB_map _ _ hmap] at this
      exact this
    · have := A.recr s ls l vps vms vmins vis vmaj
      rw [block_map_get pre η, kofB_map _ _ hmap] at this
      exact this
  · have A := A.2.2.2.1 (hz.mpr h)
    refine ⟨fun s ls vps vis => ?_, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => ?_⟩
    · have := A.ind s ls vps vis
      rw [block_map_get pre η, kofB_map _ _ hmap] at this
      exact this
    · have := A.recr s ls l vps vms vmins vis vmaj
      rw [block_map_get pre η, kofB_map _ _ hmap] at this
      exact this
  · have A := A.2.2.2.2 (fun x => h (hb.mp x)) (fun x => h2 (hz.mp x))
    exact ⟨fun s ls vps vis => A.ind s ls vps vis, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => A.recr s ls l vps vms vmins vis vmaj⟩

/-- The `.ind` field types of a block with level never `0` have numerals as elements. -/
theorem indLam_ofI {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hN : IAtomsAll E pre ε₁) (hD : DEQI E₁) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    (hne : ι ≠ Eq.sig) (hl : LgB (E₁.get η).block) (ls : Fin ι.nlevels → Level 0)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields) {ι' : IndSig}
    (η' : Head ζ₁ (.inductive ι')) (s' : Fin ι'.nsorts) (ls' : Fin ι'.nlevels → Level ι.nlevels)
    (ps' : Fin ι'.nparams → Expr ζ₁ ι.nlevels (ι.nparams + f.val))
    (is' : Fin (ι'.nindices s') → Expr ζ₁ ι.nlevels (ι.nparams + f.val)) (hne' : ι' ≠ Eq.sig)
    (hty : (((E₁.get η).block.ctors s c).ordinary f).type = .ind η' s' ls' ps' is')
    (vps : Fin ι.nparams → ZFSet.{u}) (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) :
    ∀ z ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c vfds f), z ∈ Lam.{u} := by
  intro z hz
  have hnv := hD.sideOKI η hne hl s c f η' s' ls' ps' is' hty
  unfold KofB at hz
  rw [hty] at hz
  change z ∈ fst (ε₁ (.ind η' s' _ _ _)) at hz
  by_cases hl' : LgB (E₁.get η').block
  · rw [((hN η' hne').2.2.1 ⟨hl', hnv.2, hnv.1⟩).ind, fcodeN, fst_mkCodeC, mem_fwcar] at hz
    exact hz.lam
  · by_cases hzb : ZeroB (E₁.get η').block
    · rw [((hN η' hne').2.2.2.1 hzb).ind, pcode, fst_mkCodeC, mem_pcar] at hz
      obtain ⟨rfl, -⟩ := hz
      exact mem_range.mpr ⟨0, rfl⟩
    · rw [((hN η' hne').2.2.2.2 hl' hzb).ind, enumCode, fst_mkCodeC, mem_ecar] at hz
      obtain ⟨c, rfl⟩ := hz
      exact mem_range.mpr ⟨_, rfl⟩

theorem fLam_ofI {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hN : IAtomsAll E pre ε₁) (hD : DEQI E₁) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    (hne : ι ≠ Eq.sig) (hl : LgB (E₁.get η).block) (hF : FBlock (E₁.get η).block)
    (ls : Fin ι.nlevels → Level 0) :
    ∀ (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (f : Fin (ι.ctors s c).nfields),
      ∀ z ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c vfds f), z ∈ Lam.{u} := by
  intro vps s c vfds f
  obtain ⟨ι', η', s', ls', ps', is', hne', hty⟩ := hF.fieldInd s c f
  exact indLam_ofI hN hD hne hl ls s c f η' s' ls' ps' is' hne' hty vps vfds

/-- The field values of a block with parameter or `.ind` fields lie in `XofB`. -/
theorem hXK_ofKind {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hN : IAtomsAll E pre ε₁) (hD : DEQI E₁) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    (hne : ι ≠ Eq.sig) (hl : LgB (E₁.get η).block)
    (hK : ∀ s c (f : Fin (ι.ctors s c).nfields),
      (∃ (p : Fin ι.nparams) (lp : Level ι.nlevels),
        (((E₁.get η).block.ctors s c).ordinary f).type = .var (Fin.castAdd f.val p) ∧
        (E₁.get η).block.params.entry (Nat.zero_le p.val) p.isLt = .sort lp ∧
        ∀ ls : Fin ι.nlevels → Level 0, lp{ls}.eval ![] ≤ (E₁.get η).block.level{ls}.eval ![]) ∨
      (∃ (ι' : IndSig) (η' : Head ζ₁ (.inductive ι')) (s' : Fin ι'.nsorts)
        (ls' : Fin ι'.nlevels → Level ι.nlevels)
        (ps' : Fin ι'.nparams → Expr ζ₁ ι.nlevels (ι.nparams + f.val))
        (is' : Fin (ι'.nindices s') → Expr ζ₁ ι.nlevels (ι.nparams + f.val)),
        ι' ≠ Eq.sig ∧ (((E₁.get η).block.ctors s c).ordinary f).type = .ind η' s' ls' ps' is'))
    (ls : Fin ι.nlevels → Level 0) :
    ∀ (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (w : Fin (ι.ctors s c).nfields → ZFSet.{u}) (f : Fin (ι.ctors s c).nfields),
      ∀ z ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c w f), z ∈ XofB (E₁.get η).block vps := by
  intro vps s c w f z hz
  rcases hK s c f with ⟨p, lp, hty, -, -⟩ | ⟨ι', η', s', ls', ps', is', hne', hty⟩
  · have hz' := hz
    unfold KofB at hz'
    rw [hty] at hz'
    change z ∈ fst (Fin.append vps _ (Fin.castAdd _ p)) at hz'
    rw [Fin.append_left] at hz'
    unfold XofB
    refine mem_union.mpr (.inr (mem_sUnion.mpr ⟨_, mem_range.mpr ⟨p, rfl⟩, ?_⟩))
    rw [if_pos ⟨s, c, f, hty⟩]
    exact hz'
  · unfold XofB
    exact mem_union.mpr (.inl (indLam_ofI hN hD hne hl ls s c f η' s' ls' ps' is' hne' hty vps w z hz))

/-- The environment's rules for a prefix, from the memberships of its constants. -/
theorem ceq_zrulesI {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hD : DEQI E₁) (hM : CEQModel E pre ε₁) (hN : IAtomsAll E pre ε₁)
    (G : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ₁ (.const kind nl)) (ls : Fin nl → Level 0),
      ε₁ (.const η ls) ∈ fst (zden (canZ E) ε₁ ![] ![] (E₁.get η).constType{ls}))
    (hPF : PFacts E E₁ ε₁) :
    ZRules (canZ E) E₁ ε₁ ![] where
  decls η ls := G η ls
  inductiveRules _ := fun {ι} η ls => by
    by_cases hι : ι = Eq.sig
    · subst hι
      rw [hD.toG.eqBlock η]
      exact zindRules_eqC (hM.eqAtoms η) ls
    · by_cases hn : LgB (E₁.get η).block
      · by_cases hi : HasIdx ι
        · have hI := hD.iblock_of η hι hi
          exact zindRules_I ((hN η hι).1 ⟨hn, hi⟩) hI ls
            (hXK_ofKind hN hD hι hn hI.fieldKind ls)
        · by_cases hv : VarF (E₁.get η).block
          · have hG := hD.gblock_of η hι hn hi hv
            exact zindRules_G ((hN η hι).2.1 ⟨hn, hi, hv⟩) hG ls
              (hXK_ofKind hN hD hι hn hG.fieldKind ls)
          · exact zindRules_F ((hN η hι).2.2.1 ⟨hn, hi, hv⟩) (hD.fblock_of η hι hn hi hv) ls
              (fLam_ofI hN hD hι hn (hD.fblock_of η hι hn hi hv) ls)
      · by_cases hz : ZeroB (E₁.get η).block
        · exact zindRules_PW ((hN η hι).2.2.2.1 hz) (hD.pblock_of η hι hz) ls (hPF η hι hz ls)
        · exact zindRules_enum ((hN η hι).2.2.2.2 hn hz) (hD.enumBlock_of η hι hn hz) ls
  quotientRules _ := fun η => zquotRules_can (hM.quotAtoms η)
  delta := fun {n γ nl η ls} _ => by
    refine ⟨?_, ?_⟩
    · show ε₁ (.const η ls) = _
      rw [hM.unfolds, zden_wkClosed]
    · show ε₁ (.const η ls) ∈ fst (zden (canZ E) ε₁ ![] γ (E₁.get η).constType{ls}.wkClosed)
      rw [zden_wkClosed]
      exact G η ls

/-- **The constants of every prefix denote elements of their types, and the propositional blocks
of every prefix have subsingleton field carriers at large elimination.** -/
theorem ceq_declsI {ε : Atom ζ 0 → ZFSet.{u}} (hM : CEQModel E (𝟙 E.as) ε) (hN : IAtomsAll E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQI E₁) (hE : EnvWF E₁) :
    ∀ (pre : E₁.as ⟶ E.as),
      (∀ (kind : ConstKind) (nl : Nat) (η : Head ζ₁ (.const kind nl)) (ls : Fin nl → Level 0),
        (ε ∘ Atom.map pre.sigs) (.const η ls) ∈
          fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] (E₁.get η).constType{ls})) ∧
      PFacts E E₁ (ε ∘ Atom.map pre.sigs) := by
  induction hD with
  | nil => exact fun _ => ⟨fun _ _ η => (nomatch η), fun η => (nomatch η)⟩
  | @«def» ζ' E' ℓ t e hD' ih =>
    intro pre
    obtain _ | ⟨hE', hentry⟩ := hE
    have he : E'[.nil] ⊢ e : t := by cases hentry with | «def» _ h => exact h
    obtain ⟨G', P'⟩ := ih hE' (stepE E' (.def t e) ≫ pre)
    have hrule' := ceq_zrulesI hD' (hM.restrict _) (hN.restrict _) (fun η ls => G' _ _ η ls) P'
    have hmap := atomsMap_step (ε := ε) (entry := .def t e) pre
    refine ⟨fun kind nl η ls => ?_, fun η hne hz ls => ?_⟩
    · cases η with
      | here =>
        have he' : E'[.nil] ⊢ e{ls} : t{ls} := Defeq.instLevel ls he
        have m := (zsoundness (canZ E) hrule' hE' he' ![] (fun v => v.elim0)).mem
        have hM₁ := hM.restrict pre
        show (ε ∘ Atom.map pre.sigs) (.const .here ls) ∈
          fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] (t.map (stepS _ _)){ls})
        rw [hM₁.unfolds]
        show zden (canZ E) _ ![] ![] (e.map (stepS _ _)){ls} ∈ _
        rw [← Expr.map_instL, ← Expr.map_instL, zden_map _ hmap, zden_map _ hmap]
        exact m
      | there η =>
        show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) ∈
          fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] ((E'.get η).map (stepS _ _)).constType{ls})
        rw [constType_map, ← Expr.map_instL, zden_map _ hmap,
          show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) =
            (ε ∘ Atom.map (stepE E' (.def t e) ≫ pre).sigs) (.const η ls) from congrFun hmap _]
        exact G' _ _ η ls
    · cases η with
      | there η => exact pfacts_there hmap P' η hne hz ls
  | @eq ζ' E' hD' ih =>
    intro pre
    obtain _ | ⟨hE', hentry⟩ := hE
    obtain ⟨G', P'⟩ := ih hE' (stepE E' (.inductive Eq.block) ≫ pre)
    have hmap := atomsMap_step (ε := ε) (entry := (.inductive Eq.block)) pre
    refine ⟨fun kind nl η ls => ?_, fun η hne hz ls => ?_⟩
    · cases η with
      | there η =>
        show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) ∈
          fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] ((E'.get η).map (stepS _ _)).constType{ls})
        rw [constType_map, ← Expr.map_instL, zden_map _ hmap,
          show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) =
            (ε ∘ Atom.map (stepE E' (.inductive Eq.block) ≫ pre).sigs) (.const η ls) from congrFun hmap _]
        exact G' _ _ η ls
    · cases η with
      | here => exact absurd rfl hne
      | there η => exact pfacts_there hmap P' η hne hz ls
  | @quot ζ' E' η₀ hD' ih =>
    intro pre
    obtain _ | ⟨hE', hentry⟩ := hE
    obtain ⟨G', P'⟩ := ih hE' (stepE E' (.quot η₀) ≫ pre)
    have hmap := atomsMap_step (ε := ε) (entry := (.quot η₀)) pre
    refine ⟨fun kind nl η ls => ?_, fun η hne hz ls => ?_⟩
    · cases η with
      | there η =>
        show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) ∈
          fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] ((E'.get η).map (stepS _ _)).constType{ls})
        rw [constType_map, ← Expr.map_instL, zden_map _ hmap,
          show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) =
            (ε ∘ Atom.map (stepE E' (.quot η₀) ≫ pre).sigs) (.const η ls) from congrFun hmap _]
        exact G' _ _ η ls
    · cases η with
      | there η => exact pfacts_there hmap P' η hne hz ls
  | @enum ζ' E' ι' I' _ hEn' hD' ih =>
    intro pre
    obtain _ | ⟨hE', hentry⟩ := hE
    obtain ⟨G', P'⟩ := ih hE' (stepE E' (.inductive I') ≫ pre)
    have hmap := atomsMap_step (ε := ε) (entry := (.inductive I')) pre
    refine ⟨fun kind nl η ls => ?_, fun η hne hz ls => ?_⟩
    · cases η with
      | there η =>
        show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) ∈
          fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] ((E'.get η).map (stepS _ _)).constType{ls})
        rw [constType_map, ← Expr.map_instL, zden_map _ hmap,
          show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) =
            (ε ∘ Atom.map (stepE E' (.inductive I') ≫ pre).sigs) (.const η ls) from congrFun hmap _]
        exact G' _ _ η ls
    · cases η with
      | here =>
        intro _ vps _ s c vfds f
        exact absurd (f.isLt.trans_eq (hEn'.noFields s c)) (Nat.not_lt_zero _)
      | there η => exact pfacts_there hmap P' η hne hz ls
  | @fblock ζ' E' ι' I' _ hF' _ hD' ih =>
    intro pre
    obtain _ | ⟨hE', hentry⟩ := hE
    obtain ⟨G', P'⟩ := ih hE' (stepE E' (.inductive I') ≫ pre)
    have hmap := atomsMap_step (ε := ε) (entry := (.inductive I')) pre
    refine ⟨fun kind nl η ls => ?_, fun η hne hz ls => ?_⟩
    · cases η with
      | there η =>
        show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) ∈
          fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] ((E'.get η).map (stepS _ _)).constType{ls})
        rw [constType_map, ← Expr.map_instL, zden_map _ hmap,
          show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) =
            (ε ∘ Atom.map (stepE E' (.inductive I') ≫ pre).sigs) (.const η ls) from congrFun hmap _]
        exact G' _ _ η ls
    · cases η with
      | here =>
        rw [DEQL.blk_here] at hz
        exact absurd (hz fun _ => .zero) (hF'.large _)
      | there η => exact pfacts_there hmap P' η hne hz ls
  | @gblock ζ' E' ι' I' _ hG' _ hD' ih =>
    intro pre
    obtain _ | ⟨hE', hentry⟩ := hE
    obtain ⟨G', P'⟩ := ih hE' (stepE E' (.inductive I') ≫ pre)
    have hmap := atomsMap_step (ε := ε) (entry := (.inductive I')) pre
    refine ⟨fun kind nl η ls => ?_, fun η hne hz ls => ?_⟩
    · cases η with
      | there η =>
        show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) ∈
          fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] ((E'.get η).map (stepS _ _)).constType{ls})
        rw [constType_map, ← Expr.map_instL, zden_map _ hmap,
          show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) =
            (ε ∘ Atom.map (stepE E' (.inductive I') ≫ pre).sigs) (.const η ls) from congrFun hmap _]
        exact G' _ _ η ls
    · cases η with
      | here =>
        rw [DEQL.blk_here] at hz
        exact absurd (hz fun _ => .zero) (hG'.large _)
      | there η => exact pfacts_there hmap P' η hne hz ls
  | @pblock ζ' E' ι' I' _ hP' hD' ih =>
    intro pre
    obtain _ | ⟨hE', hentry⟩ := hE
    obtain ⟨G', P'⟩ := ih hE' (stepE E' (.inductive I') ≫ pre)
    have hmap := atomsMap_step (ε := ε) (entry := (.inductive I')) pre
    refine ⟨fun kind nl η ls => ?_, fun η hne hz ls => ?_⟩
    · cases η with
      | there η =>
        show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) ∈
          fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] ((E'.get η).map (stepS _ _)).constType{ls})
        rw [constType_map, ← Expr.map_instL, zden_map _ hmap,
          show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) =
            (ε ∘ Atom.map (stepE E' (.inductive I') ≫ pre).sigs) (.const η ls) from congrFun hmap _]
        exact G' _ _ η ls
    · cases η with
      | here =>
        have hI' : InductiveWF E' I' := by cases hentry with | «inductive» h => exact h
        have hrule' := ceq_zrulesI hD' (hM.restrict _) (hN.restrict _) (fun η ls => G' _ _ η ls) P'
        rw [DEQL.blk_here]
        exact hsub_map _ hmap (hsub_of_rules hrule' hE' hI' hP' ls)
      | there η => exact pfacts_there hmap P' η hne hz ls
  | @iblock ζ' E' ι' I' _ hI' _ _ hD' ih =>
    intro pre
    obtain _ | ⟨hE', hentry⟩ := hE
    obtain ⟨G', P'⟩ := ih hE' (stepE E' (.inductive I') ≫ pre)
    have hmap := atomsMap_step (ε := ε) (entry := (.inductive I')) pre
    refine ⟨fun kind nl η ls => ?_, fun η hne hz ls => ?_⟩
    · cases η with
      | there η =>
        show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) ∈
          fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] ((E'.get η).map (stepS _ _)).constType{ls})
        rw [constType_map, ← Expr.map_instL, zden_map _ hmap,
          show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) =
            (ε ∘ Atom.map (stepE E' (.inductive I') ≫ pre).sigs) (.const η ls) from congrFun hmap _]
        exact G' _ _ η ls
    · cases η with
      | here =>
        rw [DEQL.blk_here] at hz
        exact absurd (hz fun _ => .zero) (hI'.large _)
      | there η => exact pfacts_there hmap P' η hne hz ls

/-- **The glued model of a `DEQI` environment**: the atoms exist, the rules hold, the blocks
denote glued codes (with fibre separation and the motive law for indexed blocks), and every closed
term `t : A` gives the realizer `(A, t)` of `⟦t⟧` at `⟦A⟧`. No hypothesis beyond `DEQI E` and
`EnvWF E`. -/
theorem can_model_deqi (hD : DEQI E) (hE : EnvWF E) :
    ∃ ε : Atom ζ 0 → ZFSet.{u}, ZRules (canZ E) E ε ![] ∧ CEQModel E (𝟙 E.as) ε ∧
      GlueBlocksNE E ε ∧ IAtomsAll E (𝟙 E.as) ε ∧
      ∀ {t A : Expr ζ 0 0}, E[.nil] ⊢ t : A → RelC (cden E ε ![] A) (cden E ε ![] t) (A, t) := by
  obtain ⟨ε, hM, hN⟩ := ceq_modelI (E := E) hD (𝟙 E.as)
  obtain ⟨decls, hPF⟩ := ceq_declsI hM hN hD hE (𝟙 E.as)
  rw [atoms_map_id] at decls hPF
  have hrule : ZRules (canZ E) E ε ![] := ceq_zrulesI hD hM hN (fun η ls => decls _ _ η ls) hPF
  have hA : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), ι ≠ Eq.sig →
      (LgB (E.get η).block ∧ HasIdx ι → CanIAtoms E E ε η η) ∧
      (LgB (E.get η).block ∧ ¬ HasIdx ι ∧ VarF (E.get η).block → CanGAtoms E E ε η η) ∧
      (LgB (E.get η).block ∧ ¬ HasIdx ι ∧ ¬ VarF (E.get η).block → CanFAtoms E E ε η η) ∧
      (ZeroB (E.get η).block → CanPAtoms E E ε η η) ∧
      (¬ LgB (E.get η).block → ¬ ZeroB (E.get η).block → CanEnumAtoms E ε η η) :=
    fun η hne => by
      have := hN η hne
      rwa [head_map_id' (E := E)] at this
  have hXKI : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) (hi : HasIdx ι)
      (ls : Fin ι.nlevels → Level 0), _ := fun η hne hi ls =>
    hXK_ofKind hN hD hne (hD.lgB_of_idx η hne hi) (hD.iblock_of η hne hi).fieldKind ls
  have hG : GlueBlocksNE E ε :=
    ⟨fun {ι} η hne => by
        by_cases hn : LgB (E.get η).block
        · by_cases hi : HasIdx ι
          · exact glueAtoms_I E ((hA η hne).1 ⟨hn, hi⟩) (hD.iblock_of η hne hi)
          · by_cases hv : VarF (E.get η).block
            · exact glueAtoms_G ((hA η hne).2.1 ⟨hn, hi, hv⟩) (hD.gblock_of η hne hn hi hv)
            · exact glueAtoms_F ((hA η hne).2.2.1 ⟨hn, hi, hv⟩) (hD.fblock_of η hne hn hi hv)
                (fun ls => fLam_ofI hN hD hne hn (hD.fblock_of η hne hn hi hv) ls)
        · by_cases hz : ZeroB (E.get η).block
          · exact glueAtoms_PW ((hA η hne).2.2.2.1 hz) (hD.pblock_of η hne hz)
          · exact glueAtoms_enum ((hA η hne).2.2.2.2 hn hz) (hD.enumBlock_of η hne hn hz),
      fun {ι} η hne ls => by
        by_cases hi : HasIdx ι
        · exact glueFib_I ((hA η hne).1 ⟨hD.lgB_of_idx η hne hi, hi⟩) ls (hXKI η hne hi ls)
        · exact glueFib_noIdx E ε η ls (noIdx_of_not hi),
      fun {ι} η hne ls => by
        by_cases hi : HasIdx ι
        · exact motiveLaw_I ((hA η hne).1 ⟨hD.lgB_of_idx η hne hi, hi⟩) ls (hXKI η hne hi ls)
            (fun vps s c vf hPO hk => ioof_of_wf E hrule hE (hE.entryWF η).block ls vps s c vf hPO hk)
        · exact motiveLaw_noIdx E ε η ls (noIdx_of_not hi)⟩
  exact ⟨ε, hrule, hM, hG, hN, fun ht => can_closed_deqg hrule hE hM hD.toG hG ht⟩

/-- `can_model_deqi` without the atoms. -/
theorem can_closed_deqi (hD : DEQI E) (hE : EnvWF E) :
    ∃ ε : Atom ζ 0 → ZFSet.{u}, ZRules (canZ E) E ε ![] ∧ CEQModel E (𝟙 E.as) ε ∧
      GlueBlocksNE E ε ∧
      ∀ {t A : Expr ζ 0 0}, E[.nil] ⊢ t : A → RelC (cden E ε ![] A) (cden E ε ![] t) (A, t) := by
  obtain ⟨ε, hrule, hM, hG, -, hcl⟩ := can_model_deqi hD hE
  exact ⟨ε, hrule, hM, hG, hcl⟩

/-- **Head canonicity for `DEQI` environments** (no hypothesis): a closed term of a sort of a
non-`Eq` block (`Vector α n`, `List α`, … at closed parameters and indices) is `≡` to a
constructor. -/
theorem can_head_deqi (hD : DEQI E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) :
    ∃ (c : Fin (ι.nctors s)) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0),
      E[.nil] ⊢ t ≡ .ctor η s c ls ps₀ fds₀ rfds₀ : .ind η s ls ps is := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deqi.{0} hD hE
  exact can_head_deqg hrule hE hM hD.toG hG hne ht

/-- **Consistency for `DEQI` environments** (no hypothesis). -/
theorem can_empty_deqi (hD : DEQI E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} (hs : ι.nctors s = 0) {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) : False := by
  obtain ⟨c, -⟩ := can_head_deqi hD hE hne ht
  exact absurd (c.isLt.trans_eq hs) (Nat.not_lt_zero _)

end NaturalModel.Can
