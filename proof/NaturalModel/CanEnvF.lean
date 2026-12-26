import NaturalModel.CanNatF
import NaturalModel.CanEnvEN

open Metalean.OldSet

/-!
# Environments with blocks with first-order fields — the glued model

`DEQF`: definitions, `Eq` blocks, quotients, enumeration blocks and `FBlock`s (blocks whose
ordinary fields are sorts of earlier non-`Eq` blocks: monomorphic lists and trees over `Nat`,
`Bool`, …). The fresh atoms of a block are the `FBlock` atoms when its level is never `0`
(`LgB`, stable under the prefix maps) and the enumeration atoms otherwise (`freshFC`); the field
codes of an `FBlock` are computed from the atoms of the prefix (`KofB`) and transported along the
prefix maps (`kofB_map`). Canonicity then holds without hypotheses (`can_closed_deqf`,
`can_head_deqf`).
-/

namespace NaturalModel.Can

open CategoryTheory Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- The level of a block is never `0`. -/
def LgB {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) : Prop :=
  ∀ ls : Fin ι.nlevels → Level 0, I.level{ls}.eval ![] ≠ 0

theorem EnumBlock.toF {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι} (h : EnumBlock I) (hl : LgB I) :
    FBlock I where
  noIdx := h.noIdx
  arity0 s c f := absurd (f.isLt.trans_eq (h.noRec s c)) (Nat.not_lt_zero _)
  large := hl
  fieldInd s c f := absurd (f.isLt.trans_eq (h.noFields s c)) (Nat.not_lt_zero _)

theorem FBlock.map {ζ₁ ζ₂ : Sigs} {ι : IndSig} {I : Inductive ζ₁ ι} (h : FBlock I) (pre : ζ₁ ⟶ ζ₂) :
    FBlock (I.map pre) where
  noIdx := h.noIdx
  arity0 := h.arity0
  large ls := h.large ls
  fieldInd s c f := by
    obtain ⟨ι', η', s', ls', ps', is', hne, hty⟩ := h.fieldInd s c f
    refine ⟨ι', η'.map pre, s', ls', fun p => (ps' p).map pre, fun i => (is' i).map pre, hne, ?_⟩
    show (((I.ctors s c).ordinary f).type).map pre = _
    rw [hty]
    rfl

/-- Definitions, `Eq` blocks, quotients, enumeration blocks and `FBlock`s. -/
inductive DEQF : {ζ : Sigs} → Env ζ → Prop
  | nil : DEQF .nil
  | def {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t e : Expr ζ ℓ 0} : DEQF E → DEQF (E.snoc (.def t e))
  | eq {ζ : Sigs} {E : Env ζ} : DEQF E → DEQF (E.snoc (.inductive Eq.block))
  | quot {ζ : Sigs} {E : Env ζ} (η : Head ζ (.inductive Eq.sig)) : DEQF E → DEQF (E.snoc (.quot η))
  | enum {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hEn : EnumBlock I) : DEQF E → DEQF (E.snoc (.inductive I))
  | fblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hF : FBlock I) : DEQF E → DEQF (E.snoc (.inductive I))

theorem lgB_there {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} (entry : Entry ζ₀ sig) {ι : IndSig}
    (η : Head ζ₀ (.inductive ι)) :
    LgB ((E'.snoc entry).get (Head.there η)).block ↔ LgB (E'.get η).block := by
  show LgB ((_ : Entry _ _).map _).block ↔ _
  rw [Entry.block_map]
  exact Iff.rfl

theorem lgB_here {ζ₀ : Sigs} {E' : Env ζ₀} {ι : IndSig} (I : Inductive ζ₀ ι) :
    LgB ((E'.snoc (.inductive I)).get Head.here).block ↔ LgB I := by
  show LgB ((Entry.inductive _).map _).block ↔ _
  rw [Entry.block_map]
  exact Iff.rfl

namespace DEQF

variable {ζ : Sigs} {E : Env ζ}

theorem toG (h : DEQF E) : DEQG E := by
  induction h with
  | nil => exact .nil
  | «def» _ ih => exact .def ih
  | eq _ ih => exact .eq ih
  | quot η _ ih => exact .quot η ih
  | enum hne hEn _ ih =>
    exact .glue hne (fun s c f => absurd (f.isLt.trans_eq (hEn.noRec s c)) (Nat.not_lt_zero _)) ih
  | fblock hne hF _ ih => exact .glue hne hF.arity0 ih

/-- Every non-`Eq` block is an `FBlock` or an enumeration block. -/
theorem kindBlock (h : DEQF E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) :
    FBlock (E.get η).block ∨ EnumBlock (E.get η).block := by
  induction h with
  | nil => nomatch η
  | «def» _ ih => cases η with
    | there η => show FBlock ((_ : Entry _ _).map _).block ∨ EnumBlock ((_ : Entry _ _).map _).block
                 rw [Entry.block_map]
                 exact (ih η).imp (fun h => h.map _) (fun h => h.map _)
  | eq _ ih => cases η with
    | here => exact absurd rfl hne
    | there η => show FBlock ((_ : Entry _ _).map _).block ∨ EnumBlock ((_ : Entry _ _).map _).block
                 rw [Entry.block_map]
                 exact (ih η).imp (fun h => h.map _) (fun h => h.map _)
  | quot _ _ ih => cases η with
    | there η => show FBlock ((_ : Entry _ _).map _).block ∨ EnumBlock ((_ : Entry _ _).map _).block
                 rw [Entry.block_map]
                 exact (ih η).imp (fun h => h.map _) (fun h => h.map _)
  | enum _ hEn _ ih => cases η with
    | here => show FBlock ((Entry.inductive _).map _).block ∨ EnumBlock ((Entry.inductive _).map _).block
              rw [Entry.block_map]
              exact .inr (hEn.map _)
    | there η => show FBlock ((_ : Entry _ _).map _).block ∨ EnumBlock ((_ : Entry _ _).map _).block
                 rw [Entry.block_map]
                 exact (ih η).imp (fun h => h.map _) (fun h => h.map _)
  | fblock _ hF _ ih => cases η with
    | here => show FBlock ((Entry.inductive _).map _).block ∨ EnumBlock ((Entry.inductive _).map _).block
              rw [Entry.block_map]
              exact .inl (hF.map _)
    | there η => show FBlock ((_ : Entry _ _).map _).block ∨ EnumBlock ((_ : Entry _ _).map _).block
                 rw [Entry.block_map]
                 exact (ih η).imp (fun h => h.map _) (fun h => h.map _)

theorem fblock_of (h : DEQF E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : LgB (E.get η).block) : FBlock (E.get η).block :=
  (h.kindBlock η hne).elim id fun h => h.toF hl

theorem enumBlock_of (h : DEQF E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : ¬ LgB (E.get η).block) : EnumBlock (E.get η).block :=
  (h.kindBlock η hne).resolve_left fun h => hl h.large

theorem noIdx (h : DEQF E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) :
    ∀ s, ι.nindices s = 0 :=
  (h.kindBlock η hne).elim (fun h => h.noIdx) (fun h => h.noIdx)

end DEQF

variable {ζ : Sigs} {E : Env ζ}

/-- **Transport of the field codes** along a signature map with mapped atoms. -/
theorem kofB_map {ζ₁ ζ₂ : Sigs} {ι : IndSig} (I : Inductive ζ₁ ι) (pre : ζ₁ ⟶ ζ₂)
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}} (hmap : AtomsMap pre ε₁ ε₂)
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) :
    KofB E (I.map pre) ε₂ ls vps = KofB E I ε₁ ls vps := by
  funext s c vfds f
  unfold KofB
  show zden (canZ E) ε₂ ![] _ ((((I.ctors s c).ordinary f).type).map pre){ls} = _
  rw [← Expr.map_instL, zden_map _ hmap]

open Classical in
/-- The fresh atoms of a block: those of an `FBlock` if `b`, those of an enumeration otherwise. -/
noncomputable def freshFC {ζ₀ : Sigs} {ι : IndSig} (b : Prop) (ε' : Atom ζ₀ 0 → ZFSet.{u})
    (I : Inductive ζ₀ ι) (P : ζ₀.snoc (.inductive ι) ⟶ ζ) :
    Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}
  | .ind .here s ls vps _ =>
    if b then fcodeN E (Head.here.map P) ls (KofB E I ε' ls vps) s else enumCode E (Head.here.map P) ls s
  | .ctor .here _ c _ _ vfds vrec => if b then fnode c.val vfds vrec else SetModel.numeral c.val
  | .recr .here s ls _ vps _ vmins _ vmaj =>
    if b then frecv (KofB E I ε' ls vps) vmins s vmaj else esel s vmins vmaj
  | _ => ∅

theorem old_fAtomsC {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} {entry : Entry ζ₀ sig}
    {ε' : Atom ζ₀ 0 → ZFSet.{u}} {fresh : Atom (ζ₀.snoc sig) 0 → ZFSet.{u}} {ι : IndSig}
    {η : Head ζ₀ (.inductive ι)} {ηr : Head ζ (.inductive ι)} (A : CanFAtoms E E' ε' η ηr) :
    CanFAtoms E (E'.snoc entry) (atomBelow ε' fresh) (Head.there η) ηr where
  ind s ls vps vis := by
    have hblk : ((E'.snoc entry).get (Head.there η)).block = (E'.get η).block.map (stepS ζ₀ sig) := by
      show ((_ : Entry _ _).map _).block = _
      rw [Entry.block_map]
    rw [hblk, kofB_map _ _ (atomBelow.map ε' fresh)]
    exact (congrFun (atomBelow.map ε' fresh) (.ind η s ls vps vis)).trans (A.ind s ls vps vis)
  ctor s c ls vps vfds vrec :=
    (congrFun (atomBelow.map ε' fresh) (.ctor η s c ls vps vfds vrec)).trans
      (A.ctor s c ls vps vfds vrec)
  recr s ls l vps vms vmins vis vmaj := by
    have hblk : ((E'.snoc entry).get (Head.there η)).block = (E'.get η).block.map (stepS ζ₀ sig) := by
      show ((_ : Entry _ _).map _).block = _
      rw [Entry.block_map]
    rw [hblk, kofB_map _ _ (atomBelow.map ε' fresh)]
    exact (congrFun (atomBelow.map ε' fresh) (.recr η s ls l vps vms vmins vis vmaj)).trans
      (A.recr s ls l vps vms vmins vis vmaj)

theorem old_fenAtoms {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} {entry : Entry ζ₀ sig}
    {ε' : Atom ζ₀ 0 → ZFSet.{u}} {fresh : Atom (ζ₀.snoc sig) 0 → ZFSet.{u}} {ι : IndSig}
    {η : Head ζ₀ (.inductive ι)} {ηr : Head ζ (.inductive ι)}
    (h : (LgB (E'.get η).block → CanFAtoms E E' ε' η ηr) ∧
      (¬ LgB (E'.get η).block → CanEnumAtoms E ε' η ηr)) :
    (LgB ((E'.snoc entry).get (Head.there η)).block →
        CanFAtoms E (E'.snoc entry) (atomBelow ε' fresh) (Head.there η) ηr) ∧
      (¬ LgB ((E'.snoc entry).get (Head.there η)).block →
        CanEnumAtoms E (atomBelow ε' fresh) (η.map (stepS ζ₀ sig)) ηr) :=
  ⟨fun h' => old_fAtomsC (h.1 ((lgB_there entry η).mp h')),
    fun h' => old_enumAtomsC (h.2 fun x => h' ((lgB_there entry η).mpr x))⟩

variable (E) in
/-- The non-`Eq` heads of a prefix denote the `FBlock` atoms (level never `0`) or the
enumeration atoms (otherwise) of their images. -/
def FAtomsAll {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) :
    Prop :=
  ∀ {ι : IndSig} (η : Head ζ₁ (.inductive ι)), ι ≠ Eq.sig →
    (LgB (E₁.get η).block → CanFAtoms E E₁ ε₁ η (η.map pre.sigs)) ∧
      (¬ LgB (E₁.get η).block → CanEnumAtoms E ε₁ η (η.map pre.sigs))

/-- **The atoms of every prefix exist.** -/
theorem ceq_modelF {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQF E₁) :
    ∀ pre : E₁.as ⟶ E.as, ∃ ε₁ : Atom ζ₁ 0 → ZFSet.{u}, CEQModel E pre ε₁ ∧ FAtomsAll E pre ε₁ := by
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
        have := old_fenAtoms (entry := (.def t e)) (fresh := freshDef F) (hN' η hne)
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
        have := old_fenAtoms (entry := (.inductive Eq.block)) (fresh := freshEqC (E := E) pre.sigs) (hN' η hne)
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
        have := old_fenAtoms (entry := (.quot η₀)) (fresh := freshQuotC (E := E) pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this
  | @enum ζ' E' ι' I' hne' hEn' _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    let ε : Atom (ζ'.snoc (.inductive ι')) 0 → ZFSet.{u} :=
      atomBelow ε' (freshFC (E := E) (LgB I') ε' I' pre.sigs)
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
        have := old_eqAtomsC (fresh := freshFC (E := E) (LgB I') ε' I' pre.sigs) (hM'.eqAtoms η)
        rwa [head_map_comp] at this
    · cases η with
      | there η =>
        have := old_quotAtomsC (fresh := freshFC (E := E) (LgB I') ε' I' pre.sigs) (hM'.quotAtoms η)
        rw [head_map_comp, ← eqHead_map] at this
        exact this
    · cases η with
      | here =>
        have hblk : ((E'.snoc (.inductive I')).get Head.here).block = I'.map (stepS _ _) := by
          show ((Entry.inductive _).map _).block = _
          rw [Entry.block_map]
          rfl
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have h' : LgB I' := (lgB_here I').mp h
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => if_pos h', fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap]
            exact if_pos h'
          · rw [hblk, kofB_map _ _ hmap]
            exact if_pos h'
        · have h' : ¬ LgB I' := fun x => h ((lgB_here I').mpr x)
          exact ⟨fun _ _ _ _ => if_neg h', fun _ _ _ _ _ _ => if_neg h', fun _ _ _ _ _ _ _ _ => if_neg h'⟩
      | there η =>
        have := old_fenAtoms (entry := (.inductive I')) (fresh := freshFC (E := E) (LgB I') ε' I' pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this
  | @fblock ζ' E' ι' I' hne' hF' _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    let ε : Atom (ζ'.snoc (.inductive ι')) 0 → ZFSet.{u} :=
      atomBelow ε' (freshFC (E := E) (LgB I') ε' I' pre.sigs)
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
        have := old_eqAtomsC (fresh := freshFC (E := E) (LgB I') ε' I' pre.sigs) (hM'.eqAtoms η)
        rwa [head_map_comp] at this
    · cases η with
      | there η =>
        have := old_quotAtomsC (fresh := freshFC (E := E) (LgB I') ε' I' pre.sigs) (hM'.quotAtoms η)
        rw [head_map_comp, ← eqHead_map] at this
        exact this
    · cases η with
      | here =>
        have hblk : ((E'.snoc (.inductive I')).get Head.here).block = I'.map (stepS _ _) := by
          show ((Entry.inductive _).map _).block = _
          rw [Entry.block_map]
          rfl
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have h' : LgB I' := (lgB_here I').mp h
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => if_pos h', fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap]
            exact if_pos h'
          · rw [hblk, kofB_map _ _ hmap]
            exact if_pos h'
        · have h' : ¬ LgB I' := fun x => h ((lgB_here I').mpr x)
          exact ⟨fun _ _ _ _ => if_neg h', fun _ _ _ _ _ _ => if_neg h', fun _ _ _ _ _ _ _ _ => if_neg h'⟩
      | there η =>
        have := old_fenAtoms (entry := (.inductive I')) (fresh := freshFC (E := E) (LgB I') ε' I' pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this

theorem FAtomsAll.restrict {ε : Atom ζ 0 → ZFSet.{u}} (hN : FAtomsAll E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) :
    FAtomsAll E pre (ε ∘ Atom.map pre.sigs) := fun η hne => by
  have hb : LgB (E.get (η.map pre.sigs)).block ↔ LgB (E₁.get η).block := by
    rw [block_map_get pre η]
    exact Iff.rfl
  have hmap : AtomsMap pre.sigs (ε ∘ Atom.map pre.sigs) ε := rfl
  have A := hN (η.map pre.sigs) hne
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have A := A.1 (hb.mpr h)
    refine ⟨fun s ls vps vis => ?_, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => ?_⟩
    · have := A.ind s ls vps vis
      rw [block_map_get pre η, kofB_map _ _ hmap] at this
      exact this
    · have := A.recr s ls l vps vms vmins vis vmaj
      rw [block_map_get pre η, kofB_map _ _ hmap] at this
      exact this
  · have A := A.2 fun x => h (hb.mp x)
    exact ⟨fun s ls vps vis => A.ind s ls vps vis, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => A.recr s ls l vps vms vmins vis vmaj⟩

/-- The field codes of an `FBlock` have numerals as elements (the field types are sorts of
`FBlock`s or enumerations). -/
theorem fLam_of {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hN : FAtomsAll E pre ε₁) {ι : IndSig} {η : Head ζ₁ (.inductive ι)} (hF : FBlock (E₁.get η).block)
    (ls : Fin ι.nlevels → Level 0) :
    ∀ (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (f : Fin (ι.ctors s c).nfields),
      ∀ z ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c vfds f), z ∈ Lam.{u} := by
  intro vps s c vfds f z hz
  obtain ⟨ι', η', s', ls', ps', is', hne', hty⟩ := hF.fieldInd s c f
  unfold KofB at hz
  rw [hty] at hz
  change z ∈ fst (ε₁ (.ind η' s' _ _ _)) at hz
  by_cases hl : LgB (E₁.get η').block
  · rw [((hN η' hne').1 hl).ind, fcodeN, fst_mkCodeC, mem_fwcar] at hz
    exact hz.lam
  · rw [((hN η' hne').2 hl).ind, enumCode, fst_mkCodeC, mem_ecar] at hz
    obtain ⟨c, rfl⟩ := hz
    exact mem_range.mpr ⟨_, rfl⟩

/-- The environment's rules for a prefix, from the memberships of its constants. -/
theorem ceq_zrulesF {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hD : DEQF E₁) (hM : CEQModel E pre ε₁) (hN : FAtomsAll E pre ε₁)
    (G : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ₁ (.const kind nl)) (ls : Fin nl → Level 0),
      ε₁ (.const η ls) ∈ fst (zden (canZ E) ε₁ ![] ![] (E₁.get η).constType{ls})) :
    ZRules (canZ E) E₁ ε₁ ![] where
  decls η ls := G η ls
  inductiveRules _ := fun {ι} η ls => by
    by_cases hι : ι = Eq.sig
    · subst hι
      rw [hD.toG.eqBlock η]
      exact zindRules_eqC (hM.eqAtoms η) ls
    · by_cases hn : LgB (E₁.get η).block
      · exact zindRules_F ((hN η hι).1 hn) (hD.fblock_of η hι hn) ls (fLam_of hN (hD.fblock_of η hι hn) ls)
      · exact zindRules_enum ((hN η hι).2 hn) (hD.enumBlock_of η hι hn) ls
  quotientRules _ := fun η => zquotRules_can (hM.quotAtoms η)
  delta := fun {n γ nl η ls} _ => by
    refine ⟨?_, ?_⟩
    · show ε₁ (.const η ls) = _
      rw [hM.unfolds, zden_wkClosed]
    · show ε₁ (.const η ls) ∈ fst (zden (canZ E) ε₁ ![] γ (E₁.get η).constType{ls}.wkClosed)
      rw [zden_wkClosed]
      exact G η ls

/-- **The constants of every prefix denote elements of their types.** -/
theorem ceq_declsF {ε : Atom ζ 0 → ZFSet.{u}} (hM : CEQModel E (𝟙 E.as) ε) (hN : FAtomsAll E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQF E₁) (hE : EnvWF E₁) :
    ∀ (pre : E₁.as ⟶ E.as) (kind : ConstKind) (nl : Nat) (η : Head ζ₁ (.const kind nl))
      (ls : Fin nl → Level 0),
      (ε ∘ Atom.map pre.sigs) (.const η ls) ∈
        fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] (E₁.get η).constType{ls}) := by
  induction hD with
  | nil => exact fun _ _ _ η => (nomatch η)
  | @«def» ζ' E' ℓ t e hD' ih =>
    intro pre kind nl η ls
    obtain _ | ⟨hE', hentry⟩ := hE
    have he : E'[.nil] ⊢ e : t := by cases hentry with | «def» _ h => exact h
    have G' := ih hE' (stepE E' (.def t e) ≫ pre)
    have hrule' := ceq_zrulesF hD' (hM.restrict _) (hN.restrict _) (fun η ls => G' _ _ η ls)
    have hmap := atomsMap_step (ε := ε) (entry := .def t e) pre
    cases η with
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
  | @eq ζ' E' hD' ih =>
    intro pre kind nl η ls
    obtain _ | ⟨hE', _⟩ := hE
    have G' := ih hE' (stepE E' (.inductive Eq.block) ≫ pre)
    have hmap := atomsMap_step (ε := ε) (entry := .inductive Eq.block) pre
    cases η with
    | there η =>
      show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) ∈
        fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] ((E'.get η).map (stepS _ _)).constType{ls})
      rw [constType_map, ← Expr.map_instL, zden_map _ hmap,
        show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) =
          (ε ∘ Atom.map (stepE E' (.inductive Eq.block) ≫ pre).sigs) (.const η ls) from congrFun hmap _]
      exact G' _ _ η ls
  | @quot ζ' E' η₀ hD' ih =>
    intro pre kind nl η ls
    obtain _ | ⟨hE', _⟩ := hE
    have G' := ih hE' (stepE E' (.quot η₀) ≫ pre)
    have hmap := atomsMap_step (ε := ε) (entry := .quot η₀) pre
    cases η with
    | there η =>
      show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) ∈
        fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] ((E'.get η).map (stepS _ _)).constType{ls})
      rw [constType_map, ← Expr.map_instL, zden_map _ hmap,
        show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) =
          (ε ∘ Atom.map (stepE E' (.quot η₀) ≫ pre).sigs) (.const η ls) from congrFun hmap _]
      exact G' _ _ η ls
  | @enum ζ' E' ι' I' _ _ hD' ih =>
    intro pre kind nl η ls
    obtain _ | ⟨hE', _⟩ := hE
    have G' := ih hE' (stepE E' (.inductive I') ≫ pre)
    have hmap := atomsMap_step (ε := ε) (entry := .inductive I') pre
    cases η with
    | there η =>
      show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) ∈
        fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] ((E'.get η).map (stepS _ _)).constType{ls})
      rw [constType_map, ← Expr.map_instL, zden_map _ hmap,
        show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) =
          (ε ∘ Atom.map (stepE E' (.inductive I') ≫ pre).sigs) (.const η ls) from congrFun hmap _]
      exact G' _ _ η ls
  | @fblock ζ' E' ι' I' _ _ hD' ih =>
    intro pre kind nl η ls
    obtain _ | ⟨hE', _⟩ := hE
    have G' := ih hE' (stepE E' (.inductive I') ≫ pre)
    have hmap := atomsMap_step (ε := ε) (entry := .inductive I') pre
    cases η with
    | there η =>
      show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) ∈
        fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] ((E'.get η).map (stepS _ _)).constType{ls})
      rw [constType_map, ← Expr.map_instL, zden_map _ hmap,
        show (ε ∘ Atom.map pre.sigs) (Atom.map (stepS _ _) (.const η ls)) =
          (ε ∘ Atom.map (stepE E' (.inductive I') ≫ pre).sigs) (.const η ls) from congrFun hmap _]
      exact G' _ _ η ls

theorem rfcode_F {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (A : CanFAtoms E E ε η η) (hF : FBlock (E.get η).block) (ls : Fin ι.nlevels → Level 0)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vps : Fin ι.nparams → ZFSet.{u})
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (f : Fin (ι.ctors s c).nrecFields) :
    rfcode E ε η ls s c vps vfds f =
      fcodeN E η ls (KofB E (E.get η).block ε ls vps) ((ι.ctors s c).recursiveTarget f) := by
  unfold rfcode Ctor.recursiveFieldExpr
  obtain ⟨vis, e⟩ := NaturalModel.Asm.IndB.zden_instantiatedType_arity0 (Z := canZ E) (ε := ε)
    (((E.get η).block.ctors s c).recursive f) (hF.arity0 s c f) η ls
    (gvL ι.nparams (ι.ctors s c).nfields)
    (Fin.append (gvL ι.nparams (ι.ctors s c).nfields) (gvR ι.nparams (ι.ctors s c).nfields))
    (Fin.append vps vfds)
  rw [e, A.ind]
  have : (fun p => zden (canZ E) ε ![] (Fin.append vps vfds) (gvL ι.nparams (ι.ctors s c).nfields p)) =
      vps := funext fun p => by simp
  rw [this]

theorem fcodeN_mem_VC {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0)
    (K : FK.{u} ι) (s : Fin ι.nsorts) : fcodeN.{u} E η ls K s ∈ VC E 1 :=
  mkCodeC_mem E (fwcar_mem K s 0) (sat_FRel E η ls K s)

theorem frel_grel {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (A : CanFAtoms E E ε η η) (hF : FBlock (E.get η).block) (ls : Fin ι.nlevels → Level 0)
    (vps : Fin ι.nparams → ZFSet.{u}) {s : Fin ι.nsorts} {z : ZFSet.{u}} {r : CR ζ}
    (h : FRel E η ls (KofB E (E.get η).block ε ls vps) s z r) : GRel E ε η ls vps s z r := by
  induction h with
  | mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf _ hw _ ih =>
    rw [← A.ctor s c ls vps vfds vrec]
    refine .mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf (fun f => ?_) ih
    rw [rfcode_F A hF ls s c vps vfds f]
    refine ⟨?_, 1, fcodeN_mem_VC η ls _ _⟩
    rw [fcodeN, fst_mkCodeC, mem_fwcar]
    exact hw f

theorem grel_frel {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (A : CanFAtoms E E ε η η) (hF : FBlock (E.get η).block) (ls : Fin ι.nlevels → Level 0)
    (hLam : ∀ (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (f : Fin (ι.ctors s c).nfields),
      ∀ z ∈ fst (KofB E (E.get η).block ε ls vps s c vfds f), z ∈ Lam.{u})
    (vps : Fin ι.nparams → ZFSet.{u}) {s : Fin ι.nsorts} {z : ZFSet.{u}} {r : CR ζ}
    (h : GRel E ε η ls vps s z r) : FRel E η ls (KofB E (E.get η).block ε ls vps) s z r := by
  induction h with
  | mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf hrV _ ih =>
    rw [A.ctor]
    refine .mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf (fun f => ?_) (fun f => ?_) ih
    · obtain ⟨l, hV⟩ := hfV f
      exact hLam vps s c vfds f _ (mem_of_relC E hV (hf f))
    · have h := (hrV f).1
      rwa [rfcode_F A hF ls s c vps vfds f, fcodeN, fst_mkCodeC, mem_fwcar] at h

/-- **The sorts of an `FBlock` denote glued codes**: `FRel` is `GRel`. -/
theorem glueAtoms_F {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (A : CanFAtoms E E ε η η) (hF : FBlock (E.get η).block)
    (hLam : ∀ (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts)
      (c : Fin (ι.nctors s)) (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u})
      (f : Fin (ι.ctors s c).nfields),
      ∀ z ∈ fst (KofB E (E.get η).block ε ls vps s c vfds f), z ∈ Lam.{u}) :
    GlueAtoms E ε ι η := by
  intro ls s vps vis
  rw [A.ind]
  unfold gcode fcodeN
  rw [fst_mkCodeC]
  exact mkCodeC_congr fun z _ r => ⟨frel_grel A hF ls vps, grel_frel A hF ls (hLam ls) vps⟩

/-- **The glued model of a `DEQF` environment** (definitions, `Eq`, quotients, enumerations,
`FBlock`s): the atoms exist, the rules hold, the blocks denote glued codes, and every closed term
`t : A` gives the realizer `(A, t)` of `⟦t⟧` at `⟦A⟧`. No hypothesis beyond `DEQF E` and
`EnvWF E`. -/
theorem can_closed_deqf (hD : DEQF E) (hE : EnvWF E) :
    ∃ ε : Atom ζ 0 → ZFSet.{u}, ZRules (canZ E) E ε ![] ∧ CEQModel E (𝟙 E.as) ε ∧
      GlueBlocksNE E ε ∧
      ∀ {t A : Expr ζ 0 0}, E[.nil] ⊢ t : A → RelC (cden E ε ![] A) (cden E ε ![] t) (A, t) := by
  obtain ⟨ε, hM, hN⟩ := ceq_modelF (E := E) hD (𝟙 E.as)
  have decls := ceq_declsF hM hN hD hE (𝟙 E.as)
  rw [atoms_map_id] at decls
  have hrule : ZRules (canZ E) E ε ![] := ceq_zrulesF hD hM hN (fun η ls => decls _ _ η ls)
  have hA : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), ι ≠ Eq.sig →
      (LgB (E.get η).block → CanFAtoms E E ε η η) ∧
        (¬ LgB (E.get η).block → CanEnumAtoms E ε η η) :=
    fun η hne => by
      have := hN η hne
      rwa [head_map_id' (E := E)] at this
  have hG : GlueBlocksNE E ε :=
    ⟨fun η hne => by
        by_cases hn : LgB (E.get η).block
        · exact glueAtoms_F ((hA η hne).1 hn) (hD.fblock_of η hne hn)
            (fun ls => fLam_of hN (hD.fblock_of η hne hn) ls)
        · exact glueAtoms_enum ((hA η hne).2 hn) (hD.enumBlock_of η hne hn),
      fun η hne ls => glueFib_noIdx E ε η ls (hD.noIdx η hne),
      fun η hne ls => motiveLaw_noIdx E ε η ls (hD.noIdx η hne)⟩
  exact ⟨ε, hrule, hM, hG, fun ht => can_closed_deqg hrule hE hM hD.toG hG ht⟩

/-- **Head canonicity for `DEQF` environments** (no hypothesis): a closed term of a sort of a
non-`Eq` block (`List Nat` written monomorphically, trees over `Nat`, …) is `≡` to a constructor. -/
theorem can_head_deqf (hD : DEQF E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) :
    ∃ (c : Fin (ι.nctors s)) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0),
      E[.nil] ⊢ t ≡ .ctor η s c ls ps₀ fds₀ rfds₀ : .ind η s ls ps is := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deqf.{0} hD hE
  exact can_head_deqg hrule hE hM hD.toG hG hne ht

/-- **Consistency for `DEQF` environments** (no hypothesis): no closed term of a sort without
constructors. -/
theorem can_empty_deqf (hD : DEQF E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} (hs : ι.nctors s = 0) {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) : False := by
  obtain ⟨c, -⟩ := can_head_deqf hD hE hne ht
  exact absurd (c.isLt.trans_eq hs) (Nat.not_lt_zero _)

/-- **The sorts of every non-`Eq` block of a `DEQF` environment have first-order codes**, by
induction over the environment (the field types of an `FBlock` are sorts of earlier blocks). -/
theorem foCode_deqf {ε : Atom ζ 0 → ZFSet.{u}} (hG : GlueBlocksNE E ε) {ζ₁ : Sigs} {E₁ : Env ζ₁}
    (hD : DEQF E₁) : ∀ (pre : E₁.as ⟶ E.as) {ι : IndSig} (η : Head ζ₁ (.inductive ι)),
      ι ≠ Eq.sig → ∀ (ls : Fin ι.nlevels → Level 0) (s : Fin ι.nsorts)
        (vps : Fin ι.nparams → ZFSet.{u}) (vis : Fin (ι.nindices s) → ZFSet.{u}),
        FOCode E ε (ε (.ind (η.map pre.sigs) s ls vps vis)) := by
  induction hD with
  | nil => exact fun _ _ η => (nomatch η)
  | @«def» ζ' E' ℓ t e _ ih =>
    intro pre ι η hne ls s vps vis
    cases η with
    | there η =>
      have := ih (stepE E' (.def t e) ≫ pre) η hne ls s vps vis
      rwa [head_map_comp] at this
  | @eq ζ' E' _ ih =>
    intro pre ι η hne ls s vps vis
    cases η with
    | here => exact absurd rfl hne
    | there η =>
      have := ih (stepE E' (.inductive Eq.block) ≫ pre) η hne ls s vps vis
      rwa [head_map_comp] at this
  | @quot ζ' E' η₀ _ ih =>
    intro pre ι η hne ls s vps vis
    cases η with
    | there η =>
      have := ih (stepE E' (.quot η₀) ≫ pre) η hne ls s vps vis
      rwa [head_map_comp] at this
  | @enum ζ' E' ι' I' hne' hEn' _ ih =>
    intro pre ι η hne ls s vps vis
    cases η with
    | here =>
      have hG' := hG.atoms (Head.here.map pre.sigs) hne'
      exact foCode_of_noFields hG' hEn'.noFields ls s vps vis
    | there η =>
      have := ih (stepE E' (.inductive I') ≫ pre) η hne ls s vps vis
      rwa [head_map_comp] at this
  | @fblock ζ' E' ι' I' hne' hF' _ ih =>
    intro pre ι η hne ls s vps vis
    cases η with
    | here =>
      rw [hG.atoms (Head.here.map pre.sigs) hne']
      refine .mk _ ls vps s _ fun s' c vfds f => ?_
      unfold fcode
      rw [block_map_get pre Head.here]
      obtain ⟨ι'', η'', s'', ls'', ps'', is'', hne'', hty⟩ := hF'.fieldInd s' c f
      have hty' : (((((E'.snoc (.inductive I')).get Head.here).block.map pre.sigs).ctors s' c).ordinary f).type =
          ((Expr.ind η'' s'' ls'' ps'' is'').map (stepS ζ' (.inductive ι'))).map pre.sigs := by
        show (((((Entry.inductive I').map _).block.map pre.sigs).ctors s' c).ordinary f).type = _
        rw [Entry.block_map]
        show ((((I'.ctors s' c).ordinary f).type).map _).map pre.sigs = _
        rw [hty]
      rw [hty']
      have := ih (stepE E' (.inductive I') ≫ pre) η'' hne''
      change FOCode E ε (ε (.ind ((η''.map (stepS ζ' (.inductive ι'))).map pre.sigs) s'' _ _ _))
      rw [head_map_comp] at this
      exact this _ _ _ _
    | there η =>
      have := ih (stepE E' (.inductive I') ≫ pre) η hne ls s vps vis
      rwa [head_map_comp] at this

/-- **Canonicity at first-order types for `DEQF` environments** (no hypothesis): a closed term of
a sort of a non-`Eq` block of a `DEQF` environment is `≡` to a first-order value. -/
theorem can_closed_firstorder_deqf (hD : DEQF E) (hE : EnvWF E) {ι : IndSig}
    {η : Head ζ (.inductive ι)} (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) :
    ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : .ind η s ls ps is := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deqf.{0} hD hE
  have hA : FOCode E ε (cden E ε ![] (.ind η s ls ps is)) := by
    have := foCode_deqf hG hD (𝟙 E.as) η hne ls s
      (fun p => cden E ε ![] (ps p)) (fun i => cden E ε ![] (is i))
    rw [head_map_id' (E := E)] at this
    exact this
  obtain ⟨v, hv, hd, -⟩ := can_closed_firstorder_deqg hrule hE hM hD.toG hG ht hA
  exact ⟨v, hv, hd⟩

end NaturalModel.Can
