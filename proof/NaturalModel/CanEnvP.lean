import NaturalModel.CanNatP
import NaturalModel.CanEnvF

open Metalean.OldSet

/-!
# Environments with propositional blocks with fields — the glued model

`DEQP`: definitions, `Eq` blocks, quotients, enumeration blocks, `FBlock`s and `PBlock`s
(propositional blocks without indices and recursive fields: `And`, `Or`, `Exists`, `True`,
`False`, `Iff`, structures whose fields are implications between `Prop` parameters). The fresh atoms of a block are the
`FBlock` atoms if its level is never `0` (`LgB`), the `PBlock` atoms if it is always `0` (`ZeroB`),
and the enumeration atoms otherwise. Canonicity holds without hypotheses (`can_closed_deqp`,
`can_head_deqp`, `can_empty_deqp`).
-/

namespace NaturalModel.Can

open CategoryTheory Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- The level of a block is always `0`. -/
def ZeroB {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) : Prop :=
  ∀ ls : Fin ι.nlevels → Level 0, I.level{ls}.eval ![] = 0

theorem lg_not_of_zero {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι} (h : ZeroB I) : ¬ LgB I :=
  fun hl => hl (fun _ => .zero) (h _)

theorem EnumBlock.toP {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι}
    {okH : (ι' : IndSig) → Head ζ (.inductive ι') → Prop} (h : EnumBlock I) (hz : ZeroB I) :
    PBlock okH I :=
  ⟨h.noIdx, h.noRec, hz, fun _ s c f => absurd (f.isLt.trans_eq (h.noFields s c)) (Nat.not_lt_zero _)⟩

theorem PBlock.map {ζ₁ ζ₂ : Sigs} {ι : IndSig} {I : Inductive ζ₁ ι}
    {okH : (ι' : IndSig) → Head ζ₁ (.inductive ι') → Prop}
    {okH' : (ι' : IndSig) → Head ζ₂ (.inductive ι') → Prop} (h : PBlock okH I) (pre : ζ₁ ⟶ ζ₂)
    (hok : ∀ (ι' : IndSig) (η' : Head ζ₁ (.inductive ι')), okH ι' η' → okH' ι' (η'.map pre)) :
    PBlock okH' (I.map pre) where
  noIdx := h.noIdx
  noRec := h.noRec
  zero ls := h.zero ls
  propFields hs s c f := by
    have h1 := h.propFields ((Inductive.subsingleton_map I pre).mp hs) s c f
    refine (h1.map pre hok).mono fun v hv => ?_
    obtain ⟨p, hp, hpp⟩ := hv
    refine ⟨p, hp, ?_⟩
    show (I.params.map pre).entry _ _ = _
    rw [← Ctx.entry_map, hpp]
    rfl

theorem zeroB_there {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} (entry : Entry ζ₀ sig) {ι : IndSig}
    (η : Head ζ₀ (.inductive ι)) :
    ZeroB ((E'.snoc entry).get (Head.there η)).block ↔ ZeroB (E'.get η).block := by
  show ZeroB ((_ : Entry _ _).map _).block ↔ _
  rw [Entry.block_map]
  exact Iff.rfl

theorem zeroB_here {ζ₀ : Sigs} {E' : Env ζ₀} {ι : IndSig} (I : Inductive ζ₀ ι) :
    ZeroB ((E'.snoc (.inductive I)).get Head.here).block ↔ ZeroB I := by
  show ZeroB ((Entry.inductive _).map _).block ↔ _
  rw [Entry.block_map]
  exact Iff.rfl

/-- The heads whose blocks are always in `Prop` (other than `Eq`). -/
def ZOK {ζ : Sigs} (E : Env ζ) : (ι' : IndSig) → Head ζ (.inductive ι') → Prop :=
  fun ι' η' => ZeroB (E.get η').block ∧ ι' ≠ Eq.sig

theorem zok_step {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} (entry : Entry ζ₀ sig) {ι' : IndSig}
    {η' : Head ζ₀ (.inductive ι')} (h : ZOK E' ι' η') :
    ZOK (E'.snoc entry) ι' (η'.map (stepS ζ₀ sig)) :=
  ⟨(zeroB_there entry η').mpr h.1, h.2⟩

/-- Definitions, `Eq` blocks, quotients, enumeration blocks, `FBlock`s and `PBlock`s. -/
inductive DEQP : {ζ : Sigs} → Env ζ → Prop
  | nil : DEQP .nil
  | def {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t e : Expr ζ ℓ 0} : DEQP E → DEQP (E.snoc (.def t e))
  | eq {ζ : Sigs} {E : Env ζ} : DEQP E → DEQP (E.snoc (.inductive Eq.block))
  | quot {ζ : Sigs} {E : Env ζ} (η : Head ζ (.inductive Eq.sig)) : DEQP E → DEQP (E.snoc (.quot η))
  | enum {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hEn : EnumBlock I) : DEQP E → DEQP (E.snoc (.inductive I))
  | fblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hF : FBlock I) : DEQP E → DEQP (E.snoc (.inductive I))
  | pblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hP : PBlock (ZOK E) I) : DEQP E → DEQP (E.snoc (.inductive I))

namespace DEQP

variable {ζ : Sigs} {E : Env ζ}

theorem toG (h : DEQP E) : DEQG E := by
  induction h with
  | nil => exact .nil
  | «def» _ ih => exact .def ih
  | eq _ ih => exact .eq ih
  | quot η _ ih => exact .quot η ih
  | enum hne hEn _ ih =>
    exact .glue hne (fun s c f => absurd (f.isLt.trans_eq (hEn.noRec s c)) (Nat.not_lt_zero _)) ih
  | fblock hne hF _ ih => exact .glue hne hF.arity0 ih
  | pblock hne hP _ ih =>
    exact .glue hne (fun s c f => absurd (f.isLt.trans_eq (hP.noRec s c)) (Nat.not_lt_zero _)) ih

/-- Every non-`Eq` block is an `FBlock`, an enumeration block or a `PBlock`. -/
theorem kindBlock (h : DEQP E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) :
    FBlock (E.get η).block ∨ EnumBlock (E.get η).block ∨ PBlock (ZOK E) (E.get η).block := by
  induction h with
  | nil => nomatch η
  | «def» _ ih => cases η with
    | there η =>
      show FBlock ((_ : Entry _ _).map _).block ∨ EnumBlock ((_ : Entry _ _).map _).block ∨
        PBlock _ ((_ : Entry _ _).map _).block
      rw [Entry.block_map]
      exact (ih η).imp (fun h => h.map _) (Or.imp (fun h => h.map _) (fun h => h.map _ fun _ _ h => zok_step _ h))
  | eq _ ih => cases η with
    | here => exact absurd rfl hne
    | there η =>
      show FBlock ((_ : Entry _ _).map _).block ∨ EnumBlock ((_ : Entry _ _).map _).block ∨
        PBlock _ ((_ : Entry _ _).map _).block
      rw [Entry.block_map]
      exact (ih η).imp (fun h => h.map _) (Or.imp (fun h => h.map _) (fun h => h.map _ fun _ _ h => zok_step _ h))
  | quot _ _ ih => cases η with
    | there η =>
      show FBlock ((_ : Entry _ _).map _).block ∨ EnumBlock ((_ : Entry _ _).map _).block ∨
        PBlock _ ((_ : Entry _ _).map _).block
      rw [Entry.block_map]
      exact (ih η).imp (fun h => h.map _) (Or.imp (fun h => h.map _) (fun h => h.map _ fun _ _ h => zok_step _ h))
  | enum _ hEn _ ih => cases η with
    | here =>
      show FBlock ((Entry.inductive _).map _).block ∨ EnumBlock ((Entry.inductive _).map _).block ∨
        PBlock _ ((Entry.inductive _).map _).block
      rw [Entry.block_map]
      exact .inr (.inl (hEn.map _))
    | there η =>
      show FBlock ((_ : Entry _ _).map _).block ∨ EnumBlock ((_ : Entry _ _).map _).block ∨
        PBlock _ ((_ : Entry _ _).map _).block
      rw [Entry.block_map]
      exact (ih η).imp (fun h => h.map _) (Or.imp (fun h => h.map _) (fun h => h.map _ fun _ _ h => zok_step _ h))
  | fblock _ hF _ ih => cases η with
    | here =>
      show FBlock ((Entry.inductive _).map _).block ∨ EnumBlock ((Entry.inductive _).map _).block ∨
        PBlock _ ((Entry.inductive _).map _).block
      rw [Entry.block_map]
      exact .inl (hF.map _)
    | there η =>
      show FBlock ((_ : Entry _ _).map _).block ∨ EnumBlock ((_ : Entry _ _).map _).block ∨
        PBlock _ ((_ : Entry _ _).map _).block
      rw [Entry.block_map]
      exact (ih η).imp (fun h => h.map _) (Or.imp (fun h => h.map _) (fun h => h.map _ fun _ _ h => zok_step _ h))
  | pblock _ hP _ ih => cases η with
    | here =>
      show FBlock ((Entry.inductive _).map _).block ∨ EnumBlock ((Entry.inductive _).map _).block ∨
        PBlock _ ((Entry.inductive _).map _).block
      rw [Entry.block_map]
      exact .inr (.inr (hP.map _ fun _ _ h => zok_step _ h))
    | there η =>
      show FBlock ((_ : Entry _ _).map _).block ∨ EnumBlock ((_ : Entry _ _).map _).block ∨
        PBlock _ ((_ : Entry _ _).map _).block
      rw [Entry.block_map]
      exact (ih η).imp (fun h => h.map _) (Or.imp (fun h => h.map _) (fun h => h.map _ fun _ _ h => zok_step _ h))

theorem fblock_of (h : DEQP E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : LgB (E.get η).block) : FBlock (E.get η).block := by
  rcases h.kindBlock η hne with hF | hEn | hP
  · exact hF
  · exact hEn.toF hl
  · exact absurd hl (lg_not_of_zero hP.zero)

theorem pblock_of (h : DEQP E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hz : ZeroB (E.get η).block) : PBlock (ZOK E) (E.get η).block := by
  rcases h.kindBlock η hne with hF | hEn | hP
  · exact absurd hF.large (lg_not_of_zero hz)
  · exact hEn.toP hz
  · exact hP

theorem enumBlock_of (h : DEQP E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : ¬ LgB (E.get η).block) (hz : ¬ ZeroB (E.get η).block) : EnumBlock (E.get η).block := by
  rcases h.kindBlock η hne with hF | hEn | hP
  · exact absurd hF.large hl
  · exact hEn
  · exact absurd hP.zero hz

theorem noIdx (h : DEQP E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) :
    ∀ s, ι.nindices s = 0 := by
  rcases h.kindBlock η hne with hF | hEn | hP
  · exact hF.noIdx
  · exact hEn.noIdx
  · exact hP.noIdx

end DEQP

variable {ζ : Sigs} {E : Env ζ}

open Classical in
/-- The fresh atoms of a block: `FBlock` atoms if `b₁`, `PBlock` atoms if `b₂`, enumeration atoms
otherwise. -/
noncomputable def freshPC {ζ₀ : Sigs} {ι : IndSig} (b₁ b₂ : Prop) (ε' : Atom ζ₀ 0 → ZFSet.{u})
    (I : Inductive ζ₀ ι) (P : ζ₀.snoc (.inductive ι) ⟶ ζ) :
    Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}
  | .ind .here s ls vps _ =>
    if b₁ then fcodeN E (Head.here.map P) ls (KofB E I ε' ls vps) s
    else if b₂ then pcode E (Head.here.map P) ls (KofB E I ε' ls vps) s
    else enumCode E (Head.here.map P) ls s
  | .ctor .here _ c _ _ vfds vrec =>
    if b₁ then fnode c.val vfds vrec else if b₂ then ∅ else SetModel.numeral c.val
  | .recr .here s ls _ vps _ vmins _ vmaj =>
    if b₁ then frecv (KofB E I ε' ls vps) vmins s vmaj
    else if b₂ then precv (KofB E I ε' ls vps) vmins s vmaj else esel s vmins vmaj
  | _ => ∅

theorem old_pAtomsC {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} {entry : Entry ζ₀ sig}
    {ε' : Atom ζ₀ 0 → ZFSet.{u}} {fresh : Atom (ζ₀.snoc sig) 0 → ZFSet.{u}} {ι : IndSig}
    {η : Head ζ₀ (.inductive ι)} {ηr : Head ζ (.inductive ι)} (A : CanPAtoms E E' ε' η ηr) :
    CanPAtoms E (E'.snoc entry) (atomBelow ε' fresh) (Head.there η) ηr where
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

theorem old_pAll {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} {entry : Entry ζ₀ sig}
    {ε' : Atom ζ₀ 0 → ZFSet.{u}} {fresh : Atom (ζ₀.snoc sig) 0 → ZFSet.{u}} {ι : IndSig}
    {η : Head ζ₀ (.inductive ι)} {ηr : Head ζ (.inductive ι)}
    (h : (LgB (E'.get η).block → CanFAtoms E E' ε' η ηr) ∧
      (ZeroB (E'.get η).block → CanPAtoms E E' ε' η ηr) ∧
      (¬ LgB (E'.get η).block → ¬ ZeroB (E'.get η).block → CanEnumAtoms E ε' η ηr)) :
    (LgB ((E'.snoc entry).get (Head.there η)).block →
        CanFAtoms E (E'.snoc entry) (atomBelow ε' fresh) (Head.there η) ηr) ∧
      (ZeroB ((E'.snoc entry).get (Head.there η)).block →
        CanPAtoms E (E'.snoc entry) (atomBelow ε' fresh) (Head.there η) ηr) ∧
      (¬ LgB ((E'.snoc entry).get (Head.there η)).block →
        ¬ ZeroB ((E'.snoc entry).get (Head.there η)).block →
        CanEnumAtoms E (atomBelow ε' fresh) (η.map (stepS ζ₀ sig)) ηr) :=
  ⟨fun h' => old_fAtomsC (h.1 ((lgB_there entry η).mp h')),
    fun h' => old_pAtomsC (h.2.1 ((zeroB_there entry η).mp h')),
    fun h' h'' => old_enumAtomsC (h.2.2 (fun x => h' ((lgB_there entry η).mpr x))
      (fun x => h'' ((zeroB_there entry η).mpr x)))⟩

variable (E) in
/-- The non-`Eq` heads of a prefix denote the atoms of their images: `FBlock` atoms (level never
`0`), `PBlock` atoms (level always `0`), enumeration atoms (otherwise). -/
def PAtomsAll {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) :
    Prop :=
  ∀ {ι : IndSig} (η : Head ζ₁ (.inductive ι)), ι ≠ Eq.sig →
    (LgB (E₁.get η).block → CanFAtoms E E₁ ε₁ η (η.map pre.sigs)) ∧
      (ZeroB (E₁.get η).block → CanPAtoms E E₁ ε₁ η (η.map pre.sigs)) ∧
      (¬ LgB (E₁.get η).block → ¬ ZeroB (E₁.get η).block → CanEnumAtoms E ε₁ η (η.map pre.sigs))

/-- **The atoms of every prefix exist.** -/
theorem ceq_modelP {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQP E₁) :
    ∀ pre : E₁.as ⟶ E.as, ∃ ε₁ : Atom ζ₁ 0 → ZFSet.{u}, CEQModel E pre ε₁ ∧ PAtomsAll E pre ε₁ := by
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
        have := old_pAll (entry := (.def t e)) (fresh := freshDef F) (hN' η hne)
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
        have := old_pAll (entry := (.inductive Eq.block)) (fresh := freshEqC (E := E) pre.sigs) (hN' η hne)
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
        have := old_pAll (entry := (.quot η₀)) (fresh := freshQuotC (E := E) pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this
  | @enum ζ' E' ι' I' hne' hEn' _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    let ε : Atom (ζ'.snoc (.inductive ι')) 0 → ZFSet.{u} :=
      atomBelow ε' (freshPC (E := E) (LgB I') (ZeroB I') ε' I' pre.sigs)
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
        have := old_eqAtomsC (fresh := freshPC (E := E) (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.eqAtoms η)
        rwa [head_map_comp] at this
    · cases η with
      | there η =>
        have := old_quotAtomsC (fresh := freshPC (E := E) (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.quotAtoms η)
        rw [head_map_comp, ← eqHead_map] at this
        exact this
    · cases η with
      | here =>
        have hblk : ((E'.snoc (.inductive I')).get Head.here).block = I'.map (stepS _ _) := by
          show ((Entry.inductive _).map _).block = _
          rw [Entry.block_map]
          rfl
        refine ⟨fun h => ?_, fun h => ?_, fun h h2 => ?_⟩
        · have h' : LgB I' := (lgB_here I').mp h
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => if_pos h', fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap]
            exact if_pos h'
          · rw [hblk, kofB_map _ _ hmap]
            exact if_pos h'
        · have h' : ZeroB I' := (zeroB_here I').mp h
          have hn : ¬ LgB I' := lg_not_of_zero h'
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => (if_neg hn).trans (if_pos h'),
            fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg hn).trans (if_pos h')
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg hn).trans (if_pos h')
        · have h' : ¬ LgB I' := fun x => h ((lgB_here I').mpr x)
          have h2' : ¬ ZeroB I' := fun x => h2 ((zeroB_here I').mpr x)
          exact ⟨fun _ _ _ _ => (if_neg h').trans (if_neg h2'),
            fun _ _ _ _ _ _ => (if_neg h').trans (if_neg h2'),
            fun _ _ _ _ _ _ _ _ => (if_neg h').trans (if_neg h2')⟩
      | there η =>
        have := old_pAll (entry := (.inductive I')) (fresh := freshPC (E := E) (LgB I') (ZeroB I') ε' I' pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this
  | @fblock ζ' E' ι' I' hne' hF' _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    let ε : Atom (ζ'.snoc (.inductive ι')) 0 → ZFSet.{u} :=
      atomBelow ε' (freshPC (E := E) (LgB I') (ZeroB I') ε' I' pre.sigs)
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
        have := old_eqAtomsC (fresh := freshPC (E := E) (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.eqAtoms η)
        rwa [head_map_comp] at this
    · cases η with
      | there η =>
        have := old_quotAtomsC (fresh := freshPC (E := E) (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.quotAtoms η)
        rw [head_map_comp, ← eqHead_map] at this
        exact this
    · cases η with
      | here =>
        have hblk : ((E'.snoc (.inductive I')).get Head.here).block = I'.map (stepS _ _) := by
          show ((Entry.inductive _).map _).block = _
          rw [Entry.block_map]
          rfl
        refine ⟨fun h => ?_, fun h => ?_, fun h h2 => ?_⟩
        · have h' : LgB I' := (lgB_here I').mp h
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => if_pos h', fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap]
            exact if_pos h'
          · rw [hblk, kofB_map _ _ hmap]
            exact if_pos h'
        · have h' : ZeroB I' := (zeroB_here I').mp h
          have hn : ¬ LgB I' := lg_not_of_zero h'
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => (if_neg hn).trans (if_pos h'),
            fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg hn).trans (if_pos h')
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg hn).trans (if_pos h')
        · have h' : ¬ LgB I' := fun x => h ((lgB_here I').mpr x)
          have h2' : ¬ ZeroB I' := fun x => h2 ((zeroB_here I').mpr x)
          exact ⟨fun _ _ _ _ => (if_neg h').trans (if_neg h2'),
            fun _ _ _ _ _ _ => (if_neg h').trans (if_neg h2'),
            fun _ _ _ _ _ _ _ _ => (if_neg h').trans (if_neg h2')⟩
      | there η =>
        have := old_pAll (entry := (.inductive I')) (fresh := freshPC (E := E) (LgB I') (ZeroB I') ε' I' pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this
  | @pblock ζ' E' ι' I' hne' hP' _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    let ε : Atom (ζ'.snoc (.inductive ι')) 0 → ZFSet.{u} :=
      atomBelow ε' (freshPC (E := E) (LgB I') (ZeroB I') ε' I' pre.sigs)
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
        have := old_eqAtomsC (fresh := freshPC (E := E) (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.eqAtoms η)
        rwa [head_map_comp] at this
    · cases η with
      | there η =>
        have := old_quotAtomsC (fresh := freshPC (E := E) (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.quotAtoms η)
        rw [head_map_comp, ← eqHead_map] at this
        exact this
    · cases η with
      | here =>
        have hblk : ((E'.snoc (.inductive I')).get Head.here).block = I'.map (stepS _ _) := by
          show ((Entry.inductive _).map _).block = _
          rw [Entry.block_map]
          rfl
        refine ⟨fun h => ?_, fun h => ?_, fun h h2 => ?_⟩
        · have h' : LgB I' := (lgB_here I').mp h
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => if_pos h', fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap]
            exact if_pos h'
          · rw [hblk, kofB_map _ _ hmap]
            exact if_pos h'
        · have h' : ZeroB I' := (zeroB_here I').mp h
          have hn : ¬ LgB I' := lg_not_of_zero h'
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => (if_neg hn).trans (if_pos h'),
            fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg hn).trans (if_pos h')
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg hn).trans (if_pos h')
        · have h' : ¬ LgB I' := fun x => h ((lgB_here I').mpr x)
          have h2' : ¬ ZeroB I' := fun x => h2 ((zeroB_here I').mpr x)
          exact ⟨fun _ _ _ _ => (if_neg h').trans (if_neg h2'),
            fun _ _ _ _ _ _ => (if_neg h').trans (if_neg h2'),
            fun _ _ _ _ _ _ _ _ => (if_neg h').trans (if_neg h2')⟩
      | there η =>
        have := old_pAll (entry := (.inductive I')) (fresh := freshPC (E := E) (LgB I') (ZeroB I') ε' I' pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this

theorem PAtomsAll.restrict {ε : Atom ζ 0 → ZFSet.{u}} (hN : PAtomsAll E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) :
    PAtomsAll E pre (ε ∘ Atom.map pre.sigs) := fun η hne => by
  have hb : LgB (E.get (η.map pre.sigs)).block ↔ LgB (E₁.get η).block := by
    rw [block_map_get pre η]
    exact Iff.rfl
  have hz : ZeroB (E.get (η.map pre.sigs)).block ↔ ZeroB (E₁.get η).block := by
    rw [block_map_get pre η]
    exact Iff.rfl
  have hmap : AtomsMap pre.sigs (ε ∘ Atom.map pre.sigs) ε := rfl
  have A := hN (η.map pre.sigs) hne
  refine ⟨fun h => ?_, fun h => ?_, fun h h2 => ?_⟩
  · have A := A.1 (hb.mpr h)
    refine ⟨fun s ls vps vis => ?_, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => ?_⟩
    · have := A.ind s ls vps vis
      rw [block_map_get pre η, kofB_map _ _ hmap] at this
      exact this
    · have := A.recr s ls l vps vms vmins vis vmaj
      rw [block_map_get pre η, kofB_map _ _ hmap] at this
      exact this
  · have A := A.2.1 (hz.mpr h)
    refine ⟨fun s ls vps vis => ?_, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => ?_⟩
    · have := A.ind s ls vps vis
      rw [block_map_get pre η, kofB_map _ _ hmap] at this
      exact this
    · have := A.recr s ls l vps vms vmins vis vmaj
      rw [block_map_get pre η, kofB_map _ _ hmap] at this
      exact this
  · have A := A.2.2 (fun x => h (hb.mp x)) (fun x => h2 (hz.mp x))
    exact ⟨fun s ls vps vis => A.ind s ls vps vis, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => A.recr s ls l vps vms vmins vis vmaj⟩

/-- The field codes of an `FBlock` have numerals as elements. -/
theorem fLam_ofP {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hN : PAtomsAll E pre ε₁) {ι : IndSig} {η : Head ζ₁ (.inductive ι)} (hF : FBlock (E₁.get η).block)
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
  · by_cases hzb : ZeroB (E₁.get η').block
    · rw [((hN η' hne').2.1 hzb).ind, pcode, fst_mkCodeC, mem_pcar] at hz
      obtain ⟨rfl, -⟩ := hz
      exact mem_range.mpr ⟨0, rfl⟩
    · rw [((hN η' hne').2.2 hl hzb).ind, enumCode, fst_mkCodeC, mem_ecar] at hz
      obtain ⟨c, rfl⟩ := hz
      exact mem_range.mpr ⟨_, rfl⟩

/-- The environment's rules for a prefix, from the memberships of its constants. -/
theorem ceq_zrulesP {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hD : DEQP E₁) (hM : CEQModel E pre ε₁) (hN : PAtomsAll E pre ε₁)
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
      · exact zindRules_F ((hN η hι).1 hn) (hD.fblock_of η hι hn) ls (fLam_ofP hN (hD.fblock_of η hι hn) ls)
      · by_cases hz : ZeroB (E₁.get η).block
        · refine zindRules_P ((hN η hι).2.1 hz) (hD.pblock_of η hι hz) ls ?_
          rintro ι' η' ⟨hz', hne'⟩ s' ls' vps vis x hx y hy
          rw [((hN η' hne').2.1 hz').ind, pcode, fst_mkCodeC, mem_pcar] at hx hy
          exact hx.1.trans hy.1.symm
        · exact zindRules_enum ((hN η hι).2.2 hn hz) (hD.enumBlock_of η hι hn hz) ls
  quotientRules _ := fun η => zquotRules_can (hM.quotAtoms η)
  delta := fun {n γ nl η ls} _ => by
    refine ⟨?_, ?_⟩
    · show ε₁ (.const η ls) = _
      rw [hM.unfolds, zden_wkClosed]
    · show ε₁ (.const η ls) ∈ fst (zden (canZ E) ε₁ ![] γ (E₁.get η).constType{ls}.wkClosed)
      rw [zden_wkClosed]
      exact G η ls

/-- **The constants of every prefix denote elements of their types.** -/
theorem ceq_declsP {ε : Atom ζ 0 → ZFSet.{u}} (hM : CEQModel E (𝟙 E.as) ε) (hN : PAtomsAll E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQP E₁) (hE : EnvWF E₁) :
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
    have hrule' := ceq_zrulesP hD' (hM.restrict _) (hN.restrict _) (fun η ls => G' _ _ η ls)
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
  | @pblock ζ' E' ι' I' _ _ hD' ih =>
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

/-- **The sorts of a `PBlock` denote glued codes**: `PRel` is `GRel`. -/
theorem glueAtoms_P {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {okH : (ι' : IndSig) → Head ζ (.inductive ι') → Prop}
    (A : CanPAtoms E E ε η η) (hP : PBlock okH (E.get η).block) : GlueAtoms E ε ι η := by
  intro ls s vps vis
  rw [A.ind]
  unfold gcode pcode
  rw [fst_mkCodeC]
  refine mkCodeC_congr fun z _ r => ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | mk c vfds T t ps₀ fds₀ rfds₀ hty hT ht hfV hf =>
      have e := A.ctor s c ls vps vfds
        (fun f => absurd (f.isLt.trans_eq (hP.noRec s c)) (Nat.not_lt_zero _))
      rw [← e]
      exact .mk s c vfds _ T t ps₀ fds₀ rfds₀ hty hT ht hfV hf
        (fun f => absurd (f.isLt.trans_eq (hP.noRec s c)) (Nat.not_lt_zero _))
        (fun f => absurd (f.isLt.trans_eq (hP.noRec s c)) (Nat.not_lt_zero _))
  · cases h with
    | mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf _ _ =>
      rw [A.ctor]
      exact .mk s c vfds T t ps₀ fds₀ rfds₀ hty hT ht hfV hf

/-- **The glued model of a `DEQP` environment**: the atoms exist, the rules hold, the blocks
denote glued codes, and every closed term `t : A` gives the realizer `(A, t)` of `⟦t⟧` at `⟦A⟧`.
No hypothesis beyond `DEQP E` and `EnvWF E`. -/
theorem can_closed_deqp (hD : DEQP E) (hE : EnvWF E) :
    ∃ ε : Atom ζ 0 → ZFSet.{u}, ZRules (canZ E) E ε ![] ∧ CEQModel E (𝟙 E.as) ε ∧
      GlueBlocksNE E ε ∧
      ∀ {t A : Expr ζ 0 0}, E[.nil] ⊢ t : A → RelC (cden E ε ![] A) (cden E ε ![] t) (A, t) := by
  obtain ⟨ε, hM, hN⟩ := ceq_modelP (E := E) hD (𝟙 E.as)
  have decls := ceq_declsP hM hN hD hE (𝟙 E.as)
  rw [atoms_map_id] at decls
  have hrule : ZRules (canZ E) E ε ![] := ceq_zrulesP hD hM hN (fun η ls => decls _ _ η ls)
  have hA : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), ι ≠ Eq.sig →
      (LgB (E.get η).block → CanFAtoms E E ε η η) ∧
        (ZeroB (E.get η).block → CanPAtoms E E ε η η) ∧
        (¬ LgB (E.get η).block → ¬ ZeroB (E.get η).block → CanEnumAtoms E ε η η) :=
    fun η hne => by
      have := hN η hne
      rwa [head_map_id' (E := E)] at this
  have hG : GlueBlocksNE E ε :=
    ⟨fun η hne => by
        by_cases hn : LgB (E.get η).block
        · exact glueAtoms_F ((hA η hne).1 hn) (hD.fblock_of η hne hn)
            (fun ls => fLam_ofP hN (hD.fblock_of η hne hn) ls)
        · by_cases hz : ZeroB (E.get η).block
          · exact glueAtoms_P ((hA η hne).2.1 hz) (hD.pblock_of η hne hz)
          · exact glueAtoms_enum ((hA η hne).2.2 hn hz) (hD.enumBlock_of η hne hn hz),
      fun η hne ls => glueFib_noIdx E ε η ls (hD.noIdx η hne),
      fun η hne ls => motiveLaw_noIdx E ε η ls (hD.noIdx η hne)⟩
  exact ⟨ε, hrule, hM, hG, fun ht => can_closed_deqg hrule hE hM hD.toG hG ht⟩

/-- **Head canonicity for `DEQP` environments** (no hypothesis): a closed term of a sort of a
non-`Eq` block (e.g. a closed proof of `And a b`, `Or a b`, `∃ x, p x`) is `≡` to a constructor. -/
theorem can_head_deqp (hD : DEQP E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) :
    ∃ (c : Fin (ι.nctors s)) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0),
      E[.nil] ⊢ t ≡ .ctor η s c ls ps₀ fds₀ rfds₀ : .ind η s ls ps is := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deqp.{0} hD hE
  exact can_head_deqg hrule hE hM hD.toG hG hne ht

/-- **Consistency for `DEQP` environments** (no hypothesis): no closed term of a sort without
constructors (no closed proof of `False`). -/
theorem can_empty_deqp (hD : DEQP E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} (hs : ι.nctors s = 0) {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) : False := by
  obtain ⟨c, -⟩ := can_head_deqp hD hE hne ht
  exact absurd (c.isLt.trans_eq hs) (Nat.not_lt_zero _)

end NaturalModel.Can
