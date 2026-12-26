import NaturalModel.CanNatIT
import NaturalModel.CanEnvI

open Metalean.OldSet

/-!
# Environments with fields of polymorphic block types — the glued model

`DEQT`: definitions, `Eq` blocks, quotients, enumeration blocks, propositional blocks without
indices and recursive fields (`PBlockW`) and `TBlock`s (recursive fields of arity `0`, level never
`0`, any parameters, indices and ordinary fields). Every `DEQI` environment is a `DEQT`
environment (`DEQI.toT`); in addition `DEQT` contains records whose fields are sorts of
polymorphic or indexed blocks (`xs : List Nat`, `o : Option α`, `p : Prod α β`, `v : Vector α n`)
and dependent fields, which `DEQI` excludes by `SideOKI`.

The fresh atoms of a block are the `TBlock` atoms (`CanTAtoms`, tuple codes with the field-value
bound `XofT`) if its level is never `0`, the `PBlockW` atoms if it is always `0`, and the
enumeration atoms otherwise. The formation rule of a `TBlock` needs its field codes small at typed
parameters (`TSmall`); the recursion over the environment proves this for every block of every
prefix (`TFacts`, from the soundness of the field typing under the prefix's rules,
`tsmall_of_rules`), together with the memberships of the constants and the subsingleton facts of
the propositional blocks (`ceq_declsT`). Canonicity holds without hypotheses (`can_closed_deqt`,
`can_head_deqt`, `can_empty_deqt`).
-/

namespace NaturalModel.Can

open CategoryTheory Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- Definitions, `Eq` blocks, quotients, enumerations, `PBlockW`s and `TBlock`s. -/
inductive DEQT : {ζ : Sigs} → Env ζ → Prop
  | nil : DEQT .nil
  | def {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t e : Expr ζ ℓ 0} : DEQT E → DEQT (E.snoc (.def t e))
  | eq {ζ : Sigs} {E : Env ζ} : DEQT E → DEQT (E.snoc (.inductive Eq.block))
  | quot {ζ : Sigs} {E : Env ζ} (η : Head ζ (.inductive Eq.sig)) : DEQT E → DEQT (E.snoc (.quot η))
  | enum {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hEn : EnumBlock I) : DEQT E → DEQT (E.snoc (.inductive I))
  | pblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hP : PBlockW I) : DEQT E → DEQT (E.snoc (.inductive I))
  | tblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hT : TBlock I) : DEQT E → DEQT (E.snoc (.inductive I))

namespace DEQT

variable {ζ : Sigs} {E : Env ζ}

theorem toG (h : DEQT E) : DEQG E := by
  induction h with
  | nil => exact .nil
  | «def» _ ih => exact .def ih
  | eq _ ih => exact .eq ih
  | quot η _ ih => exact .quot η ih
  | enum hne hEn _ ih =>
    exact .glue hne (fun s c f => absurd (f.isLt.trans_eq (hEn.noRec s c)) (Nat.not_lt_zero _)) ih
  | pblock hne hP _ ih =>
    exact .glue hne (fun s c f => absurd (f.isLt.trans_eq (hP.noRec s c)) (Nat.not_lt_zero _)) ih
  | tblock hne hT _ ih => exact .glue hne hT.arity0 ih

/-- Every non-`Eq` block is a `TBlock`, an enumeration block or a `PBlockW`. -/
theorem kindBlock (h : DEQT E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) :
    TBlock (E.get η).block ∨ EnumBlock (E.get η).block ∨ PBlockW (E.get η).block := by
  induction h with
  | nil => nomatch η
  | @«def» ζ' E' ℓ t e _ ih => cases η with
    | there η =>
      rw [DEQW.blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (·.map _))
  | @eq ζ' E' _ ih => cases η with
    | here => exact absurd rfl hne
    | there η =>
      rw [DEQW.blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (·.map _))
  | @quot ζ' E' η₀ _ ih => cases η with
    | there η =>
      rw [DEQW.blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (·.map _))
  | @enum ζ' E' ι' I' _ hEn _ ih => cases η with
    | here => rw [DEQW.blk_here]; exact .inr (.inl (hEn.map _))
    | there η =>
      rw [DEQW.blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (·.map _))
  | @pblock ζ' E' ι' I' _ hP _ ih => cases η with
    | here => rw [DEQW.blk_here]; exact .inr (.inr (hP.map _))
    | there η =>
      rw [DEQW.blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (·.map _))
  | @tblock ζ' E' ι' I' _ hT _ ih => cases η with
    | here => rw [DEQW.blk_here]; exact .inl (hT.map _)
    | there η =>
      rw [DEQW.blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (·.map _))

theorem tblock_of (h : DEQT E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : LgB (E.get η).block) : TBlock (E.get η).block := by
  rcases h.kindBlock η hne with hT | hEn | hP
  · exact hT
  · exact ⟨fun s c f => absurd (f.isLt.trans_eq (hEn.noRec s c)) (Nat.not_lt_zero _), hl⟩
  · exact absurd hl (lg_not_of_zero hP.zero)

theorem pblock_of (h : DEQT E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hz : ZeroB (E.get η).block) : PBlockW (E.get η).block := by
  rcases h.kindBlock η hne with hT | hEn | hP
  · exact absurd hT.large (lg_not_of_zero hz)
  · exact hEn.toPW hz
  · exact hP

theorem enumBlock_of (h : DEQT E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : ¬ LgB (E.get η).block) (hz : ¬ ZeroB (E.get η).block) : EnumBlock (E.get η).block := by
  rcases h.kindBlock η hne with hT | hEn | hP
  · exact absurd hT.large hl
  · exact hEn
  · exact absurd hP.zero hz

/-- The blocks that are not `TBlock`s have no indices. -/
theorem noIdx_of_not (h : DEQT E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : ¬ LgB (E.get η).block) : ∀ s, ι.nindices s = 0 := by
  by_cases hz : ZeroB (E.get η).block
  · exact (h.pblock_of η hne hz).noIdx
  · exact (h.enumBlock_of η hne hl hz).noIdx

end DEQT

/-- **`DEQI` environments are `DEQT` environments.** -/
theorem DEQI.toT {ζ : Sigs} {E : Env ζ} (h : DEQI E) : DEQT E := by
  induction h with
  | nil => exact .nil
  | «def» _ ih => exact .def ih
  | eq _ ih => exact .eq ih
  | quot η _ ih => exact .quot η ih
  | enum hne hEn _ ih => exact .enum hne hEn ih
  | fblock hne hF _ _ ih => exact .tblock hne hF.toT ih
  | gblock hne hG _ _ ih => exact .tblock hne hG.toT ih
  | pblock hne hP _ ih => exact .pblock hne hP ih
  | iblock hne hI _ _ _ ih => exact .tblock hne hI.toT ih

variable {ζ : Sigs} {E : Env ζ}

theorem xofT_map {ζ₁ ζ₂ : Sigs} {ι : IndSig} (I : Inductive ζ₁ ι) (pre : ζ₁ ⟶ ζ₂)
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}} (hmap : AtomsMap pre ε₁ ε₂)
    (ls : Fin ι.nlevels → Level 0) (vps : Fin ι.nparams → ZFSet.{u}) :
    XofT E (I.map pre) ε₂ ls vps = XofT E I ε₁ ls vps := by
  have h : fdomK E (I.map pre) ε₂ ls = fdomK E I ε₁ ls := by
    funext s c f δ
    unfold fdomK
    show fst (zden (canZ E) ε₂ ![] δ ((((I.ctors s c).ordinary f).type).map pre){ls}) = _
    rw [← Expr.map_instL, zden_map _ hmap]
  rw [xofT_eq_xofD, xofT_eq_xofD, h]

theorem tsmall_map {ζ₁ ζ₂ : Sigs} {ι : IndSig} {I : Inductive ζ₁ ι} (pre : ζ₁ ⟶ ζ₂)
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}} (hmap : AtomsMap pre ε₁ ε₂)
    {ls : Fin ι.nlevels → Level 0} (h : TSmall E I ε₁ ls) : TSmall E (I.map pre) ε₂ ls := by
  intro k vps hk hPO s c vf f hpre
  rw [poof_map I pre hmap] at hPO
  rw [kofB_map I pre hmap] at hpre ⊢
  exact h k vps hk hPO s c vf f hpre

/-- **Field-code smallness from the soundness of the prefix**: under the rules of an environment
in which `I` is well formed, the field codes at typed parameters and field prefixes are codes of
the field's sort, whose level is at most the block's (`FieldWF.levelOK`). -/
theorem tsmall_of_rules {ζ₀ : Sigs} {E' : Env ζ₀} {ε' : Atom ζ₀ 0 → ZFSet.{u}} {ι : IndSig}
    {I : Inductive ζ₀ ι} (hrule : ZRules (canZ E) E' ε' ![]) (hE : EnvWF E') (hI : InductiveWF E' I)
    (ls : Fin ι.nlevels → Level 0) : TSmall E I ε' ls := by
  intro k vps hk hPO s c vf f hpre
  have hm := field_code_mem_sort hrule hE hI ls s c vps vf hPO f hpre
  rw [csort, fst_mkCodeC] at hm
  have hS := fst_mem_of_mem_VC E hm
  refine mem_type_of_mem_sort ?_ hS
  have FW := (hI.ctors s c).ordinary f
  have hle : ((I.ctors s c).ordinary f).level.eval (Level.eval ![] ∘ ls) ≤
      I.level.eval (Level.eval ![] ∘ ls) := by
    rcases FW.levelOK with h0 | hle
    · have : I.level{ls}.eval ![] ≠ 0 := by rw [hk]; exact Nat.succ_ne_zero k
      rw [Level.eval_inst, h0] at this
      exact absurd rfl this
    · exact hle _
  rw [Level.eval_inst]
  rw [Level.eval_inst] at hk
  exact hle.trans hk.le

open Classical in
/-- The fresh atoms of a block: the `TBlock` atoms if `b₀`, the `PBlockW` atoms if `b₃`, the
enumeration atoms otherwise. -/
noncomputable def freshTC {ζ₀ : Sigs} {ι : IndSig} (b₀ b₃ : Prop) (ε' : Atom ζ₀ 0 → ZFSet.{u})
    (I : Inductive ζ₀ ι) (P : ζ₀.snoc (.inductive ι) ⟶ ζ) :
    Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}
  | .ind .here s ls vps vis =>
    if b₀ then icode E (Head.here.map P) ls (KofB E I ε' ls vps) (TofB E I ε' ls vps)
      (RofB E I ε' ls vps) (XofT E I ε' ls vps) (POof E I ε' ls vps) s vis
    else freshLC (E := E) False False b₃ ε' I P (.ind .here s ls vps vis)
  | .ctor .here s c ls vps vfds vrec =>
    if b₀ then gnode c.val vfds vrec
    else freshLC (E := E) False False b₃ ε' I P (.ctor .here s c ls vps vfds vrec)
  | .recr .here s ls l vps vms vmins vis vmaj =>
    if b₀ then irecv (KofB E I ε' ls vps) (TofB E I ε' ls vps) (RofB E I ε' ls vps) vmins s vis vmaj
    else freshLC (E := E) False False b₃ ε' I P (.recr .here s ls l vps vms vmins vis vmaj)
  | a => freshLC (E := E) False False b₃ ε' I P a

theorem old_tAtomsC {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} {entry : Entry ζ₀ sig}
    {ε' : Atom ζ₀ 0 → ZFSet.{u}} {fresh : Atom (ζ₀.snoc sig) 0 → ZFSet.{u}} {ι : IndSig}
    {η : Head ζ₀ (.inductive ι)} {ηr : Head ζ (.inductive ι)} (A : CanTAtoms E E' ε' η ηr) :
    CanTAtoms E (E'.snoc entry) (atomBelow ε' fresh) (Head.there η) ηr where
  ind s ls vps vis := by
    rw [DEQL.blk_there, kofB_map _ _ (atomBelow.map ε' fresh), tofB_map _ _ (atomBelow.map ε' fresh),
      rofB_map _ _ (atomBelow.map ε' fresh), poof_map _ _ (atomBelow.map ε' fresh),
      xofT_map _ _ (atomBelow.map ε' fresh)]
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
def TAtomsAll {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) :
    Prop :=
  ∀ {ι : IndSig} (η : Head ζ₁ (.inductive ι)), ι ≠ Eq.sig →
    (LgB (E₁.get η).block → CanTAtoms E E₁ ε₁ η (η.map pre.sigs)) ∧
    (ZeroB (E₁.get η).block → CanPAtoms E E₁ ε₁ η (η.map pre.sigs)) ∧
    (¬ LgB (E₁.get η).block → ¬ ZeroB (E₁.get η).block → CanEnumAtoms E ε₁ η (η.map pre.sigs))

theorem old_tAll {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} {entry : Entry ζ₀ sig}
    {ε' : Atom ζ₀ 0 → ZFSet.{u}} {fresh : Atom (ζ₀.snoc sig) 0 → ZFSet.{u}} {ι : IndSig}
    {η : Head ζ₀ (.inductive ι)} {ηr : Head ζ (.inductive ι)}
    (h : (LgB (E'.get η).block → CanTAtoms E E' ε' η ηr) ∧
      (ZeroB (E'.get η).block → CanPAtoms E E' ε' η ηr) ∧
      (¬ LgB (E'.get η).block → ¬ ZeroB (E'.get η).block → CanEnumAtoms E ε' η ηr)) :
    (LgB ((E'.snoc entry).get (Head.there η)).block →
        CanTAtoms E (E'.snoc entry) (atomBelow ε' fresh) (Head.there η) ηr) ∧
      (ZeroB ((E'.snoc entry).get (Head.there η)).block →
        CanPAtoms E (E'.snoc entry) (atomBelow ε' fresh) (Head.there η) ηr) ∧
      (¬ LgB ((E'.snoc entry).get (Head.there η)).block →
        ¬ ZeroB ((E'.snoc entry).get (Head.there η)).block →
        CanEnumAtoms E (atomBelow ε' fresh) (η.map (stepS ζ₀ sig)) ηr) :=
  ⟨fun h' => old_tAtomsC (h.1 ((lgB_there entry η).mp h')),
    fun h' => old_pAtomsC (h.2.1 ((zeroB_there entry η).mp h')),
    fun h' h'' => old_enumAtomsC (h.2.2 (fun x => h' ((lgB_there entry η).mpr x))
      (fun x => h'' ((zeroB_there entry η).mpr x)))⟩

/-- **One inductive entry**: the atoms of `E'.snoc (.inductive I')` from those of `E'`. -/
theorem ceq_step_indT {ζ' : Sigs} {E' : Env ζ'} {ι' : IndSig} {I' : Inductive ζ' ι'}
    (hne' : ι' ≠ Eq.sig) (pre : (E'.snoc (.inductive I')).as ⟶ E.as) {ε' : Atom ζ' 0 → ZFSet.{u}}
    (hM' : CEQModel E (stepE E' (.inductive I') ≫ pre) ε')
    (hN' : TAtomsAll E (stepE E' (.inductive I') ≫ pre) ε') :
    ∃ ε₁ : Atom (ζ'.snoc (.inductive ι')) 0 → ZFSet.{u}, CEQModel E pre ε₁ ∧ TAtomsAll E pre ε₁ := by
  let ε : Atom (ζ'.snoc (.inductive ι')) 0 → ZFSet.{u} :=
    atomBelow ε' (freshTC (E := E) (LgB I') (ZeroB I') ε' I' pre.sigs)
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
      have := old_eqAtomsC (fresh := freshTC (E := E) (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.eqAtoms η)
      rwa [head_map_comp] at this
  · cases η with
    | there η =>
      have := old_quotAtomsC (fresh := freshTC (E := E) (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.quotAtoms η)
      rw [head_map_comp, ← eqHead_map] at this
      exact this
  · cases η with
    | here =>
      have hblk : ((E'.snoc (.inductive I')).get Head.here).block = I'.map (stepS _ _) := by
        show ((Entry.inductive _).map _).block = _
        rw [Entry.block_map]
        rfl
      have hL : LgB ((E'.snoc (.inductive I')).get Head.here).block ↔ LgB I' := lgB_here I'
      have hZ : ZeroB ((E'.snoc (.inductive I')).get Head.here).block ↔ ZeroB I' := zeroB_here I'
      have nf : ¬ False := id
      refine ⟨fun h => ?_, fun h => ?_, fun h h2' => ?_⟩
      · have h0 : LgB I' := hL.mp h
        refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => ite_eq_left h0,
          fun s ls l vps vms vmins vis vmaj => ?_⟩
        · rw [hblk, kofB_map _ _ hmap, tofB_map _ _ hmap, rofB_map _ _ hmap, poof_map _ _ hmap,
            xofT_map _ _ hmap]
          exact ite_eq_left h0
        · rw [hblk, kofB_map _ _ hmap, tofB_map _ _ hmap, rofB_map _ _ hmap]
          exact ite_eq_left h0
      · have h3 : ZeroB I' := hZ.mp h
        have h0 : ¬ LgB I' := lg_not_of_zero h3
        refine ⟨fun s ls vps vis => ?_,
          fun _ _ _ _ _ _ => (ite_eq_right h0).trans ((ite_eq_right nf).trans ((ite_eq_right nf).trans (ite_eq_left h3))),
          fun s ls l vps vms vmins vis vmaj => ?_⟩
        · rw [hblk, kofB_map _ _ hmap]
          exact (ite_eq_right h0).trans ((ite_eq_right nf).trans ((ite_eq_right nf).trans (ite_eq_left h3)))
        · rw [hblk, kofB_map _ _ hmap]
          exact (ite_eq_right h0).trans ((ite_eq_right nf).trans ((ite_eq_right nf).trans (ite_eq_left h3)))
      · have h0 : ¬ LgB I' := fun x => h (hL.mpr x)
        have h3 : ¬ ZeroB I' := fun x => h2' (hZ.mpr x)
        exact ⟨fun _ _ _ _ => (ite_eq_right h0).trans ((ite_eq_right nf).trans ((ite_eq_right nf).trans (ite_eq_right h3))),
          fun _ _ _ _ _ _ => (ite_eq_right h0).trans ((ite_eq_right nf).trans ((ite_eq_right nf).trans (ite_eq_right h3))),
          fun _ _ _ _ _ _ _ _ => (ite_eq_right h0).trans ((ite_eq_right nf).trans ((ite_eq_right nf).trans (ite_eq_right h3)))⟩
    | there η =>
      have := old_tAll (entry := (.inductive I')) (fresh := freshTC (E := E) (LgB I') (ZeroB I') ε' I' pre.sigs) (hN' η hne)
      rwa [head_map_comp] at this

/-- **The atoms of every prefix exist.** -/
theorem ceq_modelT {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQT E₁) :
    ∀ pre : E₁.as ⟶ E.as, ∃ ε₁ : Atom ζ₁ 0 → ZFSet.{u}, CEQModel E pre ε₁ ∧ TAtomsAll E pre ε₁ := by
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
        have := old_tAll (entry := (.def t e)) (fresh := freshDef F) (hN' η hne)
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
        have := old_tAll (entry := (.inductive Eq.block)) (fresh := freshEqC (E := E) pre.sigs) (hN' η hne)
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
        have := old_tAll (entry := (.quot η₀)) (fresh := freshQuotC (E := E) pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this
  | @enum ζ' E' ι' I' hne' _ _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    exact ceq_step_indT hne' pre hM' hN'
  | @pblock ζ' E' ι' I' hne' _ _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    exact ceq_step_indT hne' pre hM' hN'
  | @tblock ζ' E' ι' I' hne' _ _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    exact ceq_step_indT hne' pre hM' hN'

theorem TAtomsAll.restrict {ε : Atom ζ 0 → ZFSet.{u}} (hN : TAtomsAll E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) :
    TAtomsAll E pre (ε ∘ Atom.map pre.sigs) := fun η hne => by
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
      rw [block_map_get pre η, kofB_map _ _ hmap, tofB_map _ _ hmap, rofB_map _ _ hmap,
        poof_map _ _ hmap, xofT_map _ _ hmap] at this
      exact this
    · have := A.recr s ls l vps vms vmins vis vmaj
      rw [block_map_get pre η, kofB_map _ _ hmap, tofB_map _ _ hmap, rofB_map _ _ hmap] at this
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

variable (E) in
/-- `TSmall` for every non-`Eq` block of `E₁`. -/
def TFacts {ζ₁ : Sigs} (E₁ : Env ζ₁) (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) : Prop :=
  ∀ {ι : IndSig} (η : Head ζ₁ (.inductive ι)), ι ≠ Eq.sig →
    ∀ ls : Fin ι.nlevels → Level 0, TSmall E (E₁.get η).block ε₁ ls

theorem tfacts_there {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} {entry : Entry ζ₀ sig}
    {ε' : Atom ζ₀ 0 → ZFSet.{u}} {ε₂ : Atom (ζ₀.snoc sig) 0 → ZFSet.{u}}
    (hmap : AtomsMap (stepS ζ₀ sig) ε' ε₂) (h : TFacts E E' ε') {ι : IndSig}
    (η : Head ζ₀ (.inductive ι)) (hne : ι ≠ Eq.sig) (ls : Fin ι.nlevels → Level 0) :
    TSmall E ((E'.snoc entry).get (Head.there η)).block ε₂ ls := by
  rw [DEQL.blk_there]
  exact tsmall_map _ hmap (h η hne ls)

/-- The environment's rules for a prefix, from the memberships of its constants and the facts. -/
theorem ceq_zrulesT {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hD : DEQT E₁) (hM : CEQModel E pre ε₁) (hN : TAtomsAll E pre ε₁)
    (G : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ₁ (.const kind nl)) (ls : Fin nl → Level 0),
      ε₁ (.const η ls) ∈ fst (zden (canZ E) ε₁ ![] ![] (E₁.get η).constType{ls}))
    (hPF : PFacts E E₁ ε₁) (hTF : TFacts E E₁ ε₁) :
    ZRules (canZ E) E₁ ε₁ ![] where
  decls η ls := G η ls
  inductiveRules _ := fun {ι} η ls => by
    by_cases hι : ι = Eq.sig
    · subst hι
      rw [hD.toG.eqBlock η]
      exact zindRules_eqC (hM.eqAtoms η) ls
    · by_cases hn : LgB (E₁.get η).block
      · exact zindRules_T ((hN η hι).1 hn) (hD.tblock_of η hι hn) ls (hTF η hι ls)
      · by_cases hz : ZeroB (E₁.get η).block
        · exact zindRules_PW ((hN η hι).2.1 hz) (hD.pblock_of η hι hz) ls (hPF η hι hz ls)
        · exact zindRules_enum ((hN η hι).2.2 hn hz) (hD.enumBlock_of η hι hn hz) ls
  quotientRules _ := fun η => zquotRules_can (hM.quotAtoms η)
  delta := fun {n γ nl η ls} _ => by
    refine ⟨?_, ?_⟩
    · show ε₁ (.const η ls) = _
      rw [hM.unfolds, zden_wkClosed]
    · show ε₁ (.const η ls) ∈ fst (zden (canZ E) ε₁ ![] γ (E₁.get η).constType{ls}.wkClosed)
      rw [zden_wkClosed]
      exact G η ls

/-- **One inductive entry of the recursion of `ceq_declsT`.** -/
theorem ceq_decls_indT {ε : Atom ζ 0 → ZFSet.{u}} (hM : CEQModel E (𝟙 E.as) ε)
    (hN : TAtomsAll E (𝟙 E.as) ε) {ζ' : Sigs} {E' : Env ζ'} {ι' : IndSig} {I' : Inductive ζ' ι'}
    (hD' : DEQT E') (hE' : EnvWF E') (hI' : InductiveWF E' I') (hP' : ZeroB I' → PBlockW I')
    (pre : (E'.snoc (.inductive I')).as ⟶ E.as)
    (G' : ∀ (kind : ConstKind) (nl : Nat) (η : Head ζ' (.const kind nl)) (ls : Fin nl → Level 0),
      (ε ∘ Atom.map (stepE E' (.inductive I') ≫ pre).sigs) (.const η ls) ∈
        fst (zden (canZ E) (ε ∘ Atom.map (stepE E' (.inductive I') ≫ pre).sigs) ![] ![]
          (E'.get η).constType{ls}))
    (P' : PFacts E E' (ε ∘ Atom.map (stepE E' (.inductive I') ≫ pre).sigs))
    (T' : TFacts E E' (ε ∘ Atom.map (stepE E' (.inductive I') ≫ pre).sigs)) :
    (∀ (kind : ConstKind) (nl : Nat) (η : Head (ζ'.snoc (.inductive ι')) (.const kind nl))
        (ls : Fin nl → Level 0),
        (ε ∘ Atom.map pre.sigs) (.const η ls) ∈
          fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![]
            ((E'.snoc (.inductive I')).get η).constType{ls})) ∧
      PFacts E (E'.snoc (.inductive I')) (ε ∘ Atom.map pre.sigs) ∧
      TFacts E (E'.snoc (.inductive I')) (ε ∘ Atom.map pre.sigs) := by
  have hmap := atomsMap_step (ε := ε) (entry := (.inductive I')) pre
  have hrule' := ceq_zrulesT hD' (hM.restrict _) (hN.restrict _) (fun η ls => G' _ _ η ls) P' T'
  refine ⟨fun kind nl η ls => ?_, fun η hne hz ls => ?_, fun η hne ls => ?_⟩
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
      have hz' : ZeroB I' := (zeroB_here I').mp hz
      rw [DEQL.blk_here]
      exact hsub_map _ hmap (hsub_of_rules hrule' hE' hI' (hP' hz') ls)
    | there η => exact pfacts_there hmap P' η hne hz ls
  · cases η with
    | here =>
      rw [DEQL.blk_here]
      exact tsmall_map _ hmap (tsmall_of_rules hrule' hE' hI' ls)
    | there η => exact tfacts_there hmap T' η hne ls

/-- **The constants of every prefix denote elements of their types, and the propositional blocks
of every prefix have subsingleton field carriers at large elimination.** -/
theorem ceq_declsT {ε : Atom ζ 0 → ZFSet.{u}} (hM : CEQModel E (𝟙 E.as) ε) (hN : TAtomsAll E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQT E₁) (hE : EnvWF E₁) :
    ∀ (pre : E₁.as ⟶ E.as),
      (∀ (kind : ConstKind) (nl : Nat) (η : Head ζ₁ (.const kind nl)) (ls : Fin nl → Level 0),
        (ε ∘ Atom.map pre.sigs) (.const η ls) ∈
          fst (zden (canZ E) (ε ∘ Atom.map pre.sigs) ![] ![] (E₁.get η).constType{ls})) ∧
      PFacts E E₁ (ε ∘ Atom.map pre.sigs) ∧ TFacts E E₁ (ε ∘ Atom.map pre.sigs) := by
  induction hD with
  | nil => exact fun _ => ⟨fun _ _ η => (nomatch η), fun η => (nomatch η), fun η => (nomatch η)⟩
  | @«def» ζ' E' ℓ t e hD' ih =>
    intro pre
    obtain _ | ⟨hE', hentry⟩ := hE
    have he : E'[.nil] ⊢ e : t := by cases hentry with | «def» _ h => exact h
    obtain ⟨G', P', T'⟩ := ih hE' (stepE E' (.def t e) ≫ pre)
    have hrule' := ceq_zrulesT hD' (hM.restrict _) (hN.restrict _) (fun η ls => G' _ _ η ls) P' T'
    have hmap := atomsMap_step (ε := ε) (entry := .def t e) pre
    refine ⟨fun kind nl η ls => ?_, fun η hne hz ls => ?_, fun η hne ls => ?_⟩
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
    · cases η with
      | there η => exact tfacts_there hmap T' η hne ls
  | @eq ζ' E' hD' ih =>
    intro pre
    obtain _ | ⟨hE', hentry⟩ := hE
    obtain ⟨G', P', T'⟩ := ih hE' (stepE E' (.inductive Eq.block) ≫ pre)
    have hmap := atomsMap_step (ε := ε) (entry := (.inductive Eq.block)) pre
    refine ⟨fun kind nl η ls => ?_, fun η hne hz ls => ?_, fun η hne ls => ?_⟩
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
    · cases η with
      | here => exact absurd rfl hne
      | there η => exact tfacts_there hmap T' η hne ls
  | @quot ζ' E' η₀ hD' ih =>
    intro pre
    obtain _ | ⟨hE', hentry⟩ := hE
    obtain ⟨G', P', T'⟩ := ih hE' (stepE E' (.quot η₀) ≫ pre)
    have hmap := atomsMap_step (ε := ε) (entry := (.quot η₀)) pre
    refine ⟨fun kind nl η ls => ?_, fun η hne hz ls => ?_, fun η hne ls => ?_⟩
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
    · cases η with
      | there η => exact tfacts_there hmap T' η hne ls
  | @enum ζ' E' ι' I' _ hEn' hD' ih =>
    intro pre
    obtain _ | ⟨hE', hentry⟩ := hE
    have hI' : InductiveWF E' I' := by cases hentry with | «inductive» h => exact h
    obtain ⟨G', P', T'⟩ := ih hE' (stepE E' (.inductive I') ≫ pre)
    exact ceq_decls_indT hM hN hD' hE' hI' (fun hz => hEn'.toPW hz) pre G' P' T'
  | @pblock ζ' E' ι' I' _ hP' hD' ih =>
    intro pre
    obtain _ | ⟨hE', hentry⟩ := hE
    have hI' : InductiveWF E' I' := by cases hentry with | «inductive» h => exact h
    obtain ⟨G', P', T'⟩ := ih hE' (stepE E' (.inductive I') ≫ pre)
    exact ceq_decls_indT hM hN hD' hE' hI' (fun _ => hP') pre G' P' T'
  | @tblock ζ' E' ι' I' _ hT' hD' ih =>
    intro pre
    obtain _ | ⟨hE', hentry⟩ := hE
    have hI' : InductiveWF E' I' := by cases hentry with | «inductive» h => exact h
    obtain ⟨G', P', T'⟩ := ih hE' (stepE E' (.inductive I') ≫ pre)
    exact ceq_decls_indT hM hN hD' hE' hI' (fun hz => absurd hT'.large (lg_not_of_zero hz)) pre G' P' T'

/-- **The glued model of a `DEQT` environment**: the atoms exist, the rules hold, the blocks
denote glued codes (with fibre separation and the motive law), and every closed term `t : A`
gives the realizer `(A, t)` of `⟦t⟧` at `⟦A⟧`. No hypothesis beyond `DEQT E` and `EnvWF E`. -/
theorem can_model_deqt (hD : DEQT E) (hE : EnvWF E) :
    ∃ ε : Atom ζ 0 → ZFSet.{u}, ZRules (canZ E) E ε ![] ∧ CEQModel E (𝟙 E.as) ε ∧
      GlueBlocksNE E ε ∧ TAtomsAll E (𝟙 E.as) ε ∧
      ∀ {t A : Expr ζ 0 0}, E[.nil] ⊢ t : A → RelC (cden E ε ![] A) (cden E ε ![] t) (A, t) := by
  obtain ⟨ε, hM, hN⟩ := ceq_modelT (E := E) hD (𝟙 E.as)
  obtain ⟨decls, hPF, hTF⟩ := ceq_declsT hM hN hD hE (𝟙 E.as)
  rw [atoms_map_id] at decls hPF hTF
  have hrule : ZRules (canZ E) E ε ![] :=
    ceq_zrulesT hD hM hN (fun η ls => decls _ _ η ls) hPF hTF
  have hA : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), ι ≠ Eq.sig →
      (LgB (E.get η).block → CanTAtoms E E ε η η) ∧
      (ZeroB (E.get η).block → CanPAtoms E E ε η η) ∧
      (¬ LgB (E.get η).block → ¬ ZeroB (E.get η).block → CanEnumAtoms E ε η η) :=
    fun η hne => by
      have := hN η hne
      rwa [head_map_id' (E := E)] at this
  have hG : GlueBlocksNE E ε :=
    ⟨fun {ι} η hne => by
        by_cases hn : LgB (E.get η).block
        · exact glueAtoms_T E ((hA η hne).1 hn) (hD.tblock_of η hne hn)
        · by_cases hz : ZeroB (E.get η).block
          · exact glueAtoms_PW ((hA η hne).2.1 hz) (hD.pblock_of η hne hz)
          · exact glueAtoms_enum ((hA η hne).2.2 hn hz) (hD.enumBlock_of η hne hn hz),
      fun {ι} η hne ls => by
        by_cases hn : LgB (E.get η).block
        · exact glueFib_T ((hA η hne).1 hn) ls
        · exact glueFib_noIdx E ε η ls (hD.noIdx_of_not η hne hn),
      fun {ι} η hne ls => by
        by_cases hn : LgB (E.get η).block
        · exact motiveLaw_T ((hA η hne).1 hn) ls
            (fun vps s c vf hPO hk => ioof_of_wf E hrule hE (hE.entryWF η).block ls vps s c vf hPO hk)
        · exact motiveLaw_noIdx E ε η ls (hD.noIdx_of_not η hne hn)⟩
  exact ⟨ε, hrule, hM, hG, hN, fun ht => can_closed_deqg hrule hE hM hD.toG hG ht⟩

/-- `can_model_deqt` without the atoms. -/
theorem can_closed_deqt (hD : DEQT E) (hE : EnvWF E) :
    ∃ ε : Atom ζ 0 → ZFSet.{u}, ZRules (canZ E) E ε ![] ∧ CEQModel E (𝟙 E.as) ε ∧
      GlueBlocksNE E ε ∧
      ∀ {t A : Expr ζ 0 0}, E[.nil] ⊢ t : A → RelC (cden E ε ![] A) (cden E ε ![] t) (A, t) := by
  obtain ⟨ε, hrule, hM, hG, -, hcl⟩ := can_model_deqt hD hE
  exact ⟨ε, hrule, hM, hG, hcl⟩

/-- **Head canonicity for `DEQT` environments** (no hypothesis): a closed term of a sort of a
non-`Eq` block (a record with `List Nat` or `Option α` fields, `Vector α n`, `List α`, … at
closed parameters and indices) is `≡` to a constructor. -/
theorem can_head_deqt (hD : DEQT E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) :
    ∃ (c : Fin (ι.nctors s)) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0),
      E[.nil] ⊢ t ≡ .ctor η s c ls ps₀ fds₀ rfds₀ : .ind η s ls ps is := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deqt.{0} hD hE
  exact can_head_deqg hrule hE hM hD.toG hG hne ht

/-- **Consistency for `DEQT` environments** (no hypothesis). -/
theorem can_empty_deqt (hD : DEQT E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} (hs : ι.nctors s = 0) {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) : False := by
  obtain ⟨c, -⟩ := can_head_deqt hD hE hne ht
  exact absurd (c.isLt.trans_eq hs) (Nat.not_lt_zero _)

end NaturalModel.Can
