import NaturalModel.CanEnvL
import NaturalModel.CanZCtx

open Metalean.OldSet

/-!
# Propositional structures with arbitrary fields, by soundness of the prefix

`DEQW`: as `DEQL`, but a propositional block only needs `PBlockW` (no condition on its fields).
For large elimination the field carriers must be subsingletons; this is now derived from the
typing of the field types (`FieldWF`, `Eligible`: the field level is `0`) by soundness of the
prefix during the construction (`hsub_of_rules`, from `field_code_mem_sort`). The recursion over
the environment proves the memberships of the constants and these facts (`PFacts`) together
(`ceq_declsW`), and the rules of every prefix use them (`ceq_zrulesW`). Canonicity holds without
hypotheses (`can_closed_deqw`, `can_head_deqw`, `can_empty_deqw`).
-/

namespace NaturalModel.Can

open CategoryTheory Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

theorem PBlockW.map {ζ₁ ζ₂ : Sigs} {ι : IndSig} {I : Inductive ζ₁ ι} (h : PBlockW I) (pre : ζ₁ ⟶ ζ₂) :
    PBlockW (I.map pre) :=
  ⟨h.noIdx, h.noRec, fun ls => h.zero ls⟩

theorem EnumBlock.toPW {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι} (h : EnumBlock I) (hz : ZeroB I) :
    PBlockW I :=
  ⟨h.noIdx, h.noRec, hz⟩

/-- Definitions, `Eq` blocks, quotients, enumeration blocks, `FBlock`s, `GBlock`s, `PBlockW`s. -/
inductive DEQW : {ζ : Sigs} → Env ζ → Prop
  | nil : DEQW .nil
  | def {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t e : Expr ζ ℓ 0} : DEQW E → DEQW (E.snoc (.def t e))
  | eq {ζ : Sigs} {E : Env ζ} : DEQW E → DEQW (E.snoc (.inductive Eq.block))
  | quot {ζ : Sigs} {E : Env ζ} (η : Head ζ (.inductive Eq.sig)) : DEQW E → DEQW (E.snoc (.quot η))
  | enum {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hEn : EnumBlock I) : DEQW E → DEQW (E.snoc (.inductive I))
  | fblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hF : FBlock I) (hside : SideOK E I) : DEQW E → DEQW (E.snoc (.inductive I))
  | gblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hG : GBlock I) (hside : SideOK E I) : DEQW E → DEQW (E.snoc (.inductive I))
  | pblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hP : PBlockW I) : DEQW E → DEQW (E.snoc (.inductive I))

namespace DEQW

variable {ζ : Sigs} {E : Env ζ}

theorem toG (h : DEQW E) : DEQG E := by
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

theorem blk_there {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} (entry : Entry ζ₀ sig) {ι : IndSig}
    (η : Head ζ₀ (.inductive ι)) :
    ((E'.snoc entry).get (Head.there η)).block = (E'.get η).block.map (stepS ζ₀ sig) := by
  show ((_ : Entry _ _).map _).block = _
  rw [Entry.block_map]

theorem blk_here {ζ₀ : Sigs} {E' : Env ζ₀} {ι : IndSig} (I : Inductive ζ₀ ι) :
    ((E'.snoc (.inductive I)).get Head.here).block = I.map (stepS ζ₀ (.inductive ι)) := by
  show ((Entry.inductive _).map _).block = _
  rw [Entry.block_map]
  rfl

/-- Every non-`Eq` block is an `FBlock`, a `GBlock`, an enumeration block or a `PBlock`. -/
theorem kindBlock (h : DEQW E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) :
    FBlock (E.get η).block ∨ GBlock (E.get η).block ∨ EnumBlock (E.get η).block ∨
      PBlockW (E.get η).block := by
  induction h with
  | nil => nomatch η
  | @«def» ζ' E' ℓ t e _ ih => cases η with
    | there η =>
      rw [blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _) (fun h => h.map _)))
  | @eq ζ' E' _ ih => cases η with
    | here => exact absurd rfl hne
    | there η =>
      rw [blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _) (fun h => h.map _)))
  | @quot ζ' E' η₀ _ ih => cases η with
    | there η =>
      rw [blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _) (fun h => h.map _)))
  | @enum ζ' E' ι' I' _ hEn _ ih => cases η with
    | here => rw [blk_here]; exact .inr (.inr (.inl (hEn.map _)))
    | there η =>
      rw [blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _) (fun h => h.map _)))
  | @fblock ζ' E' ι' I' _ hF _ _ ih => cases η with
    | here => rw [blk_here]; exact .inl (hF.map _)
    | there η =>
      rw [blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _) (fun h => h.map _)))
  | @gblock ζ' E' ι' I' _ hG _ _ ih => cases η with
    | here => rw [blk_here]; exact .inr (.inl (hG.map _))
    | there η =>
      rw [blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _) (fun h => h.map _)))
  | @pblock ζ' E' ι' I' _ hP _ ih => cases η with
    | here => rw [blk_here]; exact .inr (.inr (.inr (hP.map _)))
    | there η =>
      rw [blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _) (fun h => h.map _)))

/-- The side condition of the blocks with numeral or tuple carriers. -/
theorem sideOK (h : DEQW E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : LgB (E.get η).block) : SideOK E (E.get η).block := by
  induction h with
  | nil => nomatch η
  | @«def» ζ' E' ℓ t e _ ih => cases η with
    | there η =>
      rw [blk_there] at hl ⊢
      exact sideOK_step _ (ih η hl)
  | @eq ζ' E' _ ih => cases η with
    | here => exact absurd rfl hne
    | there η =>
      rw [blk_there] at hl ⊢
      exact sideOK_step _ (ih η hl)
  | @quot ζ' E' η₀ _ ih => cases η with
    | there η =>
      rw [blk_there] at hl ⊢
      exact sideOK_step _ (ih η hl)
  | @enum ζ' E' ι' I' _ hEn _ ih => cases η with
    | here =>
      intro s c f
      exact absurd (f.isLt.trans_eq (hEn.noFields s c)) (Nat.not_lt_zero _)
    | there η =>
      rw [blk_there] at hl ⊢
      exact sideOK_step _ (ih η hl)
  | @fblock ζ' E' ι' I' _ _ hs _ ih => cases η with
    | here => rw [blk_here]; exact sideOK_step _ hs
    | there η =>
      rw [blk_there] at hl ⊢
      exact sideOK_step _ (ih η hl)
  | @gblock ζ' E' ι' I' _ _ hs _ ih => cases η with
    | here => rw [blk_here]; exact sideOK_step _ hs
    | there η =>
      rw [blk_there] at hl ⊢
      exact sideOK_step _ (ih η hl)
  | @pblock ζ' E' ι' I' _ hP _ ih => cases η with
    | here =>
      rw [blk_here] at hl
      exact absurd hl (lg_not_of_zero hP.zero)
    | there η =>
      rw [blk_there] at hl ⊢
      exact sideOK_step _ (ih η hl)

theorem fblock_of (h : DEQW E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : LgB (E.get η).block) (hv : ¬ VarF (E.get η).block) : FBlock (E.get η).block := by
  rcases h.kindBlock η hne with hF | hG | hEn | hP
  · exact hF
  · exact hG.toF hv
  · exact hEn.toF hl
  · exact absurd hl (lg_not_of_zero hP.zero)

theorem gblock_of (h : DEQW E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : LgB (E.get η).block) (hv : VarF (E.get η).block) : GBlock (E.get η).block := by
  rcases h.kindBlock η hne with hF | hG | hEn | hP
  · exact absurd hv hF.not_varF
  · exact hG
  · exact absurd hv hEn.not_varF
  · exact absurd hl (lg_not_of_zero hP.zero)

theorem pblock_of (h : DEQW E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hz : ZeroB (E.get η).block) : PBlockW (E.get η).block := by
  rcases h.kindBlock η hne with hF | hG | hEn | hP
  · exact absurd hF.large (lg_not_of_zero hz)
  · exact absurd hG.large (lg_not_of_zero hz)
  · exact hEn.toPW hz
  · exact hP

theorem enumBlock_of (h : DEQW E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : ¬ LgB (E.get η).block) (hz : ¬ ZeroB (E.get η).block) : EnumBlock (E.get η).block := by
  rcases h.kindBlock η hne with hF | hG | hEn | hP
  · exact absurd hF.large hl
  · exact absurd hG.large hl
  · exact hEn
  · exact absurd hP.zero hz

theorem noIdx (h : DEQW E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) :
    ∀ s, ι.nindices s = 0 := by
  rcases h.kindBlock η hne with hF | hG | hEn | hP
  · exact hF.noIdx
  · exact hG.noIdx
  · exact hEn.noIdx
  · exact hP.noIdx

end DEQW

variable {ζ : Sigs} {E : Env ζ}

variable (E) in
/-- Large elimination of `I` at `ls` has subsingleton field carriers, at the atoms `ε₁`. -/
def HSub {ζ₁ : Sigs} {ι : IndSig} (I : Inductive ζ₁ ι) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (ls : Fin ι.nlevels → Level 0) : Prop :=
  I.Subsingleton → ∀ (vps : Fin ι.nparams → ZFSet.{u}),
    (∀ p : Fin ι.nparams, vps p ∈ fst (zden (canZ E) ε₁ ![]
      (fun j : Fin p.val => vps (j.castLE (by omega))) ((I.params.entry (Nat.zero_le p.val) p.isLt){ls}))) →
    ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u})
      (f : Fin (ι.ctors s c).nfields),
      (∀ g : Fin (ι.ctors s c).nfields, g.val < f.val → vfds g ∈ fst (KofB E I ε₁ ls vps s c vfds g)) →
      ∀ x ∈ fst (KofB E I ε₁ ls vps s c vfds f), ∀ y ∈ fst (KofB E I ε₁ ls vps s c vfds f), x = y

variable (E) in
/-- `HSub` for every propositional block of `E₁`. -/
def PFacts {ζ₁ : Sigs} (E₁ : Env ζ₁) (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) : Prop :=
  ∀ {ι : IndSig} (η : Head ζ₁ (.inductive ι)), ι ≠ Eq.sig → ZeroB (E₁.get η).block →
    ∀ ls : Fin ι.nlevels → Level 0, HSub E (E₁.get η).block ε₁ ls

theorem hsub_map {ζ₁ ζ₂ : Sigs} {ι : IndSig} {I : Inductive ζ₁ ι} (pre : ζ₁ ⟶ ζ₂)
    {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}} (hmap : AtomsMap pre ε₁ ε₂)
    {ls : Fin ι.nlevels → Level 0} (h : HSub E I ε₁ ls) : HSub E (I.map pre) ε₂ ls := by
  intro hs vps hps s c vfds f hpr x hx y hy
  have hs' := (Inductive.subsingleton_map I pre).mp hs
  have hps' : ∀ p : Fin ι.nparams, vps p ∈ fst (zden (canZ E) ε₁ ![]
      (fun j : Fin p.val => vps (j.castLE (by omega))) ((I.params.entry (Nat.zero_le p.val) p.isLt){ls})) :=
    fun p => by
      have h1 := hps p
      change vps p ∈ fst (zden (canZ E) ε₂ ![] _ (((I.params.map pre).entry _ _){ls})) at h1
      rw [← Ctx.entry_map, ← Expr.map_instL, zden_map _ hmap] at h1
      exact h1
  rw [kofB_map I pre hmap] at hx hy
  refine h hs' vps hps' s c vfds f (fun g hg => ?_) x hx y hy
  have h2 := hpr g hg
  rwa [kofB_map I pre hmap] at h2

/-- **Subsingleton field carriers from the soundness of the prefix.** -/
theorem hsub_of_rules {ζ₀ : Sigs} {E' : Env ζ₀} {ε' : Atom ζ₀ 0 → ZFSet.{u}} {ι : IndSig}
    {I : Inductive ζ₀ ι} (hrule : ZRules (canZ E) E' ε' ![]) (hE : EnvWF E') (hI : InductiveWF E' I)
    (hW : PBlockW I) (ls : Fin ι.nlevels → Level 0) : HSub E I ε' ls := by
  intro hs vps hps s c vfds f hpr x hx y hy
  have hm := field_code_mem_sort hrule hE hI ls s c vps vfds hps f hpr
  have hlev : ((I.ctors s c).ordinary f).level{ls}.eval ![] = 0 :=
    hs.field_eval_zero (hW.zero ls) f
  rw [hlev] at hm
  change KofB E I ε' ls vps s c vfds f ∈ fst (csort E 0) at hm
  rw [csort, fst_mkCodeC] at hm
  exact eq_of_mem_truth (fst_mem_of_mem_VC E hm) hx hy

theorem pfacts_there {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} {entry : Entry ζ₀ sig}
    {ε' : Atom ζ₀ 0 → ZFSet.{u}} {ε₂ : Atom (ζ₀.snoc sig) 0 → ZFSet.{u}}
    (hmap : AtomsMap (stepS ζ₀ sig) ε' ε₂) (h : PFacts E E' ε') {ι : IndSig}
    (η : Head ζ₀ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hz : ZeroB ((E'.snoc entry).get (Head.there η)).block) (ls : Fin ι.nlevels → Level 0) :
    HSub E ((E'.snoc entry).get (Head.there η)).block ε₂ ls := by
  rw [DEQL.blk_there] at hz ⊢
  exact hsub_map _ hmap (h η hne hz ls)

/-- **The atoms of every prefix exist.** -/
theorem ceq_modelW {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQW E₁) :
    ∀ pre : E₁.as ⟶ E.as, ∃ ε₁ : Atom ζ₁ 0 → ZFSet.{u}, CEQModel E pre ε₁ ∧ LAtomsAll E pre ε₁ := by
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
        have := old_lAll (entry := (.def t e)) (fresh := freshDef F) (hN' η hne)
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
        have := old_lAll (entry := (.inductive Eq.block)) (fresh := freshEqC (E := E) pre.sigs) (hN' η hne)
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
        have := old_lAll (entry := (.quot η₀)) (fresh := freshQuotC (E := E) pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this
  | @enum ζ' E' ι' I' hne' hEn' _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    let ε : Atom (ζ'.snoc (.inductive ι')) 0 → ZFSet.{u} :=
      atomBelow ε' (freshLC (E := E) (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs)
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
        have := old_eqAtomsC (fresh := freshLC (E := E) (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.eqAtoms η)
        rwa [head_map_comp] at this
    · cases η with
      | there η =>
        have := old_quotAtomsC (fresh := freshLC (E := E) (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.quotAtoms η)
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
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h h2' => ?_⟩
        · have h' : LgB I' ∧ VarF I' := ⟨hL.mp h.1, hV.mp h.2⟩
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => if_pos h', fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap, xofB_map]
            exact if_pos h'
          · rw [hblk, kofB_map _ _ hmap]
            exact if_pos h'
        · have h1 : ¬ (LgB I' ∧ VarF I') := fun x => h.2 (hV.mpr x.2)
          have h2 : LgB I' := hL.mp h.1
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => (if_neg h1).trans (if_pos h2),
            fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg h1).trans (if_pos h2)
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg h1).trans (if_pos h2)
        · have h3 : ZeroB I' := hZ.mp h
          have h2 : ¬ LgB I' := lg_not_of_zero h3
          have h1 : ¬ (LgB I' ∧ VarF I') := fun x => h2 x.1
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => (if_neg h1).trans ((if_neg h2).trans (if_pos h3)),
            fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg h1).trans ((if_neg h2).trans (if_pos h3))
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg h1).trans ((if_neg h2).trans (if_pos h3))
        · have h2 : ¬ LgB I' := fun x => h (hL.mpr x)
          have h3 : ¬ ZeroB I' := fun x => h2' (hZ.mpr x)
          have h1 : ¬ (LgB I' ∧ VarF I') := fun x => h2 x.1
          exact ⟨fun _ _ _ _ => (if_neg h1).trans ((if_neg h2).trans (if_neg h3)),
            fun _ _ _ _ _ _ => (if_neg h1).trans ((if_neg h2).trans (if_neg h3)),
            fun _ _ _ _ _ _ _ _ => (if_neg h1).trans ((if_neg h2).trans (if_neg h3))⟩
      | there η =>
        have := old_lAll (entry := (.inductive I')) (fresh := freshLC (E := E) (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this
  | @fblock ζ' E' ι' I' hne' hF' _ _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    let ε : Atom (ζ'.snoc (.inductive ι')) 0 → ZFSet.{u} :=
      atomBelow ε' (freshLC (E := E) (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs)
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
        have := old_eqAtomsC (fresh := freshLC (E := E) (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.eqAtoms η)
        rwa [head_map_comp] at this
    · cases η with
      | there η =>
        have := old_quotAtomsC (fresh := freshLC (E := E) (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.quotAtoms η)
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
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h h2' => ?_⟩
        · have h' : LgB I' ∧ VarF I' := ⟨hL.mp h.1, hV.mp h.2⟩
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => if_pos h', fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap, xofB_map]
            exact if_pos h'
          · rw [hblk, kofB_map _ _ hmap]
            exact if_pos h'
        · have h1 : ¬ (LgB I' ∧ VarF I') := fun x => h.2 (hV.mpr x.2)
          have h2 : LgB I' := hL.mp h.1
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => (if_neg h1).trans (if_pos h2),
            fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg h1).trans (if_pos h2)
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg h1).trans (if_pos h2)
        · have h3 : ZeroB I' := hZ.mp h
          have h2 : ¬ LgB I' := lg_not_of_zero h3
          have h1 : ¬ (LgB I' ∧ VarF I') := fun x => h2 x.1
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => (if_neg h1).trans ((if_neg h2).trans (if_pos h3)),
            fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg h1).trans ((if_neg h2).trans (if_pos h3))
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg h1).trans ((if_neg h2).trans (if_pos h3))
        · have h2 : ¬ LgB I' := fun x => h (hL.mpr x)
          have h3 : ¬ ZeroB I' := fun x => h2' (hZ.mpr x)
          have h1 : ¬ (LgB I' ∧ VarF I') := fun x => h2 x.1
          exact ⟨fun _ _ _ _ => (if_neg h1).trans ((if_neg h2).trans (if_neg h3)),
            fun _ _ _ _ _ _ => (if_neg h1).trans ((if_neg h2).trans (if_neg h3)),
            fun _ _ _ _ _ _ _ _ => (if_neg h1).trans ((if_neg h2).trans (if_neg h3))⟩
      | there η =>
        have := old_lAll (entry := (.inductive I')) (fresh := freshLC (E := E) (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this
  | @gblock ζ' E' ι' I' hne' hG' _ _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    let ε : Atom (ζ'.snoc (.inductive ι')) 0 → ZFSet.{u} :=
      atomBelow ε' (freshLC (E := E) (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs)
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
        have := old_eqAtomsC (fresh := freshLC (E := E) (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.eqAtoms η)
        rwa [head_map_comp] at this
    · cases η with
      | there η =>
        have := old_quotAtomsC (fresh := freshLC (E := E) (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.quotAtoms η)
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
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h h2' => ?_⟩
        · have h' : LgB I' ∧ VarF I' := ⟨hL.mp h.1, hV.mp h.2⟩
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => if_pos h', fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap, xofB_map]
            exact if_pos h'
          · rw [hblk, kofB_map _ _ hmap]
            exact if_pos h'
        · have h1 : ¬ (LgB I' ∧ VarF I') := fun x => h.2 (hV.mpr x.2)
          have h2 : LgB I' := hL.mp h.1
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => (if_neg h1).trans (if_pos h2),
            fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg h1).trans (if_pos h2)
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg h1).trans (if_pos h2)
        · have h3 : ZeroB I' := hZ.mp h
          have h2 : ¬ LgB I' := lg_not_of_zero h3
          have h1 : ¬ (LgB I' ∧ VarF I') := fun x => h2 x.1
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => (if_neg h1).trans ((if_neg h2).trans (if_pos h3)),
            fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg h1).trans ((if_neg h2).trans (if_pos h3))
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg h1).trans ((if_neg h2).trans (if_pos h3))
        · have h2 : ¬ LgB I' := fun x => h (hL.mpr x)
          have h3 : ¬ ZeroB I' := fun x => h2' (hZ.mpr x)
          have h1 : ¬ (LgB I' ∧ VarF I') := fun x => h2 x.1
          exact ⟨fun _ _ _ _ => (if_neg h1).trans ((if_neg h2).trans (if_neg h3)),
            fun _ _ _ _ _ _ => (if_neg h1).trans ((if_neg h2).trans (if_neg h3)),
            fun _ _ _ _ _ _ _ _ => (if_neg h1).trans ((if_neg h2).trans (if_neg h3))⟩
      | there η =>
        have := old_lAll (entry := (.inductive I')) (fresh := freshLC (E := E) (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this
  | @pblock ζ' E' ι' I' hne' hP' _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    let ε : Atom (ζ'.snoc (.inductive ι')) 0 → ZFSet.{u} :=
      atomBelow ε' (freshLC (E := E) (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs)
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
        have := old_eqAtomsC (fresh := freshLC (E := E) (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.eqAtoms η)
        rwa [head_map_comp] at this
    · cases η with
      | there η =>
        have := old_quotAtomsC (fresh := freshLC (E := E) (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs) (hM'.quotAtoms η)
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
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h h2' => ?_⟩
        · have h' : LgB I' ∧ VarF I' := ⟨hL.mp h.1, hV.mp h.2⟩
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => if_pos h', fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap, xofB_map]
            exact if_pos h'
          · rw [hblk, kofB_map _ _ hmap]
            exact if_pos h'
        · have h1 : ¬ (LgB I' ∧ VarF I') := fun x => h.2 (hV.mpr x.2)
          have h2 : LgB I' := hL.mp h.1
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => (if_neg h1).trans (if_pos h2),
            fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg h1).trans (if_pos h2)
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg h1).trans (if_pos h2)
        · have h3 : ZeroB I' := hZ.mp h
          have h2 : ¬ LgB I' := lg_not_of_zero h3
          have h1 : ¬ (LgB I' ∧ VarF I') := fun x => h2 x.1
          refine ⟨fun s ls vps vis => ?_, fun _ _ _ _ _ _ => (if_neg h1).trans ((if_neg h2).trans (if_pos h3)),
            fun s ls l vps vms vmins vis vmaj => ?_⟩
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg h1).trans ((if_neg h2).trans (if_pos h3))
          · rw [hblk, kofB_map _ _ hmap]
            exact (if_neg h1).trans ((if_neg h2).trans (if_pos h3))
        · have h2 : ¬ LgB I' := fun x => h (hL.mpr x)
          have h3 : ¬ ZeroB I' := fun x => h2' (hZ.mpr x)
          have h1 : ¬ (LgB I' ∧ VarF I') := fun x => h2 x.1
          exact ⟨fun _ _ _ _ => (if_neg h1).trans ((if_neg h2).trans (if_neg h3)),
            fun _ _ _ _ _ _ => (if_neg h1).trans ((if_neg h2).trans (if_neg h3)),
            fun _ _ _ _ _ _ _ _ => (if_neg h1).trans ((if_neg h2).trans (if_neg h3))⟩
      | there η =>
        have := old_lAll (entry := (.inductive I')) (fresh := freshLC (E := E) (LgB I' ∧ VarF I') (LgB I') (ZeroB I') ε' I' pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this

/-- The `.ind` field types of a block with level never `0` have numerals as elements. -/
theorem indLam_ofW {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hN : LAtomsAll E pre ε₁) (hD : DEQW E₁) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    (hne : ι ≠ Eq.sig) (hl : LgB (E₁.get η).block) (ls : Fin ι.nlevels → Level 0)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields) {ι' : IndSig}
    (η' : Head ζ₁ (.inductive ι')) (s' : Fin ι'.nsorts) (ls' : Fin ι'.nlevels → Level ι.nlevels)
    (ps' : Fin ι'.nparams → Expr ζ₁ ι.nlevels (ι.nparams + f.val))
    (is' : Fin (ι'.nindices s') → Expr ζ₁ ι.nlevels (ι.nparams + f.val)) (hne' : ι' ≠ Eq.sig)
    (hty : (((E₁.get η).block.ctors s c).ordinary f).type = .ind η' s' ls' ps' is')
    (vps : Fin ι.nparams → ZFSet.{u}) (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) :
    ∀ z ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c vfds f), z ∈ Lam.{u} := by
  intro z hz
  have hnv := hD.sideOK η hne hl s c f η' s' ls' ps' is' hty
  unfold KofB at hz
  rw [hty] at hz
  change z ∈ fst (ε₁ (.ind η' s' _ _ _)) at hz
  by_cases hl' : LgB (E₁.get η').block
  · rw [((hN η' hne').2.1 ⟨hl', hnv⟩).ind, fcodeN, fst_mkCodeC, mem_fwcar] at hz
    exact hz.lam
  · by_cases hzb : ZeroB (E₁.get η').block
    · rw [((hN η' hne').2.2.1 hzb).ind, pcode, fst_mkCodeC, mem_pcar] at hz
      obtain ⟨rfl, -⟩ := hz
      exact mem_range.mpr ⟨0, rfl⟩
    · rw [((hN η' hne').2.2.2 hl' hzb).ind, enumCode, fst_mkCodeC, mem_ecar] at hz
      obtain ⟨c, rfl⟩ := hz
      exact mem_range.mpr ⟨_, rfl⟩

theorem fLam_ofW {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hN : LAtomsAll E pre ε₁) (hD : DEQW E₁) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    (hne : ι ≠ Eq.sig) (hl : LgB (E₁.get η).block) (hF : FBlock (E₁.get η).block)
    (ls : Fin ι.nlevels → Level 0) :
    ∀ (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (f : Fin (ι.ctors s c).nfields),
      ∀ z ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c vfds f), z ∈ Lam.{u} := by
  intro vps s c vfds f
  obtain ⟨ι', η', s', ls', ps', is', hne', hty⟩ := hF.fieldInd s c f
  exact indLam_ofW hN hD hne hl ls s c f η' s' ls' ps' is' hne' hty vps vfds

theorem hXK_ofW {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hN : LAtomsAll E pre ε₁) (hD : DEQW E₁) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    (hne : ι ≠ Eq.sig) (hl : LgB (E₁.get η).block) (hG : GBlock (E₁.get η).block)
    (ls : Fin ι.nlevels → Level 0) :
    ∀ (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (w : Fin (ι.ctors s c).nfields → ZFSet.{u}) (f : Fin (ι.ctors s c).nfields),
      ∀ z ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c w f), z ∈ XofB (E₁.get η).block vps := by
  intro vps s c w f z hz
  rcases hG.fieldKind s c f with ⟨p, lp, hty, -, -⟩ | ⟨ι', η', s', ls', ps', is', hne', hty⟩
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
    exact mem_union.mpr (.inl (indLam_ofW hN hD hne hl ls s c f η' s' ls' ps' is' hne' hty vps w z hz))

/-- The environment's rules for a prefix, from the memberships of its constants. -/
theorem ceq_zrulesW {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hD : DEQW E₁) (hM : CEQModel E pre ε₁) (hN : LAtomsAll E pre ε₁)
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
      · by_cases hv : VarF (E₁.get η).block
        · exact zindRules_G ((hN η hι).1 ⟨hn, hv⟩) (hD.gblock_of η hι hn hv) ls
            (hXK_ofW hN hD hι hn (hD.gblock_of η hι hn hv) ls)
        · exact zindRules_F ((hN η hι).2.1 ⟨hn, hv⟩) (hD.fblock_of η hι hn hv) ls
            (fLam_ofW hN hD hι hn (hD.fblock_of η hι hn hv) ls)
      · by_cases hz : ZeroB (E₁.get η).block
        · exact zindRules_PW ((hN η hι).2.2.1 hz) (hD.pblock_of η hι hz) ls (hPF η hι hz ls)
        · exact zindRules_enum ((hN η hι).2.2.2 hn hz) (hD.enumBlock_of η hι hn hz) ls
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
theorem ceq_declsW {ε : Atom ζ 0 → ZFSet.{u}} (hM : CEQModel E (𝟙 E.as) ε) (hN : LAtomsAll E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQW E₁) (hE : EnvWF E₁) :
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
    have hrule' := ceq_zrulesW hD' (hM.restrict _) (hN.restrict _) (fun η ls => G' _ _ η ls) P'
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
        rw [DEQW.blk_here] at hz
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
        rw [DEQW.blk_here] at hz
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
        have hrule' := ceq_zrulesW hD' (hM.restrict _) (hN.restrict _) (fun η ls => G' _ _ η ls) P'
        rw [DEQW.blk_here]
        exact hsub_map _ hmap (hsub_of_rules hrule' hE' hI' hP' ls)
      | there η => exact pfacts_there hmap P' η hne hz ls

/-- **The sorts of a `PBlockW` denote glued codes**: `PRel` is `GRel`. -/
theorem glueAtoms_PW {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (A : CanPAtoms E E ε η η) (hP : PBlockW (E.get η).block) : GlueAtoms E ε ι η := by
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

/-- **The glued model of a `DEQW` environment**: the atoms exist, the rules hold, the blocks
denote glued codes, and every closed term `t : A` gives the realizer `(A, t)` of `⟦t⟧` at `⟦A⟧`.
No hypothesis beyond `DEQW E` and `EnvWF E`. -/
theorem can_closed_deqw (hD : DEQW E) (hE : EnvWF E) :
    ∃ ε : Atom ζ 0 → ZFSet.{u}, ZRules (canZ E) E ε ![] ∧ CEQModel E (𝟙 E.as) ε ∧
      GlueBlocksNE E ε ∧
      ∀ {t A : Expr ζ 0 0}, E[.nil] ⊢ t : A → RelC (cden E ε ![] A) (cden E ε ![] t) (A, t) := by
  obtain ⟨ε, hM, hN⟩ := ceq_modelW (E := E) hD (𝟙 E.as)
  obtain ⟨decls, hPF⟩ := ceq_declsW hM hN hD hE (𝟙 E.as)
  rw [atoms_map_id] at decls hPF
  have hrule : ZRules (canZ E) E ε ![] := ceq_zrulesW hD hM hN (fun η ls => decls _ _ η ls) hPF
  have hA : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), ι ≠ Eq.sig →
      (LgB (E.get η).block ∧ VarF (E.get η).block → CanGAtoms E E ε η η) ∧
        (LgB (E.get η).block ∧ ¬ VarF (E.get η).block → CanFAtoms E E ε η η) ∧
        (ZeroB (E.get η).block → CanPAtoms E E ε η η) ∧
        (¬ LgB (E.get η).block → ¬ ZeroB (E.get η).block → CanEnumAtoms E ε η η) :=
    fun η hne => by
      have := hN η hne
      rwa [head_map_id' (E := E)] at this
  have hG : GlueBlocksNE E ε :=
    ⟨fun η hne => by
        by_cases hn : LgB (E.get η).block
        · by_cases hv : VarF (E.get η).block
          · exact glueAtoms_G ((hA η hne).1 ⟨hn, hv⟩) (hD.gblock_of η hne hn hv)
          · exact glueAtoms_F ((hA η hne).2.1 ⟨hn, hv⟩) (hD.fblock_of η hne hn hv)
              (fun ls => fLam_ofW hN hD hne hn (hD.fblock_of η hne hn hv) ls)
        · by_cases hz : ZeroB (E.get η).block
          · exact glueAtoms_PW ((hA η hne).2.2.1 hz) (hD.pblock_of η hne hz)
          · exact glueAtoms_enum ((hA η hne).2.2.2 hn hz) (hD.enumBlock_of η hne hn hz),
      fun η hne ls => glueFib_noIdx E ε η ls (hD.noIdx η hne),
      fun η hne ls => motiveLaw_noIdx E ε η ls (hD.noIdx η hne)⟩
  exact ⟨ε, hrule, hM, hG, fun ht => can_closed_deqg hrule hE hM hD.toG hG ht⟩

/-- **Head canonicity for `DEQW` environments** (no hypothesis): e.g. a closed proof of a
propositional structure (with any propositional fields) is `≡` to its constructor. -/
theorem can_head_deqw (hD : DEQW E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) :
    ∃ (c : Fin (ι.nctors s)) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0),
      E[.nil] ⊢ t ≡ .ctor η s c ls ps₀ fds₀ rfds₀ : .ind η s ls ps is := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deqw.{0} hD hE
  exact can_head_deqg hrule hE hM hD.toG hG hne ht

/-- **Consistency for `DEQW` environments** (no hypothesis). -/
theorem can_empty_deqw (hD : DEQW E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} (hs : ι.nctors s = 0) {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) : False := by
  obtain ⟨c, -⟩ := can_head_deqw hD hE hne ht
  exact absurd (c.isLt.trans_eq hs) (Nat.not_lt_zero _)

end NaturalModel.Can
