import NaturalModel.CanEnum
import NaturalModel.CanFOVal

open Metalean.OldSet

/-!
# Environments of definitions, `Eq`, quotients and enumerations — the glued model

`DEQE`: `DEQ` extended by enumeration blocks (`EnumBlock`). The atoms of every
prefix are constructed by induction (`ceq_modelE`, `ceq_model` with the fresh atoms
`freshEnumC` of an enumeration), the rules hold (`ceq_zrulesE`, `ceq_declsE`; the enumeration
rules are `zindRules_enum`), and the sorts of the enumerations denote glued codes
(`glueAtoms_enum`: `EnumRel` is `GRel` without fields). The canonicity theorems of `CanDEQG.lean`
then hold **without hypotheses** (`can_closed_deqe`, `can_head_deqe`, `can_closed_firstorder_deqe`,
`can_empty_deqe`).
-/

namespace NaturalModel.Can

open CategoryTheory Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- Definitions, `Eq` blocks, quotients and enumeration blocks. -/
inductive DEQE : {ζ : Sigs} → Env ζ → Prop
  | nil : DEQE .nil
  | def {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t e : Expr ζ ℓ 0} : DEQE E → DEQE (E.snoc (.def t e))
  | eq {ζ : Sigs} {E : Env ζ} : DEQE E → DEQE (E.snoc (.inductive Eq.block))
  | quot {ζ : Sigs} {E : Env ζ} (η : Head ζ (.inductive Eq.sig)) : DEQE E → DEQE (E.snoc (.quot η))
  | enum {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hEn : EnumBlock I) : DEQE E → DEQE (E.snoc (.inductive I))

theorem EnumBlock.map {ζ₁ ζ₂ : Sigs} {ι : IndSig} {I : Inductive ζ₁ ι} (h : EnumBlock I)
    (pre : ζ₁ ⟶ ζ₂) : EnumBlock (I.map pre) :=
  ⟨h.noIdx, h.noFields, h.noRec, fun ls => h.large ls⟩

namespace DEQE

variable {ζ : Sigs} {E : Env ζ}

theorem toG (h : DEQE E) : DEQG E := by
  induction h with
  | nil => exact .nil
  | «def» _ ih => exact .def ih
  | eq _ ih => exact .eq ih
  | quot η _ ih => exact .quot η ih
  | enum hne hEn _ ih =>
    exact .glue hne (fun s c f => absurd (f.isLt.trans_eq (hEn.noRec s c)) (Nat.not_lt_zero _)) ih

theorem enumBlock (h : DEQE E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) :
    EnumBlock (E.get η).block := by
  induction h with
  | nil => nomatch η
  | «def» _ ih => cases η with
    | there η => show EnumBlock ((_ : Entry _ _).map _).block; rw [Entry.block_map]; exact (ih η).map _
  | eq _ ih => cases η with
    | here => exact absurd rfl hne
    | there η => show EnumBlock ((_ : Entry _ _).map _).block; rw [Entry.block_map]; exact (ih η).map _
  | quot _ _ ih => cases η with
    | there η => show EnumBlock ((_ : Entry _ _).map _).block; rw [Entry.block_map]; exact (ih η).map _
  | enum _ hEn _ ih => cases η with
    | here => show EnumBlock ((Entry.inductive _).map _).block; rw [Entry.block_map]; exact hEn.map _
    | there η => show EnumBlock ((_ : Entry _ _).map _).block; rw [Entry.block_map]; exact (ih η).map _

end DEQE

variable {ζ : Sigs} {E : Env ζ}

/-- The fresh atoms of an enumeration block. -/
noncomputable def freshEnumC {ζ₀ : Sigs} {ι : IndSig} (P : ζ₀.snoc (.inductive ι) ⟶ ζ) :
    Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}
  | .ind .here s ls _ _ => enumCode E (Head.here.map P) ls s
  | .ctor .here _ c _ _ _ _ => SetModel.numeral c.val
  | .recr .here s _ _ _ _ vmins _ vmaj => esel s vmins vmaj
  | _ => ∅

theorem old_enumAtomsC {ζ₀ : Sigs} {sig : Sig} {ε' : Atom ζ₀ 0 → ZFSet.{u}}
    {fresh : Atom (ζ₀.snoc sig) 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ₀ (.inductive ι)}
    {ηr : Head ζ (.inductive ι)}
    (A : CanEnumAtoms E ε' η ηr) : CanEnumAtoms E (atomBelow ε' fresh) (η.map (stepS ζ₀ sig)) ηr where
  ind s ls vps vis :=
    (congrFun (atomBelow.map ε' fresh) (.ind η s ls vps vis)).trans (A.ind s ls vps vis)
  ctor s c ls vps vfds vrec :=
    (congrFun (atomBelow.map ε' fresh) (.ctor η s c ls vps vfds vrec)).trans
      (A.ctor s c ls vps vfds vrec)
  recr s ls l vps vms vmins vis vmaj :=
    (congrFun (atomBelow.map ε' fresh) (.recr η s ls l vps vms vmins vis vmaj)).trans
      (A.recr s ls l vps vms vmins vis vmaj)

variable (E) in
/-- The enumeration heads of a prefix denote the enumeration atoms of their images. -/
def EnumAtomsAll {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) :
    Prop :=
  ∀ {ι : IndSig} (η : Head ζ₁ (.inductive ι)), ι ≠ Eq.sig → CanEnumAtoms E ε₁ η (η.map pre.sigs)

/-- **The atoms of every prefix exist.** -/
theorem ceq_modelE {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQE E₁) :
    ∀ pre : E₁.as ⟶ E.as, ∃ ε₁ : Atom ζ₁ 0 → ZFSet.{u}, CEQModel E pre ε₁ ∧ EnumAtomsAll E pre ε₁ := by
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
        have := old_enumAtomsC (fresh := freshDef F) (hN' η hne)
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
        have := old_enumAtomsC (fresh := freshEqC (E := E) pre.sigs) (hN' η hne)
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
        have := old_enumAtomsC (fresh := freshQuotC (E := E) pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this
  | @enum ζ' E' ι' I' hne' hEn' _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    let ε : Atom (ζ'.snoc (.inductive ι')) 0 → ZFSet.{u} :=
      atomBelow ε' (freshEnumC (E := E) pre.sigs)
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
        have := old_eqAtomsC (fresh := freshEnumC (E := E) pre.sigs) (hM'.eqAtoms η)
        rwa [head_map_comp] at this
    · cases η with
      | there η =>
        have := old_quotAtomsC (fresh := freshEnumC (E := E) pre.sigs) (hM'.quotAtoms η)
        rw [head_map_comp, ← eqHead_map] at this
        exact this
    · cases η with
      | here => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
      | there η =>
        have := old_enumAtomsC (fresh := freshEnumC (E := E) pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this

theorem EnumAtomsAll.restrict {ε : Atom ζ 0 → ZFSet.{u}} (hN : EnumAtomsAll E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) :
    EnumAtomsAll E pre (ε ∘ Atom.map pre.sigs) := fun η hne =>
  have A := hN (η.map pre.sigs) hne
  ⟨fun s ls vps vis => A.ind s ls vps vis, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
    fun s ls l vps vms vmins vis vmaj => A.recr s ls l vps vms vmins vis vmaj⟩

/-- The environment's rules for a prefix, from the memberships of its constants. -/
theorem ceq_zrulesE {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hD : DEQE E₁) (hM : CEQModel E pre ε₁) (hN : EnumAtomsAll E pre ε₁)
    (G : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ₁ (.const kind nl)) (ls : Fin nl → Level 0),
      ε₁ (.const η ls) ∈ fst (zden (canZ E) ε₁ ![] ![] (E₁.get η).constType{ls})) :
    ZRules (canZ E) E₁ ε₁ ![] where
  decls η ls := G η ls
  inductiveRules _ := fun {ι} η ls => by
    by_cases hι : ι = Eq.sig
    · subst hι
      rw [hD.toG.eqBlock η]
      exact zindRules_eqC (hM.eqAtoms η) ls
    · exact zindRules_enum (hN η hι) (hD.enumBlock η hι) ls
  quotientRules _ := fun η => zquotRules_can (hM.quotAtoms η)
  delta := fun {n γ nl η ls} _ => by
    refine ⟨?_, ?_⟩
    · show ε₁ (.const η ls) = _
      rw [hM.unfolds, zden_wkClosed]
    · show ε₁ (.const η ls) ∈ fst (zden (canZ E) ε₁ ![] γ (E₁.get η).constType{ls}.wkClosed)
      rw [zden_wkClosed]
      exact G η ls

/-- **The constants of every prefix denote elements of their types.** -/
theorem ceq_declsE {ε : Atom ζ 0 → ZFSet.{u}} (hM : CEQModel E (𝟙 E.as) ε) (hN : EnumAtomsAll E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQE E₁) (hE : EnvWF E₁) :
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
    have hrule' := ceq_zrulesE hD' (hM.restrict _) (hN.restrict _) (fun η ls => G' _ _ η ls)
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

/-- **The sorts of an enumeration block denote glued codes**: `EnumRel` is `GRel` without fields. -/
theorem glueAtoms_enum {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (A : CanEnumAtoms E ε η η) (hEn : EnumBlock (E.get η).block) : GlueAtoms E ε ι η := by
  intro ls s vps vis
  rw [A.ind]
  unfold gcode enumCode
  rw [fst_mkCodeC]
  refine mkCodeC_congr fun z _ r => ?_
  obtain ⟨T, t⟩ := r
  constructor
  · rintro ⟨c, ps₀, fds₀, rfds₀, hty, hT, ht, rfl⟩
    have e := A.ctor s c ls vps (fun f => absurd (f.isLt.trans_eq (hEn.noFields s c)) (Nat.not_lt_zero _))
      (fun f => absurd (f.isLt.trans_eq (hEn.noRec s c)) (Nat.not_lt_zero _))
    rw [← e]
    exact .mk s c _ _ T t ps₀ fds₀ rfds₀ hty hT ht
      (fun f => absurd (f.isLt.trans_eq (hEn.noFields s c)) (Nat.not_lt_zero _))
      (fun f => absurd (f.isLt.trans_eq (hEn.noFields s c)) (Nat.not_lt_zero _))
      (fun f => absurd (f.isLt.trans_eq (hEn.noRec s c)) (Nat.not_lt_zero _))
      (fun f => absurd (f.isLt.trans_eq (hEn.noRec s c)) (Nat.not_lt_zero _))
  · intro h
    cases h with
    | mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht _ _ _ _ =>
      exact ⟨c, ps₀, fds₀, rfds₀, hty, hT, ht, A.ctor s c ls vps vfds vrec⟩

theorem head_map_id' {sig : Sig} (η : Head ζ sig) : η.map (Env.Prefix.sigs (𝟙 E.as)) = η :=
  (Head.functor sig).map_id_apply (X := ζ) η

/-- **The glued model of a `DEQE` environment** (definitions, `Eq`, quotients, enumerations):
the atoms exist, the rules hold, the enumerations denote glued codes, and every closed term
`t : A` gives the realizer `(A, t)` of `⟦t⟧` at `⟦A⟧`. No hypothesis beyond `DEQE E` and
`EnvWF E`. -/
theorem can_closed_deqe (hD : DEQE E) (hE : EnvWF E) :
    ∃ ε : Atom ζ 0 → ZFSet.{u}, ZRules (canZ E) E ε ![] ∧ CEQModel E (𝟙 E.as) ε ∧
      GlueBlocksNE E ε ∧
      ∀ {t A : Expr ζ 0 0}, E[.nil] ⊢ t : A → RelC (cden E ε ![] A) (cden E ε ![] t) (A, t) := by
  obtain ⟨ε, hM, hN⟩ := ceq_modelE (E := E) hD (𝟙 E.as)
  have decls := ceq_declsE hM hN hD hE (𝟙 E.as)
  rw [atoms_map_id] at decls
  have hrule : ZRules (canZ E) E ε ![] := ceq_zrulesE hD hM hN (fun η ls => decls _ _ η ls)
  have hA : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), ι ≠ Eq.sig → CanEnumAtoms E ε η η :=
    fun η hne => by
      have := hN η hne
      rwa [head_map_id'] at this
  have hG : GlueBlocksNE E ε :=
    ⟨fun η hne => glueAtoms_enum (hA η hne) (hD.enumBlock η hne),
      fun η hne ls => glueFib_noIdx E ε η ls (hD.enumBlock η hne).noIdx,
      fun η hne ls => motiveLaw_noIdx E ε η ls (hD.enumBlock η hne).noIdx⟩
  exact ⟨ε, hrule, hM, hG, fun ht => can_closed_deqg hrule hE hM hD.toG hG ht⟩

/-- **Head canonicity for `DEQE` environments** (no hypothesis): a closed term of an enumeration
type (`Bool`, …) is `≡` to one of its constructors. -/
theorem can_head_deqe (hD : DEQE E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) :
    ∃ (c : Fin (ι.nctors s)) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0),
      E[.nil] ⊢ t ≡ .ctor η s c ls ps₀ fds₀ rfds₀ : .ind η s ls ps is := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deqe.{0} hD hE
  exact can_head_deqg hrule hE hM hD.toG hG hne ht

/-- **Canonicity at enumeration types for `DEQE` environments** (no hypothesis): a closed term of
an enumeration type is `≡` to a first-order value (a constructor) with the same denotation. -/
theorem can_closed_firstorder_deqe (hD : DEQE E) (hE : EnvWF E) {ι : IndSig}
    {η : Head ζ (.inductive ι)} (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) :
    ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : .ind η s ls ps is := by
  obtain ⟨c, ps₀, fds₀, rfds₀, hd⟩ := can_head_deqe hD hE hne ht
  have hEn := hD.enumBlock η hne
  exact ⟨_, .mk η s c ls ps₀ fds₀ rfds₀
    (fun f => absurd (f.isLt.trans_eq (hEn.noFields s c)) (Nat.not_lt_zero _))
    (fun f => absurd (f.isLt.trans_eq (hEn.noRec s c)) (Nat.not_lt_zero _)), hd⟩

/-- **Consistency for `DEQE` environments** (no hypothesis): no closed term of an empty
enumeration. -/
theorem can_empty_deqe (hD : DEQE E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} (hs : ι.nctors s = 0) {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) : False := by
  obtain ⟨c, -⟩ := can_head_deqe hD hE hne ht
  exact absurd (c.isLt.trans_eq hs) (Nat.not_lt_zero _)

/-- **Reflection of closed equality proofs over a `DEQE` environment**:
a closed `h : @Eq B a b` gives `a ≡ b : B`. -/
theorem can_eq_reflect_deqe (hD : DEQE E) (hE : EnvWF E) {η : Head ζ (.inductive Eq.sig)}
    {l : Level 0} {B a b h : Expr ζ 0 0} (hh : E[.nil] ⊢ h : eqTy η l B a b)
    (ha : E[.nil] ⊢ a : B) : E[.nil] ⊢ a ≡ b : B := by
  obtain ⟨ε, -, hM, -, hcl⟩ := can_closed_deqe.{0} hD hE
  have r := hcl hh
  have A := hM.eqAtoms η
  change RelC (ε (.ind η 0 ![l] _ _)) _ _ at r
  rw [A.ind, eqCodeC, relC_mkCodeC] at r
  obtain ⟨-, -, l', B₀, a₀, b₀, hT, hab⟩ := r
  obtain ⟨k, hk⟩ := hh.regular
  exact eq_reflect_core hE hk hT hab ha

/-- **Closed elements of quotients over a `DEQE` environment are classes**: a closed
`q : Quot r` (without `Quot.sound` in the environment) is `≡ Quot.mk r a` for a closed `a`. -/
theorem can_quot_deqe (hD : DEQE E) (hE : EnvWF E) {η : Head ζ .quot} {l : Level 0}
    {α r q : Expr ζ 0 0} (hq : E[.nil] ⊢ q : .quot η l α r) :
    ∃ a, E[.nil] ⊢ a : α ∧ E[.nil] ⊢ q ≡ .quotMk η l α r a : .quot η l α r := by
  obtain ⟨ε, hrule, hM, -, hcl⟩ := can_closed_deqe.{0} hD hE
  have rr := hcl hq
  have Q := hM.quotAtoms η
  change RelC (ε (.quot η l _ _)) _ _ at rr
  rw [Q.quot, qcodeC, relC_mkCodeC] at rr
  obtain ⟨-, -, l₀, α₀, r₀, a₀, x, hx, hxa, -, hT, htm⟩ := rr
  obtain ⟨hl, hα, hr⟩ := TypeEq.quot_inj hE ctxWF_nil hT
  subst hl
  obtain ⟨k, hk⟩ := hq.regular
  obtain ⟨hαty, -⟩ := Defeq.quot_formation_inv hk
  have hVA := den_mem_VC hrule hE hαty (γ := ![]) (fun v => v.elim0)
  have ha₀ : E[.nil] ⊢ a₀ : α₀ := ((sat_of_mem_VC E hVA) _ _ _ hxa).1
  have hαα := hα
  have ha : E[.nil] ⊢ a₀ : α := TypeEq.conv (TypeEq.ofDefEq hα).symm ha₀
  exact ⟨a₀, ha, htm.trans (Defeq.quotMkDF hαα hr ha).symm⟩


end NaturalModel.Can
