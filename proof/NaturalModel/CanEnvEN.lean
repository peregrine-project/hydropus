import NaturalModel.CanEnvNat

open Metalean.OldSet

/-!
# Environments of definitions, `Eq`, quotients, enumerations and `NatBlock`s

`DEQEN`: the union of `DEQE` (enumerations, also in `Prop`: `True`, `False`) and `DEQN`
(`NatBlock`s: `Nat`, `Bool : Type`, mutual blocks such as even/odd numbers). The fresh atoms of a
block are the `NatBlock` atoms when the block is a `NatBlock` and the enumeration atoms otherwise
(`freshENC`); the rest is the construction of `CanEnvEnum.lean`/`CanEnvNat.lean`. Canonicity holds
**without hypotheses** (`can_closed_deqen`, `can_head_deqen`, `can_closed_firstorder_deqen`,
`can_empty_deqen`).
-/

namespace NaturalModel.Can

open CategoryTheory Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- Definitions, `Eq` blocks, quotients, enumeration blocks and `NatBlock`s. -/
inductive DEQEN : {ζ : Sigs} → Env ζ → Prop
  | nil : DEQEN .nil
  | def {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t e : Expr ζ ℓ 0} : DEQEN E → DEQEN (E.snoc (.def t e))
  | eq {ζ : Sigs} {E : Env ζ} : DEQEN E → DEQEN (E.snoc (.inductive Eq.block))
  | quot {ζ : Sigs} {E : Env ζ} (η : Head ζ (.inductive Eq.sig)) : DEQEN E → DEQEN (E.snoc (.quot η))
  | enum {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hEn : EnumBlock I) : DEQEN E → DEQEN (E.snoc (.inductive I))
  | nat {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hNb : NatBlock I) : DEQEN E → DEQEN (E.snoc (.inductive I))

theorem NatBlock.map_iff {ζ₁ ζ₂ : Sigs} {ι : IndSig} {I : Inductive ζ₁ ι} (pre : ζ₁ ⟶ ζ₂) :
    NatBlock (I.map pre) ↔ NatBlock I :=
  ⟨fun h => ⟨h.noIdx, h.noFields, h.arity0, fun ls => h.large ls⟩, fun h => h.map pre⟩

theorem natBlock_there {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} (entry : Entry ζ₀ sig) {ι : IndSig}
    (η : Head ζ₀ (.inductive ι)) :
    NatBlock ((E'.snoc entry).get (Head.there η)).block ↔ NatBlock (E'.get η).block := by
  show NatBlock ((_ : Entry _ _).map _).block ↔ _
  rw [Entry.block_map]
  exact NatBlock.map_iff _

theorem natBlock_here {ζ₀ : Sigs} {E' : Env ζ₀} {ι : IndSig} (I : Inductive ζ₀ ι) :
    NatBlock ((E'.snoc (.inductive I)).get Head.here).block ↔ NatBlock I := by
  show NatBlock ((Entry.inductive _).map _).block ↔ _
  rw [Entry.block_map]
  exact NatBlock.map_iff _

namespace DEQEN

variable {ζ : Sigs} {E : Env ζ}

theorem toG (h : DEQEN E) : DEQG E := by
  induction h with
  | nil => exact .nil
  | «def» _ ih => exact .def ih
  | eq _ ih => exact .eq ih
  | quot η _ ih => exact .quot η ih
  | enum hne hEn _ ih =>
    exact .glue hne (fun s c f => absurd (f.isLt.trans_eq (hEn.noRec s c)) (Nat.not_lt_zero _)) ih
  | nat hne hNb _ ih => exact .glue hne hNb.arity0 ih

/-- Every non-`Eq` block is a `NatBlock` or an enumeration block. -/
theorem kindBlock (h : DEQEN E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) :
    NatBlock (E.get η).block ∨ EnumBlock (E.get η).block := by
  induction h with
  | nil => nomatch η
  | «def» _ ih => cases η with
    | there η => show NatBlock ((_ : Entry _ _).map _).block ∨ EnumBlock ((_ : Entry _ _).map _).block; rw [Entry.block_map]
                 exact (ih η).imp (fun h => h.map _) (fun h => h.map _)
  | eq _ ih => cases η with
    | here => exact absurd rfl hne
    | there η => show NatBlock ((_ : Entry _ _).map _).block ∨ EnumBlock ((_ : Entry _ _).map _).block; rw [Entry.block_map]
                 exact (ih η).imp (fun h => h.map _) (fun h => h.map _)
  | quot _ _ ih => cases η with
    | there η => show NatBlock ((_ : Entry _ _).map _).block ∨ EnumBlock ((_ : Entry _ _).map _).block; rw [Entry.block_map]
                 exact (ih η).imp (fun h => h.map _) (fun h => h.map _)
  | enum _ hEn _ ih => cases η with
    | here => show NatBlock ((Entry.inductive _).map _).block ∨ EnumBlock ((Entry.inductive _).map _).block; rw [Entry.block_map]
              exact .inr (hEn.map _)
    | there η => show NatBlock ((_ : Entry _ _).map _).block ∨ EnumBlock ((_ : Entry _ _).map _).block; rw [Entry.block_map]
                 exact (ih η).imp (fun h => h.map _) (fun h => h.map _)
  | nat _ hNb _ ih => cases η with
    | here => show NatBlock ((Entry.inductive _).map _).block ∨ EnumBlock ((Entry.inductive _).map _).block; rw [Entry.block_map]
              exact .inl (hNb.map _)
    | there η => show NatBlock ((_ : Entry _ _).map _).block ∨ EnumBlock ((_ : Entry _ _).map _).block; rw [Entry.block_map]
                 exact (ih η).imp (fun h => h.map _) (fun h => h.map _)

theorem enumBlock_of (h : DEQEN E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hn : ¬ NatBlock (E.get η).block) : EnumBlock (E.get η).block :=
  (h.kindBlock η hne).resolve_left hn

theorem noIdx (h : DEQEN E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) :
    ∀ s, ι.nindices s = 0 :=
  (h.kindBlock η hne).elim (fun h => h.noIdx) (fun h => h.noIdx)

theorem noFields (h : DEQEN E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) :
    ∀ s c, (ι.ctors s c).nfields = 0 :=
  (h.kindBlock η hne).elim (fun h => h.noFields) (fun h => h.noFields)

end DEQEN

variable {ζ : Sigs} {E : Env ζ}

open Classical in
/-- The fresh atoms of a block: those of a `NatBlock` if `b`, those of an enumeration otherwise. -/
noncomputable def freshENC {ζ₀ : Sigs} {ι : IndSig} (b : Prop) (P : ζ₀.snoc (.inductive ι) ⟶ ζ) :
    Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}
  | .ind .here s ls _ _ => if b then natCode E (Head.here.map P) ls s else enumCode E (Head.here.map P) ls s
  | .ctor .here _ c _ _ _ vrec => if b then node c.val vrec else SetModel.numeral c.val
  | .recr .here s _ _ _ _ vmins _ vmaj => if b then recv vmins s vmaj else esel s vmins vmaj
  | _ => ∅

theorem old_enAtoms {ζ₀ : Sigs} {sig : Sig} {ε' : Atom ζ₀ 0 → ZFSet.{u}}
    {fresh : Atom (ζ₀.snoc sig) 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ₀ (.inductive ι)}
    {ηr : Head ζ (.inductive ι)} {b b' : Prop} (hb : b' ↔ b)
    (h : (b → CanNatAtoms E ε' η ηr) ∧ (¬ b → CanEnumAtoms E ε' η ηr)) :
    (b' → CanNatAtoms E (atomBelow ε' fresh) (η.map (stepS ζ₀ sig)) ηr) ∧
      (¬ b' → CanEnumAtoms E (atomBelow ε' fresh) (η.map (stepS ζ₀ sig)) ηr) :=
  ⟨fun h' => old_natAtomsC (h.1 (hb.mp h')), fun h' => old_enumAtomsC (h.2 fun x => h' (hb.mpr x))⟩

variable (E) in
/-- The non-`Eq` heads of a prefix denote the `NatBlock` atoms (for a `NatBlock`) or the
enumeration atoms (otherwise) of their images. -/
def ENAtomsAll {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) :
    Prop :=
  ∀ {ι : IndSig} (η : Head ζ₁ (.inductive ι)), ι ≠ Eq.sig →
    (NatBlock (E₁.get η).block → CanNatAtoms E ε₁ η (η.map pre.sigs)) ∧
      (¬ NatBlock (E₁.get η).block → CanEnumAtoms E ε₁ η (η.map pre.sigs))

/-- **The atoms of every prefix exist.** -/
theorem ceq_modelEN {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQEN E₁) :
    ∀ pre : E₁.as ⟶ E.as, ∃ ε₁ : Atom ζ₁ 0 → ZFSet.{u}, CEQModel E pre ε₁ ∧ ENAtomsAll E pre ε₁ := by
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
        have := old_enAtoms (fresh := freshDef F) (natBlock_there (E' := E') (.def t e) η) (hN' η hne)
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
        have := old_enAtoms (fresh := freshEqC (E := E) pre.sigs) (natBlock_there (E' := E') (.inductive Eq.block) η) (hN' η hne)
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
        have := old_enAtoms (fresh := freshQuotC (E := E) pre.sigs) (natBlock_there (E' := E') (.quot η₀) η) (hN' η hne)
        rwa [head_map_comp] at this
  | @enum ζ' E' ι' I' hne' hEn' _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    let ε : Atom (ζ'.snoc (.inductive ι')) 0 → ZFSet.{u} :=
      atomBelow ε' (freshENC (E := E) (NatBlock I') pre.sigs)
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
        have := old_eqAtomsC (fresh := freshENC (E := E) (NatBlock I') pre.sigs) (hM'.eqAtoms η)
        rwa [head_map_comp] at this
    · cases η with
      | there η =>
        have := old_quotAtomsC (fresh := freshENC (E := E) (NatBlock I') pre.sigs) (hM'.quotAtoms η)
        rw [head_map_comp, ← eqHead_map] at this
        exact this
    · cases η with
      | here =>
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have h' : NatBlock I' := (natBlock_here I').mp h
          exact ⟨fun _ _ _ _ => if_pos h', fun _ _ _ _ _ _ => if_pos h', fun _ _ _ _ _ _ _ _ => if_pos h'⟩
        · have h' : ¬ NatBlock I' := fun x => h ((natBlock_here I').mpr x)
          exact ⟨fun _ _ _ _ => if_neg h', fun _ _ _ _ _ _ => if_neg h', fun _ _ _ _ _ _ _ _ => if_neg h'⟩
      | there η =>
        have := old_enAtoms (fresh := freshENC (E := E) (NatBlock I') pre.sigs) (natBlock_there (E' := E') (.inductive I') η) (hN' η hne)
        rwa [head_map_comp] at this
  | @nat ζ' E' ι' I' hne' hNb' _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    let ε : Atom (ζ'.snoc (.inductive ι')) 0 → ZFSet.{u} :=
      atomBelow ε' (freshENC (E := E) (NatBlock I') pre.sigs)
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
        have := old_eqAtomsC (fresh := freshENC (E := E) (NatBlock I') pre.sigs) (hM'.eqAtoms η)
        rwa [head_map_comp] at this
    · cases η with
      | there η =>
        have := old_quotAtomsC (fresh := freshENC (E := E) (NatBlock I') pre.sigs) (hM'.quotAtoms η)
        rw [head_map_comp, ← eqHead_map] at this
        exact this
    · cases η with
      | here =>
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have h' : NatBlock I' := (natBlock_here I').mp h
          exact ⟨fun _ _ _ _ => if_pos h', fun _ _ _ _ _ _ => if_pos h', fun _ _ _ _ _ _ _ _ => if_pos h'⟩
        · have h' : ¬ NatBlock I' := fun x => h ((natBlock_here I').mpr x)
          exact ⟨fun _ _ _ _ => if_neg h', fun _ _ _ _ _ _ => if_neg h', fun _ _ _ _ _ _ _ _ => if_neg h'⟩
      | there η =>
        have := old_enAtoms (fresh := freshENC (E := E) (NatBlock I') pre.sigs) (natBlock_there (E' := E') (.inductive I') η) (hN' η hne)
        rwa [head_map_comp] at this

theorem ENAtomsAll.restrict {ε : Atom ζ 0 → ZFSet.{u}} (hN : ENAtomsAll E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) :
    ENAtomsAll E pre (ε ∘ Atom.map pre.sigs) := fun η hne => by
  have hb : NatBlock (E.get (η.map pre.sigs)).block ↔ NatBlock (E₁.get η).block := by
    rw [block_map_get pre η]
    exact NatBlock.map_iff _
  have A := hN (η.map pre.sigs) hne
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have A := A.1 (hb.mpr h)
    exact ⟨fun s ls vps vis => A.ind s ls vps vis, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => A.recr s ls l vps vms vmins vis vmaj⟩
  · have A := A.2 fun x => h (hb.mp x)
    exact ⟨fun s ls vps vis => A.ind s ls vps vis, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => A.recr s ls l vps vms vmins vis vmaj⟩

/-- The environment's rules for a prefix, from the memberships of its constants. -/
theorem ceq_zrulesEN {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hD : DEQEN E₁) (hM : CEQModel E pre ε₁) (hN : ENAtomsAll E pre ε₁)
    (G : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ₁ (.const kind nl)) (ls : Fin nl → Level 0),
      ε₁ (.const η ls) ∈ fst (zden (canZ E) ε₁ ![] ![] (E₁.get η).constType{ls})) :
    ZRules (canZ E) E₁ ε₁ ![] where
  decls η ls := G η ls
  inductiveRules _ := fun {ι} η ls => by
    by_cases hι : ι = Eq.sig
    · subst hι
      rw [hD.toG.eqBlock η]
      exact zindRules_eqC (hM.eqAtoms η) ls
    · by_cases hn : NatBlock (E₁.get η).block
      · exact zindRules_nat ((hN η hι).1 hn) hn ls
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
theorem ceq_declsEN {ε : Atom ζ 0 → ZFSet.{u}} (hM : CEQModel E (𝟙 E.as) ε) (hN : ENAtomsAll E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQEN E₁) (hE : EnvWF E₁) :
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
    have hrule' := ceq_zrulesEN hD' (hM.restrict _) (hN.restrict _) (fun η ls => G' _ _ η ls)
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
  | @nat ζ' E' ι' I' _ _ hD' ih =>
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

/-- **The glued model of a `DEQEN` environment** (definitions, `Eq`, quotients, enumerations,
`NatBlock`s): the atoms exist, the rules hold, the blocks denote glued codes, and every closed term
`t : A` gives the realizer `(A, t)` of `⟦t⟧` at `⟦A⟧`. No hypothesis beyond `DEQEN E` and
`EnvWF E`. -/
theorem can_closed_deqen (hD : DEQEN E) (hE : EnvWF E) :
    ∃ ε : Atom ζ 0 → ZFSet.{u}, ZRules (canZ E) E ε ![] ∧ CEQModel E (𝟙 E.as) ε ∧
      GlueBlocksNE E ε ∧
      ∀ {t A : Expr ζ 0 0}, E[.nil] ⊢ t : A → RelC (cden E ε ![] A) (cden E ε ![] t) (A, t) := by
  obtain ⟨ε, hM, hN⟩ := ceq_modelEN (E := E) hD (𝟙 E.as)
  have decls := ceq_declsEN hM hN hD hE (𝟙 E.as)
  rw [atoms_map_id] at decls
  have hrule : ZRules (canZ E) E ε ![] := ceq_zrulesEN hD hM hN (fun η ls => decls _ _ η ls)
  have hA : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), ι ≠ Eq.sig →
      (NatBlock (E.get η).block → CanNatAtoms E ε η η) ∧
        (¬ NatBlock (E.get η).block → CanEnumAtoms E ε η η) :=
    fun η hne => by
      have := hN η hne
      rwa [head_map_id' (E := E)] at this
  have hG : GlueBlocksNE E ε :=
    ⟨fun η hne => by
        by_cases hn : NatBlock (E.get η).block
        · exact glueAtoms_nat ((hA η hne).1 hn) hn
        · exact glueAtoms_enum ((hA η hne).2 hn) (hD.enumBlock_of η hne hn),
      fun η hne ls => glueFib_noIdx E ε η ls (hD.noIdx η hne),
      fun η hne ls => motiveLaw_noIdx E ε η ls (hD.noIdx η hne)⟩
  exact ⟨ε, hrule, hM, hG, fun ht => can_closed_deqg hrule hE hM hD.toG hG ht⟩

/-- **Head canonicity for `DEQEN` environments** (no hypothesis): a closed term of an enumeration
type (`Bool`, …) is `≡` to one of its constructors. -/
theorem can_head_deqen (hD : DEQEN E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) :
    ∃ (c : Fin (ι.nctors s)) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0),
      E[.nil] ⊢ t ≡ .ctor η s c ls ps₀ fds₀ rfds₀ : .ind η s ls ps is := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deqen.{0} hD hE
  exact can_head_deqg hrule hE hM hD.toG hG hne ht

/-- **Canonicity at first-order types for `DEQEN` environments** (no hypothesis): a closed term of
a sort of an enumeration or a `NatBlock` (`Bool`, `Nat`, …) is `≡` to a first-order value (a hereditary constructor term,
for `Nat` a numeral `succ (… (succ zero))`) (a closed numeral for `Nat`). -/
theorem can_closed_firstorder_deqen (hD : DEQEN E) (hE : EnvWF E) {ι : IndSig}
    {η : Head ζ (.inductive ι)} (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) :
    ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : .ind η s ls ps is := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deqen.{0} hD hE
  have hA : FOCode E ε (cden E ε ![] (.ind η s ls ps is)) :=
    foCode_of_noFields (hG.atoms η hne) (hD.noFields η hne) ls s _ _
  obtain ⟨v, hv, hd, -⟩ := can_closed_firstorder_deqg hrule hE hM hD.toG hG ht hA
  exact ⟨v, hv, hd⟩

/-- **Consistency for `DEQEN` environments** (no hypothesis): no closed term of an empty
enumeration. -/
theorem can_empty_deqen (hD : DEQEN E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} (hs : ι.nctors s = 0) {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) : False := by
  obtain ⟨c, -⟩ := can_head_deqen hD hE hne ht
  exact absurd (c.isLt.trans_eq hs) (Nat.not_lt_zero _)

end NaturalModel.Can
