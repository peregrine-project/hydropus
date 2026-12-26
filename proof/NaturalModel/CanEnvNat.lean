import NaturalModel.CanNat
import NaturalModel.CanEnvEnum

open Metalean.OldSet

/-!
# Environments of definitions, `Eq`, quotients and `NatBlock`s — the glued model

`DEQN`: `DEQ` extended by blocks without indices and ordinary fields, with
recursive fields of arity `0`, in a universe `≠ Prop` (`NatBlock`: `Nat`, `Bool : Type`,
enumerations in `Type`, unlabeled trees, mutual blocks such as even/odd). The atoms of every prefix
are constructed by induction (`ceq_modelN`, with the fresh atoms `freshNatC`: codes of
well-founded trees and the recursor function `recv`), the rules hold (`ceq_zrulesN`, `ceq_declsN`;
the block rules are `zindRules_nat`), and the sorts denote glued codes (`glueAtoms_nat`: `NRel` is
`GRel` without ordinary fields). Canonicity then holds **without hypotheses** (`can_closed_deqn`,
`can_head_deqn`, `can_closed_firstorder_deqn`: a closed `t : Nat` is `≡` to a numeral
`succ (… (succ zero))` with the same denotation).
-/

namespace NaturalModel.Can

open CategoryTheory Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- Definitions, `Eq` blocks, quotients and `NatBlock`s. -/
inductive DEQN : {ζ : Sigs} → Env ζ → Prop
  | nil : DEQN .nil
  | def {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t e : Expr ζ ℓ 0} : DEQN E → DEQN (E.snoc (.def t e))
  | eq {ζ : Sigs} {E : Env ζ} : DEQN E → DEQN (E.snoc (.inductive Eq.block))
  | quot {ζ : Sigs} {E : Env ζ} (η : Head ζ (.inductive Eq.sig)) : DEQN E → DEQN (E.snoc (.quot η))
  | nat {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hNb : NatBlock I) : DEQN E → DEQN (E.snoc (.inductive I))

theorem NatBlock.map {ζ₁ ζ₂ : Sigs} {ι : IndSig} {I : Inductive ζ₁ ι} (h : NatBlock I)
    (pre : ζ₁ ⟶ ζ₂) : NatBlock (I.map pre) :=
  ⟨h.noIdx, h.noFields, h.arity0, fun ls => h.large ls⟩

namespace DEQN

variable {ζ : Sigs} {E : Env ζ}

theorem toG (h : DEQN E) : DEQG E := by
  induction h with
  | nil => exact .nil
  | «def» _ ih => exact .def ih
  | eq _ ih => exact .eq ih
  | quot η _ ih => exact .quot η ih
  | nat hne hNb _ ih =>
    exact .glue hne hNb.arity0 ih

theorem natBlock (h : DEQN E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) :
    NatBlock (E.get η).block := by
  induction h with
  | nil => nomatch η
  | «def» _ ih => cases η with
    | there η => show NatBlock ((_ : Entry _ _).map _).block; rw [Entry.block_map]; exact (ih η).map _
  | eq _ ih => cases η with
    | here => exact absurd rfl hne
    | there η => show NatBlock ((_ : Entry _ _).map _).block; rw [Entry.block_map]; exact (ih η).map _
  | quot _ _ ih => cases η with
    | there η => show NatBlock ((_ : Entry _ _).map _).block; rw [Entry.block_map]; exact (ih η).map _
  | nat _ hNb _ ih => cases η with
    | here => show NatBlock ((Entry.inductive _).map _).block; rw [Entry.block_map]; exact hNb.map _
    | there η => show NatBlock ((_ : Entry _ _).map _).block; rw [Entry.block_map]; exact (ih η).map _

end DEQN

variable {ζ : Sigs} {E : Env ζ}

/-- The fresh atoms of a `NatBlock`. -/
noncomputable def freshNatC {ζ₀ : Sigs} {ι : IndSig} (P : ζ₀.snoc (.inductive ι) ⟶ ζ) :
    Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}
  | .ind .here s ls _ _ => natCode E (Head.here.map P) ls s
  | .ctor .here _ c _ _ _ vrec => node c.val vrec
  | .recr .here s _ _ _ _ vmins _ vmaj => recv vmins s vmaj
  | _ => ∅

theorem old_natAtomsC {ζ₀ : Sigs} {sig : Sig} {ε' : Atom ζ₀ 0 → ZFSet.{u}}
    {fresh : Atom (ζ₀.snoc sig) 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ₀ (.inductive ι)}
    {ηr : Head ζ (.inductive ι)}
    (A : CanNatAtoms E ε' η ηr) : CanNatAtoms E (atomBelow ε' fresh) (η.map (stepS ζ₀ sig)) ηr where
  ind s ls vps vis :=
    (congrFun (atomBelow.map ε' fresh) (.ind η s ls vps vis)).trans (A.ind s ls vps vis)
  ctor s c ls vps vfds vrec :=
    (congrFun (atomBelow.map ε' fresh) (.ctor η s c ls vps vfds vrec)).trans
      (A.ctor s c ls vps vfds vrec)
  recr s ls l vps vms vmins vis vmaj :=
    (congrFun (atomBelow.map ε' fresh) (.recr η s ls l vps vms vmins vis vmaj)).trans
      (A.recr s ls l vps vms vmins vis vmaj)

variable (E) in
/-- The `NatBlock` heads of a prefix denote the atoms of their images. -/
def NatAtomsAll {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) :
    Prop :=
  ∀ {ι : IndSig} (η : Head ζ₁ (.inductive ι)), ι ≠ Eq.sig → CanNatAtoms E ε₁ η (η.map pre.sigs)

/-- **The atoms of every prefix exist.** -/
theorem ceq_modelN {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQN E₁) :
    ∀ pre : E₁.as ⟶ E.as, ∃ ε₁ : Atom ζ₁ 0 → ZFSet.{u}, CEQModel E pre ε₁ ∧ NatAtomsAll E pre ε₁ := by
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
        have := old_natAtomsC (fresh := freshDef F) (hN' η hne)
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
        have := old_natAtomsC (fresh := freshEqC (E := E) pre.sigs) (hN' η hne)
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
        have := old_natAtomsC (fresh := freshQuotC (E := E) pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this
  | @nat ζ' E' ι' I' hne' hNb' _ ih =>
    intro pre
    obtain ⟨ε', hM', hN'⟩ := ih (stepE E' (.inductive I') ≫ pre)
    let ε : Atom (ζ'.snoc (.inductive ι')) 0 → ZFSet.{u} :=
      atomBelow ε' (freshNatC (E := E) pre.sigs)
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
        have := old_eqAtomsC (fresh := freshNatC (E := E) pre.sigs) (hM'.eqAtoms η)
        rwa [head_map_comp] at this
    · cases η with
      | there η =>
        have := old_quotAtomsC (fresh := freshNatC (E := E) pre.sigs) (hM'.quotAtoms η)
        rw [head_map_comp, ← eqHead_map] at this
        exact this
    · cases η with
      | here => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
      | there η =>
        have := old_natAtomsC (fresh := freshNatC (E := E) pre.sigs) (hN' η hne)
        rwa [head_map_comp] at this

theorem NatAtomsAll.restrict {ε : Atom ζ 0 → ZFSet.{u}} (hN : NatAtomsAll E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) :
    NatAtomsAll E pre (ε ∘ Atom.map pre.sigs) := fun η hne =>
  have A := hN (η.map pre.sigs) hne
  ⟨fun s ls vps vis => A.ind s ls vps vis, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
    fun s ls l vps vms vmins vis vmaj => A.recr s ls l vps vms vmins vis vmaj⟩

/-- The environment's rules for a prefix, from the memberships of its constants. -/
theorem ceq_zrulesN {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hD : DEQN E₁) (hM : CEQModel E pre ε₁) (hN : NatAtomsAll E pre ε₁)
    (G : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ₁ (.const kind nl)) (ls : Fin nl → Level 0),
      ε₁ (.const η ls) ∈ fst (zden (canZ E) ε₁ ![] ![] (E₁.get η).constType{ls})) :
    ZRules (canZ E) E₁ ε₁ ![] where
  decls η ls := G η ls
  inductiveRules _ := fun {ι} η ls => by
    by_cases hι : ι = Eq.sig
    · subst hι
      rw [hD.toG.eqBlock η]
      exact zindRules_eqC (hM.eqAtoms η) ls
    · exact zindRules_nat (hN η hι) (hD.natBlock η hι) ls
  quotientRules _ := fun η => zquotRules_can (hM.quotAtoms η)
  delta := fun {n γ nl η ls} _ => by
    refine ⟨?_, ?_⟩
    · show ε₁ (.const η ls) = _
      rw [hM.unfolds, zden_wkClosed]
    · show ε₁ (.const η ls) ∈ fst (zden (canZ E) ε₁ ![] γ (E₁.get η).constType{ls}.wkClosed)
      rw [zden_wkClosed]
      exact G η ls

/-- **The constants of every prefix denote elements of their types.** -/
theorem ceq_declsN {ε : Atom ζ 0 → ZFSet.{u}} (hM : CEQModel E (𝟙 E.as) ε) (hN : NatAtomsAll E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQN E₁) (hE : EnvWF E₁) :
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
    have hrule' := ceq_zrulesN hD' (hM.restrict _) (hN.restrict _) (fun η ls => G' _ _ η ls)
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

theorem rfcode_nat {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (A : CanNatAtoms E ε η η) (hNb : NatBlock (E.get η).block) (ls : Fin ι.nlevels → Level 0)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vps : Fin ι.nparams → ZFSet.{u})
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (f : Fin (ι.ctors s c).nrecFields) :
    rfcode E ε η ls s c vps vfds f = natCode E η ls ((ι.ctors s c).recursiveTarget f) := by
  unfold rfcode Ctor.recursiveFieldExpr
  obtain ⟨vis, e⟩ := NaturalModel.Asm.IndB.zden_instantiatedType_arity0 (Z := canZ E) (ε := ε)
    (((E.get η).block.ctors s c).recursive f) (hNb.arity0 s c f) η ls
    (gvL ι.nparams (ι.ctors s c).nfields)
    (Fin.append (gvL ι.nparams (ι.ctors s c).nfields) (gvR ι.nparams (ι.ctors s c).nfields))
    (Fin.append vps vfds)
  rw [e, A.ind]

theorem natCode_mem_VC {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0)
    (s : Fin ι.nsorts) : natCode.{u} E η ls s ∈ VC E 1 :=
  mkCodeC_mem E (wcar_mem s 0) (sat_NRel E η ls s)

theorem nrel_grel {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (A : CanNatAtoms E ε η η) (hNb : NatBlock (E.get η).block) (ls : Fin ι.nlevels → Level 0)
    (vps : Fin ι.nparams → ZFSet.{u}) {s : Fin ι.nsorts} {z : ZFSet.{u}} {r : CR ζ}
    (h : NRel E η ls s z r) : GRel E ε η ls vps s z r := by
  induction h with
  | mk s c vrec T t ps₀ fds₀ rfds₀ hty hT ht hw _ ih =>
    have e := A.ctor s c ls vps (fun f => absurd (f.isLt.trans_eq (hNb.noFields s c)) (Nat.not_lt_zero _))
      vrec
    rw [← e]
    refine .mk s c _ vrec T t ps₀ fds₀ rfds₀ hty hT ht
      (fun f => absurd (f.isLt.trans_eq (hNb.noFields s c)) (Nat.not_lt_zero _))
      (fun f => absurd (f.isLt.trans_eq (hNb.noFields s c)) (Nat.not_lt_zero _))
      (fun f => ?_) ih
    rw [rfcode_nat A hNb ls s c vps _ f]
    refine ⟨?_, 1, natCode_mem_VC η ls _⟩
    rw [natCode, fst_mkCodeC, mem_wcar]
    exact hw f

theorem grel_nrel {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (A : CanNatAtoms E ε η η) (hNb : NatBlock (E.get η).block) (ls : Fin ι.nlevels → Level 0)
    (vps : Fin ι.nparams → ZFSet.{u}) {s : Fin ι.nsorts} {z : ZFSet.{u}} {r : CR ζ}
    (h : GRel E ε η ls vps s z r) : NRel E η ls s z r := by
  induction h with
  | mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht _ _ hrV _ ih =>
    rw [A.ctor]
    refine .mk s c vrec T t ps₀ fds₀ rfds₀ hty hT ht (fun f => ?_) ih
    have h := (hrV f).1
    rwa [rfcode_nat A hNb ls s c vps vfds f, natCode, fst_mkCodeC, mem_wcar] at h

/-- **The sorts of a `NatBlock` denote glued codes**: `NRel` is `GRel` without ordinary fields. -/
theorem glueAtoms_nat {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (A : CanNatAtoms E ε η η) (hNb : NatBlock (E.get η).block) : GlueAtoms E ε ι η := by
  intro ls s vps vis
  rw [A.ind]
  unfold gcode natCode
  rw [fst_mkCodeC]
  exact mkCodeC_congr fun z _ r => ⟨nrel_grel A hNb ls vps, grel_nrel A hNb ls vps⟩

/-- **The glued model of a `DEQN` environment** (definitions, `Eq`, quotients, enumerations):
the atoms exist, the rules hold, the enumerations denote glued codes, and every closed term
`t : A` gives the realizer `(A, t)` of `⟦t⟧` at `⟦A⟧`. No hypothesis beyond `DEQN E` and
`EnvWF E`. -/
theorem can_closed_deqn (hD : DEQN E) (hE : EnvWF E) :
    ∃ ε : Atom ζ 0 → ZFSet.{u}, ZRules (canZ E) E ε ![] ∧ CEQModel E (𝟙 E.as) ε ∧
      GlueBlocksNE E ε ∧
      ∀ {t A : Expr ζ 0 0}, E[.nil] ⊢ t : A → RelC (cden E ε ![] A) (cden E ε ![] t) (A, t) := by
  obtain ⟨ε, hM, hN⟩ := ceq_modelN (E := E) hD (𝟙 E.as)
  have decls := ceq_declsN hM hN hD hE (𝟙 E.as)
  rw [atoms_map_id] at decls
  have hrule : ZRules (canZ E) E ε ![] := ceq_zrulesN hD hM hN (fun η ls => decls _ _ η ls)
  have hA : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), ι ≠ Eq.sig → CanNatAtoms E ε η η :=
    fun η hne => by
      have := hN η hne
      rwa [head_map_id' (E := E)] at this
  have hG : GlueBlocksNE E ε :=
    ⟨fun η hne => glueAtoms_nat (hA η hne) (hD.natBlock η hne),
      fun η hne ls => glueFib_noIdx E ε η ls (hD.natBlock η hne).noIdx,
      fun η hne ls => motiveLaw_noIdx E ε η ls (hD.natBlock η hne).noIdx⟩
  exact ⟨ε, hrule, hM, hG, fun ht => can_closed_deqg hrule hE hM hD.toG hG ht⟩

/-- **Head canonicity for `DEQN` environments** (no hypothesis): a closed term of an enumeration
type (`Bool`, …) is `≡` to one of its constructors. -/
theorem can_head_deqn (hD : DEQN E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) :
    ∃ (c : Fin (ι.nctors s)) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0),
      E[.nil] ⊢ t ≡ .ctor η s c ls ps₀ fds₀ rfds₀ : .ind η s ls ps is := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deqn.{0} hD hE
  exact can_head_deqg hrule hE hM hD.toG hG hne ht

/-- **Canonicity at `NatBlock` types for `DEQN` environments** (no hypothesis): a closed term of
a sort of a `NatBlock` (`Nat`, …) is `≡` to a first-order value (a hereditary constructor term,
for `Nat` a numeral `succ (… (succ zero))`) with the same denotation. -/
theorem can_closed_firstorder_deqn (hD : DEQN E) (hE : EnvWF E) {ι : IndSig}
    {η : Head ζ (.inductive ι)} (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) :
    ∃ v, FOVal v ∧ E[.nil] ⊢ t ≡ v : .ind η s ls ps is := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deqn.{0} hD hE
  have hNb := hD.natBlock η hne
  have hA : FOCode E ε (cden E ε ![] (.ind η s ls ps is)) :=
    foCode_of_noFields (hG.atoms η hne) hNb.noFields ls s _ _
  obtain ⟨v, hv, hd, -⟩ := can_closed_firstorder_deqg hrule hE hM hD.toG hG ht hA
  exact ⟨v, hv, hd⟩

/-- **Consistency for `DEQN` environments** (no hypothesis): no closed term of an empty
enumeration. -/
theorem can_empty_deqn (hD : DEQN E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} (hs : ι.nctors s = 0) {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) : False := by
  obtain ⟨c, -⟩ := can_head_deqn hD hE hne ht
  exact absurd (c.isLt.trans_eq hs) (Nat.not_lt_zero _)

end NaturalModel.Can
