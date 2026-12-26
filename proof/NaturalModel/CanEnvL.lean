import NaturalModel.CanNatG
import NaturalModel.CanEnvP

open Metalean.OldSet

/-!
# Environments with polymorphic blocks — the glued model

`DEQL`: definitions, `Eq` blocks, quotients, enumeration blocks, `FBlock`s, `GBlock`s
(polymorphic fields: `List α`, `Prod α β`, `Option α`, `Sum α β`) and `PBlock`s. The fresh atoms
of a block are the `GBlock` atoms if its level is never `0` and some field is a parameter
(`VarF`), the `FBlock` atoms if its level is never `0` otherwise, the `PBlock` atoms if its level
is always `0`, and the enumeration atoms otherwise. The ordinary fields of `FBlock`s and `GBlock`s
must not be sorts of blocks with parameter fields (`SideOK`), since only the other carriers are
sets of numerals. Canonicity holds without hypotheses (`can_closed_deql`, `can_head_deql`,
`can_empty_deql`).
-/

namespace NaturalModel.Can

open CategoryTheory Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- Some ordinary field is a parameter. -/
def VarF {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) : Prop :=
  ∃ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields) (p : Fin ι.nparams),
    ((I.ctors s c).ordinary f).type = .var (Fin.castAdd f.val p)

theorem expr_map_var_iff {ζ₁ ζ₂ : Sigs} {ℓ n : Nat} (pre : ζ₁ ⟶ ζ₂) (e : Expr ζ₁ ℓ n) (v : Fin n) :
    e.map pre = .var v ↔ e = .var v := by
  constructor
  · intro h
    cases e <;> simp [Expr.map] at h ⊢
    exact h
  · intro h
    subst h
    rfl

theorem expr_map_ind_inv {ζ₁ ζ₂ : Sigs} {ℓ n : Nat} (pre : ζ₁ ⟶ ζ₂) (e : Expr ζ₁ ℓ n) {ι : IndSig}
    (η : Head ζ₂ (.inductive ι)) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₂ ℓ n) (is : Fin (ι.nindices s) → Expr ζ₂ ℓ n)
    (h : e.map pre = .ind η s ls ps is) :
    ∃ (η₀ : Head ζ₁ (.inductive ι)) (ps₀ : Fin ι.nparams → Expr ζ₁ ℓ n)
      (is₀ : Fin (ι.nindices s) → Expr ζ₁ ℓ n), e = .ind η₀ s ls ps₀ is₀ ∧ η₀.map pre = η := by
  cases e with
  | ind η₀ s₀ ls₀ ps₀ is₀ =>
    simp [Expr.map] at h
    obtain ⟨rfl, h1, h2, h3, -, -⟩ := h
    cases eq_of_heq h2
    cases eq_of_heq h3
    exact ⟨η₀, ps₀, is₀, rfl, eq_of_heq h1⟩
  | _ => simp [Expr.map] at h

theorem varF_map_iff {ζ₁ ζ₂ : Sigs} {ι : IndSig} {I : Inductive ζ₁ ι} (pre : ζ₁ ⟶ ζ₂) :
    VarF (I.map pre) ↔ VarF I := by
  constructor
  · rintro ⟨s, c, f, p, h⟩
    exact ⟨s, c, f, p, (expr_map_var_iff pre _ _).mp h⟩
  · rintro ⟨s, c, f, p, h⟩
    exact ⟨s, c, f, p, (expr_map_var_iff pre _ _).mpr h⟩

theorem varF_there {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} (entry : Entry ζ₀ sig) {ι : IndSig}
    (η : Head ζ₀ (.inductive ι)) :
    VarF ((E'.snoc entry).get (Head.there η)).block ↔ VarF (E'.get η).block := by
  show VarF ((_ : Entry _ _).map _).block ↔ _
  rw [Entry.block_map]
  exact varF_map_iff _

theorem varF_here {ζ₀ : Sigs} {E' : Env ζ₀} {ι : IndSig} (I : Inductive ζ₀ ι) :
    VarF ((E'.snoc (.inductive I)).get Head.here).block ↔ VarF I := by
  show VarF ((Entry.inductive _).map _).block ↔ _
  rw [Entry.block_map]
  exact varF_map_iff _

theorem GBlock.map {ζ₁ ζ₂ : Sigs} {ι : IndSig} {I : Inductive ζ₁ ι} (h : GBlock I) (pre : ζ₁ ⟶ ζ₂) :
    GBlock (I.map pre) where
  noIdx := h.noIdx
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

theorem GBlock.toF {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι} (h : GBlock I) (hv : ¬ VarF I) :
    FBlock I where
  noIdx := h.noIdx
  arity0 := h.arity0
  large := h.large
  fieldInd s c f :=
    (h.fieldKind s c f).resolve_left fun ⟨p, _, hty, _⟩ => hv ⟨s, c, f, p, hty⟩

theorem FBlock.not_varF {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι} (h : FBlock I) : ¬ VarF I := by
  rintro ⟨s, c, f, p, hty⟩
  obtain ⟨_, _, _, _, _, _, _, hty'⟩ := h.fieldInd s c f
  rw [hty'] at hty
  cases hty

theorem EnumBlock.not_varF {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι} (h : EnumBlock I) :
    ¬ VarF I := by
  rintro ⟨s, c, f, p, -⟩
  exact absurd (f.isLt.trans_eq (h.noFields s c)) (Nat.not_lt_zero _)

/-- The ordinary fields that are sorts of blocks are sorts of blocks without parameter fields. -/
def SideOK {ζ : Sigs} (E : Env ζ) {ι : IndSig} (I : Inductive ζ ι) : Prop :=
  ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields) {ι' : IndSig}
    (η' : Head ζ (.inductive ι')) (s' : Fin ι'.nsorts) (ls' : Fin ι'.nlevels → Level ι.nlevels)
    (ps' : Fin ι'.nparams → Expr ζ ι.nlevels (ι.nparams + f.val))
    (is' : Fin (ι'.nindices s') → Expr ζ ι.nlevels (ι.nparams + f.val)),
    ((I.ctors s c).ordinary f).type = .ind η' s' ls' ps' is' → ¬ VarF (E.get η').block

theorem sideOK_step {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} (entry : Entry ζ₀ sig) {ι : IndSig}
    {I : Inductive ζ₀ ι} (h : SideOK E' I) : SideOK (E'.snoc entry) (I.map (stepS ζ₀ sig)) := by
  intro s c f ι' η'' s' ls' ps' is' hty
  obtain ⟨η₀, ps₀, is₀, hty₀, hη⟩ := expr_map_ind_inv (stepS ζ₀ sig) _ η'' s' ls' ps' is' hty
  subst hη
  have := h s c f η₀ s' ls' ps₀ is₀ hty₀
  exact fun hv => this ((varF_there entry η₀).mp hv)

/-- Definitions, `Eq` blocks, quotients, enumeration blocks, `FBlock`s, `GBlock`s, `PBlock`s. -/
inductive DEQL : {ζ : Sigs} → Env ζ → Prop
  | nil : DEQL .nil
  | def {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t e : Expr ζ ℓ 0} : DEQL E → DEQL (E.snoc (.def t e))
  | eq {ζ : Sigs} {E : Env ζ} : DEQL E → DEQL (E.snoc (.inductive Eq.block))
  | quot {ζ : Sigs} {E : Env ζ} (η : Head ζ (.inductive Eq.sig)) : DEQL E → DEQL (E.snoc (.quot η))
  | enum {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hEn : EnumBlock I) : DEQL E → DEQL (E.snoc (.inductive I))
  | fblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hF : FBlock I) (hside : SideOK E I) : DEQL E → DEQL (E.snoc (.inductive I))
  | gblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hG : GBlock I) (hside : SideOK E I) : DEQL E → DEQL (E.snoc (.inductive I))
  | pblock {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (hne : ι ≠ Eq.sig)
      (hP : PBlock (ZOK E) I) : DEQL E → DEQL (E.snoc (.inductive I))

namespace DEQL

variable {ζ : Sigs} {E : Env ζ}

theorem toG (h : DEQL E) : DEQG E := by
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
theorem kindBlock (h : DEQL E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) :
    FBlock (E.get η).block ∨ GBlock (E.get η).block ∨ EnumBlock (E.get η).block ∨
      PBlock (ZOK E) (E.get η).block := by
  induction h with
  | nil => nomatch η
  | @«def» ζ' E' ℓ t e _ ih => cases η with
    | there η =>
      rw [blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _) (fun h => h.map _ fun _ _ h => zok_step _ h)))
  | @eq ζ' E' _ ih => cases η with
    | here => exact absurd rfl hne
    | there η =>
      rw [blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _) (fun h => h.map _ fun _ _ h => zok_step _ h)))
  | @quot ζ' E' η₀ _ ih => cases η with
    | there η =>
      rw [blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _) (fun h => h.map _ fun _ _ h => zok_step _ h)))
  | @enum ζ' E' ι' I' _ hEn _ ih => cases η with
    | here => rw [blk_here]; exact .inr (.inr (.inl (hEn.map _)))
    | there η =>
      rw [blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _) (fun h => h.map _ fun _ _ h => zok_step _ h)))
  | @fblock ζ' E' ι' I' _ hF _ _ ih => cases η with
    | here => rw [blk_here]; exact .inl (hF.map _)
    | there η =>
      rw [blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _) (fun h => h.map _ fun _ _ h => zok_step _ h)))
  | @gblock ζ' E' ι' I' _ hG _ _ ih => cases η with
    | here => rw [blk_here]; exact .inr (.inl (hG.map _))
    | there η =>
      rw [blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _) (fun h => h.map _ fun _ _ h => zok_step _ h)))
  | @pblock ζ' E' ι' I' _ hP _ ih => cases η with
    | here => rw [blk_here]; exact .inr (.inr (.inr (hP.map _ fun _ _ h => zok_step _ h)))
    | there η =>
      rw [blk_there]
      exact (ih η).imp (·.map _) (Or.imp (·.map _) (Or.imp (·.map _) (fun h => h.map _ fun _ _ h => zok_step _ h)))

/-- The side condition of the blocks with numeral or tuple carriers. -/
theorem sideOK (h : DEQL E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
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

theorem fblock_of (h : DEQL E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : LgB (E.get η).block) (hv : ¬ VarF (E.get η).block) : FBlock (E.get η).block := by
  rcases h.kindBlock η hne with hF | hG | hEn | hP
  · exact hF
  · exact hG.toF hv
  · exact hEn.toF hl
  · exact absurd hl (lg_not_of_zero hP.zero)

theorem gblock_of (h : DEQL E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : LgB (E.get η).block) (hv : VarF (E.get η).block) : GBlock (E.get η).block := by
  rcases h.kindBlock η hne with hF | hG | hEn | hP
  · exact absurd hv hF.not_varF
  · exact hG
  · exact absurd hv hEn.not_varF
  · exact absurd hl (lg_not_of_zero hP.zero)

theorem pblock_of (h : DEQL E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hz : ZeroB (E.get η).block) : PBlock (ZOK E) (E.get η).block := by
  rcases h.kindBlock η hne with hF | hG | hEn | hP
  · exact absurd hF.large (lg_not_of_zero hz)
  · exact absurd hG.large (lg_not_of_zero hz)
  · exact hEn.toP hz
  · exact hP

theorem enumBlock_of (h : DEQL E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig)
    (hl : ¬ LgB (E.get η).block) (hz : ¬ ZeroB (E.get η).block) : EnumBlock (E.get η).block := by
  rcases h.kindBlock η hne with hF | hG | hEn | hP
  · exact absurd hF.large hl
  · exact absurd hG.large hl
  · exact hEn
  · exact absurd hP.zero hz

theorem noIdx (h : DEQL E) {ι : IndSig} (η : Head ζ (.inductive ι)) (hne : ι ≠ Eq.sig) :
    ∀ s, ι.nindices s = 0 := by
  rcases h.kindBlock η hne with hF | hG | hEn | hP
  · exact hF.noIdx
  · exact hG.noIdx
  · exact hEn.noIdx
  · exact hP.noIdx

end DEQL

variable {ζ : Sigs} {E : Env ζ}

open Classical in
theorem xofB_map {ζ₁ ζ₂ : Sigs} {ι : IndSig} (I : Inductive ζ₁ ι) (pre : ζ₁ ⟶ ζ₂)
    (vps : Fin ι.nparams → ZFSet.{u}) : XofB (I.map pre) vps = XofB I vps := by
  unfold XofB
  congr 1
  congr 1
  congr 1
  funext p
  refine if_congr ?_ rfl rfl
  exact exists_congr fun s => exists_congr fun c => exists_congr fun f => expr_map_var_iff pre _ _

open Classical in
/-- The fresh atoms of a block. -/
noncomputable def freshLC {ζ₀ : Sigs} {ι : IndSig} (b₁ b₂ b₃ : Prop) (ε' : Atom ζ₀ 0 → ZFSet.{u})
    (I : Inductive ζ₀ ι) (P : ζ₀.snoc (.inductive ι) ⟶ ζ) :
    Atom (ζ₀.snoc (.inductive ι)) 0 → ZFSet.{u}
  | .ind .here s ls vps _ =>
    if b₁ then gcodeG E (Head.here.map P) ls (KofB E I ε' ls vps) (XofB I vps) s
    else if b₂ then fcodeN E (Head.here.map P) ls (KofB E I ε' ls vps) s
    else if b₃ then pcode E (Head.here.map P) ls (KofB E I ε' ls vps) s
    else enumCode E (Head.here.map P) ls s
  | .ctor .here _ c _ _ vfds vrec =>
    if b₁ then gnode c.val vfds vrec else if b₂ then fnode c.val vfds vrec
    else if b₃ then ∅ else SetModel.numeral c.val
  | .recr .here s ls _ vps _ vmins _ vmaj =>
    if b₁ then grecv (KofB E I ε' ls vps) vmins s vmaj
    else if b₂ then frecv (KofB E I ε' ls vps) vmins s vmaj
    else if b₃ then precv (KofB E I ε' ls vps) vmins s vmaj else esel s vmins vmaj
  | _ => ∅

theorem old_gAtomsC {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} {entry : Entry ζ₀ sig}
    {ε' : Atom ζ₀ 0 → ZFSet.{u}} {fresh : Atom (ζ₀.snoc sig) 0 → ZFSet.{u}} {ι : IndSig}
    {η : Head ζ₀ (.inductive ι)} {ηr : Head ζ (.inductive ι)} (A : CanGAtoms E E' ε' η ηr) :
    CanGAtoms E (E'.snoc entry) (atomBelow ε' fresh) (Head.there η) ηr where
  ind s ls vps vis := by
    rw [DEQL.blk_there, kofB_map _ _ (atomBelow.map ε' fresh), xofB_map]
    exact (congrFun (atomBelow.map ε' fresh) (.ind η s ls vps vis)).trans (A.ind s ls vps vis)
  ctor s c ls vps vfds vrec :=
    (congrFun (atomBelow.map ε' fresh) (.ctor η s c ls vps vfds vrec)).trans
      (A.ctor s c ls vps vfds vrec)
  recr s ls l vps vms vmins vis vmaj := by
    rw [DEQL.blk_there, kofB_map _ _ (atomBelow.map ε' fresh)]
    exact (congrFun (atomBelow.map ε' fresh) (.recr η s ls l vps vms vmins vis vmaj)).trans
      (A.recr s ls l vps vms vmins vis vmaj)

theorem old_lAll {ζ₀ : Sigs} {E' : Env ζ₀} {sig : Sig} {entry : Entry ζ₀ sig}
    {ε' : Atom ζ₀ 0 → ZFSet.{u}} {fresh : Atom (ζ₀.snoc sig) 0 → ZFSet.{u}} {ι : IndSig}
    {η : Head ζ₀ (.inductive ι)} {ηr : Head ζ (.inductive ι)}
    (h : (LgB (E'.get η).block ∧ VarF (E'.get η).block → CanGAtoms E E' ε' η ηr) ∧
      (LgB (E'.get η).block ∧ ¬ VarF (E'.get η).block → CanFAtoms E E' ε' η ηr) ∧
      (ZeroB (E'.get η).block → CanPAtoms E E' ε' η ηr) ∧
      (¬ LgB (E'.get η).block → ¬ ZeroB (E'.get η).block → CanEnumAtoms E ε' η ηr)) :
    (LgB ((E'.snoc entry).get (Head.there η)).block ∧ VarF ((E'.snoc entry).get (Head.there η)).block →
        CanGAtoms E (E'.snoc entry) (atomBelow ε' fresh) (Head.there η) ηr) ∧
      (LgB ((E'.snoc entry).get (Head.there η)).block ∧
          ¬ VarF ((E'.snoc entry).get (Head.there η)).block →
        CanFAtoms E (E'.snoc entry) (atomBelow ε' fresh) (Head.there η) ηr) ∧
      (ZeroB ((E'.snoc entry).get (Head.there η)).block →
        CanPAtoms E (E'.snoc entry) (atomBelow ε' fresh) (Head.there η) ηr) ∧
      (¬ LgB ((E'.snoc entry).get (Head.there η)).block →
        ¬ ZeroB ((E'.snoc entry).get (Head.there η)).block →
        CanEnumAtoms E (atomBelow ε' fresh) (η.map (stepS ζ₀ sig)) ηr) :=
  ⟨fun h' => old_gAtomsC (h.1 ⟨(lgB_there entry η).mp h'.1, (varF_there entry η).mp h'.2⟩),
    fun h' => old_fAtomsC (h.2.1 ⟨(lgB_there entry η).mp h'.1, fun x => h'.2 ((varF_there entry η).mpr x)⟩),
    fun h' => old_pAtomsC (h.2.2.1 ((zeroB_there entry η).mp h')),
    fun h' h'' => old_enumAtomsC (h.2.2.2 (fun x => h' ((lgB_there entry η).mpr x))
      (fun x => h'' ((zeroB_there entry η).mpr x)))⟩

variable (E) in
/-- The non-`Eq` heads of a prefix denote the atoms of their images. -/
def LAtomsAll {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) :
    Prop :=
  ∀ {ι : IndSig} (η : Head ζ₁ (.inductive ι)), ι ≠ Eq.sig →
    (LgB (E₁.get η).block ∧ VarF (E₁.get η).block → CanGAtoms E E₁ ε₁ η (η.map pre.sigs)) ∧
      (LgB (E₁.get η).block ∧ ¬ VarF (E₁.get η).block → CanFAtoms E E₁ ε₁ η (η.map pre.sigs)) ∧
      (ZeroB (E₁.get η).block → CanPAtoms E E₁ ε₁ η (η.map pre.sigs)) ∧
      (¬ LgB (E₁.get η).block → ¬ ZeroB (E₁.get η).block → CanEnumAtoms E ε₁ η (η.map pre.sigs))

/-- **The atoms of every prefix exist.** -/
theorem ceq_modelL {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQL E₁) :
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

theorem LAtomsAll.restrict {ε : Atom ζ 0 → ZFSet.{u}} (hN : LAtomsAll E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E.as) :
    LAtomsAll E pre (ε ∘ Atom.map pre.sigs) := fun η hne => by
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
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h h2 => ?_⟩
  · have A := A.1 ⟨hb.mpr h.1, hv.mpr h.2⟩
    refine ⟨fun s ls vps vis => ?_, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => ?_⟩
    · have := A.ind s ls vps vis
      rw [block_map_get pre η, kofB_map _ _ hmap, xofB_map] at this
      exact this
    · have := A.recr s ls l vps vms vmins vis vmaj
      rw [block_map_get pre η, kofB_map _ _ hmap] at this
      exact this
  · have A := A.2.1 ⟨hb.mpr h.1, fun x => h.2 (hv.mp x)⟩
    refine ⟨fun s ls vps vis => ?_, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => ?_⟩
    · have := A.ind s ls vps vis
      rw [block_map_get pre η, kofB_map _ _ hmap] at this
      exact this
    · have := A.recr s ls l vps vms vmins vis vmaj
      rw [block_map_get pre η, kofB_map _ _ hmap] at this
      exact this
  · have A := A.2.2.1 (hz.mpr h)
    refine ⟨fun s ls vps vis => ?_, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => ?_⟩
    · have := A.ind s ls vps vis
      rw [block_map_get pre η, kofB_map _ _ hmap] at this
      exact this
    · have := A.recr s ls l vps vms vmins vis vmaj
      rw [block_map_get pre η, kofB_map _ _ hmap] at this
      exact this
  · have A := A.2.2.2 (fun x => h (hb.mp x)) (fun x => h2 (hz.mp x))
    exact ⟨fun s ls vps vis => A.ind s ls vps vis, fun s c ls vps vfds vrec => A.ctor s c ls vps vfds vrec,
      fun s ls l vps vms vmins vis vmaj => A.recr s ls l vps vms vmins vis vmaj⟩

/-- The `.ind` field types of a block with level never `0` have numerals as elements. -/
theorem indLam_ofL {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hN : LAtomsAll E pre ε₁) (hD : DEQL E₁) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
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

theorem fLam_ofL {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hN : LAtomsAll E pre ε₁) (hD : DEQL E₁) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    (hne : ι ≠ Eq.sig) (hl : LgB (E₁.get η).block) (hF : FBlock (E₁.get η).block)
    (ls : Fin ι.nlevels → Level 0) :
    ∀ (vps : Fin ι.nparams → ZFSet.{u}) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
      (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (f : Fin (ι.ctors s c).nfields),
      ∀ z ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c vfds f), z ∈ Lam.{u} := by
  intro vps s c vfds f
  obtain ⟨ι', η', s', ls', ps', is', hne', hty⟩ := hF.fieldInd s c f
  exact indLam_ofL hN hD hne hl ls s c f η' s' ls' ps' is' hne' hty vps vfds

theorem hXK_ofL {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hN : LAtomsAll E pre ε₁) (hD : DEQL E₁) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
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
    exact mem_union.mpr (.inl (indLam_ofL hN hD hne hl ls s c f η' s' ls' ps' is' hne' hty vps w z hz))

/-- The environment's rules for a prefix, from the memberships of its constants. -/
theorem ceq_zrulesL {ζ₁ : Sigs} {E₁ : Env ζ₁} {pre : E₁.as ⟶ E.as} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    (hD : DEQL E₁) (hM : CEQModel E pre ε₁) (hN : LAtomsAll E pre ε₁)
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
      · by_cases hv : VarF (E₁.get η).block
        · exact zindRules_G ((hN η hι).1 ⟨hn, hv⟩) (hD.gblock_of η hι hn hv) ls
            (hXK_ofL hN hD hι hn (hD.gblock_of η hι hn hv) ls)
        · exact zindRules_F ((hN η hι).2.1 ⟨hn, hv⟩) (hD.fblock_of η hι hn hv) ls
            (fLam_ofL hN hD hι hn (hD.fblock_of η hι hn hv) ls)
      · by_cases hz : ZeroB (E₁.get η).block
        · refine zindRules_P ((hN η hι).2.2.1 hz) (hD.pblock_of η hι hz) ls ?_
          rintro ι' η' ⟨hz', hne'⟩ s' ls' vps vis x hx y hy
          rw [((hN η' hne').2.2.1 hz').ind, pcode, fst_mkCodeC, mem_pcar] at hx hy
          exact hx.1.trans hy.1.symm
        · exact zindRules_enum ((hN η hι).2.2.2 hn hz) (hD.enumBlock_of η hι hn hz) ls
  quotientRules _ := fun η => zquotRules_can (hM.quotAtoms η)
  delta := fun {n γ nl η ls} _ => by
    refine ⟨?_, ?_⟩
    · show ε₁ (.const η ls) = _
      rw [hM.unfolds, zden_wkClosed]
    · show ε₁ (.const η ls) ∈ fst (zden (canZ E) ε₁ ![] γ (E₁.get η).constType{ls}.wkClosed)
      rw [zden_wkClosed]
      exact G η ls

/-- **The constants of every prefix denote elements of their types.** -/
theorem ceq_declsL {ε : Atom ζ 0 → ZFSet.{u}} (hM : CEQModel E (𝟙 E.as) ε) (hN : LAtomsAll E (𝟙 E.as) ε)
    {ζ₁ : Sigs} {E₁ : Env ζ₁} (hD : DEQL E₁) (hE : EnvWF E₁) :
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
    have hrule' := ceq_zrulesL hD' (hM.restrict _) (hN.restrict _) (fun η ls => G' _ _ η ls)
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
  | @fblock ζ' E' ι' I' _ _ _ hD' ih =>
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
  | @gblock ζ' E' ι' I' _ _ _ hD' ih =>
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

theorem rfcode_G {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (A : CanGAtoms E E ε η η) (hG : GBlock (E.get η).block) (ls : Fin ι.nlevels → Level 0)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vps : Fin ι.nparams → ZFSet.{u})
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (f : Fin (ι.ctors s c).nrecFields) :
    rfcode E ε η ls s c vps vfds f =
      gcodeG E η ls (KofB E (E.get η).block ε ls vps) (XofB (E.get η).block vps)
        ((ι.ctors s c).recursiveTarget f) := by
  unfold rfcode Ctor.recursiveFieldExpr
  obtain ⟨vis, e⟩ := NaturalModel.Asm.IndB.zden_instantiatedType_arity0 (Z := canZ E) (ε := ε)
    (((E.get η).block.ctors s c).recursive f) (hG.arity0 s c f) η ls
    (gvL ι.nparams (ι.ctors s c).nfields)
    (Fin.append (gvL ι.nparams (ι.ctors s c).nfields) (gvR ι.nparams (ι.ctors s c).nfields))
    (Fin.append vps vfds)
  rw [e, A.ind]
  have : (fun p => zden (canZ E) ε ![] (Fin.append vps vfds) (gvL ι.nparams (ι.ctors s c).nfields p)) =
      vps := funext fun p => by simp
  rw [this]

theorem grelG_grel {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (A : CanGAtoms E E ε η η) (hG : GBlock (E.get η).block) (ls : Fin ι.nlevels → Level 0)
    (vps : Fin ι.nparams → ZFSet.{u}) {s : Fin ι.nsorts} {z : ZFSet.{u}} {r : CR ζ}
    (h : GRelG E η ls (KofB E (E.get η).block ε ls vps) (XofB (E.get η).block vps) s z r) :
    GRel E ε η ls vps s z r := by
  induction h with
  | mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf hw hS _ ih =>
    rw [← A.ctor s c ls vps vfds vrec]
    refine .mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf (fun f => ?_) ih
    rw [rfcode_G A hG ls s c vps vfds f]
    obtain ⟨l, hl⟩ := hS f
    refine ⟨?_, l, mkCodeC_mem E hl (sat_GRelG E η ls _ _ _)⟩
    rw [gcodeG, fst_mkCodeC]
    exact hw f

theorem grel_grelG {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (A : CanGAtoms E E ε η η) (hG : GBlock (E.get η).block) (ls : Fin ι.nlevels → Level 0)
    (vps : Fin ι.nparams → ZFSet.{u}) {s : Fin ι.nsorts} {z : ZFSet.{u}} {r : CR ζ}
    (h : GRel E ε η ls vps s z r) :
    GRelG E η ls (KofB E (E.get η).block ε ls vps) (XofB (E.get η).block vps) s z r := by
  induction h with
  | mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf hrV _ ih =>
    rw [A.ctor]
    refine .mk s c vfds vrec T t ps₀ fds₀ rfds₀ hty hT ht hfV hf (fun f => ?_) (fun f => ?_) ih
    · have h := (hrV f).1
      rwa [rfcode_G A hG ls s c vps vfds f, gcodeG, fst_mkCodeC] at h
    · obtain ⟨l, hl⟩ := (hrV f).2
      have h := fst_mem_of_mem_VC E hl
      rw [rfcode_G A hG ls s c vps vfds f, gcodeG, fst_mkCodeC] at h
      exact ⟨l, h⟩

/-- **The sorts of a `GBlock` denote glued codes**: `GRelG` is `GRel`. -/
theorem glueAtoms_G {ε : Atom ζ 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (A : CanGAtoms E E ε η η) (hG : GBlock (E.get η).block) : GlueAtoms E ε ι η := by
  intro ls s vps vis
  rw [A.ind]
  unfold gcode gcodeG
  rw [fst_mkCodeC]
  exact mkCodeC_congr fun z _ r => ⟨grelG_grel A hG ls vps, grel_grelG A hG ls vps⟩

/-- **The glued model of a `DEQL` environment**: the atoms exist, the rules hold, the blocks
denote glued codes, and every closed term `t : A` gives the realizer `(A, t)` of `⟦t⟧` at `⟦A⟧`.
No hypothesis beyond `DEQL E` and `EnvWF E`. -/
theorem can_closed_deql (hD : DEQL E) (hE : EnvWF E) :
    ∃ ε : Atom ζ 0 → ZFSet.{u}, ZRules (canZ E) E ε ![] ∧ CEQModel E (𝟙 E.as) ε ∧
      GlueBlocksNE E ε ∧
      ∀ {t A : Expr ζ 0 0}, E[.nil] ⊢ t : A → RelC (cden E ε ![] A) (cden E ε ![] t) (A, t) := by
  obtain ⟨ε, hM, hN⟩ := ceq_modelL (E := E) hD (𝟙 E.as)
  have decls := ceq_declsL hM hN hD hE (𝟙 E.as)
  rw [atoms_map_id] at decls
  have hrule : ZRules (canZ E) E ε ![] := ceq_zrulesL hD hM hN (fun η ls => decls _ _ η ls)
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
              (fun ls => fLam_ofL hN hD hne hn (hD.fblock_of η hne hn hv) ls)
        · by_cases hz : ZeroB (E.get η).block
          · exact glueAtoms_P ((hA η hne).2.2.1 hz) (hD.pblock_of η hne hz)
          · exact glueAtoms_enum ((hA η hne).2.2.2 hn hz) (hD.enumBlock_of η hne hn hz),
      fun η hne ls => glueFib_noIdx E ε η ls (hD.noIdx η hne),
      fun η hne ls => motiveLaw_noIdx E ε η ls (hD.noIdx η hne)⟩
  exact ⟨ε, hrule, hM, hG, fun ht => can_closed_deqg hrule hE hM hD.toG hG ht⟩

/-- **Head canonicity for `DEQL` environments** (no hypothesis): a closed term of a sort of a
non-`Eq` block (`List α`, `Prod α β`, … at closed parameters) is `≡` to a constructor. -/
theorem can_head_deql (hD : DEQL E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) :
    ∃ (c : Fin (ι.nctors s)) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0),
      E[.nil] ⊢ t ≡ .ctor η s c ls ps₀ fds₀ rfds₀ : .ind η s ls ps is := by
  obtain ⟨ε, hrule, hM, hG, -⟩ := can_closed_deql.{0} hD hE
  exact can_head_deqg hrule hE hM hD.toG hG hne ht

/-- **Consistency for `DEQL` environments** (no hypothesis). -/
theorem can_empty_deql (hD : DEQL E) (hE : EnvWF E) {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hne : ι ≠ Eq.sig) {s : Fin ι.nsorts} (hs : ι.nctors s = 0) {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 0} {is : Fin (ι.nindices s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : .ind η s ls ps is) : False := by
  obtain ⟨c, -⟩ := can_head_deql hD hE hne ht
  exact absurd (c.isLt.trans_eq hs) (Nat.not_lt_zero _)

/-- **Reflection of closed equality proofs over a `DEQL` environment**:
a closed `h : @Eq B a b` gives `a ≡ b : B`. -/
theorem can_eq_reflect_deql (hD : DEQL E) (hE : EnvWF E) {η : Head ζ (.inductive Eq.sig)}
    {l : Level 0} {B a b h : Expr ζ 0 0} (hh : E[.nil] ⊢ h : eqTy η l B a b)
    (ha : E[.nil] ⊢ a : B) : E[.nil] ⊢ a ≡ b : B := by
  obtain ⟨ε, -, hM, -, hcl⟩ := can_closed_deql.{0} hD hE
  have r := hcl hh
  have A := hM.eqAtoms η
  change RelC (ε (.ind η 0 ![l] _ _)) _ _ at r
  rw [A.ind, eqCodeC, relC_mkCodeC] at r
  obtain ⟨-, -, l', B₀, a₀, b₀, hT, hab⟩ := r
  obtain ⟨k, hk⟩ := hh.regular
  exact eq_reflect_core hE hk hT hab ha

/-- **Closed elements of quotients over a `DEQL` environment are classes**: a closed
`q : Quot r` (without `Quot.sound` in the environment) is `≡ Quot.mk r a` for a closed `a`. -/
theorem can_quot_deql (hD : DEQL E) (hE : EnvWF E) {η : Head ζ .quot} {l : Level 0}
    {α r q : Expr ζ 0 0} (hq : E[.nil] ⊢ q : .quot η l α r) :
    ∃ a, E[.nil] ⊢ a : α ∧ E[.nil] ⊢ q ≡ .quotMk η l α r a : .quot η l α r := by
  obtain ⟨ε, hrule, hM, -, hcl⟩ := can_closed_deql.{0} hD hE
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
