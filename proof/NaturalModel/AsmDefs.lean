import NaturalModel.AsmEnv
import MetaleanExt.Compat.OldSet.SetSemantics.Consistency.Environment

open Metalean.OldSet

/-!
# Environments of definitions: constants are realised by the erasure of their bodies

For an environment whose declarations are all definitions (`DefsOnly`), with atoms interpreting
each constant by the denotation of its body in the assembly model and erasure parameters erasing
each constant to the erasure of its body (`ADefModel`), the environment's rules `ZRules` and the
open cases `AOpen` hold (`defs_zrules`, `defs_aopen`), by induction over the environment: the body
of the last definition is typed in the prefix environment, where the fundamental lemma applies,
and the result is transported along the signature map (`rj_closed_map`).
-/

namespace NaturalModel.Asm

open CategoryTheory Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem
open NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- Environments of definitions only. -/
inductive DefsOnly : {ζ : Sigs} → Env ζ → Prop
  | nil : DefsOnly .nil
  | snoc {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {t e : Expr ζ ℓ 0} :
    DefsOnly E → DefsOnly (E.snoc (.def t e))

theorem DefsOnly.no_ind {ζ : Sigs} {E : Env ζ} (h : DefsOnly E) {ι : IndSig}
    (η : Head ζ (.inductive ι)) : False := by
  induction h with
  | nil => nomatch η
  | snoc _ ih => cases η with
    | there η => exact ih η

theorem DefsOnly.no_quot {ζ : Sigs} {E : Env ζ} (h : DefsOnly E) (η : Head ζ .quot) : False := by
  induction h with
  | nil => nomatch η
  | snoc _ ih => cases η with
    | there η => exact ih η

theorem DefsOnly.kind {ζ : Sigs} {E : Env ζ} (h : DefsOnly E) {kind : ConstKind} {nl : Nat}
    (η : Head ζ (.const kind nl)) : kind = .def := by
  induction h with
  | nil => nomatch η
  | snoc _ ih => cases η with
    | here => rfl
    | there η => exact ih η

theorem defValue_map {ζ₁ ζ₂ : Sigs} {nl : Nat} (entry : Entry ζ₁ (.const .def nl))
    (pre : ζ₁ ⟶ ζ₂) : (entry.map pre).defValue = entry.defValue.map pre := by
  cases entry; rfl

theorem constType_map {ζ₁ ζ₂ : Sigs} {kind : ConstKind} {nl : Nat}
    (entry : Entry ζ₁ (.const kind nl)) (pre : ζ₁ ⟶ ζ₂) :
    (entry.map pre).constType = entry.constType.map pre := by
  cases entry <;> rfl

variable (ρ : RParams)

/-- The atoms and erasure parameters of an environment of definitions: a constant denotes the
denotation of its body in the assembly model and is erased to the erasure of its body. -/
structure ADefModel {ζ : Sigs} (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ) :
    Prop where
  unfolds : ∀ {nl : Nat} (η : Head ζ (.const .def nl)) (ls : Fin nl → Level 0),
    ε (.const η ls) = zden (asmZ ρ) ε ![] ![] (E.get η).defValue{ls}
  erases : ∀ {nl : Nat} (η : Head ζ (.const .def nl)) (ls : Fin nl → Level 0),
    Ep.cst η = er Ep (E.get η).defValue{ls}

variable {ρ}

/-- The one-step signature map. -/
abbrev stepS (ζ : Sigs) (sig : Sig) : ζ ⟶ ζ.snoc sig := Sigs.Prefix.step Sigs.Prefix.refl

theorem atomsMap_comp {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) (ε : Atom ζ₂ 0 → ZFSet.{u}) :
    AtomsMap pre (ε ∘ Atom.map pre) ε := rfl

/-- Restriction of the model of an environment to its prefix. -/
theorem ADefModel.restrict {ζ : Sigs} {sig : Sig} {E : Env ζ} {entry : Entry ζ sig}
    {ε : Atom (ζ.snoc sig) 0 → ZFSet.{u}} {Ep : ErParams (ζ.snoc sig)}
    (h : ADefModel ρ (E.snoc entry) ε Ep) :
    ADefModel ρ E (ε ∘ Atom.map (stepS ζ sig)) (Ep.comap (stepS ζ sig)) where
  unfolds η ls := by
    have h1 := h.unfolds (η.map (stepS ζ sig)) ls
    show ε (.const (η.map (stepS ζ sig)) ls) = _
    rw [h1]
    show zden (asmZ ρ) ε ![] ![] ((E.get η).map (stepS ζ sig)).defValue{ls} = _
    rw [defValue_map, ← Expr.map_instL, zden_map _ (atomsMap_comp _ ε)]
  erases η ls := by
    show Ep.cst (η.map (stepS ζ sig)) = _
    rw [h.erases]
    show er Ep ((E.get η).map (stepS ζ sig)).defValue{ls} = _
    rw [defValue_map, ← Expr.map_instL, er_map]

theorem _root_.NaturalModel.SetModel.Real.ErParams.Closed.restrict {ζ₁ ζ₂ : Sigs} {Ep : ErParams ζ₂} (hc : Ep.Closed)
    (pre : ζ₁ ⟶ ζ₂) : (Ep.comap pre).Closed where
  cst η := hc.cst (η.map pre)
  ctor η := hc.ctor (η.map pre)
  recr η := hc.recr (η.map pre)

/-- **Transport of the realizability of closed terms along a signature map.** -/
theorem rj_closed_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ε : Atom ζ₂ 0 → ZFSet.{u}}
    {Ep : ErParams ζ₂} {t A : Expr ζ₁ 0 0}
    (h : RJ ρ (ε ∘ Atom.map pre) (Ep.comap pre) .nil t A) :
    RJ ρ ε Ep .nil (t.map pre) (A.map pre) := by
  intro γ _ σ hσ
  have ht := h γ (fun v => v.elim0) σ ⟨hσ.1, hσ.2.1, fun v => v.elim0⟩
  rw [aden, aden, zden_map _ (atomsMap_comp pre ε), zden_map _ (atomsMap_comp pre ε), er_map]
  exact ht

variable (ρ) in
/-- What the induction over an environment of definitions proves: constants denote elements of
their types, and bodies are realised. -/
structure DefsGood {ζ : Sigs} (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ) : Prop where
  decls : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) (ls : Fin nl → Level 0),
    ε (.const η ls) ∈ (asmZ ρ).car (zden (asmZ ρ) ε ![] ![] (E.get η).constType{ls})
  bodies : ∀ {nl : Nat} (η : Head ζ (.const .def nl)) (ls : Fin nl → Level 0),
    RJ ρ ε Ep .nil (E.get η).defValue{ls} (E.get η).constType{ls}

/-- The environment's rules for an environment of definitions. -/
theorem defs_zrules {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ}
    (hD : DefsOnly E) (hM : ADefModel ρ E ε Ep) (G : DefsGood ρ E ε Ep) :
    ZRules (asmZ ρ) E ε ![] where
  decls η ls := G.decls η ls
  inductiveRules _ := fun η => (hD.no_ind η).elim
  quotientRules _ := fun η => (hD.no_quot η).elim
  delta := fun {n γ nl η ls} _ => by
    refine ⟨?_, ?_⟩
    · show ε (.const η ls) = _
      rw [hM.unfolds, zden_wkClosed]
    · show ε (.const η ls) ∈ fst (zden (asmZ ρ) ε ![] γ (E.get η).constType{ls}.wkClosed)
      rw [zden_wkClosed]
      exact G.decls η ls

/-- The open cases for an environment of definitions. -/
theorem defs_aopen {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ}
    (hD : DefsOnly E) (hM : ADefModel ρ E ε Ep) (G : DefsGood ρ E ε Ep) (hE : EnvWF E)
    (hc : Ep.Closed) : AOpen ρ ε Ep E where
  const := fun {n nl kind Γ η ls l} _ => by
    have hk := hD.kind η
    subst hk
    have h := ar_const_def (defs_zrules hD hM G) hE hc (hM.erases η ls) (G.bodies η ls) Γ
    exact ⟨h, h⟩
  ctor := fun {_ _ _ η} => (hD.no_ind η).elim
  recr := fun {_ _ _ η} => (hD.no_ind η).elim
  quotMk := fun {_ _ η} => (hD.no_quot η).elim
  quotLift := fun {_ _ η} => (hD.no_quot η).elim
  quotInd := fun {_ _ η} => (hD.no_quot η).elim

/-- **The induction over an environment of definitions.** -/
theorem defs_good {ζ : Sigs} {E : Env ζ} (hD : DefsOnly E) (hE : EnvWF E) :
    ∀ (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ), ADefModel ρ E ε Ep → Ep.Closed →
      DefsGood ρ E ε Ep := by
  induction hD with
  | nil => exact fun _ _ _ _ => ⟨fun η => (nomatch η), fun η => (nomatch η)⟩
  | @snoc ζ' E' ℓ t e hD' ih =>
    intro ε Ep hM hc
    obtain _ | ⟨hE', hentry⟩ := hE
    have he : E'[.nil] ⊢ e : t := by cases hentry with | «def» _ h => exact h
    have hM' := hM.restrict
    have hc' := hc.restrict (stepS _ _)
    have G' := ih hE' _ _ hM' hc'
    have hrule' := defs_zrules hD' hM' G'
    have O' := defs_aopen hD' hM' G' hE' hc'
    -- the new body, at every level instance
    have hnew : ∀ ls : Fin ℓ → Level 0, RJ ρ ε Ep .nil (e.map (stepS _ _)){ls} (t.map (stepS _ _)){ls} := by
      intro ls
      have he' : E'[.nil] ⊢ e{ls} : t{ls} := Defeq.instLevel ls he
      have r := asm_fundamental_typing hrule' hE' hc' O' he'
      have r' := rj_closed_map (stepS _ _) r
      rwa [Expr.map_instL, Expr.map_instL] at r'
    have hmem : ∀ ls : Fin ℓ → Level 0,
        zden (asmZ ρ) ε ![] ![] (e.map (stepS _ _)){ls} ∈
          fst (zden (asmZ ρ) ε ![] ![] (t.map (stepS _ _)){ls}) := by
      intro ls
      have he' : E'[.nil] ⊢ e{ls} : t{ls} := Defeq.instLevel ls he
      have m := (zsoundness (asmZ ρ) hrule' hE' he' ![] zctx_nil).mem
      rw [← Expr.map_instL, ← Expr.map_instL, zden_map _ (atomsMap_comp _ ε),
        zden_map _ (atomsMap_comp _ ε)]
      exact m
    refine ⟨fun η ls => ?_, fun η ls => ?_⟩
    · cases η with
      | here =>
        show ε (.const .here ls) ∈ fst (zden (asmZ ρ) ε ![] ![] (t.map (stepS _ _)){ls})
        rw [hM.unfolds]
        exact hmem ls
      | there η =>
        show (ε ∘ Atom.map (stepS _ _)) (.const η ls) ∈
          fst (zden (asmZ ρ) ε ![] ![] ((E'.get η).map (stepS _ _)).constType{ls})
        rw [constType_map, ← Expr.map_instL, zden_map _ (atomsMap_comp _ ε)]
        exact G'.decls η ls
    · cases η with
      | here => exact hnew ls
      | there η =>
        show RJ ρ ε Ep .nil ((E'.get η).map (stepS _ _)).defValue{ls}
          ((E'.get η).map (stepS _ _)).constType{ls}
        rw [defValue_map, constType_map, ← Expr.map_instL, ← Expr.map_instL]
        exact rj_closed_map (stepS _ _) (G'.bodies η ls)

/-- **Closed terms over an environment of definitions are realised by their erasure**, given
only the model of the environment (`ADefModel`: constants denote and erase as their bodies). -/
theorem defs_closed {ζ : Sigs} {E : Env ζ} (hD : DefsOnly E) (hE : EnvWF E)
    {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ} (hM : ADefModel ρ E ε Ep) (hc : Ep.Closed)
    {t A : Expr ζ 0 0} (ht : E[.nil] ⊢ t : A) :
    CompF ρ (aden ρ ε ![] A) (aden ρ ε ![] t) (er Ep t) :=
  have G := defs_good hD hE ε Ep hM hc
  asm_closed (defs_zrules hD hM G) hE hc (defs_aopen hD hM G hE hc) ht

/-! ## The model of an environment of definitions exists -/

/-- The fresh atom of a definition: its constant denotes `F ls`. -/
noncomputable def freshDef {ζ : Sigs} {ℓ : Nat} (F : (Fin ℓ → Level 0) → ZFSet.{u}) :
    Atom (ζ.snoc (.const .def ℓ)) 0 → ZFSet.{u}
  | .const .here ls => F ls
  | _ => ∅

/-- The erasure parameters of an environment extended by a definition erased to `v`. -/
def _root_.NaturalModel.SetModel.Real.ErParams.snocDef {ζ : Sigs} {ℓ : Nat} (Ep : ErParams ζ)
    (v : LBTerm) : ErParams (ζ.snoc (.const .def ℓ)) where
  cst η := match η with
    | .here => v
    | .there η => Ep.cst η
  ctor η := match η with
    | .there η => Ep.ctor η
  recr η := match η with
    | .there η => Ep.recr η

theorem comap_snocDef {ζ : Sigs} {ℓ : Nat} (Ep : ErParams ζ) (v : LBTerm) :
    (Ep.snocDef (ℓ := ℓ) v).comap (stepS _ _) = Ep := rfl

def erParamsNil : ErParams .nil where
  cst η := nomatch η
  ctor η := nomatch η
  recr η := nomatch η

/-- **The model of an environment of definitions exists.** -/
theorem defs_model {ζ : Sigs} {E : Env ζ} (hD : DefsOnly E) :
    ∃ (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ), ADefModel ρ E ε Ep ∧ Ep.Closed := by
  induction hD with
  | nil =>
    exact ⟨fun _ => ∅, erParamsNil, ⟨fun η => (nomatch η), fun η => (nomatch η)⟩,
      erClosed_nil _⟩
  | @snoc ζ' E' ℓ t e _ ih =>
    obtain ⟨ε', Ep', hM', hc'⟩ := ih
    let F : (Fin ℓ → Level 0) → ZFSet.{u} := fun ls => zden (asmZ ρ) ε' ![] ![] e{ls}
    let ε : Atom (ζ'.snoc (.const .def ℓ)) 0 → ZFSet.{u} := atomBelow ε' (freshDef F)
    have hmap : AtomsMap (stepS _ _) ε' ε := atomBelow.map ε' (freshDef F)
    let Ep : ErParams (ζ'.snoc (.const .def ℓ)) := Ep'.snocDef (erCoreG Ep' (znG e))
    refine ⟨ε, Ep, ⟨fun η ls => ?_, fun η ls => ?_⟩, ⟨fun η => ?_, fun η => ?_, fun η => ?_⟩⟩
    · cases η with
      | here =>
        show F ls = zden (asmZ ρ) ε ![] ![] (e.map (stepS _ _)){ls}
        rw [← Expr.map_instL, zden_map _ hmap]
      | there η =>
        show ε' (.const η ls) = zden (asmZ ρ) ε ![] ![] ((E'.get η).map (stepS _ _)).defValue{ls}
        rw [hM'.unfolds, defValue_map, ← Expr.map_instL, zden_map _ hmap]
    · cases η with
      | here =>
        show erCoreG Ep' (znG e) = er Ep (e.map (stepS _ _)){ls}
        rw [← Expr.map_instL, er_map, comap_snocDef, er_instL]
      | there η =>
        show Ep'.cst η = er Ep ((E'.get η).map (stepS _ _)).defValue{ls}
        rw [hM'.erases, defValue_map, ← Expr.map_instL, er_map, comap_snocDef]
    · cases η with
      | here =>
        show closedn 0 (erCoreG Ep' (znG e)) = true
        rw [← er_instL Ep' (fun _ => Level.zero)]
        exact erClosed hc' _
      | there η => exact hc'.cst η
    · cases η with
      | there η => exact hc'.ctor η
    · cases η with
      | there η => exact hc'.recr η

/-- **Closed terms over a well-formed environment of definitions are realised by their
erasure**, with no further hypothesis. -/
theorem defs_closed' {ζ : Sigs} {E : Env ζ} (hD : DefsOnly E) (hE : EnvWF E) :
    ∃ (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ), ADefModel ρ E ε Ep ∧
      ∀ {t A : Expr ζ 0 0}, E[.nil] ⊢ t : A →
        CompF ρ (aden ρ ε ![] A) (aden ρ ε ![] t) (er Ep t) := by
  obtain ⟨ε, Ep, hM, hc⟩ := defs_model (ρ := ρ) hD
  exact ⟨ε, Ep, hM, fun ht => defs_closed hD hE hM hc ht⟩

end NaturalModel.Asm
