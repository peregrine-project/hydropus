import Pipeline.Spec.Wf
import LcnfProof.PassB5.Input
import Middle.SatLBInst.EtaSim

/-!
# `WfLB` through a rewrite of the bodies and appended constants

The λ□ passes M1–M8 have the shape `(mapBodies g L ++ new, t')`: every constant body `b` of `L`
rewritten to `g b`, fresh constants `new` appended (none for M1–M5, M7), the main term rewritten.
`wfLB_mapApp` reduces `WfLB` of the output to properties of `g` on the bodies that `lookupConst`
finds, of `new` and of the new main term: `WfLB`'s conjuncts on the environment are stated through
`lookupConst`, so only the bodies found by a lookup matter. `RGoodS` follows from `AxResOK`
(`rgoodS_of_axResOK`) and pass B's input condition from closedness (`inputCheck_of_closed`).

Counterpart: the lemmas that the λ□ transformations of MetaRocq preserve MetaRocq's `wellformed`
(MetaRocq's files `EWellformed.v`, `EInlining.v`, `ERemoveParams.v`), here generic over the body
rewrite.
-/

open Lean EraseProof AsmNat
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open Middle.LBoxNat Pipeline.Spec

namespace Middle.LBoxWf

/-! ## Lookups in `mapBodies g L ++ new` -/

theorem lookupConst_mapApp {g : LBTerm → LBTerm} {L new : GlobalDeclarations} {k : Kername}
    {cb' : ConstantBody} (h : lookupConst (PG.mapBodies g L ++ new) k = some cb') :
    (∃ cb, lookupConst L k = some cb ∧ cb' = ⟨cb.cst_body.map g⟩) ∨
      (L.find? (·.1 == k) = none ∧ lookupConst new k = some cb') := by
  unfold lookupConst at h ⊢
  rw [PG.find?_mapBodies_app] at h
  cases e : L.find? (·.1 == k) with
  | none => rw [e] at h; exact .inr ⟨rfl, h⟩
  | some d =>
    rw [e] at h
    obtain ⟨kn, d⟩ := d
    cases d with
    | inductiveDecl _ => cases h
    | constantDecl cb =>
      obtain ⟨b⟩ := cb
      cases b with
      | none =>
        simp only [PG.mapDecl, Option.some.injEq] at h
        exact .inl ⟨⟨none⟩, rfl, h.symm⟩
      | some b =>
        simp only [PG.mapDecl, Option.some.injEq] at h
        exact .inl ⟨⟨some b⟩, rfl, h.symm⟩

theorem lookupInd_mapApp {g : LBTerm → LBTerm} {L new : GlobalDeclarations}
    (hN : ∀ e ∈ new, ∃ cb, e.2 = .constantDecl cb) (i : InductiveId) :
    lookupInd (PG.mapBodies g L ++ new) i = lookupInd L i := by
  unfold lookupInd
  rw [PG.find?_mapBodies_app]
  cases e : L.find? (·.1 == i.mutualBlockName) with
  | some d =>
    obtain ⟨kn, d⟩ := d
    cases d with
    | inductiveDecl _ => rfl
    | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl
  | none =>
    cases e' : new.find? (·.1 == i.mutualBlockName) with
    | none => rfl
    | some d =>
      obtain ⟨cb, hc⟩ := hN d (List.mem_of_find?_eq_some e')
      obtain ⟨kn, d⟩ := d
      simp only at hc
      subst hc
      rfl

/-- A property of the bodies that `lookupConst` finds. -/
def BodyP (P : LBTerm → Prop) (L : GlobalDeclarations) : Prop :=
  ∀ kn cb b, lookupConst L kn = some cb → cb.cst_body = some b → P b

theorem bodyP_mapApp {P : LBTerm → Prop} {g : LBTerm → LBTerm} {L new : GlobalDeclarations}
    (hg : ∀ kn cb b, lookupConst L kn = some cb → cb.cst_body = some b → P (g b))
    (hN : ∀ kn cb b, lookupConst new kn = some cb → cb.cst_body = some b → P b) :
    BodyP P (PG.mapBodies g L ++ new) := by
  intro kn cb' b' hl hb
  rcases lookupConst_mapApp hl with ⟨cb, hl', rfl⟩ | ⟨-, hl'⟩
  · simp only [Option.map_eq_some_iff] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    exact hg kn cb b hl' hb
  · exact hN kn cb' b' hl' hb

/-! ## The new constants -/

/-- The appended constants: each has a closed, guarded, saturated body and is not a realised
operation. -/
def NewOK (new : GlobalDeclarations) : Prop :=
  ∀ e ∈ new, ∃ b, e.2 = .constantDecl ⟨some b⟩ ∧ closedn 0 b = true ∧ G0.wfix b = true ∧
    satT b = true ∧ natOpOf e.1 = none

theorem NewOK.nil : NewOK [] := fun _ h => by cases h

theorem NewOK.decl {new : GlobalDeclarations} (h : NewOK new) :
    ∀ e ∈ new, ∃ cb, e.2 = .constantDecl cb := fun e he => by
  obtain ⟨b, hb, -⟩ := h e he
  exact ⟨_, hb⟩

theorem NewOK.lookup {new : GlobalDeclarations} (h : NewOK new) {kn : Kername} {cb : ConstantBody}
    (hl : lookupConst new kn = some cb) :
    ∃ b, cb.cst_body = some b ∧ closedn 0 b = true ∧ G0.wfix b = true ∧ satT b = true ∧
      natOpOf kn = none := by
  unfold lookupConst at hl
  cases e : new.find? (·.1 == kn) with
  | none => rw [e] at hl; cases hl
  | some d =>
    rw [e] at hl
    have hk := List.find?_some e
    obtain ⟨b, hd, h1, h2, h3, h4⟩ := h d (List.mem_of_find?_eq_some e)
    obtain ⟨kn', d⟩ := d
    simp only at hd
    subst hd
    simp only [Option.some.injEq] at hl
    subst hl
    simp only [beq_iff_eq] at hk
    subst hk
    exact ⟨b, rfl, h1, h2, h3, h4⟩

/-! ## `WfLB` of the output -/

theorem resOK_congr {L L' : GlobalDeclarations} (hi : ∀ i, lookupInd L' i = lookupInd L i) :
    ∀ r : NatRes, ResOK L r → ResOK L' r := by
  have hc : ∀ i c, lookupCtor L' i c = lookupCtor L i c := fun i c => by
    simp only [lookupCtor, hi i]
  intro r h
  cases r <;> simp only [ResOK, hc] at h ⊢ <;> exact h

/-- **`WfLB` of `(mapBodies g L ++ new, t')`** from `WfLB (L, t)`, the closedness, guardedness and
saturation of the rewritten bodies, `NewOK new`, the same of `t'` and the check `noLimbsProg`. -/
theorem wfLB_mapApp {L new : GlobalDeclarations} {t t' : LBTerm} {g : LBTerm → LBTerm}
    (h : WfLB (L, t))
    (hB : ∀ kn cb b, lookupConst L kn = some cb → cb.cst_body = some b →
      closedn 0 (g b) = true ∧ G0.wfix (g b) = true ∧ satT (g b) = true)
    (hN : NewOK new) (hc : closedn 0 t' = true) (hw : G0.wfix t' = true) (hs : satT t' = true)
    (hn : noLimbsProg (PG.mapBodies g L ++ new, t') = true) :
    WfLB (PG.mapBodies g L ++ new, t') := by
  have hi := lookupInd_mapApp (g := g) (L := L) hN.decl
  have hcl : NaturalModel.LBEvalFuel.BodiesClosed (PG.mapBodies g L ++ new) :=
    bodyP_mapApp (P := fun b => closedn 0 b = true) (fun kn cb b hl hb => (hB kn cb b hl hb).1)
      fun kn cb b hl hb => by
        obtain ⟨b', hb', h1, -⟩ := hN.lookup hl
        rw [hb] at hb'; cases hb'; exact h1
  have hax : G0.N.AxResOK (PG.mapBodies g L ++ new) := by
    intro c op hl hop xs hxs
    rcases lookupConst_mapApp hl with ⟨cb, hl', e⟩ | ⟨-, hl'⟩
    · obtain ⟨b⟩ := cb
      cases b with
      | some b => simp at e
      | none => exact resOK_congr hi _ (h.axRes c op hl' hop xs hxs)
    · obtain ⟨b, hb, -⟩ := hN.lookup hl'
      cases hb
  refine ⟨hc, hcl, hw, ?_, hs, ?_, ?_, hax, Middle.SatLBInst.rgoodS_of_axResOK hax, hn, ?_⟩
  · exact bodyP_mapApp (P := fun b => G0.wfix b = true) (fun kn cb b hl hb => (hB kn cb b hl hb).2.1)
      fun kn cb b hl hb => by
        obtain ⟨b', hb', -, h2, -⟩ := hN.lookup hl
        rw [hb] at hb'; cases hb'; exact h2
  · exact bodyP_mapApp (P := fun b => satT b = true) (fun kn cb b hl hb => (hB kn cb b hl hb).2.2)
      fun kn cb b hl hb => by
        obtain ⟨b', hb', -, -, h3, -⟩ := hN.lookup hl
        rw [hb] at hb'; cases hb'; exact h3
  · intro c hop d hl
    rcases lookupConst_mapApp hl with ⟨cb, hl', rfl⟩ | ⟨-, hl'⟩
    · simp [h.axNoBody c hop cb hl']
    · obtain ⟨b, -, -, -, -, h4⟩ := hN.lookup hl'
      rw [h4] at hop; cases hop
  · exact LcnfProof.PassB5.inputCheck_of_closed hc hcl

end Middle.LBoxWf
