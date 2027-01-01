import NaturalModel.Struct3.NV1F
import NaturalModel.Struct3.SubEncInst

open Metalean.OldSet

set_option autoImplicit false

/-!
# A universe-polymorphic definition in an assembled environment: `B.casesOn`

The environment `E3` of the `NV1` test (`B`, `B.casesOn.{u}`, `B.neg`) assembled by `Asm`: `B` by
`Asm.snocB`, `B.casesOn` (one universe parameter) erased to `tC` (`λ motive b f t. case b [f, t]`,
the λ□ `case` that the shipped erasure emits for a recognized `casesOn`) at every level where its
type is not a proposition (`erS_casesOn1`, from `NV1F.erS_casesOn` in the prefix `E1`).
`asmNV1`; `tE_evalA` (kernel); `vdecide_nv1A`.
-/

namespace NaturalModel.Struct3.DefPolyInst

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3 (erS pfL pfL_ok InFrag Uses canonPf canonPf_ok erS_agree erSS_eq)
open NaturalModel.Struct3.NV0 (ρB final_ctorB lenvB)
open NaturalModel.Struct3.VDecideB (brs0 closednB_brs0)
open NaturalModel.Struct3.NV1F (tC imax_ne)
open NaturalModel.Struct3.Multi

/-- The erasure of `B` (that of the `NV0` test), the prefix of the assembly. -/
def Ep0 : ErParams Sigs.nil where
  cst η := nomatch η
  ctor η := nomatch η
  recr η := nomatch η

abbrev EpB1 : ErParams ζ1 := EpSnocB Ep0

/-- The minors of `B.casesOn`'s body. -/
def minsL : (t : Fin 1) → Fin (bSig.nctors t) → Expr ζ1 0 4 :=
  fun _ c => .var ⟨c.val + 2, by have h : c.val < 2 := c.isLt; omega⟩

/-- The recursor in `B.casesOn`'s body. -/
def recL (L : Level 0) : Expr ζ1 0 4 :=
  .recr ηB1 0 Fin.elim0 L Fin.elim0 (fun _ => #0) minsL Fin.elim0 #1

/-- `B.casesOn`'s body at the level `L`. -/
def casesOnValL (L : Level 0) : Expr ζ1 0 0 :=
  .lam (mMot ηB1 L) (.lam (mB ηB1) (.lam (.app #0 (mF ηB1)) (.lam (.app #0 (mT ηB1)) (recL L))))

/-- `B.casesOn`'s type at the level `L`. -/
def casesOnTyL (L : Level 0) : Expr ζ1 0 0 :=
  .forallE (mMot ηB1 L) (.forallE (mB ηB1) (.forallE (.app #0 (mF ηB1))
    (.forallE (.app #0 (mT ηB1)) (.app #0 #1))))

section Typing

variable (L : Level 0)

abbrev Γ1 : Ctx ζ1 0 0 1 := #t[mMot ηB1 L]
abbrev Γ2 : Ctx ζ1 0 0 2 := #t[mMot ηB1 L, mB ηB1]
abbrev Γ3 : Ctx ζ1 0 0 3 := #t[mMot ηB1 L, mB ηB1, .app #0 (mF ηB1)]
abbrev Γ4 : Ctx ζ1 0 0 4 := #t[mMot ηB1 L, mB ηB1, .app #0 (mF ηB1), .app #0 (mT ηB1)]

theorem Γ1_wf : E1[Γ1 L] ⊢ ok := .snoc .nil ⟨_, motB_typed hb1⟩
theorem Γ2_wf : E1[Γ2 L] ⊢ ok := .snoc (Γ1_wf L) ⟨_, indB_typed hb1⟩
theorem v0_2 : E1[Γ2 L] ⊢ (#0 : Expr ζ1 0 2) : mMot ηB1 L :=
  var_of_get (Γ2_wf L) ⟨0, by decide⟩ (by nvsimp)
theorem hF2 : E1[Γ2 L] ⊢ .app #0 (mF ηB1) : .sort L := appMot_typed hb1 (v0_2 L) (ctorB_typed hb1)
theorem Γ3_wf : E1[Γ3 L] ⊢ ok := .snoc (Γ2_wf L) ⟨_, hF2 L⟩
theorem v0_3 : E1[Γ3 L] ⊢ (#0 : Expr ζ1 0 3) : mMot ηB1 L :=
  var_of_get (Γ3_wf L) ⟨0, by decide⟩ (by nvsimp)
theorem hT3 : E1[Γ3 L] ⊢ .app #0 (mT ηB1) : .sort L := appMot_typed hb1 (v0_3 L) (ctorB_typed hb1)
theorem Γ4_wf : E1[Γ4 L] ⊢ ok := .snoc (Γ3_wf L) ⟨_, hT3 L⟩
theorem v0_4 : E1[Γ4 L] ⊢ (#0 : Expr ζ1 0 4) : mMot ηB1 L :=
  var_of_get (Γ4_wf L) ⟨0, by decide⟩ (by nvsimp)
theorem v1_4 : E1[Γ4 L] ⊢ (#1 : Expr ζ1 0 4) : mB ηB1 :=
  var_of_get (Γ4_wf L) ⟨1, by decide⟩ (by nvsimp)
theorem v2_4 : E1[Γ4 L] ⊢ (#2 : Expr ζ1 0 4) : .app #0 (mF ηB1) :=
  var_of_get (Γ4_wf L) ⟨2, by decide⟩ (by nvsimp)
theorem v3_4 : E1[Γ4 L] ⊢ (#3 : Expr ζ1 0 4) : .app #0 (mT ηB1) :=
  var_of_get (Γ4_wf L) ⟨3, by decide⟩ (by nvsimp)
theorem hres4 : E1[Γ4 L] ⊢ .app #0 #1 : .sort L := appMot_typed hb1 (v0_4 L) (v1_4 L)

theorem recL_typed : E1[Γ4 L] ⊢ recL L : .app #0 #1 := by
  have h := Defeq.recrDF (E := E1) (Γ := Γ4 L) (η := ηB1) (s := 0) (ls := Fin.elim0) (l := L)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms₁ := fun _ => #0) (ms₂ := fun _ => #0)
    (mins₁ := minsL) (mins₂ := minsL) (is₁ := Fin.elim0) (is₂ := Fin.elim0)
    (maj₁ := #1) (maj₂ := #1) (recAllowedB hb1) (fun p => Fin.elim0 p) ?_ ?_
    (fun i => Fin.elim0 i) ?_ ?_
  · exact h
  · intro s; fin_cases s; rw [hb1]; exact var_of_get (Γ4_wf L) ⟨0, by decide⟩ (by nvsimp)
  · intro s c; fin_cases s; fin_cases c <;> rw [hb1]
    · exact var_of_get (Γ4_wf L) ⟨2, by decide⟩ (by nvsimp)
    · exact var_of_get (Γ4_wf L) ⟨3, by decide⟩ (by nvsimp)
  · exact v1_4 L
  · exact hres4 L

theorem hres3 : E1[(Γ3 L).snoc (.app #0 (mT ηB1))] ⊢ .app #0 #1 : .sort L := hres4 L
theorem X3_typed : E1[Γ3 L] ⊢ .lam (.app #0 (mT ηB1)) (recL L) :
    .forallE (.app #0 (mT ηB1)) (.app #0 #1) :=
  .lamDF (hT3 L) (hres3 L) (hres3 L) (recL_typed L) (recL_typed L)
theorem P3_typed : E1[Γ3 L] ⊢ .forallE (.app #0 (mT ηB1)) (.app #0 #1) : .sort (.imax L L) :=
  .forallEDF (hT3 L) (hres3 L) (hres3 L)
theorem X2_typed : E1[Γ2 L] ⊢ .lam (.app #0 (mF ηB1)) (.lam (.app #0 (mT ηB1)) (recL L)) :
    .forallE (.app #0 (mF ηB1)) (.forallE (.app #0 (mT ηB1)) (.app #0 #1)) :=
  .lamDF (hF2 L) (P3_typed L) (P3_typed L) (X3_typed L) (X3_typed L)
theorem P2_typed : E1[Γ2 L] ⊢ .forallE (.app #0 (mF ηB1)) (.forallE (.app #0 (mT ηB1)) (.app #0 #1)) :
    .sort (.imax L (.imax L L)) :=
  .forallEDF (hF2 L) (P3_typed L) (P3_typed L)
theorem X1_typed : E1[Γ1 L] ⊢ .lam (mB ηB1) (.lam (.app #0 (mF ηB1)) (.lam (.app #0 (mT ηB1))
    (recL L))) : .forallE (mB ηB1) (.forallE (.app #0 (mF ηB1))
      (.forallE (.app #0 (mT ηB1)) (.app #0 #1))) :=
  .lamDF (indB_typed hb1) (P2_typed L) (P2_typed L) (X2_typed L) (X2_typed L)
theorem P1_typed : E1[Γ1 L] ⊢ .forallE (mB ηB1) (.forallE (.app #0 (mF ηB1))
    (.forallE (.app #0 (mT ηB1)) (.app #0 #1))) :
    .sort (.imax (.succ .zero) (.imax L (.imax L L))) :=
  .forallEDF (indB_typed hb1) (P2_typed L) (P2_typed L)
theorem casesOnValL_typed : E1[.nil] ⊢ casesOnValL L : casesOnTyL L :=
  .lamDF (motB_typed hb1) (P1_typed L) (P1_typed L) (X1_typed L) (X1_typed L)
theorem casesOnTyL_typed : E1[.nil] ⊢ casesOnTyL L :
    .sort (.imax (.imax (.succ .zero) (.succ L)) (.imax (.succ .zero) (.imax L (.imax L L)))) :=
  .forallEDF (motB_typed hb1) (P1_typed L) (P1_typed L)

end Typing

theorem pf_false {n : Nat} {Γ : Ctx ζ1 0 0 n} {e T : Expr ζ1 0 n} {l : Level 0}
    (hΓ : E1[Γ] ⊢ ok) (he : E1[Γ] ⊢ e : T) (hT : E1[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0) :
    canonPf E1 Γ e = false := by
  simpa using ((canonPf_ok wf1) _ _ _ _ hΓ he hT).not.2 hl

/-- **At a level `L ≠ 0`, `B.casesOn`'s body erases to `tC`.** -/
theorem erS_casesOn1 {L : Level 0} (hL : L.eval ν0 ≠ 0) :
    erS EpB1 (canonPf E1) .nil (casesOnValL L) = tC := by
  have hΓ0 : E1[(Ctx.nil : Ctx ζ1 0 0 0)] ⊢ ok := .nil
  have h0 := pf_false hΓ0 (casesOnValL_typed L) (casesOnTyL_typed L)
    (by simp only [Level.eval_imax]; exact imax_ne (imax_ne (imax_ne (imax_ne hL))))
  have h1 := pf_false (Γ1_wf L) (X1_typed L) (P1_typed L)
    (by simp only [Level.eval_imax]; exact imax_ne (imax_ne (imax_ne hL)))
  have h2 := pf_false (Γ2_wf L) (X2_typed L) (P2_typed L)
    (by simp only [Level.eval_imax]; exact imax_ne (imax_ne hL))
  have h3 := pf_false (Γ3_wf L) (X3_typed L) (P3_typed L)
    (by simp only [Level.eval_imax]; exact imax_ne hL)
  have h4 := pf_false (Γ4_wf L) (recL_typed L) (hres4 L) hL
  have hF4 : E1[Γ4 L] ⊢ .app #0 (mF ηB1) : .sort L := appMot_typed hb1 (v0_4 L) (ctorB_typed hb1)
  have hT4 : E1[Γ4 L] ⊢ .app #0 (mT ηB1) : .sort L := appMot_typed hb1 (v0_4 L) (ctorB_typed hb1)
  have hv1 := pf_false (Γ4_wf L) (v1_4 L) (indB_typed hb1) (by simp)
  have hv2 := pf_false (Γ4_wf L) (v2_4 L) hF4 hL
  have hv3 := pf_false (Γ4_wf L) (v3_4 L) hT4 hL
  unfold casesOnValL at h0 ⊢
  rw [erS_lam, boxIf_of_not h0, erS_lam, boxIf_of_not h1, erS_lam, boxIf_of_not h2, erS_lam,
    boxIf_of_not h3]
  unfold recL at h4 ⊢
  rw [erS, boxIf_of_not h4]
  have e2 : erS EpB1 (canonPf E1) (Γ4 L) (minsL 0 0) = .bvar 1 := by
    show erS EpB1 (canonPf E1) (Γ4 L) (#2) = _
    rw [erS_var, boxIf_of_not hv2]
    rfl
  have e3 : erS EpB1 (canonPf E1) (Γ4 L) (minsL 0 1) = .bvar 0 := by
    show erS EpB1 (canonPf E1) (Γ4 L) (#3) = _
    rw [erS_var, boxIf_of_not hv3]
    rfl
  have e1 : erS EpB1 (canonPf E1) (Γ4 L) (#1) = .bvar 2 := by
    rw [erS_var, boxIf_of_not hv1]
    rfl
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, Fin.succ_zero_eq_one,
    List.append_nil, e1, e2, e3]
  rfl

/-! ## The assembly -/

open NaturalModel.Struct3.PropAx (EpSnoc EpSnoc_closed)
open NaturalModel.Struct3.BlockKB (MR SR)

theorem casesOnValM_inst (ls : Fin 1 → Level 0) : (casesOnValM ηB1){ls} = casesOnValL (ls 0) := by
  simp! [casesOnValM, casesOnValL, recL, mMot, mB, mF, mT, minsC, minsL]
  rfl

theorem casesOnTyM_inst (ls : Fin 1 → Level 0) : (casesOnTyM ηB1){ls} = casesOnTyL (ls 0) := by
  simp! [casesOnTyM, casesOnTyL, mMot, mB, mF, mT]

theorem frag_casesOnValL (L : Level 0) : InFrag (casesOnValL L) :=
  ⟨fun _ _ => trivial, trivial⟩

/-- **`B.casesOn` erases to `tC` at every level where its type is not a proposition.** -/
theorem ht_casesOn (ls : Fin 1 → Level 0) (u : Level 0)
    (hT : E1[.nil] ⊢ (casesOnTyM ηB1){ls} : .sort u) (hu : u.eval ν0 ≠ 0) :
    erS EpB1 (pfL E1) Ctx.nil ((casesOnValM ηB1){ls}) = tC := by
  rw [casesOnTyM_inst] at hT
  rw [casesOnValM_inst]
  have heq := TypeEq.sort_inj wf1 .nil (Defeq.uniqTy wf1 .nil hT (casesOnTyL_typed (ls 0)))
  subst heq
  have hL : (ls 0).eval ν0 ≠ 0 := by
    intro h0
    apply hu
    simp only [Level.eval_imax, h0]
    rfl
  rw [erS_agree wf1 (pfL_ok wf1) (canonPf_ok wf1) EpB1 (casesOnValL (ls 0)) .nil
    (casesOnValL_typed (ls 0)) (frag_casesOnValL (ls 0))]
  exact erS_casesOn1 hL

def A1 : Allow ζ1 := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩
def A2 : Allow ζ2 := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩
def A3 : Allow ζ3 := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩

abbrev Ep2A : ErParams ζ2 := EpSnoc (sig := .const .def 1) EpB1 tC
noncomputable abbrev Ep3A : ErParams ζ3 := EpSnoc (sig := .const .def 0) Ep2A (erS Ep2A (pfL E2) Ctx.nil negValM)

theorem pf_false2 {n : Nat} {Γ : Ctx ζ2 0 0 n} {e T : Expr ζ2 0 n} {l : Level 0}
    (hΓ : E2[Γ] ⊢ ok) (he : E2[Γ] ⊢ e : T) (hT : E2[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0) :
    canonPf E2 Γ e = false := by
  simpa using ((canonPf_ok wf2) _ _ _ _ hΓ he hT).not.2 hl

theorem erS_ind2 {n : Nat} {Γ : Ctx ζ2 0 0 n} :
    erS Ep2A (canonPf E2) Γ (mB ηB2) = .box := by
  unfold mB; rw [erS]

theorem erS_const2 {n nl : Nat} {kind : ConstKind} {Γ : Ctx ζ2 0 0 n}
    {η : Head ζ2 (.const kind nl)} {ls : Fin nl → Level 0} :
    erS Ep2A (canonPf E2) Γ (.const η ls) = boxIf (canonPf E2) Γ (.const η ls) (Ep2A.cst η) := by
  rw [erS]

theorem erS_ctorB2 {n : Nat} {Γ : Ctx ζ2 0 0 n} (c : Fin 2)
    (h : canonPf E2 Γ (.ctor ηB2 0 c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0) = false) :
    erS Ep2A (canonPf E2) Γ (.ctor ηB2 0 c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0) =
      .construct iidB c.val List.nil := by
  rw [erS, boxIf_of_not h]
  rfl

/-- **`B.neg`'s body erases to `tNeg`** (in `E2`). -/
theorem erS_negV2 : erS Ep2A (canonPf E2) .nil negValM = NV1F.tNeg := by
  have hΓ0 : E2[(Ctx.nil : Ctx ζ2 0 0 0)] ⊢ ok := .nil
  have hΓN : E2[(Ctx.nil : Ctx ζ2 0 0 0).snoc (mB ηB2)] ⊢ ok := .snoc .nil ⟨_, indB_typed hb2⟩
  have hP : E2[(Ctx.nil : Ctx ζ2 0 0 0)] ⊢ .forallE (mB ηB2) (mB ηB2) :
      .sort (.imax (.succ .zero) (.succ .zero)) :=
    .forallEDF (indB_typed hb2) (indB_typed hb2) (indB_typed hb2)
  have h0 := pf_false2 hΓ0 negValM_typed hP (by simp [Level.eval_imax, Nat.imax])
  unfold negValM at h0
  obtain ⟨_, hb, hb0⟩ := NV1F.pf_lam_false wf2 hΓ0 negValM_typed h0
  obtain ⟨_, h4, h40⟩ := NV1F.pf_app_false wf2 hΓN hb hb0
  obtain ⟨_, h3, h30⟩ := NV1F.pf_app_false wf2 hΓN h4 h40
  obtain ⟨_, h2, h20⟩ := NV1F.pf_app_false wf2 hΓN h3 h30
  obtain ⟨_, _, h10⟩ := NV1F.pf_app_false wf2 hΓN h2 h20
  have hmv := pf_false2 hΓN (mvB_typed hb2) (motB_typed hb2) (by simp [Level.eval_imax, Nat.imax])
  have hv : E2[(Ctx.nil : Ctx ζ2 0 0 0).snoc (mB ηB2)] ⊢ (#0 : Expr ζ2 0 1) : mB ηB2 :=
    var_of_get hΓN ⟨0, by decide⟩ (by nvsimp)
  have hv0 := pf_false2 hΓN hv (indB_typed hb2) (by simp)
  have hT : E2[(Ctx.nil : Ctx ζ2 0 0 0).snoc (mB ηB2)] ⊢ (mT ηB2 : Expr ζ2 0 1) : mB ηB2 :=
    ctorB_typed hb2
  have hF : E2[(Ctx.nil : Ctx ζ2 0 0 0).snoc (mB ηB2)] ⊢ (mF ηB2 : Expr ζ2 0 1) : mB ηB2 :=
    ctorB_typed hb2
  have hT0 := pf_false2 hΓN hT (indB_typed hb2) (by simp)
  have hF0 := pf_false2 hΓN hF (indB_typed hb2) (by simp)
  unfold negValM
  rw [erS_lam, boxIf_of_not h0, erS_app, boxIf_of_not hb0, erS_app, boxIf_of_not h40, erS_app,
    boxIf_of_not h30, erS_app, boxIf_of_not h20, erS_const2, boxIf_of_not h10]
  unfold mvB at hmv
  rw [erS_lam, boxIf_of_not hmv, erS_ind2, erS_var, boxIf_of_not hv0]
  unfold mT at hT0; unfold mF at hF0; unfold mT mF
  rw [erS_ctorB2 1 hT0, erS_ctorB2 0 hF0]
  rfl

/-! ## Open cases with `B.casesOn` -/

theorem negValM_frag : InFrag negValM :=
  ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, fun f => f.elim0, fun f => f.elim0⟩, fun f => f.elim0,
    fun f => f.elim0⟩

theorem lokNil : LOK (List.nil : List (GBlk ρB)) where
  pw := List.Pairwise.nil
  neB := fun _ h => nomatch h

theorem bEnvB : NaturalModel.Struct3.SK.GP.BEnv ρB := ⟨rfl, rfl, rfl⟩

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

noncomputable abbrev HN1 : HeadSem ζ1 (MR hm hi ρB) :=
  (HeadSem.trivial .nil _).snoc
    ((IndL hm hi (List.nil : List (GBlk ρB))).sem Env.nil (HeadSem.trivial .nil _) bBlock)
noncomputable abbrev HN2 : HeadSem ζ2 (MR hm hi ρB) :=
  (HN1 hm hi).snoc (sig := .const .def 1) (defSem E1 (MR hm hi ρB) (HN1 hm hi) (casesOnValM ηB1))
noncomputable abbrev HN3 : HeadSem ζ3 (MR hm hi ρB) :=
  (HN2 hm hi).snoc (sig := .const .def 0) (defSem E2 (MR hm hi ρB) (HN2 hm hi) negValM)

/-- **The `NV1` environment assembled by `Asm`**, with `B.casesOn.{u}` by `Asm.defnP`. -/
theorem asmNV1 : Asm hm hi (List.nil : List (GBlk ρB)) E3 (HN3 hm hi) Ep3A := by
  have a1 : Asm hm hi (List.nil : List (GBlk ρB)) E1 (HN1 hm hi) EpB1 :=
    (Asm.nil Ep0).snocB hm hi (closed_nil Ep0)
  have a2 : Asm hm hi (List.nil : List (GBlk ρB)) E2 (HN2 hm hi) Ep2A :=
    .defnP a1 wf2 A1 tC rfl (fun ls => by rw [casesOnValM_inst]; exact frag_casesOnValL _)
      (fun ls => ListProp.uses_all _ A1 (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) _ _) ht_casesOn
  exact .defn a2 wf3 negValM_frag A2
    (ListProp.uses_all _ A2 (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _)

theorem tE_frag : InFrag tE := ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

theorem pf_false3 {n : Nat} {Γ : Ctx ζ3 0 0 n} {e T : Expr ζ3 0 n} {l : Level 0}
    (hΓ : E3[Γ] ⊢ ok) (he : E3[Γ] ⊢ e : T) (hT : E3[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0) :
    canonPf E3 Γ e = false := by
  simpa using ((canonPf_ok wf3) _ _ _ _ hΓ he hT).not.2 hl

/-- The erasure of `B.neg B.f` under `Ep3A`: `tNeg (construct iidB 0 [])`. -/
theorem erS_tEA : erS Ep3A (pfL E3) .nil tE = .app NV1F.tNeg (.construct iidB 0 List.nil) := by
  rw [erS_agree wf3 (pfL_ok wf3) (canonPf_ok wf3) Ep3A tE .nil tE_typed tE_frag]
  have hΓ0 : E3[(Ctx.nil : Ctx ζ3 0 0 0)] ⊢ ok := .nil
  have h0 := pf_false3 hΓ0 tE_typed (indB_typed hb3) (by simp)
  unfold tE at h0
  obtain ⟨_, _, h1⟩ := NV1F.pf_app_false wf3 hΓ0 tE_typed h0
  have hF : E3[(Ctx.nil : Ctx ζ3 0 0 0)] ⊢ (mF ηB3 : Expr ζ3 0 0) : mB ηB3 := ctorB_typed hb3
  have hF0 := pf_false3 hΓ0 hF (indB_typed hb3) (by simp)
  unfold tE
  rw [NaturalModel.Struct3.erS, boxIf_of_not h0]
  simp only [NaturalModel.Struct3.erS]
  rw [boxIf_of_not h1]
  unfold mF at hF0 ⊢
  rw [NaturalModel.Struct3.erS, boxIf_of_not hF0]
  have hN : Ep3A.cst ηN3 = NV1F.tNeg := by
    show erS Ep2A (pfL E2) Ctx.nil negValM = NV1F.tNeg
    rw [erS_agree wf2 (pfL_ok wf2) (canonPf_ok wf2) Ep2A negValM .nil negValM_typed negValM_frag]
    exact erS_negV2
  rw [hN]
  rfl

/-- The run of the erasure of `B.neg B.f` (kernel). -/
theorem tE_evalA : Ev ρB (erS Ep3A (pfL E3) .nil tE) (.construct iidB 1 List.nil) := by
  rw [erS_tEA]
  exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) rfl

theorem HSN : HeadSound E3 (MR hm hi ρB) (HN3 hm hi) ν0 :=
  have h := (asmNV1 hm hi).inv hm hi lokNil bEnvB
  headSound_of_ok h.1 (h.2.1.ok h.1) ν0

/-- **`NV1` through `Asm` with the universe-polymorphic `B.casesOn`**: `⟦B.neg B.f⟧ = ⟦B.t⟧`. -/
theorem vdecide_nv1A :
    den E3 (MR hm hi ρB) (HN3 hm hi) ν0 Ctx.nil tE Fin.elim0 =
      den E3 (MR hm hi ρB) (HN3 hm hi) ν0 Ctx.nil (mT ηB3) Fin.elim0 :=
  vdecide_asm hm hi lokNil bEnvB (asmNV1 hm hi) A3 (pfL_ok wf3) tE_typed tE_frag
    (ListProp.uses_all _ A3 (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρB wf3 (HSN hm hi) hb3
      (wL_B hm hi lokNil _ _) (fun _ _ _ _ _ _ => rfl))
    tE_evalA

end NaturalModel.Struct3.DefPolyInst
