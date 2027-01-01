import NaturalModel.Struct3.EmitNegCase
import NaturalModel.Struct3.EmitDefK

open Metalean.OldSet

set_option autoImplicit false

/-!
# `casesOn` through its definition: the α-check at `B.neg`

`#erase (B.neg B.f)` with `def B.neg (b : B) : B := B.casesOn (motive := fun _ => B) b B.t B.f`
emits `B.neg := λ b. case b [B.t, B.f]` (`EmitNegCase.lenvN`). With `B.casesOn` added as a
definition, the erasure of `B.neg`'s body is the β-expansion `tC (λ □) b B.t B.f`
and the α-check fails (`EmitNegCase.alpha_failsN`). Here the translation unfolds `B.casesOn`
by its definition (δ, then β): `B.neg`'s body is `λ b. B.rec (fun _ => B) B.t B.f b` (`negValR`), the
same denotation. `B`'s recursor erases to a λ□ `case` on the major premise (`EpSnocB`), so
the erasure of the body is `λ b. case b [B.t, B.f]` (`erS_negValR`), the shipped erasure's up to binder
names. `B.neg` is added as a λ□ constant; `vdecide_alpha_parA` with the declarations
up to binder names (`hlenvAR`), the α-check of the main term (`alphaR`) and the kernel run of the
emitted program (`EmitNegCase.htbN`) gives `vdecide_negR_emitted`. For a type whose constructors
have fields, the shipped erasure strips the field λs of the minor premises in the branches, while the
erased recursor applies the minor premise to the fields: the two differ by β there.
-/

namespace NaturalModel.Struct3.EmitNegRec

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS pfL pfL_ok InFrag Uses canonPf canonPf_ok erS_agree boxIf_of_not)
open NaturalModel.Struct3.NV0 (lenvB)
open NaturalModel.Struct3.VDecideB (brs0)
open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.DefPolyInst (Ep0 EpB1 lokNil)
open NaturalModel.Struct3.EmitNegCase (knNeg negE lenvN tbN ρN htbN)
open NaturalModel.Struct3.PropAx (EpSnoc EpSnoc_closed)
open NaturalModel.Struct3.BlockKB (MR SR)

/-! ## `B.neg` through `B.rec` -/

/-- The minor premises: `B.t` for `B.f`, `B.f` for `B.t` (`B.casesOn b B.t B.f`). -/
def minsN : (t : Fin 1) → Fin (bSig.nctors t) → Expr ζ1 0 1
  | _, ⟨0, _⟩ => mT ηB1
  | _, ⟨_ + 1, _⟩ => mF ηB1

def recN : Expr ζ1 0 1 :=
  .recr ηB1 0 Fin.elim0 (.succ .zero) Fin.elim0 (fun _ => mvB ηB1) minsN Fin.elim0 #0

/-- `B.neg`'s body with `B.casesOn` unfolded: `λ b. B.rec (fun _ => B) B.t B.f b`. -/
def negValR : Expr ζ1 0 0 := .lam (mB ηB1) recN

def negTyR : Expr ζ1 0 0 := .forallE (mB ηB1) (mB ηB1)

abbrev Γ1 : Ctx ζ1 0 0 1 := #t[mB ηB1]

theorem recN_typed : E1[Γ1] ⊢ recN : mB ηB1 := by
  have hΓ : E1[Γ1] ⊢ ok := .snoc .nil ⟨_, indB_typed hb1⟩
  have hv : E1[Γ1] ⊢ (#0 : Expr ζ1 0 1) : mB ηB1 := var_of_get hΓ ⟨0, by decide⟩ (by nvsimp)
  have hF1 : E1[Γ1] ⊢ (mF ηB1 : Expr ζ1 0 1) : mB ηB1 := ctorB_typed hb1
  have hT1 : E1[Γ1] ⊢ (mT ηB1 : Expr ζ1 0 1) : mB ηB1 := ctorB_typed hb1
  have h := Defeq.recrDF (E := E1) (Γ := Γ1) (η := ηB1) (s := 0) (ls := Fin.elim0)
    (l := .succ .zero) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms₁ := fun _ => mvB ηB1)
    (ms₂ := fun _ => mvB ηB1) (mins₁ := minsN) (mins₂ := minsN) (is₁ := Fin.elim0)
    (is₂ := Fin.elim0) (maj₁ := #0) (maj₂ := #0) (recAllowedB hb1) (fun p => Fin.elim0 p) ?_ ?_
    (fun i => Fin.elim0 i) hv ?_
  · exact .defeqDF (mvB_beta hb1 hv) h
  · intro s; fin_cases s; rw [hb1]; exact typed_of_eq (mvB_typed hb1) (by nvsimp [mMot])
  · intro s c; fin_cases s; fin_cases c <;> rw [hb1]
    · exact typed_of_eq (.defeqDF (mvB_beta hb1 hF1).symm hT1) (by nvsimp [mvB, mT, mF, Expr.wkN])
    · exact typed_of_eq (.defeqDF (mvB_beta hb1 hT1).symm hF1) (by nvsimp [mvB, mT, mF, Expr.wkN])
  · exact appMot_typed hb1 (mvB_typed hb1) hv

theorem negValR_typed : E1[.nil] ⊢ negValR : negTyR :=
  .lamDF (indB_typed hb1) (indB_typed hb1) (indB_typed hb1) recN_typed recN_typed

theorem negValR_frag : InFrag negValR := by
  refine ⟨fun s c => ?_, trivial⟩
  fin_cases s
  match c with
  | ⟨0, _⟩ => exact ⟨fun f => f.elim0, fun f => f.elim0⟩
  | ⟨1, _⟩ => exact ⟨fun f => f.elim0, fun f => f.elim0⟩

/-- The erasure of the body: `λ b. case b [B.t, B.f]`. -/
def tNegR : LBTerm :=
  .lambda .anon (.case (iidB, 0) (.bvar 0)
    (brs0 (.construct iidB 1 List.nil :: .construct iidB 0 List.nil :: List.nil)))

theorem pf_false1 {n : Nat} {Γ : Ctx ζ1 0 0 n} {e T : Expr ζ1 0 n} {l : Level 0}
    (hΓ : E1[Γ] ⊢ ok) (he : E1[Γ] ⊢ e : T) (hT : E1[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0) :
    pfL E1 Γ e = false := by
  simpa using ((pfL_ok wf1) _ _ _ _ hΓ he hT).not.2 hl

theorem erS_negValR : erS EpB1 (pfL E1) .nil negValR = tNegR := by
  have hΓ0 : E1[(Ctx.nil : Ctx ζ1 0 0 0)] ⊢ ok := .nil
  have hΓ : E1[Γ1] ⊢ ok := .snoc .nil ⟨_, indB_typed hb1⟩
  have hP : E1[(Ctx.nil : Ctx ζ1 0 0 0)] ⊢ negTyR : .sort (.imax (.succ .zero) (.succ .zero)) :=
    .forallEDF (indB_typed hb1) (indB_typed hb1) (indB_typed hb1)
  have h0 := pf_false1 hΓ0 negValR_typed hP (by simp [Level.eval_imax, Nat.imax])
  have h1 := pf_false1 hΓ recN_typed (indB_typed hb1) (by simp)
  have hv : E1[Γ1] ⊢ (#0 : Expr ζ1 0 1) : mB ηB1 := var_of_get hΓ ⟨0, by decide⟩ (by nvsimp)
  have hv0 := pf_false1 hΓ hv (indB_typed hb1) (by simp)
  have hT := pf_false1 hΓ (e := mT ηB1) (ctorB_typed (is := Fin.elim0) hb1) (indB_typed hb1) (by simp)
  have hF := pf_false1 hΓ (e := mF ηB1) (ctorB_typed (is := Fin.elim0) hb1) (indB_typed hb1) (by simp)
  unfold negValR at h0 ⊢
  rw [NaturalModel.Struct3.erS_lam, boxIf_of_not h0]
  unfold recN at h1 ⊢
  rw [NaturalModel.Struct3.erS, boxIf_of_not h1]
  have eT : erS EpB1 (pfL E1) Γ1 (mT ηB1) = .construct iidB 1 List.nil := by
    unfold mT at hT ⊢; rw [NaturalModel.Struct3.erS, boxIf_of_not hT]; rfl
  have eF : erS EpB1 (pfL E1) Γ1 (mF ηB1) = .construct iidB 0 List.nil := by
    unfold mF at hF ⊢; rw [NaturalModel.Struct3.erS, boxIf_of_not hF]; rfl
  have e0 : erS EpB1 (pfL E1) Γ1 (#0 : Expr ζ1 0 1) = .bvar 0 := by
    rw [NaturalModel.Struct3.erS_var, boxIf_of_not hv0]; rfl
  have hL : List.flatten (List.ofFn fun s : Fin 1 => List.ofFn fun c : Fin (bSig.nctors s) =>
      erS EpB1 (pfL E1) Γ1 (minsN s c)) =
      erS EpB1 (pfL E1) Γ1 (mT ηB1) :: erS EpB1 (pfL E1) Γ1 (mF ηB1) :: List.nil := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
    rfl
  rw [hL, eT, eF, e0]
  rfl

/-! ## The environment and the assembly -/

abbrev ζR : Sigs := ζ1.snoc (.const .def 0)
def ER : Env ζR := E1.snoc (.def negTyR negValR)
abbrev ηBR : Head ζR (.inductive bSig) := .there .here
abbrev ηNR : Head ζR (.const .def 0) := .here

theorem wfR : EnvWF ER := .snoc wf1 (.def negValR_typed.regular negValR_typed)
theorem hbR : (ER.get ηBR).block = bBlock := by simp! [ER, E1, Env.get, Entry.block]

/-- The declarations: `B.neg := tNegR` (anonymous binder), then `B`. -/
def lenvR : GlobalDeclarations := (knNeg, .constantDecl ⟨some tNegR⟩) :: lenvB
def ρR : RParams := ⟨defaultFlags, lenvR, fun _ _ => .box, fun _ _ => .box⟩

theorem lokR : LOK (List.nil : List (GBlk ρR)) where
  pw := List.Pairwise.nil
  neB := fun _ h => nomatch h

theorem bEnvR : NaturalModel.Struct3.SK.GP.BEnv ρR := ⟨rfl, rfl, rfl⟩

def A1R : Allow ζ1 := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩
def AR : Allow ζR := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩

abbrev EpR : ErParams ζR := EpSnoc (sig := .const .def 0) EpB1 (.const knNeg)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

noncomputable abbrev HR1 : HeadSem ζ1 (MR hm hi ρR) :=
  (HeadSem.trivial .nil _).snoc
    ((IndL hm hi (List.nil : List (GBlk ρR))).sem Env.nil (HeadSem.trivial .nil _) bBlock)
noncomputable abbrev HR2 : HeadSem ζR (MR hm hi ρR) :=
  (HR1 hm hi).snoc (sig := .const .def 0) (defSem E1 (MR hm hi ρR) (HR1 hm hi) negValR)

/-- `B`, then `B.neg` (through `B.rec`) as the λ□ constant `B.neg`. -/
theorem asmR : Asm hm hi (List.nil : List (GBlk ρR)) ER (HR2 hm hi) EpR := by
  have a1 : Asm hm hi (List.nil : List (GBlk ρR)) E1 (HR1 hm hi) EpB1 :=
    (Asm.nil Ep0).snocB hm hi (closed_nil Ep0)
  exact .defnK a1 wfR negValR_frag A1R
    (ListProp.uses_all _ A1R (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _) knNeg (by rw [erS_negValR]; rfl)

/-! ## The main term, the α-check, the theorem -/

/-- `B.neg B.f`. -/
def tR : Expr ζR 0 0 := .app (.const ηNR Fin.elim0) (mF ηBR)

theorem tR_typed : ER[.nil] ⊢ tR : mB ηBR := by
  have h0 : ER[(.nil : Ctx ζR 0 0 0)] ⊢ .const ηNR Fin.elim0 : .forallE (mB ηBR) (mB ηBR) :=
    const_typed wfR ηNR Fin.elim0 (by simp! [ER, Env.get, Entry.constType, negTyR, mB])
  have h1 := app_typed (a := mF ηBR) h0 (ctorB_typed (is := Fin.elim0) hbR)
  exact typed_of_eq h1 (by nvsimp [Expr.inst])

theorem tR_frag : InFrag tR := ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

theorem usesR : Uses (pfL ER) AR Ctx.nil tR :=
  ListProp.uses_all _ AR (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) _ _

theorem pf_falseR {n : Nat} {Γ : Ctx ζR 0 0 n} {e T : Expr ζR 0 n} {l : Level 0}
    (hΓ : ER[Γ] ⊢ ok) (he : ER[Γ] ⊢ e : T) (hT : ER[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0) :
    pfL ER Γ e = false := by
  simpa using ((pfL_ok wfR) _ _ _ _ hΓ he hT).not.2 hl

/-- **The main term `#erase` prints and the erasure `erS` of `B.neg B.f`, up to binder names.** -/
theorem alphaR : Anon.an tbN = Anon.an (ParBox.ap (fun _ => 0) (erS EpR (pfL ER) Ctx.nil tR)) := by
  have hΓ0 : ER[(Ctx.nil : Ctx ζR 0 0 0)] ⊢ ok := .nil
  have h0 := pf_falseR hΓ0 tR_typed (indB_typed hbR) (by simp)
  have hc : ER[(.nil : Ctx ζR 0 0 0)] ⊢ .const ηNR Fin.elim0 : .forallE (mB ηBR) (mB ηBR) :=
    const_typed wfR ηNR Fin.elim0 (by simp! [ER, Env.get, Entry.constType, negTyR, mB])
  have hP : ER[(.nil : Ctx ζR 0 0 0)] ⊢ .forallE (mB ηBR) (mB ηBR) :
      .sort (.imax (.succ .zero) (.succ .zero)) :=
    .forallEDF (indB_typed hbR) (indB_typed hbR) (indB_typed hbR)
  have h1 := pf_falseR hΓ0 hc hP (by simp [Level.eval_imax, Nat.imax])
  have hF := pf_falseR hΓ0 (e := mF ηBR) (ctorB_typed (is := Fin.elim0) hbR) (indB_typed hbR) (by simp)
  unfold tR at h0 ⊢
  rw [NaturalModel.Struct3.erS, boxIf_of_not h0, NaturalModel.Struct3.erS, boxIf_of_not h1]
  unfold mF at hF ⊢
  rw [NaturalModel.Struct3.erS, boxIf_of_not hF]
  rfl

/-- **The declarations `#erase` prints and those of `ρR`, up to binder names.** -/
theorem hlenvAR : Anon.mapLenvA ρN.lenv = Anon.mapLenvA (ParBox.mapLenv (fun _ => 0) ρR.lenv) := by
  rfl

theorem HSRR : HeadSound ER (MR hm hi ρR) (HR2 hm hi) ν0 :=
  have h := (asmR hm hi).inv hm hi lokR bEnvR
  headSound_of_ok h.1 (h.2.1.ok h.1) ν0

/-- **The meta-theorem at the program `#erase (B.neg B.f)` emits, by the α-check**:
`B.casesOn` unfolded by its definition in the translation, the emitted `case` is the
erasure of `B.rec` up to binder names; with the kernel run of the emitted program,
`⟦B.neg B.f⟧ = ⟦B.t⟧`. -/
theorem vdecide_negR_emitted :
    den ER (MR hm hi ρR) (HR2 hm hi) ν0 Ctx.nil tR Fin.elim0 =
      den ER (MR hm hi ρR) (HR2 hm hi) ν0 Ctx.nil (mT ηBR) Fin.elim0 :=
  EmitDefK.vdecide_alpha_parA hm hi lokR bEnvR (asmR hm hi) AR (fun _ => 0) (ρE := ρN) rfl hlenvAR
    tR_typed tR_frag usesR
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρR wfR (HSRR hm hi) hbR
      (wL_B hm hi lokR _ _) (fun _ _ _ _ _ _ => rfl))
    alphaR htbN

/-! ## With the kernel-checked run of the eraser (`NV1`) -/

/-- The declarations of the `NV1` program (`EraseProof.Test.NV1.p0`), whose run of the eraser is
kernel-checked (`EraseProof.Test.NV1.hrun`). -/
def lenvNV1 : GlobalDeclarations :=
  (toKername `B.neg, .constantDecl ⟨some EraseProof.Test.NV1.negL⟩) :: lenvB

theorem p0_eq : EraseProof.Test.NV1.p0 = .untyped lenvNV1 (some tbN) := rfl

def ρNV1 : RParams := { ρR with lenv := lenvNV1, sys := .lb _ _ }

theorem hlenvNV1 : Anon.mapLenvA ρNV1.lenv = Anon.mapLenvA (ParBox.mapLenv (fun _ => 0) ρR.lenv) := by
  rfl

theorem tbN_evalNV1 : Ev ρNV1 tbN (.construct iidB 1 List.nil) := by
  refine NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) (ListProp.eq_of_isCtorVal ?_)
  decide +kernel

/-- **`casesOn` with a kernel-checked run of the eraser**: on the `NV1` program
(`def B.neg (b : B) : B := B.casesOn (motive := fun _ => B) b B.t B.f`, the term `B.neg B.f`),
the eraser returns `(lenvNV1, B.neg B.f)` (kernel), and `⟦B.neg B.f⟧ = ⟦B.t⟧` by the α-check
with `B.casesOn` unfolded in the translation. -/
theorem vdecide_negR_joint :
    Erasure.eraseEntry EraseProof.Test.NV1.view EraseProof.Test.NV1.cfg EraseProof.Test.NV1.e =
        pure (.untyped lenvNV1 (some tbN), []) ∧
    den ER (MR hm hi ρR) (HR2 hm hi) ν0 Ctx.nil tR Fin.elim0 =
      den ER (MR hm hi ρR) (HR2 hm hi) ν0 Ctx.nil (mT ηBR) Fin.elim0 :=
  ⟨EraseProof.Test.NV1.hrun,
    EmitDefK.vdecide_alpha_parA hm hi lokR bEnvR (asmR hm hi) AR (fun _ => 0) (ρE := ρNV1) rfl
      hlenvNV1 tR_typed tR_frag usesR
      (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρR wfR (HSRR hm hi) hbR
        (wL_B hm hi lokR _ _) (fun _ _ _ _ _ _ => rfl))
      alphaR tbN_evalNV1⟩

end NaturalModel.Struct3.EmitNegRec
