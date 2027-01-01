import NaturalModel.Struct3.EmitTyArg
import NaturalModel.Struct3.TyBox

set_option autoImplicit false

/-!
# The entry-point theorem with type variables boxed at their redex

`boxEqB n x y` extends the α-check (`lbEqB` on `Anon.an`) by two rules: congruence at an
application, and a redex `(λ b) □` against `(λ b') □` whose bodies are related after substituting
`□` for the bound variable (`TyBox.ev_beta_box`). This is where the shipped erasure boxes a type variable
that `erS` keeps. `boxEqB_sound`: every value of `x` is a value of `y`.

`vdecide_box_parA` is `EmitDefK.vdecide_alpha_parA` with `boxEqB` in place of the α-equality;
`entryCheckB` and `vdecide_entryB` are `EntryCheck.entryCheck` and `vdecide_entry` with that check
in the α branch. `vdecide_tyArg_entryB`: the type-argument program by the α branch, without a run of
the program of `erS`.
-/

namespace NaturalModel.Struct3.EntryBox

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS pfL pfL_ok InFrag Uses Allow real_fundamentalX canonPf_ok
  uses_agree erS_agree)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)
open NaturalModel.Struct3.ListProp (isCtorVal eq_of_isCtorVal)
open NaturalModel.Struct3.EntryCheck (gdEqB gdEqB_sound routeProg routeProg_entry noProjs
  equiv_noProjs)

/-! ## The check -/

/-- α-equality, congruence at applications, and type variables boxed at a redex `(λ b) □`. -/
def boxEqB : Nat → LBTerm → LBTerm → Bool
  | 0, x, y => lbEqB x y
  | n + 1, x, y => lbEqB x y ||
      match x, y with
      | .app f a, .app f' a' =>
        (boxEqB n f f' && boxEqB n a a') ||
          match f, a, f', a' with
          | .lambda _ b, .box, .lambda _ b', .box =>
            boxEqB n (csubst .box 0 b) (csubst .box 0 b')
          | _, _, _, _ => false
      | _, _ => false

theorem boxEqB_sound {fl : WcbvFlags} {lenv : GlobalDeclarations} :
    ∀ (n : Nat) {x y : LBTerm}, boxEqB n x y = true →
      ∀ v, LBEval fl lenv x v → LBEval fl lenv y v
  | 0, x, y, h, v, hv => by
    simp only [boxEqB] at h
    rw [← lbEqB_sound h]; exact hv
  | n + 1, x, y, h, v, hv => by
    simp only [boxEqB, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [← lbEqB_sound h]; exact hv
    · split at h
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨h1, h2⟩ | h
        · exact TyBox.ev_app_congR (boxEqB_sound n h2) (TyBox.ev_app_congL (boxEqB_sound n h1) hv)
        · split at h
          · exact .beta (.atom rfl) (.atom rfl)
              (boxEqB_sound n h _ (TyBox.ev_beta_inv (.atom rfl) hv))
          · simp at h
      · simp at h

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **`vdecide_alpha_parA` with `boxEqB`** in place of the α-equality of the main terms. -/
theorem vdecide_box_parA {ρ : RParams} {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs}
    {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep)
    (A : Allow ζ) (np : Kername → Nat) {ρE : RParams} (hfl : ρE.fl = ρ.fl)
    (hlenv : Anon.mapLenvA ρE.lenv = Anon.mapLenvA (ParBox.mapLenv np ρ.lenv)) {tb : LBTerm}
    {t tB ttrue : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t)
    (hu : Uses (pfL E) A Ctx.nil t) {i : InductiveId} {c : Nat}
    (hfo : ∀ o, (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
      o (.construct i c List.nil) → o = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0)
    (n : Nat) (hbox : boxEqB n (Anon.an tb) (Anon.an (ParBox.ap np (erS Ep (pfL E) Ctx.nil t))) = true)
    (hev : Ev ρE tb (.construct i c List.nil))
    (hplE : NaturalModel.SetModel.Real.Plain ρE := by plain) :
    den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0 = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0 := by
  have h := hA.inv hm hi hL hB
  have hE := h.1
  have HS := headSound_of_ok h.1 (h.2.1.ok h.1) ν0
  have OC := openCasesX_asm hm hi hL hB hA A
  have hu' := (uses_agree hE (pfL_ok hE) (canonPf_ok hE) A t .nil hty hfr).1 hu
  have C := ((real_fundamentalX hE HS (canonPf_ok hE) h.2.2.1 OC hty) .nil).1 hu' Fin.elim0
    List.nil rfl
  obtain ⟨w, hw⟩ := C.1
  have hw' : Ev ρ (erS Ep (pfL E) Ctx.nil t) w := by
    rw [erS_agree hE (pfL_ok hE) (canonPf_ok hE) Ep t .nil hty hfr]
    exact hw
  have hfb : ρ.fl.with_constructor_as_block = false := by rw [hB.fl]; rfl
  have a1 := Anon.an_eval hfb (ParBox.ap_eval (np := np) hfb (hB.plain.ev ▸ hw'))
  have hev' : LBEval ρ.fl ρE.lenv tb (.construct i c List.nil) := by
    have := hev
    rw [hplE.ev, hfl] at this
    exact this
  have a2 := Anon.an_eval hfb hev'
  rw [hlenv] at a2
  have a3 := boxEqB_sound n hbox _ a2
  have e := Test.LBEval.deterministic a1 a3
  have hwv : w = .construct i c List.nil := EmitAlpha.ap_an_eq_ctor_nil np (by rw [e]; rfl)
  subst hwv
  exact vdecide_asm hm hi hL hB hA A (pfL_ok hE) hty hfr hu hfo hw'

/-! ## The entry point -/

/-- `EntryCheck.entryCheck` with `boxEqB n` in the α branch. -/
def entryCheckB (n : Nat) (view : Erasure.EnvView) (cfg : Erasure.ErasureConfig) (e : Lean.Expr)
    (np : Kername → Nat) (lenvS : GlobalDeclarations) (s : LBTerm) (i : InductiveId) (c : Nat) :
    Bool :=
  match routeProg view cfg e with
  | some (lenvE, tb) =>
    gdEqB (Anon.mapLenvA (noProjs lenvE)) (Anon.mapLenvA (ParBox.mapLenv np lenvS)) &&
      isCtorVal i c (NaturalModel.LBEvalFuel.lbEvalEnv n lenvE tb) &&
      (boxEqB n (Anon.an tb) (Anon.an (ParBox.ap np s)) ||
        isCtorVal i c (NaturalModel.LBEvalFuel.lbEvalEnv n lenvS s))
  | none => false

/-- `entryCheckB` accepts whatever `entryCheck` accepts. -/
theorem entryCheckB_of {n : Nat} {view : Erasure.EnvView} {cfg : Erasure.ErasureConfig}
    {e : Lean.Expr} {np : Kername → Nat} {lenvS : GlobalDeclarations} {s : LBTerm}
    {i : InductiveId} {c : Nat} (h : EntryCheck.entryCheck n view cfg e np lenvS s i c = true) :
    entryCheckB n view cfg e np lenvS s i c = true := by
  unfold EntryCheck.entryCheck at h
  unfold entryCheckB
  split at h
  · rename_i hr
    rw [hr]
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    rcases h.2 with ha | hw
    · left
      cases n with
      | zero => simpa [boxEqB] using ha
      | succ n => simp [boxEqB, ha]
    · exact Or.inr hw
  · simp at h

/-- **`EntryCheck.vdecide_entry` with the check `entryCheckB`**: type variables boxed at their
redex are related without a run of the program of `erS`. -/
theorem vdecide_entryB {ρ : RParams} {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs}
    {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep)
    (A : Allow ζ) (np : Kername → Nat) {view : Erasure.EnvView} {cfg : Erasure.ErasureConfig}
    {e : Lean.Expr} {t tB ttrue : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t)
    (hu : Uses (pfL E) A Ctx.nil t) {i : InductiveId} {c : Nat}
    (hfo : ∀ o, (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
      o (.construct i c List.nil) → o = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0)
    {s : LBTerm} (hs : erS Ep (pfL E) Ctx.nil t = s)
    (n : Nat) (hchk : entryCheckB n view cfg e np ρ.lenv s i c = true) :
    (∃ lenvE tb inl, Erasure.eraseEntry view cfg e = pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρ.fl lenvE tb (.construct i c List.nil)) ∧
    den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0 = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0 := by
  unfold entryCheckB at hchk
  split at hchk
  · rename_i lenvE tb hr
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
    obtain ⟨⟨hd, hv⟩, hb⟩ := hchk
    obtain ⟨inl, hrun⟩ := routeProg_entry hr
    have hvE : LBEval ρ.fl lenvE tb (.construct i c List.nil) := by
      rw [hB.fl]
      exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (eq_of_isCtorVal hv)
    refine ⟨⟨lenvE, tb, inl, hrun, hvE⟩, ?_⟩
    rcases hb with ha | hw
    · let ρE : RParams := ⟨ρ.fl, noProjs lenvE, ρ.pairV, ρ.nodeV⟩
      rw [← hs] at ha
      exact vdecide_box_parA hm hi hL hB hA A np (ρE := ρE) rfl (gdEqB_sound hd) hty
        hfr hu hfo n ha (LenvTransfer.eval_transfer (equiv_noProjs lenvE) hvE)
    · have hw' : Ev ρ (erS Ep (pfL E) Ctx.nil t) (.construct i c List.nil) := by
        rw [hs]
        rw [hB.plain.ev, hB.fl]
        exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (eq_of_isCtorVal hw)
      have h := hA.inv hm hi hL hB
      exact vdecide_asm hm hi hL hB hA A (pfL_ok h.1) hty hfr hu hfo hw'
  · simp at hchk

/-! ## The type-argument program by the box check -/

section tyArg

open NaturalModel.Struct3.EmitTyArg
open EraseProof.Test.NV1
open NaturalModel.Struct3.EmitMixRec (ρX lokX bEnvX HX1 asmX HSX AX)

/-- The box check relates the emitted main term to the erasure `erS` (the α-check fails:
`alpha_failsTy`). -/
theorem boxTy : boxEqB 4 (Anon.an tbTy) (Anon.an (erS DefPolyInst.EpB1 (pfL E1) Ctx.nil tTy)) = true := by
  rw [erS_tTy]; decide +kernel

/-- The check that `vdecide_entryB` takes on the type-argument program, with the program of `erS`
not run (the run branch is not evaluated: the α branch accepts). -/
theorem chkTy : entryCheckB 1000 TyArgRun.view TyArgRun.cfg TyArgRun.e (fun _ => 0) ρX.lenv
    (.app (.lambda .anon (.app (.app (.lambda .anon (.lambda .anon (.bvar 0))) (.bvar 0))
      (.construct iidB 1 List.nil))) .box) iidB 1 = true := by
  decide +kernel

/-- **`vdecide_entryB` on the type-argument program**: the α branch with the type variable boxed
at its redex. -/
theorem vdecide_tyArg_entryB :
    (∃ lenvE tb inl, Erasure.eraseEntry TyArgRun.view TyArgRun.cfg TyArgRun.e =
        pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρX.fl lenvE tb (.construct iidB 1 List.nil)) ∧
    den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil tTy Fin.elim0 =
      den E1 (MR hm hi ρX) (HX1 hm hi) ν0 Ctx.nil (mT ηB1) Fin.elim0 :=
  vdecide_entryB hm hi lokX bEnvX (asmX hm hi) AX (fun _ => 0) tTy_typed tTy_frag
    (ListProp.uses_all _ AX (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρX wf1 (HSX hm hi) hb1
      (wL_B hm hi lokX _ _) (fun _ _ _ _ _ _ => rfl))
    erS_tTy 1000 chkTy

end tyArg

end NaturalModel.Struct3.EntryBox
