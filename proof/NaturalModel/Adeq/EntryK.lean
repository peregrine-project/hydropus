import NaturalModel.Adeq.StructAdeq
import NaturalModel.Adeq.AlphaSimK

set_option autoImplicit false

/-!
# The α-check at the emitted names

`alphaCheck` (file `StructAdeq`) compares the emitted declaration list with STRUCT's as lists.
STRUCT's λ□ environment always declares the block `B` (`BEnv`), which a program that does not use
`B` does not declare, so that comparison fails on such programs. `alphaCheckK` compares the two
environments only at the names the emitted program declares (`K`), and checks that the emitted
main term and the emitted constant bodies refer to these names only. By `alpha_evalK` this
suffices to transfer STRUCT's run (`adeq_entryK`). Nothing is evaluated by the check.
-/

namespace NaturalModel.Adeq

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS pfL InFrag Uses Allow Val ν0)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.EntryCheck (routeProg routeProg_entry noProjs equiv_noProjs gdeclEqB
  gdeclEqB_sound lookupConst_noProjs)
open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.LenvTransfer (LenvEquiv eval_transfer)
open NaturalModel.Struct3.Anon (an mapLenvA lookupConst_mapA lookupInd_mapA)
open NaturalModel.Struct3.ParBox (ap ap_eval mapLenv kername_eq_of_beq)

universe u

/-! ## The check -/

/-- The names a declaration list declares. -/
def keysB (l : GlobalDeclarations) (kn : Kername) : Bool := l.any fun d => d.1 == kn

/-- Boolean equality of two lookups. -/
def optDeclEqB : Option (Kername × GlobalDecl) → Option (Kername × GlobalDecl) → Bool
  | none, none => true
  | some a, some b => (a.1 == b.1) && gdeclEqB a.2 b.2
  | _, _ => false

theorem optDeclEqB_sound : ∀ {a b : Option (Kername × GlobalDecl)}, optDeclEqB a b = true → a = b
  | none, none, _ => rfl
  | some a, some b, h => by
    simp only [optDeclEqB, Bool.and_eq_true] at h
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    have e1 : a1 = b1 := kername_eq_of_beq _ _ h.1
    have e2 : a2 = b2 := gdeclEqB_sound _ _ h.2
    rw [e1, e2]
  | none, some _, h => by simp [optDeclEqB] at h
  | some _, none, h => by simp [optDeclEqB] at h

/-- The names of an emitted constant body lie in `K`. -/
def bodyNamesB (K : Kername → Bool) : Kername × GlobalDecl → Bool
  | (_, .constantDecl ⟨some b⟩) => nm K b
  | _ => true

/-- **The α-check at the emitted names**: the emitted main term is STRUCT's erasure `s` up to
binder names and parameter boxes; the emitted declarations (projection names removed) agree with
STRUCT's (`lenvS`, parameters boxed) at every name the emitted program declares, up to binder
names; the emitted main term and constant bodies refer to these names only. -/
def alphaCheckK (view : Erasure.EnvView) (cfg : Erasure.ErasureConfig) (e : Lean.Expr)
    (np : Kername → Nat) (lenvS : GlobalDeclarations) (s : LBTerm) : Bool :=
  match routeProg view cfg e with
  | some (lenvE, tb) =>
    lbEqB (an tb) (an (ap np s)) && nm (keysB lenvE) tb &&
      lenvE.all (fun d => optDeclEqB ((mapLenvA (mapLenv np lenvS)).find? (·.1 == d.1))
        ((mapLenvA (noProjs lenvE)).find? (·.1 == d.1))) &&
      lenvE.all (bodyNamesB (keysB lenvE))
  | none => false

/-! ## Soundness of the check -/

theorem keysB_eq {l : GlobalDeclarations} {kn : Kername} (h : keysB l kn = true) :
    ∃ d ∈ l, d.1 = kn := by
  unfold keysB at h
  obtain ⟨d, hd, e⟩ := List.any_eq_true.1 h
  exact ⟨d, hd, kername_eq_of_beq _ _ e⟩

theorem mem_of_lookupConst {l : GlobalDeclarations} {kn : Kername} {cb : ConstantBody}
    (h : lookupConst l kn = some cb) : ∃ kn', (kn', GlobalDecl.constantDecl cb) ∈ l := by
  unfold lookupConst at h
  split at h
  · rename_i kn' cb' hf
    cases h
    exact ⟨kn', List.mem_of_find?_eq_some hf⟩
  · cases h

/-- The environments `alphaCheckK` relates satisfy the hypotheses of `alpha_evalK`. -/
theorem alphaK_env {l₁ lenvE : GlobalDeclarations}
    (hd : lenvE.all (fun d => optDeclEqB ((mapLenvA l₁).find? (·.1 == d.1))
      ((mapLenvA (noProjs lenvE)).find? (·.1 == d.1))) = true)
    (hbn : lenvE.all (bodyNamesB (keysB lenvE)) = true) :
    (∀ kn, keysB lenvE kn = true →
      lookupConst (mapLenvA l₁) kn = lookupConst (mapLenvA (noProjs lenvE)) kn) ∧
    (∀ ind : InductiveId, keysB lenvE ind.mutualBlockName = true →
      lookupInd l₁ ind = lookupInd (noProjs lenvE) ind) ∧
    (∀ kn cb b, keysB lenvE kn = true → lookupConst l₁ kn = some cb → cb.cst_body = some b →
      nm (keysB lenvE) b = true) := by
  have hf : ∀ kn, keysB lenvE kn = true →
      (mapLenvA l₁).find? (·.1 == kn) = (mapLenvA (noProjs lenvE)).find? (·.1 == kn) := by
    intro kn hk
    obtain ⟨d, hdm, rfl⟩ := keysB_eq hk
    exact optDeclEqB_sound (List.all_eq_true.1 hd d hdm)
  have hc : ∀ kn, keysB lenvE kn = true →
      lookupConst (mapLenvA l₁) kn = lookupConst (mapLenvA (noProjs lenvE)) kn := by
    intro kn hk
    unfold lookupConst
    rw [hf kn hk]
  refine ⟨hc, fun ind hk => ?_, fun kn cb b hk hl hb => ?_⟩
  · rw [← lookupInd_mapA l₁, ← lookupInd_mapA (noProjs lenvE)]
    unfold lookupInd
    rw [hf _ hk]
  · have e := hc kn hk
    rw [lookupConst_mapA, lookupConst_mapA, hl] at e
    cases h2 : lookupConst (noProjs lenvE) kn with
    | none => rw [h2] at e; cases e
    | some cb₂ =>
      rw [h2] at e
      simp only [Option.map_some, Option.some.injEq, ConstantBody.mk.injEq, hb] at e
      cases h3 : cb₂.cst_body with
      | none => rw [h3] at e; cases e
      | some b₂ =>
        rw [h3] at e
        have eb := Option.some.inj e
        rw [lookupConst_noProjs] at h2
        obtain ⟨kn', hmem⟩ := mem_of_lookupConst h2
        have hb2 := List.all_eq_true.1 hbn _ hmem
        obtain ⟨cbb⟩ := cb₂
        simp only at h3
        subst h3
        simp only [bodyNamesB] at hb2
        rw [← nm_an, eb, nm_an]
        exact hb2

/-- **Adequacy of the emitted program under the α-check at the emitted names.** -/
theorem adeq_entryK {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams} {L : List (GBlk ρ)} (hL : LOK L)
    (hB : BEnv ρ) {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ}
    (hA : Asm hm hi L E H Ep) (A : Allow ζ) (np : Kername → Nat) {view : Erasure.EnvView}
    {cfg : Erasure.ErasureConfig} {e : Lean.Expr} {t tB : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB)
    (hfr : InFrag t) (hu : Uses (pfL E) A Ctx.nil t) {s : LBTerm}
    (hs : erS Ep (pfL E) Ctx.nil t = s) (hchk : alphaCheckK view cfg e np ρ.lenv s = true) :
    ∃ lenvE tb inl, Erasure.eraseEntry view cfg e = pure (.untyped lenvE (some tb), inl) ∧
      ∃ v w, LBEval defaultFlags lenvE tb v ∧ an v = an (ap np w) ∧
        Ev ρ (erS Ep (pfL E) Ctx.nil t) w ∧ Val ρ w ∧
        (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
          (den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0) w := by
  unfold alphaCheckK at hchk
  split at hchk
  · rename_i lenvE tb hr
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨ha, hn⟩, hd⟩, hbn⟩ := hchk
    obtain ⟨inl, hrun⟩ := routeProg_entry hr
    obtain ⟨⟨w, hw⟩, hall⟩ := adeq_struct hm hi hL hB hA A hty hfr hu
    obtain ⟨hv, hR⟩ := hall w hw
    have hfb : ρ.fl.with_constructor_as_block = false := by rw [hB.fl]; rfl
    have hw' : LBEval ρ.fl ρ.lenv s w := by rw [← hs, ← hB.plain.ev]; exact hw
    have h1 := ap_eval (np := np) hfb hw'
    obtain ⟨hc, hi', hb⟩ := alphaK_env hd hbn
    have hns : nm (keysB lenvE) (ap np s) = true := by
      rw [← nm_an, ← lbEqB_sound ha, nm_an]
      exact hn
    obtain ⟨v, hv1, ev, -⟩ := alpha_evalK hfb hc hi' hb h1 hns tb (lbEqB_sound ha)
    have hv2 := eval_transfer (lenvEquiv_symm (equiv_noProjs lenvE)) hv1
    rw [hB.fl] at hv2
    exact ⟨lenvE, tb, inl, hrun, v, w, hv2, ev, hw, hv, hR⟩
  · simp at hchk

end NaturalModel.Adeq
