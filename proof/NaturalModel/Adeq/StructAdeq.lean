import NaturalModel.Adeq.AlphaSim
import NaturalModel.Struct3.EntryCheck

set_option autoImplicit false

/-!
# Adequacy of the erased program over the glued model

The assembly tower `MR hm hi ρ` is a model of Metalean (`Models`) whose types carry a
realizer relation on closed λ□ values (`SR hm hi ρ`, Kleene realizability over the λ□ environment
`ρ`). Its codes carry their level, so a proposition is realised by `□` alone, `propext` and
`Quot.sound` hold in it, and its fundamental theorem `real_fundamentalX` is the
glued model's fundamental lemma: the erasure `erS Ep (pfL E)` of a typed term evaluates, and every
result realises the denotation.

* `adeq_struct`: for every term of an assembled environment (`Asm`), the erasure `erS` evaluates to
  a value realising the term's denotation. No run of the source or of the program is assumed.
* `alphaCheck`: the comparison of the program that `#erase`'s entry point emits with the erasure
  `erS`, up to binder names, parameter boxes and projection names, by syntax only. It evaluates
  nothing.
* `adeq_entry`: under `alphaCheck`, the emitted main term evaluates in the emitted declarations,
  to a value α-equivalent to the realizer of `erS` with parameter boxes (`alpha_eval`).
-/

namespace NaturalModel.Adeq

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS erSS pfL pfL_ok InFrag Uses Allow real_fundamentalX canonPf_ok
  uses_agree erS_agree Val ν0)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.EntryCheck (gdEqB gdEqB_sound routeProg routeProg_entry noProjs
  equiv_noProjs)
open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.LenvTransfer (LenvEquiv eval_transfer)
open NaturalModel.Struct3.Anon (an mapLenvA)
open NaturalModel.Struct3.ParBox (ap ap_eval mapLenv)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The fundamental lemma at closed terms -/

/-- **Adequacy of the erasure `erS`**: in an assembled environment, the erasure of a closed typed
term in the fragment evaluates, and every result is a λ□ value realising the term's denotation
at its type. -/
theorem adeq_struct {ρ : RParams} {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs}
    {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep)
    (A : Allow ζ) {t tB : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t)
    (hu : Uses (pfL E) A Ctx.nil t) :
    (∃ w, Ev ρ (erS Ep (pfL E) Ctx.nil t) w) ∧
      ∀ w, Ev ρ (erS Ep (pfL E) Ctx.nil t) w → Val ρ w ∧
        (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
          (den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0) w := by
  have h := hA.inv hm hi hL hB
  have hE := h.1
  have HS := headSound_of_ok h.1 (h.2.1.ok h.1) ν0
  have OC := openCasesX_asm hm hi hL hB hA A
  have hu' := (uses_agree hE (pfL_ok hE) (canonPf_ok hE) A t .nil hty hfr).1 hu
  have C := ((real_fundamentalX hE HS (canonPf_ok hE) h.2.2.1 OC hty) .nil).1 hu' Fin.elim0
    List.nil rfl
  have he := erS_agree hE (pfL_ok hE) (canonPf_ok hE) Ep t .nil hty hfr
  refine ⟨?_, fun w hw => ?_⟩
  · obtain ⟨w, hw⟩ := C.1
    exact ⟨w, by rw [he]; exact hw⟩
  · rw [he] at hw
    exact C.2 w hw

/-! ## The program `#erase` emits -/

/-- **The α-check**: the pure path of `#erase`'s entry point emits a program whose declarations
(without projection names) and main term agree with the erasure `s` in the declarations `lenvS`, up to binder
names and with the parameters of constructors boxed (`np`). A comparison of syntax; nothing is
evaluated. -/
def alphaCheck (view : Erasure.EnvView) (cfg : Erasure.ErasureConfig) (e : Lean.Expr)
    (np : Kername → Nat) (lenvS : GlobalDeclarations) (s : LBTerm) : Bool :=
  match routeProg view cfg e with
  | some (lenvE, tb) =>
    gdEqB (mapLenvA (noProjs lenvE)) (mapLenvA (mapLenv np lenvS)) &&
      lbEqB (an tb) (an (ap np s))
  | none => false

theorem lenvEquiv_symm {l₁ l₂ : GlobalDeclarations} (h : LenvEquiv l₁ l₂) :
    LenvEquiv l₂ l₁ :=
  ⟨fun kn => (h.const kn).symm, fun ind c => (h.ctor ind c).symm, fun ind => (h.ind ind).symm,
    fun ind c => (h.ctorN ind c).symm⟩

/-- **Adequacy of the emitted program under the α-check.** The main term that `#erase`'s entry
point emits evaluates in the emitted declarations; its value is α-equivalent to the parameter-boxed
form of a value of the erasure `erS`, which realises the term's denotation. -/
theorem adeq_entry {ρ : RParams} {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs}
    {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep)
    (A : Allow ζ) (np : Kername → Nat) {view : Erasure.EnvView} {cfg : Erasure.ErasureConfig}
    {e : Lean.Expr} {t tB : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t)
    (hu : Uses (pfL E) A Ctx.nil t) {s : LBTerm} (hs : erS Ep (pfL E) Ctx.nil t = s)
    (hchk : alphaCheck view cfg e np ρ.lenv s = true) :
    ∃ lenvE tb inl, Erasure.eraseEntry view cfg e = pure (.untyped lenvE (some tb), inl) ∧
      ∃ v w, LBEval defaultFlags lenvE tb v ∧ an v = an (ap np w) ∧
        Ev ρ (erS Ep (pfL E) Ctx.nil t) w ∧ Val ρ w ∧
        (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
          (den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0) w := by
  unfold alphaCheck at hchk
  split at hchk
  · rename_i lenvE tb hr
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hd, ha⟩ := hchk
    obtain ⟨inl, hrun⟩ := routeProg_entry hr
    obtain ⟨⟨w, hw⟩, hall⟩ := adeq_struct hm hi hL hB hA A hty hfr hu
    obtain ⟨hv, hR⟩ := hall w hw
    have hfb : ρ.fl.with_constructor_as_block = false := by rw [hB.fl]; rfl
    have hw' : LBEval ρ.fl ρ.lenv s w := by rw [← hs, ← hB.plain.ev]; exact hw
    have h1 := ap_eval (np := np) hfb hw'
    obtain ⟨v, hv1, ev⟩ := alpha_eval_an hfb (gdEqB_sound hd) (lbEqB_sound ha) h1
    have hv2 := eval_transfer (lenvEquiv_symm (equiv_noProjs lenvE)) hv1
    rw [hB.fl] at hv2
    exact ⟨lenvE, tb, inl, hrun, v, w, hv2, ev, hw, hv, hR⟩
  · simp at hchk

end NaturalModel.Adeq
