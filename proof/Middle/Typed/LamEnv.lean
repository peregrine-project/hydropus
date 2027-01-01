import LM.Glue.RealHeads
import NaturalModel.Struct3.NatK

/-!
# The λ□ environments of the connecting lemma

`connect` evaluates the λ□ term of the models in an environment `ρ`. `LamOK fb ρ` lists what it uses: the
constructors and the recursor of `Nat`, and, if `fb = true`, the constructors and the `case` of the block
with the two constant constructors.

* `lamOK_N`: `ρN`, the environment of the models with `Nat` only (`NatI.lean`), without `Bool`;
* `lamOK_NB`: `ρNB`, the environment of the models with `Nat` and `B` (`NatK.lean`), with `Bool`. The models
  give every block of constant constructors the λ□ name `iidB`, so `Bool` has it here.

Counterpart: none.
-/

open EraseProof
open NaturalModel.SetModel.Real (RParams Final Ev)
open NaturalModel.Struct3.NatI (ρN iidN recHN fixN fnN)
open NaturalModel.Struct3.NatK (ρNB)
open EraseProof.Test.NV1 (iidB)
open LM.Glue (lbNum)

namespace Middle.Typed

/-- The λ□ constructor of a truth value. -/
def lbBool (b : Bool) : LBTerm := .construct iidB b.toNat List.nil

/-- The λ□ `case` on a truth value. -/
def caseB (m f t : LBTerm) : LBTerm :=
  .case (iidB, 0) m ((List.nil, f) :: (List.nil, t) :: List.nil)

/-- **What the connecting lemma uses of the λ□ environment.** -/
structure LamOK (fb : Bool) (ρ : RParams) : Prop where
  c0 : Ev ρ (.construct iidN 0 List.nil) (.construct iidN 0 List.nil)
  c1 : ∀ {a w : LBTerm}, Ev ρ a w →
    Ev ρ (.app (.construct iidN 1 List.nil) a) (.app (.construct iidN 1 List.nil) w)
  fixN_app : ∀ {zv sv f a av r : LBTerm}, closedn 0 zv = true → closedn 0 sv = true →
    Ev ρ f (fixN zv sv) → Ev ρ a av → Ev ρ (.app (fnN zv sv) av) r → Ev ρ (.app f a) r
  head : ∀ {zv sv z s : LBTerm}, closedn 0 zv = true → closedn 0 sv = true →
    Ev ρ z zv → Ev ρ s sv → Ev ρ (.app (.app recHN z) s) (fixN zv sv)
  fnN_zero : ∀ {zv sv : LBTerm}, closedn 0 zv = true → closedn 0 sv = true → Final ρ zv →
    Ev ρ (.app (fnN zv sv) (.construct iidN 0 List.nil)) zv
  fnN_succ : ∀ {zv sv pv r : LBTerm}, closedn 0 zv = true → closedn 0 sv = true → Final ρ pv →
    closedn 0 pv = true → Ev ρ (.app (.app sv pv) (.app (fixN zv sv) pv)) r →
    Ev ρ (.app (fnN zv sv) (.app (.construct iidN 1 List.nil) pv)) r
  bool : fb = true → ∀ b, Ev ρ (lbBool b) (lbBool b)
  case : fb = true → ∀ (b : Bool) {m f t w : LBTerm}, Ev ρ m (lbBool b) →
    Ev ρ (match b with | false => f | true => t) w → Ev ρ (caseB m f t) w

theorem lbNum_closed : ∀ k, closedn 0 (lbNum k) = true
  | 0 => rfl
  | k + 1 => by
    simp only [lbNum, closedn, Bool.and_eq_true]
    exact ⟨rfl, lbNum_closed k⟩

theorem LamOK.num {fb : Bool} {ρ : RParams} (h : LamOK fb ρ) : ∀ k, Ev ρ (lbNum k) (lbNum k)
  | 0 => h.c0
  | k + 1 => h.c1 (h.num k)

theorem LamOK.numF {fb : Bool} {ρ : RParams} (h : LamOK fb ρ) (k : Nat) : Final ρ (lbNum k) :=
  ⟨h.num k, fun _ hw => NaturalModel.SetModel.Real.Ev.det hw (h.num k)⟩

/-- **The environment with `Nat` only.** -/
theorem lamOK_N : LamOK false ρN where
  c0 := NaturalModel.Struct3.NatI.ev_c0
  c1 := NaturalModel.Struct3.NatI.ev_c1
  fixN_app h1 h2 := NaturalModel.Struct3.NatI.ev_fixN_app h1 h2
  head h1 h2 := NaturalModel.Struct3.NatI.ev_head h1 h2
  fnN_zero h1 h2 := NaturalModel.Struct3.NatI.ev_fnN_zero h1 h2
  fnN_succ h1 h2 := NaturalModel.Struct3.NatI.ev_fnN_succ h1 h2
  bool h := nomatch h
  case h := nomatch h

/-- **The environment with `Nat` and the block of truth values.** -/
theorem lamOK_NB (fb : Bool) : LamOK fb ρNB where
  c0 := NaturalModel.Struct3.NatK.ev_c0
  c1 := NaturalModel.Struct3.NatK.ev_c1
  fixN_app h1 h2 := NaturalModel.Struct3.NatK.ev_fixN_app h1 h2
  head h1 h2 := NaturalModel.Struct3.NatK.ev_head h1 h2
  fnN_zero h1 h2 := NaturalModel.Struct3.NatK.ev_fnN_zero h1 h2
  fnN_succ h1 h2 := NaturalModel.Struct3.NatK.ev_fnN_succ h1 h2
  bool _ b := by cases b <;> exact .atom rfl
  case _ b := by
    intro m f t w hm hw
    cases b with
    | false => exact LBEval.iota (args := List.nil) rfl hm rfl rfl rfl rfl hw
    | true => exact LBEval.iota (args := List.nil) rfl hm rfl rfl rfl rfl hw

/-- The λ□ environment for the fragment with or without `Bool`. -/
def lamEnv : Bool → RParams
  | false => ρN
  | true => ρNB

theorem lamEnv_ok : ∀ fb, LamOK fb (lamEnv fb)
  | false => lamOK_N
  | true => lamOK_NB true

/-- Closing substitution of a `case` on a truth value. -/
theorem substl_caseB : ∀ (δ : List LBTerm) (m f t : LBTerm),
    substl δ (caseB m f t) = caseB (substl δ m) (substl δ f) (substl δ t)
  | [], _, _, _ => rfl
  | _ :: δ, _, _, _ => substl_caseB δ _ _ _

theorem caseB_closed {k : Nat} {m f t : LBTerm} (h1 : closedn k m = true) (h2 : closedn k f = true)
    (h3 : closedn k t = true) : closedn k (caseB m f t) = true := by
  simp [caseB, closedn, closednB, h1, h2, h3]

end Middle.Typed
