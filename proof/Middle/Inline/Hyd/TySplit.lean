import Middle.Inline.Hyd.PrepSplit

/-!
# The typing of one term, in steps

`EnvAt.defn` and `EnvAt.thm` (`PrepSplit.lean`) type a value in one evaluation. The proof of an equation can have many conversions, and Lean's kernel
keeps the caches of all of them. Here the typing of a term is cut along the term, with one evaluation for each conversion:

* `ty_infer`: a term whose type is inferred in one evaluation;
* `ty_app`, `ty_appS`: an application, from its function and its argument; `ty_appS` infers the type of the argument in the same evaluation;
* `ty_lam`: an abstraction; `ok_snoc` is its context;
* `ty_conv`: another type that is equal by definition.

They are the cases of `SlowF.infer`, with the types as data. `EnvAt.defnOf` and `EnvAt.thmOf` take the typing as a premise.

Counterpart: none.
-/

open Lean Erasure EraseProof Metalean
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF EraseProof.ProgModel.QEnv
open EraseProof.MachineEnv EraseProof.MachineEnv.Lit EraseProof.MachineEnv.Lazy
open Middle.FrontProg.Closed Middle.FrontProg.EnvLit Middle.ComposeK.Iface13

namespace Middle.Inline.Hyd.Prep

variable {ζ : Sigs} {E : Env ζ} {l n : Nat} {Γ : Ctx ζ l 0 n}

/-! ## The judgments, as constants for the metaprogram -/

/-- `Γ` is a context of `E`. -/
def OkAt (E : Env ζ) (Γ : Ctx ζ l 0 n) : Prop := E[Γ] ⊢ ok

/-- `T` is a type in `Γ`. -/
def TypAt (E : Env ζ) (Γ : Ctx ζ l 0 n) (T : Metalean.Expr ζ l n) : Prop := E[Γ] ⊢ T typ

/-- `e` has the type `T` in `Γ`. -/
def TyAt (E : Env ζ) (Γ : Ctx ζ l 0 n) (e T : Metalean.Expr ζ l n) : Prop := E[Γ] ⊢ e : T

/-- The empty context. -/
def ctxNil (ζ : Sigs) (l : Nat) : Ctx ζ l 0 0 := .nil

/-- The context with one more variable. -/
def ctxSnoc (Γ : Ctx ζ l 0 n) (A : Metalean.Expr ζ l n) : Ctx ζ l 0 (n + 1) := Γ.snoc A

theorem ok_nil : OkAt E (ctxNil ζ l) := ctxWF_nil

theorem ok_snoc {A : Metalean.Expr ζ l n} (hG : OkAt E Γ) (hA : TypAt E Γ A) : OkAt E (ctxSnoc Γ A) :=
  have hG : E[Γ] ⊢ ok := hG
  hG.snoc hA

/-! ## The rules -/

/-- The check that `A` is a type. -/
def typB (f : Nat) (hE : EnvWF E) (hG : OkAt E Γ) (A : Metalean.Expr ζ l n) : Bool := ((SlowG.recG f).checkIsType hE hG A).toBool

theorem typ_of {A : Metalean.Expr ζ l n} (f : Nat) (hE : EnvWF E) (hG : OkAt E Γ) (hb : typB f hE hG A = true) : TypAt E Γ A := by
  unfold typB at hb
  match hc : (SlowG.recG f).checkIsType hE hG A with
  | .ok a => exact ⟨a.1, a.2⟩
  | .error _ => rw [hc] at hb; cases hb

/-- The type of `e` is inferred, and it is `T`. -/
def inferB (f : Nat) (hE : EnvWF E) (hG : OkAt E Γ) (e T : Metalean.Expr ζ l n) : Bool :=
  match (SlowG.recG f).infer hE hG e with
  | .ok ⟨T', _⟩ => eqE T' T
  | .error _ => false

theorem ty_infer {e T : Metalean.Expr ζ l n} (f : Nat) (hE : EnvWF E) (hG : OkAt E Γ) (hb : inferB f hE hG e T = true) : TyAt E Γ e T := by
  unfold inferB at hb
  split at hb
  · rename_i T' h _
    cases eqE_sound hb
    exact h
  · cases hb

/-- The function type `F` takes an argument `a` of the type `A`, with the result type `T`. -/
def appB (f : Nat) (hE : EnvWF E) (hG : OkAt E Γ) (F A a T : Metalean.Expr ζ l n) (hF : E[Γ] ⊢ F typ) (hA : E[Γ] ⊢ A typ) : Bool :=
  match (SlowG.recG f).whnfType hE hG F hF with
  | .ok ⟨.forallE A' B, h⟩ => eqE (B.inst a) T &&
      ((SlowG.recG f).checkTypeEq hE hG A A' hA (have ⟨_, hpi⟩ := h.right; hpi.forallE_inv.1)).toBool
  | _ => false

theorem ty_app {e a F A T : Metalean.Expr ζ l n} (f : Nat) (hE : EnvWF E) (hG : OkAt E Γ) (he : TyAt E Γ e F) (ha : TyAt E Γ a A)
    (hb : appB f hE hG F A a T (Defeq.regular he) (Defeq.regular ha) = true) : TyAt E Γ (.app e a) T := by
  unfold appB at hb
  split at hb
  · rename_i A' B h _
    rw [Bool.and_eq_true] at hb
    cases eqE_sound hb.1
    have hconv := holds_of_toBool hb.2
    have hpi : E[Γ] ⊢ e : .forallE A' B := h.conv he
    obtain ⟨_, hty⟩ := hpi.regular
    obtain ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hty.forallE_inv
    exact .appDF ht ht' hpi (hconv.conv ha) (ht'.inst_congr (hconv.conv ha))
  · cases hb

/-- `appB` with the inferred type of `a`. -/
def appSB (f : Nat) (hE : EnvWF E) (hG : OkAt E Γ) (F a T : Metalean.Expr ζ l n) (hF : E[Γ] ⊢ F typ) : Bool :=
  match (SlowG.recG f).infer hE hG a with
  | .ok ⟨A, ha⟩ => appB f hE hG F A a T hF ha.regular
  | .error _ => false

theorem ty_appS {e a F T : Metalean.Expr ζ l n} (f : Nat) (hE : EnvWF E) (hG : OkAt E Γ) (he : TyAt E Γ e F)
    (hb : appSB f hE hG F a T (Defeq.regular he) = true) : TyAt E Γ (.app e a) T := by
  unfold appSB at hb
  split at hb
  · rename_i A ha _
    exact ty_app f hE hG he ha hb
  · cases hb

theorem ty_lam {A : Metalean.Expr ζ l n} {b B : Metalean.Expr ζ l (n + 1)} (hA : TypAt E Γ A) (hbody : TyAt E (ctxSnoc Γ A) b B) :
    TyAt E Γ (.lam A b) (.forallE A B) := by
  obtain ⟨_, ht⟩ := hA
  have hbody : E[Γ.snoc A] ⊢ b : B := hbody
  obtain ⟨_, ht'⟩ := hbody.regular
  exact .lamDF ht ht' ht' hbody hbody

/-- The types `A` and `T` are equal by definition. -/
def convTB (f : Nat) (hE : EnvWF E) (hG : OkAt E Γ) (A T : Metalean.Expr ζ l n) (hA : E[Γ] ⊢ A typ) (hT : TypAt E Γ T) : Bool :=
  ((SlowG.recG f).checkTypeEq hE hG A T hA hT).toBool

theorem ty_conv {e A T : Metalean.Expr ζ l n} (f : Nat) (hE : EnvWF E) (hG : OkAt E Γ) (he : TyAt E Γ e A) (hT : TypAt E Γ T)
    (hb : convTB f hE hG A T (Defeq.regular he) hT = true) : TyAt E Γ e T :=
  (holds_of_toBool hb).conv he

/-! ## Declarations with typed data -/

variable {F : DefinitionVal → Lean.Expr} {P : List ConstantInfo} {B : Binds ζ}

/-- The translation of a closed term. -/
def trB (f : Nat) (hE : EnvWF E) (B : Binds ζ) (lps : List Name) (e : Lean.Expr) (t : Metalean.Expr ζ lps.length 0) : Bool :=
  trG (B := B) (SlowG.recG f) hE f e t

/-- **A definition whose type `t` and value `e` are typed.** -/
theorem EnvAt.defnOf {new : Name → Option Lean.Expr} (h : EnvAt (valOf new) P E B) (f : Nat) (hE : EnvWF E) {v : DefinitionVal}
    (t e : Metalean.Expr ζ v.levelParams.length 0) (hb : ((new v.name).isNone && defB P v) = true)
    (htr : trB f hE B v.levelParams v.type t = true) (hval : trB f hE B v.levelParams v.value e = true)
    (hT : TypAt E (ctxNil ζ v.levelParams.length) t) (ht : TyAt E (ctxNil ζ v.levelParams.length) e t) :
    EnvAt (valOf new) (.defnInfo v :: P) (E.snoc (.def t e)) (setC B v.name .def v.levelParams.length) := by
  rw [Bool.and_eq_true] at hb
  have he := trM_of_G hval
  exact h.defnT hb.2 (trM_of_G htr) he hT (valOf_none hb.1 ▸ he) ht

/-- The check that `A` is a proposition. -/
def propB (f : Nat) (hE : EnvWF E) (hG : OkAt E Γ) (A : Metalean.Expr ζ l n) : Bool :=
  match (SlowG.recG f).checkIsType hE hG A with
  | .ok ⟨u, _⟩ => decide (u = .zero)
  | .error _ => false

theorem prop_of {A : Metalean.Expr ζ l n} {f : Nat} {hE : EnvWF E} {hG : OkAt E Γ} (hb : propB f hE hG A = true) : E[Γ] ⊢ A : .prop := by
  unfold propB at hb
  split at hb
  · rename_i u h _
    cases of_decide_eq_true hb
    exact h
  · cases hb

/-- **A theorem whose proof `e` is typed.** -/
theorem EnvAt.thmOf (h : EnvAt F P E B) (f : Nat) (hE : EnvWF E) {v : TheoremVal} (t e : Metalean.Expr ζ v.levelParams.length 0)
    (hb : thmB P v = true)
    (htr : trB f hE B v.levelParams v.type t = true) (hprop : propB f hE (ok_nil (l := v.levelParams.length)) t = true)
    (ht : TyAt E (ctxNil ζ v.levelParams.length) e t) :
    EnvAt F (.thmInfo v :: P) (E.snoc (.opaque t)) (setC B v.name .opaque v.levelParams.length) := by
  exact h.thmT hb (trM_of_G htr) (prop_of hprop) ht

end Middle.Inline.Hyd.Prep
