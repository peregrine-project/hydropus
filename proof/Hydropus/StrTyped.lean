import EraseProof.Oracle.Infer
import Hydropus.StrView

/-!
# The translation of a string literal is typed

`strTerm_typed`: in an environment that has the four constants of the kernel's reading of a literal at their types (`StrConsts`), every string literal has a
translation, of the type `String`. The premise does not depend on the literal. The proof is one step for each character, by `TrM.apps`, so it holds for a constructor
that takes its arguments at once (`List.cons`) as for a constant.
-/

set_option autoImplicit false

open Lean Erasure EraseProof
open Metalean (Defeq EnvWF WHRedS Env Sigs Head)

namespace Hydropus

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

/-- The Lean term `e` has a translation of the type `T`, closed and without level parameters. -/
def TrTyped (E : Env ζ) (B : Binds ζ) (e : Lean.Expr) (T : Metalean.Expr ζ 0 0) : Prop :=
  ∃ t, TrM E B .nil .nil .nil e t ∧ E[.nil] ⊢ t : T

/-- The type of functions from `A` to `C`. -/
abbrev arrow (A C : Metalean.Expr ζ 0 0) : Metalean.Expr ζ 0 0 := .forallE A C.wk

/-- **An application of typed translations has one**, of the result type. -/
theorem TrTyped.app (hE : EnvWF E) {f a : Lean.Expr} {A C : Metalean.Expr ζ 0 0} (hf : TrTyped E B f (arrow A C)) (ha : TrTyped E B a A) :
    TrTyped E B (.app f a) C := by
  obtain ⟨f', hf, hfT⟩ := hf
  obtain ⟨a', ha, haT⟩ := ha
  obtain ⟨t, ht, hred⟩ := TrM.apps hf (.cons ha .nil)
  have h : E[.nil] ⊢ .app f' a' : C := by simpa using Defeq.app hfT haT
  exact ⟨t, ht, (WHRedS.defeq hE SrcDefeq.nil_ok hred h).right⟩

/-- **The constants of a string literal at their types**: `nat`, `char`, `list` and `str` are the types `Nat`, `Char`, `List Char` and `String`. -/
structure StrConsts (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive natSig)) (char list str : Metalean.Expr ζ 0 0) : Prop where
  /-- Numerals are the constructors of `Nat`, as `TrM.lit` reads them. -/
  nat : B ``Nat = some (.ind ηN 0) ∧ ∃ o₀ o₁, B ``Nat.zero = some (.ctor ηN 0 0 o₀) ∧ B ``Nat.succ = some (.ctor ηN 0 1 o₁)
  ofNat : TrTyped E B (.const ``Char.ofNat .nil) (arrow (.ind ηN 0 ![] ![] ![]) char)
  nil : TrTyped E B (.app (.const ``List.nil (.zero :: .nil)) (.const ``Char .nil)) list
  cons : TrTyped E B (.app (.const ``List.cons (.zero :: .nil)) (.const ``Char .nil)) (arrow char (arrow list list))
  ofList : TrTyped E B (.const ``String.ofList .nil) (arrow list str)

section
variable {ηN : Head ζ (.inductive natSig)} {char list str : Metalean.Expr ζ 0 0}

/-- The characters of a literal. -/
theorem charsTerm_typed (hE : EnvWF E) (h : StrConsts E B ηN char list str) (cs : List Char) : TrTyped E B (charsTerm cs) list := by
  induction cs with
  | nil => exact h.nil
  | cons c cs ih =>
    obtain ⟨hN, o₀, o₁, h0, h1⟩ := h.nat
    have hn : TrTyped E B (.lit (.natVal c.toNat)) (.ind ηN 0 ![] ![] ![]) := ⟨_, .lit hN h0 h1, OracleInfer.natLitM_typed (lps := .nil) ηN _⟩
    exact ((h.cons.app hE (h.ofNat.app hE hn)).app hE ih)

/-- **The translation of a string literal is typed**, for every literal. -/
theorem strTerm_typed (hE : EnvWF E) (h : StrConsts E B ηN char list str) (s : String) : TrTyped E B (expand (.lit (.strVal s))) str :=
  h.ofList.app hE (charsTerm_typed hE h s.toList)

end

end Hydropus
