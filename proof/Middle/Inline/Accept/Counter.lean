import Hydropus.Correct

/-!
# `wcheck` alone does not make the emitter succeed

`wcheck ds` speaks about the names of the builtins only. Two programs that pass it and that the emitter refuses:

* `noDecls`, the program without declarations: it has every size `0`, so no bounds on sizes help (`emit_noDecls`);
* `incName`, a small program with a function named `pg_inc`, a symbol of the emitter: the gate refuses it (`incName_gate`).

So the statement "`wcheck ds` and bounds on sizes give a text" is false. `emits_of_wcheck_false` is its negation, for every bound that the empty program meets.
-/

open Lean Lean.Compiler.LCNF
open E2E.NatW (wcheck)
open LcnfProof.PassB (mkDecl letV mainName)
open Middle.Inline.Hyd

namespace Middle.Inline.Accept

/-- The program without declarations. -/
def noDecls : Array (Decl .impure) := #[]

theorem noDecls_wcheck : wcheck noDecls = true := by decide +kernel

/-- **What a written output says about the gate**: one of the two gates accepted the program after the passes. -/
theorem gate_of_emit {c : Hydropus.Config} {ds : Array (Decl .impure)} {o : Hydropus.Output} (h : Hydropus.emit c ds = .ok o) :
    Middle.Inline.Tag.rcCheckB c.route.kind (c.route.dsBig ds) = true ∨ c.route.gate ds = true := by
  obtain ⟨-, ⟨-, -, -, ht⟩ | ⟨-, -, -, ht⟩ | ⟨-, -, t, ht, -⟩⟩ := Hydropus.emit_ok h
  · exact .inl (Middle.Inline.Checks.bigTextT_ok ht).1
  · exact .inl (Middle.Inline.Checks.bigTextT_ok ht).1
  · exact .inr (Route.text_ok ht).1

/-- The options without the optimiser and without the removal of copies: no pass at all. -/
def plain : Hydropus.Config := { optimize := false, without := ["copyprop", "trap"] }

/-- **The code generator gives no text for the program without declarations.** -/
theorem emit_noDecls : ¬ ∃ o, Hydropus.emit plain noDecls = .ok o := by
  rintro ⟨o, h⟩
  have h1 : Middle.Inline.Tag.rcCheckB plain.route.kind (plain.route.dsBig noDecls) = false := by decide +kernel
  have h2 : plain.route.gate noDecls = false := by decide +kernel
  rcases gate_of_emit h with h | h
  · rw [h1] at h; cases h
  · rw [h2] at h; cases h

/-- **The statement with `wcheck` and any bound `B` on the program is false**, if the empty program meets the bound. -/
theorem emits_of_wcheck_false {B : Hydropus.Config → Array (Decl .impure) → Prop} (hB : B plain noDecls) :
    ¬ ∀ c ds, wcheck ds = true → B c ds → ∃ o, Hydropus.emit c ds = .ok o :=
  fun h => emit_noDecls (h plain noDecls noDecls_wcheck hB)

/-- A program whose main function calls a function with the name `f`. -/
def callName (f : Name) : Array (Decl .impure) :=
  let v (n : Nat) : FVarId := ⟨.num `v n⟩
  #[mkDecl mainName List.nil (letV (v 0) (.lit (.nat 7)) (letV (v 1) (.fap f #[.fvar (v 0)]) (.return (v 1)))),
    mkDecl f (List.cons (v 0) List.nil) (.return (v 0))]

def incName : Array (Decl .impure) := callName `pg_inc

theorem incName_wcheck : wcheck incName = true := by decide +kernel

theorem incName_gate : Middle.Inline.Tag.rcCheckB .br incName = false := by decide +kernel

-- With another name the gate accepts the same program (a test, not a theorem).
#guard Middle.Inline.Tag.rcCheckB .br (callName `f)

end Middle.Inline.Accept
