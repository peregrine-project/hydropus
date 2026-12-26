import Pipeline.Spec.Statements
import Middle.M4.NamesSplit

/-!
# Counterexamples: the λpure passes P1–P5 do not preserve `WfPure`

`not_P1_statement` to `not_P5_statement` refute, for each of the passes P1–P5, the statement that
it preserves `WfPure`.

`WfPure ds` contains the fragment check `InFragment` on the translated declarations
(`declB`). For a declaration whose body has a self tail call `let r := fap f args; return r`
(`hasSelfTail`), `declB` checks the body with the self-loop signature, and then every other call
of `f` in the body must also be a tail call (`chkB`, case `fap` with `sl = some (f, ps)`): the
emitter compiles the self tail calls of such a declaration to a loop. A pass that creates a
self tail call in a declaration that also has a non-tail self call turns a declaration that the
check accepts into one that it refuses:

* P1 (`knownDs`): `let y := pap f []; let r := fvar y [a]; return r` becomes the call
  `let r := fap f [a]; return r` (`cexK`).
* P4 (`deadDs`): `let a := fap f [c]; let b := lit 0; return a` loses the dead `let b` and
  becomes `let a := fap f [c]; return a` (`cexD`).

P2 and P3 (`uncurryDsP PB spec`) read the arities of `progP PB ds`, the program with pass B's
builtins: the saturated application `let y := pap Nat.beq [a]; let r := fvar y [b]` becomes
`fap Nat.beq [a, b]` with an object binder; the emitter's builtin `Nat.beq` returns a `UInt8`
(`builtinSig`), and only the wrapper `passB.natw.Nat.beq` (which `wrapDs` substitutes for the
partial application) returns an object, so `fapB` fails (`cexU`).

P5 (`globDsP PB`) binds every selected constant `c` in the entry's prelude at an object binder,
`let gOf c : tobj := fap c []` (`initCode`, `LcnfProof.PassB.letV`). A static allocating constant
whose declared type is a scalar (`UInt8`, returning a `UInt8` literal after allocating a
constructor) is selected (`constOK` reads neither the type nor the returned variable), and the
prelude's call fails `fapB` (`rtyIs tobj (.u 8)`) (`cexG`).

The inputs pass the whole of `WfPure` (all six conjuncts, at the emitter's widths); the outputs
fail `progBN`. All facts are kernel evaluations (`decide +kernel`).

Counterpart: none in CertiRocq (its λANF passes preserve `unique_bindings` and
`closed_fundefs`, invariants that do not mention the shape of the code generator's loops).
-/

open Lean Lean.Compiler.LCNF
open Pipeline.Spec E2E.NatW E2E.NatE2E

namespace Middle.M4.WfCex

open LcnfProof.PassB (mkDecl letV tobjTy mainName)

/-- A variable. -/
def v (n : Nat) : FVarId := ⟨.num `cex.x n⟩

/-- The recursive declaration of the counterexamples. -/
def fName : Name := `cex.f

/-- The entry: `let n := 5; let r := fap f [n]; return r`. -/
def mainD : Decl .impure :=
  mkDecl mainName List.nil (letV (v 0) (.lit (.nat 5)) (letV (v 1) (.fap fName #[.fvar (v 0)]) (.return (v 1))))

/-! ## P1 -/

/-- `f x := let a := fap f [x]; let y := pap f []; let r := fvar y [a]; return r`. -/
def fK : Decl .impure :=
  mkDecl fName (List.cons (v 10) List.nil) (letV (v 11) (.fap fName #[.fvar (v 10)])
    (letV (v 12) (.pap fName #[]) (letV (v 13) (.fvar (v 12) #[.fvar (v 11)]) (.return (v 13)))))

def cexK : Array (Decl .impure) := #[mainD, fK]

theorem cexK_wf : WfPure cexK := (Middle.M4.NamesSplit.wfPure_iff_E _).mpr (by decide +kernel)

theorem cexK_out_not_wf : ¬ WfPure (Middle.Known.knownDs cexK) := by
  rw [Middle.M4.NamesSplit.wfPure_iff_E]; decide +kernel

/-- **The statement of P1 is false.** -/
theorem not_P1_statement : ¬ P1_statement := fun h => cexK_out_not_wf (h _ cexK_wf)

/-! ## P4 -/

/-- `f x := let c := fap f [x]; let a := fap f [c]; let b := 0; return a`. -/
def fD : Decl .impure :=
  mkDecl fName (List.cons (v 10) List.nil) (letV (v 11) (.fap fName #[.fvar (v 10)])
    (letV (v 12) (.fap fName #[.fvar (v 11)]) (letV (v 13) (.lit (.nat 0)) (.return (v 12)))))

def cexD : Array (Decl .impure) := #[mainD, fD]

theorem cexD_wf : WfPure cexD := (Middle.M4.NamesSplit.wfPure_iff_E _).mpr (by decide +kernel)

theorem cexD_out_not_wf : ¬ WfPure (Middle.Dead.deadDs cexD) := by
  rw [Middle.M4.NamesSplit.wfPure_iff_E]; decide +kernel

/-- **The statement of P4 is false.** -/
theorem not_P4_statement : ¬ P4_statement := fun h => cexD_out_not_wf (h _ cexD_wf)

/-! ## P2, P3 -/

/-- The entry: `let a := 1; let b := 2; let y := pap Nat.beq [a]; let r := fvar y [b]; return r`. -/
def mainU : Decl .impure :=
  mkDecl mainName List.nil (letV (v 0) (.lit (.nat 1)) (letV (v 1) (.lit (.nat 2))
    (letV (v 2) (.pap ``Nat.beq #[.fvar (v 0)]) (letV (v 3) (.fvar (v 2) #[.fvar (v 1)])
      (.return (v 3))))))

def cexU : Array (Decl .impure) := #[mainU]

theorem cexU_wf : WfPure cexU := (Middle.M4.NamesSplit.wfPure_iff_E _).mpr (by decide +kernel)

theorem cexU_out_not_wf (spec : Bool) :
    ¬ WfPure (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB spec cexU) := by
  rw [Middle.M4.NamesSplit.wfPure_iff_E]; cases spec <;> decide +kernel

/-- **The statement of P2 is false.** -/
theorem not_P2_statement : ¬ P2_statement := fun h => cexU_out_not_wf false (h _ cexU_wf)

/-- **The statement of P3 is false.** -/
theorem not_P3_statement : ¬ P3_statement := fun h => cexU_out_not_wf true (h _ cexU_wf)

/-! ## P5 -/

/-- A static constant that allocates and returns a scalar:
`c : UInt8 := let o := 0; let b := ctor C [o]; let a : UInt8 := 1; return a`. -/
def cName : Name := `cex.c

def cC : Decl .impure :=
  { name := cName, levelParams := [], type := .const `UInt8 List.nil, params := #[],
    value := .code (letV (v 20) (.lit (.nat 0))
      (.let { fvarId := v 21, binderName := `x, type := tobjTy,
              value := .ctor { name := `cex.C, cidx := 0, size := 1, usize := 0, ssize := 0 }
                #[.fvar (v 20)] }
        (.let { fvarId := v 22, binderName := `x, type := .const `UInt8 List.nil,
                value := .lit (.uint8 1) } (.return (v 22))))),
    inlineAttr? := none }

/-- The entry: `let n := 5; return n`. -/
def mainG : Decl .impure :=
  mkDecl mainName List.nil (letV (v 0) (.lit (.nat 5)) (.return (v 0)))

def cexG : Array (Decl .impure) := #[mainG, cC]

theorem cexG_wf : WfPure cexG := (Middle.M4.NamesSplit.wfPure_iff_E _).mpr (by decide +kernel)

theorem cexG_out_not_wf : ¬ WfPure (Middle.M4.Glob.globDsP Middle.M4.PB cexG) := by
  rw [Middle.M4.NamesSplit.wfPure_iff_E]; decide +kernel

/-- **The statement of P5 is false.** -/
theorem not_P5_statement : ¬ P5_statement := fun h => cexG_out_not_wf (h _ cexG_wf)

/-- **The conjunction of the five statements is false**, so a theorem that takes it as a
hypothesis cannot be applied. -/
theorem not_P_statement : ¬ P_statement := fun h => not_P1_statement h.1

end Middle.M4.WfCex
