import Middle.E2E.RealCode
import Asm.AddTwo
import PureVeir.WeakForm.ExampleRun
import PureVeir.WeakForm.EmitOk

/-!
# The program `add 2` below λ□: the output of pass B and its checks

* `addDs`, `decls_eq`: the declarations that pass B returns for the program of `Asm/AddTwo.lean`, written out, and the kernel's check that
  they are the ones.
* `linked`: the checks on the program that `realizable_code_data` asks for.
-/

open Lean Lean.Compiler.LCNF LcnfProof.PassB
open AsmF.AddTwo
open PureVeir.WeakForm
open PureVeir.WeakForm.Example (TE rtE)
open PureVeir.Proof.RcMain (progC compC tableC rcFragB compB)
open PureVeir.Proof.RcMain.Free (cntMode)
open PureVeir.Proof.Mpn (checkedRun_ok)
open PureVeir.Proof.Mpn.Cnt (cntStart rtCnt_cntRuntime)
open PureVeir.Proof.Loop (idealK_runs idealK_arrRuns)
open EraseProof.Test.NVL (iidN)

namespace RealCode.Add

attribute [local instance] cntStart cntMode

def pb (n : Nat) : FVarId := ⟨.num `_pb n⟩
def ty : Lean.Expr := .const `tobj List.nil
def par (n : Nat) : Param .impure := { fvarId := pb n, binderName := `x, type := ty, borrow := false }
def dec (f : Name) (ps : Array Nat) (b : Code .impure) : Decl .impure :=
  { name := f, levelParams := List.nil, type := ty, params := (ps.toList.map par).toArray, value := .code b, inlineAttr? := none }
def letV (x : Nat) (v : LetValue .impure) (k : Code .impure) : Code .impure :=
  .let { fvarId := pb x, binderName := `x, type := ty, value := v } k
def ret (x : Nat) : Code .impure := .return (pb x)
def args (l : Array Nat) : Array (Arg .impure) := (l.toList.map fun n => .fvar (pb n)).toArray
def ap (f x : Nat) : LetValue .impure := .fvar (pb f) (args #[x])
def pa (f : Name) (l : Array Nat) : LetValue .impure := .pap f (args l)
/-- The constructor `c` of `Nat` with `n` fields. -/
def ci (c n : Nat) : CtorInfo := LcnfProof.PassB.ctorInfo iidN c n
def lam (n : Nat) : Name := .num `passB.lam n
def fixN : Name := .num `passB.fix 6
def addN : Name := .str (.num `passB.c 0) "add"
def ctorN : Name := .num (.num (.num `passB.ctor 1) 0) 1

def d0 := dec (lam 2) #[3] (ret 3)
def d1 := dec (lam 5) #[7, 8] (letV 9 (ap 7 8) <| letV 10 (.ctor (ci 1 1) (args #[9])) <| ret 10)
def d2 := dec (lam 4) #[6] (letV 11 (pa (lam 5) #[6]) <| ret 11)
def d3 := dec (lam 3) #[5] (letV 12 (pa (lam 4) #[]) <| ret 12)
/-- The recursion on the second argument. -/
def d4 := dec fixN #[14, 15, 16] (letV 17 (pa fixN #[14, 15]) <|
  .jp (.mk (pb 18) `jp #[par 19] ty (ret 19)) (.cases ⟨`passB, ty, pb 16,
    #[.ctorAlt (ci 0 0) (.jmp (pb 18) (args #[15])) rfl,
      .ctorAlt (ci 1 1) (letV 20 (.oproj 0 (pb 16)) <| letV 21 (ap 14 20) <| letV 22 (ap 17 20) <| letV 23 (ap 21 22) <|
        .jmp (pb 18) (args #[23])) rfl]⟩))
def d5 := dec (lam 1) #[1, 2] (letV 4 (pa (lam 2) #[]) <| letV 13 (pa (lam 3) #[]) <| letV 24 (pa fixN #[13, 4]) <|
  letV 25 (ap 24 1) <| letV 26 (ap 25 2) <| ret 26)
def d6 := dec (lam 0) #[0] (letV 27 (pa (lam 1) #[0]) <| ret 27)
def d7 := dec addN #[] (letV 28 (pa (lam 0) #[]) <| ret 28)
def d8 := dec `passB.main #[] (letV 29 (.fap addN #[]) <| letV 30 (.ctor (ci 0 0) #[]) <| letV 31 (.ctor (ci 1 1) (args #[30])) <|
  letV 32 (.ctor (ci 1 1) (args #[31])) <| letV 33 (ap 29 32) <| ret 33)
def d9 := dec `passB.box #[34] (letV 35 (pa `passB.box #[]) <| ret 35)
def d10 := dec ctorN #[36] (letV 37 (.ctor (ci 1 1) (args #[36])) <| ret 37)

/-- The declarations that pass B returns for `add 2`. -/
def addDs : List (Decl .impure) := [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10]

/-- **`addDs` is the output of pass B**, by evaluation of pass B in the kernel. -/
theorem decls_eq : out2.decls.toList = addDs := by
  unfold out2
  krfl

/-- The declarations of which the program makes closures: those with parameters. -/
def Cs : List Name := [lam 2, lam 5, lam 4, lam 3, fixN, lam 1, lam 0, `passB.box, ctorN]

theorem frag : rcFragB addDs Cs List.nil = true := by decide +kernel

/-- The emitter returns a function for each declaration. The kernel runs the check `emitDeclB`, not the emitter. -/
theorem comp : compB addDs = true := EmitOk.compB_of_emitB (by decide +kernel)

/-- **All premises on the program hold.** `F` is the fuel of the number runtime. -/
theorem linked (F : Nat) : letI := rtE F; CntLinked TE out2.decls.toList Cs List.nil mainName :=
  letI := rtE F
  decls_eq ▸ { tptr := ⟨default, rfl⟩, tint := fun _ => ⟨_, rfl⟩, frag := frag, comp := comp, tags := fun _ => by decide +kernel
               big := fun _ => by decide +kernel
               rt := rtCnt_cntRuntime (T := TE) (checkedRun_ok TE) (fun _ => ⟨_, rfl⟩) ⟨default, rfl⟩ F idealK_runs idealK_arrRuns
               mem := by decide +kernel, ar := by decide +kernel }

end RealCode.Add
