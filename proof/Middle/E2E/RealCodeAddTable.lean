import Middle.E2E.RealCodeAdd
import Middle.E2E.EvalSteps

/-!
# The table of the emitted functions of `add 2`, evaluated

`tbl` is the table of the functions that the emitter returns for the declarations `addDs`, written out, and `tbl_eq` is the proof. The emitter is
evaluated in steps (`EvalSteps.lean`), one entry in each declaration.
-/

set_option autoImplicit false

open PureVeir.Compiler (sym mangle nameStr MFunc)
open PureVeir.Proof.RcMain (progC compC arC tableC)

namespace RealCode.Add

/-- The entry of a declaration. -/
def entryD (d : Lean.Compiler.LCNF.Decl .impure) : ByteArray × MFunc := (sym (mangle (nameStr d.name)), (compC (progC addDs) d).getD default)

/-- The entry of the function that calls a closure of `g`. -/
def entryC (g : Lean.Name) : ByteArray × MFunc :=
  (sym (mangle (nameStr g) ++ "._clo"), PureVeir.Proof.cloLitN (mangle (nameStr g)) (arC addDs g))

steps_def t0 := entryD d0
steps_def t1 := entryD d1
steps_def t2 := entryD d2
steps_def t3 := entryD d3
steps_def t4a := entryD d4
steps_def t4 := t4a
steps_def t5a := entryD d5
steps_def t5 := t5a
steps_def t6 := entryD d6
steps_def t7 := entryD d7
steps_def t8a := entryD d8
steps_def t8 := t8a
steps_def t9 := entryD d9
steps_def t10 := entryD d10
steps_def c0 := entryC (lam 2)
steps_def c1 := entryC (lam 5)
steps_def c2 := entryC (lam 4)
steps_def c3 := entryC (lam 3)
steps_def c4 := entryC fixN
steps_def c5 := entryC (lam 1)
steps_def c6 := entryC (lam 0)
steps_def c7 := entryC `passB.box
steps_def c8 := entryC ctorN

/-- The table of the emitted functions, evaluated. -/
noncomputable def tbl : List (ByteArray × MFunc) := t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 :: t8 :: t9 :: t10 ::
  c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: (sym "pg_apply_1", PureVeir.Proof.applyRCLit) :: .nil

theorem tbl_eq : tableC addDs Cs .nil = tbl := by
  show entryD d0 :: entryD d1 :: entryD d2 :: entryD d3 :: entryD d4 :: entryD d5 :: entryD d6 :: entryD d7 :: entryD d8 :: entryD d9 ::
    entryD d10 :: entryC (lam 2) :: entryC (lam 5) :: entryC (lam 4) :: entryC (lam 3) :: entryC fixN :: entryC (lam 1) :: entryC (lam 0) ::
    entryC `passB.box :: entryC ctorN :: _ :: .nil = _
  rw [t0_eq, t1_eq, t2_eq, t3_eq, t4a_eq, t4_eq, t5a_eq, t5_eq, t6_eq, t7_eq, t8a_eq, t8_eq, t9_eq, t10_eq, c0_eq, c1_eq, c2_eq, c3_eq, c4_eq,
    c5_eq, c6_eq, c7_eq, c8_eq]
  rfl

end RealCode.Add
