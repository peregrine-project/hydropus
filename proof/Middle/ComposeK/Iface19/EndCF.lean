import Middle.ComposeK.Iface18.Ckpt
import Middle.ComposeK.Iface19.EnvCB.Comp
import Middle.ComposeK.Iface19.EnvCB.Dec
import Middle.ComposeK.Iface19.EnvCB.Front
import Middle.ComposeK.Iface19.EnvCB.Hook
import Middle.ComposeK.Iface19.EnvCB.Ops
import Middle.ComposeK.Iface19.EnvCB.OpsB
import Middle.ComposeK.Iface19.EnvCB.Rest
import Middle.ComposeK.Iface19.EnvCB.Val

/-!
# The compiler theorem at the benchmark `const_fold`

`lean_veir_const_fold`: the text of the benchmark, compiled by Lean with `backward.match.sparseCases false`
(`ProgsCF.lean`), at the argument `1`, with its value `4`. `constFold_sparse`: Lean's default compilation of the same
text is the same function.

Counterpart: none (a test program).
-/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

theorem cb_ops : OpsAt J0.E gen_cbP.props.2 J0.B :=
  ⟨cb_all, cb_ble, cb_add, cb_beq, cb_sub, cb_mul, cb_shl, cb_rest, fun o ho => by
    simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact cb_decEq
    · exact cb_decLt
    · exact cb_decLe⟩

theorem cb_env : EnvOk cbP J0 :=
  ⟨gen_cbP, cb_names, cb_pre, ⟨cb_sigma, cb_ops, cb_fo, cb_types⟩⟩

theorem cb_test : TestOn cb_env cbP.e 4 := ⟨cb_main, cb_hook, cb_value, cb_front, cb_run⟩

/-- **The benchmark `const_fold` at `1` has the value `4`** in Lean and in VeIR. No hypotheses. For VeIR this means: for
every heap limit and every runtime, if the emitter gives a module whose start memory lies below `2 ^ 64` and whose
parsed form is validated, then its run returns a representation of `4`, or the model of the run fails at every
fuel (`LeanVeirValue`). -/
theorem lean_veir_const_fold : LeanVeirValue cbP 3 4 := value_of_test rfl cb_test

/-! ## The default compilation -/

namespace CF.Expr

/-! The functions with a branch `| e => …`, again, compiled by default with a sparse `casesOn`. -/

def appendAddS : Expr → Expr → Expr
| Add e₁ e₂,   e₃ => Add e₁ (appendAddS e₂ e₃)
| e₁,          e₂ => Add e₁ e₂

def appendMulS : Expr → Expr → Expr
| Mul e₁ e₂,   e₃ => Mul e₁ (appendMulS e₂ e₃)
| e₁,          e₂ => Mul e₁ e₂

def reassocS : Expr → Expr
| Add e₁ e₂   =>
  let e₁' := reassocS e₁;
  let e₂' := reassocS e₂;
  appendAddS e₁' e₂'
| Mul e₁ e₂   =>
  let e₁' := reassocS e₁;
  let e₂' := reassocS e₂;
  appendMulS e₁' e₂'
| e => e

def constFoldingS : Expr → Expr
| Add e₁ e₂   =>
  let e₁ := constFoldingS e₁;
  let e₂ := constFoldingS e₂;
  (match e₁, e₂ with
   | Val a, Val b         => Val (a+b)
   | Val a, Add e (Val b) => Add (Val (a+b)) e
   | Val a, Add (Val b) e => Add (Val (a+b)) e
   | _,     _             => Add e₁ e₂)
| Mul e₁ e₂   =>
  let e₁ := constFoldingS e₁;
  let e₂ := constFoldingS e₂;
  (match e₁, e₂ with
   | Val a, Val b         => Val (a*b)
   | Val a, Mul e (Val b) => Mul (Val (a*b)) e
   | Val a, Mul (Val b) e => Mul (Val (a*b)) e
   | _,     _             => Mul e₁ e₂)
| e         => e

theorem appendAddS_eq (a b : Expr) : appendAddS a b = appendAdd a b := by
  induction a with
  | Add _ _ _ ih => simp only [appendAddS, appendAdd, ih]
  | _ => rfl

theorem appendMulS_eq (a b : Expr) : appendMulS a b = appendMul a b := by
  induction a with
  | Mul _ _ _ ih => simp only [appendMulS, appendMul, ih]
  | _ => rfl

theorem reassocS_eq (e : Expr) : reassocS e = reassoc e := by
  induction e with
  | Add _ _ h1 h2 => simp only [reassocS, reassoc, h1, h2, appendAddS_eq]
  | Mul _ _ h1 h2 => simp only [reassocS, reassoc, h1, h2, appendMulS_eq]
  | _ => rfl

theorem constFoldingS_eq (e : Expr) : constFoldingS e = constFolding e := by
  induction e with
  | Add a b h1 h2 =>
    simp only [constFoldingS, constFolding, h1, h2]
    generalize constFolding a = x
    generalize constFolding b = y
    rcases x with _ | _ | _ | _ <;> rcases y with _ | _ | ⟨_ | _ | _ | _, _ | _ | _ | _⟩ | _ <;> rfl
  | Mul a b h1 h2 =>
    simp only [constFoldingS, constFolding, h1, h2]
    generalize constFolding a = x
    generalize constFolding b = y
    rcases x with _ | _ | _ | _ <;> rcases y with _ | _ | _ | ⟨_ | _ | _ | _, _ | _ | _ | _⟩ <;> rfl
  | _ => rfl

end CF.Expr

open CF.Expr in
/-- The benchmark as Lean compiles it by default. -/
def constFoldS (n : Nat) : Nat :=
  let e  := (mkExpr n 1)
  let v₁ := eval e
  let v₂ := eval (constFoldingS (reassocS e))
  v₁ + v₂

/-- **Lean's default compilation of the matches gives the same function**: for every number `n`, the benchmark with
sparse case distinctions (`constFoldS`) and the one with full case distinctions (`constFoldB`) are equal at `n`. No
hypotheses. The theorem is about the two Lean functions, not about compiled code. -/
theorem constFold_sparse (n : Nat) : constFoldS n = constFoldB n := by
  simp only [constFoldS, constFoldB, CF.const_fold, CF.Expr.constFoldingS_eq, CF.Expr.reassocS_eq]

end Middle.ComposeK.Iface19
