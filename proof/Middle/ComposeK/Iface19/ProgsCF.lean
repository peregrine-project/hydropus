import FromLeanCommon.const_fold
import Middle.ComposeK.Iface18.Repl

/-!
# The benchmark `const_fold`

The text of `benchmarks/FromLeanCommon/const_fold.lean`, unchanged, compiled by Lean **with
`backward.match.sparseCases false`**: a branch `| e => …` becomes an ordinary `casesOn`. By default Lean compiles
it with a sparse `casesOn`, whose type computes `Nat.land`; Lean's proof that `Nat.bitwise` terminates uses `Acc`, for
which no environment of Metalean exists with the recursor of Lean v4.36 (`AccBlock.lean`). The value of the function
is the same (`constFold_sparse` in `EndCF.lean`).

As in `Iface18/ReplCF.lean`, the theorems behind `Nat.decEq` have other proofs of the same statements.

Counterpart: none (a test program).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
  Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV EraseProof.MachineEnv.DivRepl

namespace Middle.ComposeK.Iface19

/-! ## The text of the benchmark -/

namespace CF

set_option backward.match.sparseCases false

inductive Expr
| Var : Nat → Expr
| Val : Nat → Expr
| Add : Expr → Expr → Expr
| Mul : Expr → Expr → Expr

namespace Expr
open Nat

def mkExpr : Nat → Nat → Expr
| 0,     v => if v = 0 then Var 1 else Val v
| n+1,   v => Add (mkExpr n (v+1)) (mkExpr n (v-1))

def appendAdd : Expr → Expr → Expr
| Add e₁ e₂,   e₃ => Add e₁ (appendAdd e₂ e₃)
| e₁,          e₂ => Add e₁ e₂

def appendMul : Expr → Expr → Expr
| Mul e₁ e₂,   e₃ => Mul e₁ (appendMul e₂ e₃)
| e₁,          e₂ => Mul e₁ e₂

def reassoc : Expr → Expr
| Add e₁ e₂   =>
  let e₁' := reassoc e₁;
  let e₂' := reassoc e₂;
  appendAdd e₁' e₂'
| Mul e₁ e₂   =>
  let e₁' := reassoc e₁;
  let e₂' := reassoc e₂;
  appendMul e₁' e₂'
| e => e

def constFolding : Expr → Expr
| Add e₁ e₂   =>
  let e₁ := constFolding e₁;
  let e₂ := constFolding e₂;
  (match e₁, e₂ with
   | Val a, Val b         => Val (a+b)
   | Val a, Add e (Val b) => Add (Val (a+b)) e
   | Val a, Add (Val b) e => Add (Val (a+b)) e
   | _,     _             => Add e₁ e₂)
| Mul e₁ e₂   =>
  let e₁ := constFolding e₁;
  let e₂ := constFolding e₂;
  (match e₁, e₂ with
   | Val a, Val b         => Val (a*b)
   | Val a, Mul e (Val b) => Mul (Val (a*b)) e
   | Val a, Mul (Val b) e => Mul (Val (a*b)) e
   | _,     _             => Mul e₁ e₂)
| e         => e

def eval : Expr → Nat
| Var _   => 0
| Val v   => v
| Add l r   => eval l + eval r
| Mul l r   => eval l * eval r

end Expr

open CF.Expr

def const_fold (n: Nat): Nat:=
  let e  := (mkExpr n 1)
  let v₁ := eval e
  let v₂ := eval (constFolding (reassoc e))
  v₁ + v₂

end CF

/-! ## The source -/

open Middle.ComposeK.Iface16 Middle.ComposeK.Iface18

/-- The benchmark. -/
def constFoldB (n : Nat) : Nat := CF.const_fold n

set_option maxRecDepth 20000 in
#k16 constFoldB 1

set_option maxRecDepth 20000 in
#repl_prog cbT := Middle.ComposeK.Iface19.constFoldBRoot
  (noConfusion_of_Nat.aux EraseProof.MachineEnv.DivRepl.noConfusion_aux)
  (Nat.eq_of_beq_eq_true Middle.ComposeK.Iface18.eqOfBeq)
  (Nat.ne_of_beq_eq_false Middle.ComposeK.Iface18.neOfBeq)

/-- The declarations of the view of `constFoldB`. -/
def cbD : List ConstantInfo := replDecls cbT_R cbT_drop constFoldBP_decls

/-- `constFoldB 1`. -/
def cbP : FrontSrc :=
  ⟨constFoldBP_names.filter fun n => !cbT_drop.contains n,
    viewOf cbD constFoldBP_ext constFoldBP_inl, cfgK, atN ``constFoldB 1⟩

end Middle.ComposeK.Iface19
