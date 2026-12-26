import Mathlib.Data.Nat.Digits.Defs
import EraseProof.MachineEnv.DivRepl
import Middle.ComposeK.Iface18.Progs

/-!
# The program that compares, with short proofs behind `Nat.decLe` and `Nat.decEq`

A program with `<`, `≤` or `==` declares Lean's proofs that `Nat.ble` and `Nat.beq` decide their relations.
Lean compiles these proofs by structural recursion through `Nat.brecOn` and `Nat.le.brecOn`, and the kernel's
check of them in the generated environment needs much memory. As for the
division program (`EraseProof/MachineEnv/DivRepl.lean`), the program here has **another proof of the same
statement** for each of these theorems, by `Nat.rec` or `Nat.le.rec`, and not the declarations that only the
replaced proofs reached. Every definition is Lean's, and no theorem becomes an axiom (`mem_cmpD`,
`cmpS_axioms`). The eraser drops proofs.

`cmpS e`: the source with the declarations of `cmpAll` (`Progs.lean`) and the main term `e`.

Counterpart: none (test programs).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
  Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV EraseProof.MachineEnv.DivRepl

namespace Middle.ComposeK.Iface18

open Middle.ComposeK.Iface16 Middle.ComposeK.Iface17

/-! ## Two more replacement proofs -/

-- The proofs mention only constants that every program with `Nat.decEq` declares: no `True`, no `False.elim`.
theorem eqOfBeq {n m : Nat} (h : Nat.beq n m = true) : n = m :=
  Nat.rec (motive := fun n => ∀ m, Nat.beq n m = true → n = m)
    (fun m => Nat.casesOn (motive := fun m => Nat.beq Nat.zero m = true → Nat.zero = m) m
      (fun _ => Eq.refl Nat.zero)
      (fun k h => Eq.rec (motive := fun b _ => Bool.rec (motive := fun _ => Prop)
        (Nat.zero = Nat.zero) (Nat.zero = Nat.succ k) b) (Eq.refl Nat.zero) h))
    (fun n ih m => Nat.casesOn (motive := fun m => Nat.beq (Nat.succ n) m = true → Nat.succ n = m) m
      (fun h => Eq.rec (motive := fun b _ => Bool.rec (motive := fun _ => Prop)
        (Nat.zero = Nat.zero) (Nat.succ n = Nat.zero) b) (Eq.refl Nat.zero) h)
      (fun m h => Eq.rec (motive := fun k _ => Nat.succ n = Nat.succ k) (Eq.refl (Nat.succ n))
        (ih m h))) n m h

theorem neOfBeq {n m : Nat} (h : Nat.beq n m = false) : ¬ n = m := fun e =>
  Eq.rec (motive := fun m _ => Nat.beq n m = false → False)
    (Nat.rec (motive := fun n => Nat.beq n n = false → False)
      (fun h => Eq.rec (motive := fun b _ => Bool.rec (motive := fun _ => Prop)
        False (Nat.zero = Nat.zero) b) (Eq.refl Nat.zero) h)
      (fun _ ih => ih) n) e h

/-! ## The source -/

set_option maxRecDepth 20000 in
#repl_prog cmpT := Middle.ComposeK.Iface18.cmpAllRoot
  (Nat.zero_le EraseProof.MachineEnv.DivRepl.zero_le)
  (Nat.succ_le_succ EraseProof.MachineEnv.DivRepl.succ_le_succ)
  (Nat.le_of_ble_eq_true EraseProof.MachineEnv.DivRepl.le_of_ble_eq_true)
  (Nat.ble_self_eq_true EraseProof.MachineEnv.DivRepl.ble_self_eq_true)
  (Nat.ble_succ_eq_true EraseProof.MachineEnv.DivRepl.ble_succ_eq_true)
  (Nat.ble_eq_true_of_le EraseProof.MachineEnv.DivRepl.ble_eq_true_of_le)
  (noConfusion_of_Nat.aux EraseProof.MachineEnv.DivRepl.noConfusion_aux)
  (Nat.eq_of_beq_eq_true Middle.ComposeK.Iface18.eqOfBeq)
  (Nat.ne_of_beq_eq_false Middle.ComposeK.Iface18.neOfBeq)

/-- The declarations of the program's view. -/
def cmpD : List ConstantInfo := replDecls cmpT_R cmpT_drop cmpAllP_decls

/-- The source with the declarations of `cmpAll` and the main term `e`. -/
def cmpS (e : Lean.Expr) : FrontSrc :=
  ⟨cmpAllP_names.filter fun n => !cmpT_drop.contains n, viewOf cmpD cmpAllP_ext cmpAllP_inl, cfgK, e⟩

/-- `f n` for a function `f` of the program. -/
def atN (f : Name) (n : Nat) : Lean.Expr := .app (.const f List.nil) (.lit (.natVal n))

/-- **Every declaration of the program's view is one of Lean's**, or a theorem of Lean's with another proof
of the same statement. -/
theorem mem_cmpD {ci : ConstantInfo} (h : ci ∈ cmpD) :
    ci ∈ cmpAllP_decls ∨
      ∃ v ∈ cmpAllP_decls.filterMap (fun c => match c with | .thmInfo v => some v | _ => none),
        ∃ e, ci = .thmInfo { v with value := e } :=
  mem_replDecls h

/-- The program has no axiom. -/
theorem cmpS_axioms (e : Lean.Expr) : (cmpS e).P.filterMap
    (fun | .axiomInfo v => some v.name | _ => none) = List.nil := by
  have h : (cmpS (.sort .zero)).P.filterMap (fun | .axiomInfo v => some v.name | _ => none) =
      List.nil := by decide +kernel
  exact h

end Middle.ComposeK.Iface18
