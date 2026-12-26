import NaturalModel.AsmOpen

/-!
# Environments of definitions

Erasure commutes with signature maps (`er_map`) and does not depend on universe levels
(`er_instL`). These are the transport lemmas for the induction over an environment of
definitions (`AsmDefs.lean`).
-/

namespace NaturalModel.Asm

open CategoryTheory Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem
open NaturalModel.SetModel.Real

universe u

variable {ζ₁ ζ₂ : Sigs}

/-- The erasure parameters of a smaller signature, read through a signature map. -/
def _root_.NaturalModel.SetModel.Real.ErParams.comap (Ep : ErParams ζ₂) (pre : ζ₁ ⟶ ζ₂) : ErParams ζ₁ where
  cst η := Ep.cst (η.map pre)
  ctor η := Ep.ctor (η.map pre)
  recr η := Ep.recr (η.map pre)

theorem zn_map (pre : ζ₁ ⟶ ζ₂) {n : Nat} (e : Expr ζ₁ 0 n) : zn (e.map pre) = (zn e).map pre := by
  induction e <;> simp! [*]

theorem erCore_map (Ep : ErParams ζ₂) (pre : ζ₁ ⟶ ζ₂) {n : Nat} (e : Expr ζ₁ 0 n) :
    erCore Ep (e.map pre) = erCore (Ep.comap pre) e := by
  induction e <;> simp! [ErParams.comap, *]

theorem er_map (Ep : ErParams ζ₂) (pre : ζ₁ ⟶ ζ₂) {n : Nat} (e : Expr ζ₁ 0 n) :
    er Ep (e.map pre) = er (Ep.comap pre) e := by
  rw [er, zn_map, erCore_map]; rfl

section Levels

variable {ζ : Sigs}

/-- `zn` at any number of universe parameters. -/
def znG {ℓ : Nat} : {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n
  | _, .var v => .var v
  | _, .sort l => .sort l
  | _, .const η ls => .const η ls
  | _, .ind η s ls ps is => .ind η s ls (fun i => znG (ps i)) (fun i => znG (is i))
  | _, .ctor η s c ls ps fds recFds =>
    .ctor η s c ls (fun i => znG (ps i)) (fun i => znG (fds i)) (fun i => znG (recFds i))
  | _, .recr η s ls u ps ms mins is maj =>
    .recr η s ls u (fun i => znG (ps i)) (fun s => znG (ms s)) (fun s c => znG (mins s c))
      (fun i => znG (is i)) (znG maj)
  | _, .quot η l α r => .quot η l (znG α) (znG r)
  | _, .quotMk η l α r a => .quotMk η l (znG α) (znG r) (znG a)
  | _, .quotLift η l₁ l₂ α r β f h a =>
    .quotLift η l₁ l₂ (znG α) (znG r) (znG β) (znG f) (znG h) (znG a)
  | _, .quotInd η l α r β f a => .quotInd η l (znG α) (znG r) (znG β) (znG f) (znG a)
  | _, .app f a => .app (znG f) (znG a)
  | _, .lam A b => .lam (znG A) (znG b)
  | _, .forallE A B => .forallE (znG A) (znG B)
  | _, .letE _ v b => (znG b).inst (znG v)

/-- `erCore` at any number of universe parameters (levels are erased). -/
def erCoreG (Ep : ErParams ζ) {ℓ : Nat} : {n : Nat} → Expr ζ ℓ n → LBTerm
  | n, .var v => .bvar (n - 1 - v.val)
  | _, .sort _ => .box
  | _, .const η _ => Ep.cst η
  | _, .ind .. => .box
  | _, .ctor η s c _ _ fds recFds =>
    Ep.ctor η s.val c.val (List.ofFn (fun f => erCoreG Ep (fds f)) ++ List.ofFn (fun f => erCoreG Ep (recFds f)))
  | _, .recr η s _ _ _ _ mins _ maj =>
    Ep.recr η s.val (List.flatten (List.ofFn fun s => List.ofFn fun c => erCoreG Ep (mins s c)))
      (erCoreG Ep maj)
  | _, .quot .. => .box
  | _, .quotMk _ _ _ _ a => erCoreG Ep a
  | _, .quotLift _ _ _ _ _ _ f _ a => .app (erCoreG Ep f) (erCoreG Ep a)
  | _, .quotInd _ _ _ _ _ f a => .app (erCoreG Ep f) (erCoreG Ep a)
  | _, .app f a => .app (erCoreG Ep f) (erCoreG Ep a)
  | _, .lam _ b => .lambda .anon (erCoreG Ep b)
  | _, .forallE .. => .box
  | _, .letE _ v b => .letIn .anon (erCoreG Ep v) (erCoreG Ep b)

theorem znG_zero {n : Nat} (e : Expr ζ 0 n) : znG e = zn e := by
  induction e <;> simp! [*]

theorem erCoreG_zero (Ep : ErParams ζ) {n : Nat} (e : Expr ζ 0 n) : erCoreG Ep e = erCore Ep e := by
  induction e <;> simp! [*]

theorem znG_instL {ℓ ℓ' : Nat} (ls : Param ℓ → Level ℓ') {n : Nat} (e : Expr ζ ℓ n) :
    znG e{ls} = (znG e){ls} := by
  induction e <;> simp! [*] <;> (repeat' constructor)

theorem erCoreG_instL (Ep : ErParams ζ) {ℓ ℓ' : Nat} (ls : Param ℓ → Level ℓ') {n : Nat}
    (e : Expr ζ ℓ n) : erCoreG Ep e{ls} = erCoreG Ep e := by
  induction e <;> simp! [*]

/-- **Erasure does not depend on universe levels.** -/
theorem er_instL (Ep : ErParams ζ) {ℓ : Nat} (ls : Param ℓ → Level 0) {n : Nat}
    (e : Expr ζ ℓ n) : er Ep e{ls} = erCoreG Ep (znG e) := by
  rw [er, ← znG_zero, ← erCoreG_zero, znG_instL, erCoreG_instL]

end Levels

end NaturalModel.Asm
