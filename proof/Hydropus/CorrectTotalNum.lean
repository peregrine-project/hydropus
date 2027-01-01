import Hydropus.CorrectTotalRn
import NaturalModel.Er.Gen.MachNum

/-!
# The theorem of the command with the number of the source term

Two forms say that the number `n` of the end theorem is the number of the source term `e`:

* `KernelNatStd P e n`, for each program of the class. If no numeral is equal to `e`, then only its field `model` speaks about `n`: each
  standard environment has a set model in which `e` has the value `n`.
* `KernelNum P e n`: the term **is equal** to the numeral `n` in a standard environment, by computation or by a proof. It has the
  premise `numB`, a computation, which evaluates `e` in the environment that the class builds.

The second is the one to cite: it speaks of the kernel's equality only, and it determines `n` (`KernelNum.unique`). It is not a
theorem for each program of the class, since a term that is cast along `propext` can have a number that no evaluation finds.

* `compile_correct_num`: `compile_correct_total_box_std` with this premise and this conclusion.
* `compile_correct_num_rn`: `compile_correct_num` for `kernelPureR`.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF EraseProof Erasure
open Pipeline Pipeline.Spec
open EraseProof.Machine.NV Middle.FrontProg.Closed
open NaturalModel.E4.Gen.Mach

namespace Hydropus

universe u

/-- **`n` is the number of the closed term `e : Nat`**: in a standard environment of `P` the term is equal to the numeral `n`, by
computation or by a proof, and `n` is the number of `e` in every standard environment (`KernelNatStd`). At most one `n` has this
property (`KernelNum.unique`). -/
structure KernelNum (P : List ConstantInfo) (e : Lean.Expr) (n : Nat) : Prop where
  num : HasNum P e n
  std : KernelNatStd.{u} P e n

theorem KernelNum.unique {P : List ConstantInfo} {e : Lean.Expr} {n m : Nat} (h : KernelNum.{u} P e n) (h' : KernelNum.{u} P e m) :
    n = m := h'.std.eq_of_hasNum h.num

/-- The number of the source term, computed in the environment of the class. `k`, `ns`, `v`: as in `inClass`; `d`: the depth of the
evaluation. -/
def numSrc? (k d : Nat) (ns : List Name) (v : EnvView) (s : FrontSrc) : Option Nat :=
  numK? (opsKB k) (fun g h => opsK_of_B g h) k d (classP v ns) s.e

/-- **The check that the source term has a number.** -/
def numB (k d : Nat) (ns : List Name) (v : EnvView) (s : FrontSrc) : Bool := (numSrc? k d ns v s).isSome

theorem kernelNum_of_B {k d n : Nat} {ns : List Name} {v : EnvView} {s : FrontSrc} (h : numB k d ns v s = true)
    (hn : KernelNatStd.{u} (classP v ns) s.e n) : KernelNum.{u} (classP v ns) s.e n := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 h
  have h1 := numK_sound hm
  exact ⟨hn.eq_of_hasNum h1 ▸ h1, hn⟩

/-- **Every number that the theorem names is the computed one.** -/
theorem num_is {k d n m : Nat} {ns : List Name} {v : EnvView} {s : FrontSrc} (h : numSrc? k d ns v s = some m)
    (hn : KernelNatStd.{u} (classP v ns) s.e n) : m = n := hn.eq_of_hasNum (numK_sound h)

section con
open Metalean
open EraseProof.Test.NVL (nSig mN)

/-- **An environment that `KernelNatStd` speaks about is consistent**: `StdEnv.ax` admits no false axiom there. -/
theorem std_con {P : List ConstantInfo} {e : Lean.Expr} {n : ℕ} (h : KernelNatStd.{u} P e n) {ζ : Sigs} {E : Env ζ}
    {B : EraseProof.Binds ζ} {ηN : Head ζ (.inductive nSig)} (S : StdEnv P E B ηN) {t : Metalean.Expr ζ 0 0}
    (ht : EraseProof.TrM E B .nil .nil .nil e t) (hty : E[.nil] ⊢ t : mN ηN) : E.Con := by
  obtain ⟨N, -⟩ := h.model S ht hty
  exact N.models.con S.wf

end con

section main

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} {s : FrontSrc}
  {ds : Array (Decl .impure)} {o : Output} {k d : Nat} {ns : List Name}
  {v : EnvView}
include hm hi

/-- **The module returns the number of the source term.** As `compile_correct_total_box_std`, with the premise `hnum`, a
computation, and with `KernelNum` in the conclusion: the term is equal to the numeral `n`. -/
theorem compile_correct_num (hbox : boxB s = true) (hcl : inClass k ns v s = true) (hnum : numB k d ns v s = true)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    ∃ n : Nat, o.Correct c n ∧ KernelNum.{u} (classP v ns) s.e n := by
  obtain ⟨n, h1, h2⟩ := compile_correct_total_box_std hm hi hbox hcl hp ho
  exact ⟨n, h1, kernelNum_of_B hnum h2⟩

/-- `compile_correct_num` for `kernelPureR`, the compiler with the pass for operations that keep their Lean body. -/
theorem compile_correct_num_rn (hbox : boxRB s = true) (hcl : inClass k ns v s = true) (hnum : numB k d ns v s = true)
    (hp : kernelPureR c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    ∃ n : Nat, o.Correct c n ∧ KernelNum.{u} (classP v ns) s.e n := by
  obtain ⟨n, h1, h2⟩ := compile_correct_total_rn hm hi hbox hcl hp ho
  exact ⟨n, h1, kernelNum_of_B hnum h2⟩

end main

end Hydropus
