import Hydropus.IO.CodeWord

/-!
# The check `inClassFun` in three parts

The kernel takes about a minute for `inClassFun` of a program with a few operations. Here are three parts for three modules:

* `classRun`: the check without the equations of the kernel operations.
* `classOps₁`, `classOps₂`: the equations of the kernel operations, in two parts of the table `opTable`.
* `inClassFun_of_parts`: they give `inClassFun`.
-/

set_option autoImplicit false

open Lean Erasure EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV EraseProof.ProgModel.Gen
open Middle.FrontProg.Inst Middle.FrontProg.Closed Pipeline.Spec
open NaturalModel.E4.Gen (buildEnvQ)
open NaturalModel.E4.Gen.Mach (acceptFunM opsChk classP)

namespace Hydropus.IO

/-- The first part of `opsKB`: the operations on bits, `Nat.gcd`, `Nat.mod`, and those built from the other operations. -/
def ops₁ (k : Nat) {P : List ConstantInfo} (g : GEnv P) : Bool := (Middle.Word.opTable.take 9).all fun e => e.run (opsFuels k) g.E g.hwf g.B

/-- The second part: the other operations of the table, and the comparisons. -/
def ops₂ (k : Nat) {P : List ConstantInfo} (g : GEnv P) : Bool :=
  ((Middle.Word.opTable.drop 9).all fun e => e.run (opsFuels k) g.E g.hwf g.B) && (opsFuels k).any fun k => decOpB k k g.E g.hwf g.B

/-- The environment of the model is built, and `b` holds of it. -/
def envB (k : Nat) (P : List ConstantInfo) (b : GEnv P → Bool) : Bool := match buildEnvQ k P.length P with
  | .ok g => b g
  | .error _ => false

/-- `inClassFun` without the equations of the kernel operations. -/
def classRun (k : Nat) (ns : List Name) (v : EnvView) (s : FrontSrc) : Bool :=
  match acceptFunM (opsChk fun g => natBindsB g.B && boolBindsB g.B) k (classP v ns) s.view s.cfg s.e with
  | .ok _ => true
  | .error _ => false

def classOps₁ (k : Nat) (ns : List Name) (v : EnvView) : Bool := envB k (classP v ns) (ops₁ k)
def classOps₂ (k : Nat) (ns : List Name) (v : EnvView) : Bool := envB k (classP v ns) (ops₂ k)

theorem opsChk_of_parts {k : Nat} {P : List ConstantInfo} {g : GEnv P} (h : opsChk (fun g => natBindsB g.B && boolBindsB g.B) g = true)
    (h1 : ops₁ k g = true) (h2 : ops₂ k g = true) : opsChk (opsKB k) g = true := by
  unfold opsChk at h ⊢
  split at h
  · rw [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := Bool.and_eq_true_iff.1 h2
    refine Bool.and_eq_true_iff.2 ⟨h.2, Bool.and_eq_true_iff.2 ⟨?_, h2.2⟩⟩
    rw [← List.take_append_drop 9 Middle.Word.opTable, List.all_append]
    exact Bool.and_eq_true_iff.2 ⟨h1, h2.1⟩
  · cases h

theorem inClassFun_of_parts {k : Nat} {ns : List Name} {v : EnvView} {s : FrontSrc} (h : classRun k ns v s = true)
    (h1 : classOps₁ k ns v = true) (h2 : classOps₂ k ns v = true) : inClassFun k ns v s = true := by
  unfold classOps₁ envB at h1
  unfold classOps₂ envB at h2
  unfold classRun acceptFunM at h
  unfold inClassFun acceptFunM
  split at h1
  case h_2 => cases h1
  rename_i g hg
  rw [hg] at h h2 ⊢
  dsimp only at h h2 ⊢
  by_cases hc : opsChk (fun g => natBindsB g.B && boolBindsB g.B) g = true
  · simp only [hc, ite_true] at h
    simp only [opsChk_of_parts hc h1 h2, ite_true]
    exact h
  · grind

end Hydropus.IO
