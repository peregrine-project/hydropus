import NaturalModel.Er.Gen.AccMain
import NaturalModel.Er.Gen.KernelRun

/-!
# The premises of the theorem on the eraser hold for a closed program

`prog := addN 2 3` is in the class (`prog_inClass`, evaluated by the kernel), and its declarations are taken from the view
(`prog_fromView`). `prog_accept_of_erase` applies `accept_of_erase` to it: the acceptance follows from the run, without an
evaluation of the check.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.KernelRun

open Lean Erasure EraseProof EraseProof.Test

/-- **The program is in the class.** -/
theorem prog_inClass : InClass 300 P view cfgK (.const ``prog .nil) :=
  show inClass 300 P view cfgK (.const ``prog .nil) = .ok () by krfl

/-- The declarations have different names. -/
def namesB : List ConstantInfo → Bool
  | .nil => true
  | ci :: l => l.all (fun ci' => ci.name != ci'.name) && namesB l

theorem findConst_of_names : ∀ {l : List ConstantInfo}, namesB l = true → ∀ ci ∈ l, findConst l ci.name = some ci
  | ci₀ :: l, h, ci, hci => by
    unfold namesB at h
    rw [Bool.and_eq_true, List.all_eq_true] at h
    show List.find? _ (ci₀ :: l) = _
    rcases List.mem_cons.1 hci with rfl | hci
    · rw [List.find?_cons, beq_self_eq_true]
    · have hn : (ci₀.name == ci.name) = false := by simpa using h.1 ci hci
      rw [List.find?_cons, hn]
      exact findConst_of_names h.2 ci hci

theorem prog_names : namesB prog_decls = true := by krfl

/-- **The declarations of the program are those of the view.** -/
theorem prog_fromView : FromView view P := by
  intro ci hci
  obtain ⟨ci₀, h, rfl⟩ := List.mem_map.1 hci
  exact ⟨ci₀, by rw [modelDecl_name]; exact findConst_of_names prog_names ci₀ h, rfl⟩

/-- **The theorem applied**: each answer of the eraser for the program is accepted. -/
theorem prog_accept_of_erase {decls : List ConstantInfo} {lenv : GlobalDeclarations} {tb : LBTerm} {inl : List Kername}
    (hd : collectDeps view cfgK (.const ``prog .nil) = .ok decls)
    (hr : erasePure view cfgK decls (.const ``prog .nil) = .ok (.untyped lenv (some tb), inl)) :
    ∃ i, acceptAll 300 P view cfgK (.const ``prog .nil) = .ok (lenv, tb, i) :=
  accept_of_erase prog_fromView prog_inClass hd hr

/-- An accepted program is the output of the shipped functions. -/
theorem acceptAll_run {k : Nat} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Expr}
    {lenv : GlobalDeclarations} {tb : LBTerm} {i : InductiveId} (h : acceptAll k P view cfg e = .ok (lenv, tb, i)) :
    ∃ decls inl, collectDeps view cfg e = .ok decls ∧ erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl) := by
  unfold acceptAll at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  case isFalse => cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i o ho
  cases h
  exact (acceptProg_ok ho).1

/-- The eraser has an answer, so the statement above is not empty. -/
theorem prog_run : ∃ decls lenv tb inl, collectDeps view cfgK (.const ``prog .nil) = .ok decls ∧
    erasePure view cfgK decls (.const ``prog .nil) = .ok (.untyped lenv (some tb), inl) := by
  obtain ⟨decls, inl, h1, h2⟩ := acceptAll_run prog_accept
  exact ⟨decls, _, _, inl, h1, h2⟩

end NaturalModel.E4.Gen.KernelRun
