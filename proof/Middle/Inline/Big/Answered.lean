import Middle.Inline.Big.Route
import PureVeir.Compiler.Used

/-!
# The functions that the model of the conclusion answers

The second case of `Route.CorrectBig`, `Route.CorrectPart` and `IO.RunsAt` is "an operation of the model fails". The model has the functions of the table
of the program, the four of the reference counts, and the entry points of the number runtime with the stubs of the primitives on arrays (`IsRtA`); a call
of any other name fails in it. A program that calls such a name at every run falls under the second case, and the theorem says nothing about its number.
The checks of the module do not see this: they accept a call of a name without a type.

* `Answers t s`: the model with the table `t` has a function of the name `s`.
* `unanswered t`: the names that the functions of `t` which a run from the entry can reach call, and that the model does not answer.
* `answers_of_nil`: if there is none, each call in these functions is one that the model answers.
* `fails_of_not_answers`: at a name that the model does not answer it does fail, at every fuel and level. So the check asks for nothing superfluous.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.Arena PureVeir.Proof.Loop
open PureVeir.Proof.RcMain.Free.CntLink (moduleCnt)

namespace Middle.Inline.Big

/-- The functions of the reference counts and the allocator, which the model has in itself (`rcGR`). -/
def countNames : List String := "pg_dec" :: "pg_inc" :: "pg_free" :: "pg_alloc" :: List.nil

/-- The model with the table `t` has a function of the name `s`. -/
def Answers (t : List (ByteArray × MFunc)) (s : String) : Prop := s ∈ countNames ∨ (∃ q ∈ t, q.1 = sym s) ∨ IsRtA (sym s)

def answersB (t : List (ByteArray × MFunc)) (s : String) : Bool :=
  countNames.contains s || t.any (·.1 == sym s) || rtDecls.any (·.1 == sym s) || arrCalls.any (sym s == sym ·.sym)

theorem answersB_iff {t : List (ByteArray × MFunc)} {s : String} : answersB t s = true ↔ Answers t s := by
  simp [answersB, Answers, IsRtA, IsRt, or_assoc]

/-- The functions of the module that something outside it calls: the entry. -/
def partRoots : List String := [mangle (nameStr LcnfProof.PassB.mainName)]

/-- The functions of the table, as a module. -/
def tableMod (t : List (ByteArray × MFunc)) : MModule := { funcs := t.map (·.2) }

/-- The names that the reachable functions of the table call or take the address of. -/
def calledNames (t : List (ByteArray × MFunc)) : List String :=
  (usedNames partRoots (tableMod t)).flatMap (tableMod t).refsOf

/-- **The names that the program can call and the model does not answer.** -/
def unanswered (t : List (ByteArray × MFunc)) : List String := ((calledNames t).filter fun s => !answersB t s).eraseDups

/-- With no such name the model answers each call of a function that a run can reach. -/
theorem answers_of_nil {t : List (ByteArray × MFunc)} (h : unanswered t = List.nil) {s : String} (hs : s ∈ calledNames t) : Answers t s := by
  by_contra hn
  have h1 : s ∈ unanswered t := by
    unfold unanswered
    rw [List.mem_eraseDups, List.mem_filter]
    refine ⟨hs, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    exact fun e => hn (answersB_iff.1 e)
  rw [h] at h1
  cases h1

/-- **A name that the model does not answer fails in it**, with every fuel, at every level, for every linked side. -/
theorem fails_of_not_answers {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {t : List (ByteArray × MFunc)} {s : String}
    (h : ¬ Answers t s) (F fi fuel n : Nat) (a : Array RuntimeValue) (m : MemoryState) :
    RcNumR.knotP (numRtA M T F) T fi (fueled fuel t) n (sym s) a m = .fail none := by
  have hc : ∀ x ∈ countNames, sym s ≠ sym x := fun x hx e => h (.inl (sym_inj e ▸ hx))
  have ht : (fueled fuel t).find? (fun q => q.1 == sym s) = none := by
    rw [List.find?_eq_none]
    intro q hq e
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact h (.inr (.inl ⟨p, hp, eq_of_beq e⟩))
  have hr : ¬ IsRtA (sym s) := fun e => h (.inr (.inr e))
  unfold RcNumR.knotP
  rw [knotR_fix]
  unfold rcGR
  rw [ite_eq_right (hc _ (by simp [countNames])), ite_eq_right (hc _ (by simp [countNames])), ite_eq_right (hc _ (by simp [countNames])),
    ite_eq_right (hc _ (by simp [countNames]))]
  cases n with
  | zero => rfl
  | succ n =>
    simp only [extR, tabR, ht]
    unfold numRtA rtNA
    rw [ite_eq_right hr]

end Middle.Inline.Big
