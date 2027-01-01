import Middle.Shrink.Unrec.Wf
import Middle.LBoxWf.Compose

/-!
# The λ□ passes of the kernel front as one pass

`boxProg n` is `unrecProg n` (recursors that do not use their induction hypotheses are case distinctions) followed by the passes M1–M9
(`m4Prog n`). `boxPass n : PassI LBoxN LBoxN` has `pre = post = WfLB`, no Boolean check, and the identity on numbers as its value relation, as
`Middle.LBoxWf.m4Pass`.
-/

open Lean EraseProof AsmNat
open Pipeline Pipeline.Spec

namespace Middle.Unrec

/-- `unrecProg`, then M1–M9. -/
def boxProg (n : Nat) (p : LProg) : Option LProg := Middle.M4.m4Prog n (unrecProg n p)

/-- `boxProg` with the result type of a pass. -/
def boxCompile (n : Nat) (p : LProg) : Except Unit LProg := lboxCompile n (unrecProg n p)

theorem boxProg_stage (n : Nat) : LBoxStage_statement (boxProg n) :=
  lboxStage_comp (unrecProg_stage n) (Middle.LBoxWf.m4Prog_stage19 Middle.LBoxWf.m19 n)

theorem boxCompile_ok {n : Nat} {p q : LProg} (h : boxCompile n p = .ok q) : boxProg n p = some q := by
  unfold boxCompile lboxCompile at h
  unfold boxProg
  cases hr : Middle.M4.m4Prog n (unrecProg n p) with
  | none => simp [hr] at h
  | some r =>
    simp only [hr] at h
    rw [Except.ok.inj h]

theorem boxCompile_of {n : Nat} {p q : LProg} (h : boxProg n p = some q) : boxCompile n p = .ok q := by
  unfold boxProg at h
  unfold boxCompile lboxCompile
  rw [h]

/-- **`unrecProg` and M1–M9 as a pass.** -/
def boxPass (n₀ : Nat) : PassI LBoxN LBoxN where
  Err := Unit
  compile := boxCompile n₀
  pre := WfLB
  post := WfLB
  Rel _ n m := m = n
  wf := fun {p q} hp hq => (boxProg_stage n₀).1 p q hp (boxCompile_ok hq)
  correct := by
    intro p q n hp hq hv
    obtain ⟨w, hw, e⟩ := (boxProg_stage n₀).2 p q (enc n) hp (boxCompile_ok hq) hv
    have e' := e n rfl
    subst e'
    exact ⟨n, hw, rfl⟩

end Middle.Unrec
