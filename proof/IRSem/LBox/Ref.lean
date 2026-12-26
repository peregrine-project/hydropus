import LcnfProof.LBEnv.Guarded

/-!
# The reference semantics of λ□

The reference semantics of λ□ is `LBEval defaultFlags` (`EraseProof/Target.lean`): big-step weak
call by value with substitution, the rules of MetaRocq's `EWcbvEval.eval` restricted to `LBTerm`,
at the flags `defaultFlags = ⟨with_prop_case := true, with_guarded_fix := true,
with_constructor_as_block := false⟩` (`default_wcbv_flags`). The Lean front
(`erase_correct_firstorder`) ends in it; every other λ□ semantics in use is related to it in
`IRSem/LBox/Equiv.lean`.

The flags with unguarded fixpoints (`LcnfProof/LBEnv/Semantics.lean`) differ from `defaultFlags` in
`with_guarded_fix` only: a fixpoint unfolds when it is applied to any argument (`fix'`) instead of
when its principal argument arrives (`fix`, `fixValue`). `GuardedToUnguarded` states the step
from the guarded to the unguarded semantics on first-order results, for closed terms whose
fixpoint bodies begin with enough λs (`wfix`, `LenvWfix`); it is not proved, and it is a field of
`LBoxSemGaps`. Pass A avoids it: `lbox_env_correct_guarded` goes from the guarded
semantics to λ□env directly.
-/

open Lean EraseProof LcnfProof.LBEnv

namespace IRSem.LBox

/-- The reference semantics of λ□: `LBEval` at `defaultFlags` (guarded fixpoints). -/
abbrev Ref (lenv : GlobalDeclarations) (t v : LBTerm) : Prop :=
  LBEval defaultFlags lenv t v

/-- The flags of the reference semantics (`with_prop_case`, `with_guarded_fix`,
`with_constructor_as_block`). -/
theorem defaultFlags_eq : defaultFlags = ⟨true, true, false⟩ := rfl

/-- The flags of pass A: unguarded fixpoints, otherwise as `defaultFlags`. -/
theorem unguardedFlags_eq : unguardedFlags = ⟨true, false, false⟩ := rfl

/-- **The guarded-to-unguarded lemma** (statement; not proved): on a closed term whose
fixpoints begin with at least `principalArgIdx + 1` λs, in an environment of closed bodies with
the same property, a first-order result of the reference semantics is a result of the unguarded
semantics. -/
def GuardedToUnguarded : Prop :=
  ∀ (lenv : GlobalDeclarations) (t v : LBTerm), BodiesClosedL lenv → LenvWfix lenv →
    closedn 0 t = true → wfix t = true → FOTerm v → Ref lenv t v → LBEval unguardedFlags lenv t v

end IRSem.LBox
