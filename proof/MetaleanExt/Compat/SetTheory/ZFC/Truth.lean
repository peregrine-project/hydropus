/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetTheory.ZFC.Truth
public import Mathlib.SetTheory.ZFC.Basic

public section

namespace ZFSet

/-- False propositions are not true propositions -/
@[simp] theorem falsum_ne_verum : falsum ≠ verum := by
  intro h
  simpa using congrArg (fun x => ∅ ∈ x) h

variable {p u v : ZFSet}

end ZFSet

