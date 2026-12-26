/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public meta import Lean.Meta.Tactic.Grind.Extension
import Lean.Meta.Tactic.Grind.RegisterCommand

/-!
The module `Metalean.Grind` of the earlier tree: the `grind` attributes `reachability` and
`zfBounds`, which the restored set-theory lemmas under `Metalean/Compat/SetTheory/` carry.
-/

register_grind_attr reachability
register_grind_attr zfBounds
