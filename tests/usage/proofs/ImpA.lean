module

/-! A `module` whose theorems are proved by `sorry` and by an axiom (`tests/usage/ProofsCli.lean`). -/

public theorem impBad : 5 < 3 := sorry
public axiom impOwn : 7 < 3
public theorem impVia : 7 < 3 := impOwn
public theorem impGood : 2 < 3 := by decide
