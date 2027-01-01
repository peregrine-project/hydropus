module
public import ImpA

/-! A `module` that imports `ImpA`: Lean gives the theorems of `ImpA` as axioms here. -/

@[expose] public def small (x : { n : Nat // n < 3 }) : Nat := x.val
@[expose] public def pImp : Nat := small ⟨5, impBad⟩
@[expose] public def pVia : Nat := small ⟨7, impVia⟩
@[expose] public def pGood : Nat := small ⟨2, impGood⟩
public theorem own : 5 < 3 := sorry
@[expose] public def pOwnSorry : Nat := small ⟨5, own⟩
