import ImpA

/-! The programs of `ImpB` in a file that is no `module`. -/

def small (x : { n : Nat // n < 3 }) : Nat := x.val
def pImp : Nat := small ⟨5, impBad⟩
def pVia : Nat := small ⟨7, impVia⟩
