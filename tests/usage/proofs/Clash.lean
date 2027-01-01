/-! A file that declares a name of the equations for arrays, which the shell tool imports beside the imports of a file (`HydropusCli.elabFile`). The
file means the same as in Lean: the tool reads it again without the equations. -/

theorem Array.push._hydropus_eq : 1 = 1 := rfl
def pClash : Nat := [1, 2, 4].foldl (· + ·) 0
