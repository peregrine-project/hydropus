import Middle.Inline.Pass.Direct

/-!
# The pass `specialise`

A call or a partial application with a known function in its arguments gets a copy of the called function for this form of the arguments (`Spec/Table.lean`). The rewriting has a simulation
for every table of copies (`keeps_spec`).

The copies make the program longer, by 1000 operations and four times its size at most, and by 256 functions in each round (`Spec.Opts`; `Mem.copies` remembers what is left).
-/

open Middle.M4 (PB)
open LcnfProof.PassB (mainName)

namespace Middle.Inline.Passes

/-- One round of copies (`Spec.specDs`). -/
def specialiseRun (o : Spec.Opts) (K : Keep) (s : Mem) (ds : Ds) : Ds × Mem :=
  let r := Spec.specDs K o mainName PB s.copies ds
  (r.1, { s with copies := r.2 })

/-- **The pass `specialise`.** -/
def specialise (o : Spec.Opts := {}) : Pass :=
  .checked "specialise" "A call with a known function in its arguments gets a copy of the called function that knows it." (specialiseRun o) (fun K _ ds => keeps_spec K _ ds)
    (grow := { extra := o.maxCopies })
    (size := fun K s ds => by
      simp only [Grow.at, Nat.zero_mul, Nat.add_zero]
      exact Nat.le_trans (specWith_size K _ _ ds) (Nat.add_le_add_left (List.length_take_le _ _) _))

end Middle.Inline.Passes
