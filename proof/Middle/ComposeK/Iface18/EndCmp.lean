import Middle.ComposeK.Iface18.Env.BeqIf
import Middle.ComposeK.Iface18.Env.ConstFold
import Middle.ComposeK.Iface18.Env.LeIf
import Middle.ComposeK.Iface18.Env.LitMatch3
import Middle.ComposeK.Iface18.Env.LtIf
import Middle.ComposeK.Iface18.Env.RbLt
import Middle.ComposeK.Iface18.Env.Sort

/-!
# The compiler theorem at programs that compare

Each theorem gives the value of the Lean program (`LeanVeirValue`), so none of them holds for want of a
value. The source `cmpS e` has the declarations of the small test functions and the main term `e`; `cfP` and
`rbP` are programs of their own. In all three, some theorems behind `Nat.decLe` and `Nat.decEq` have another
proof of the same statement (`Repl.lean`, `ReplCF.lean`).

* `lean_veir_ltIf`, `lean_veir_beqIf`, `lean_veir_leIf`: one `if` on `<`, `==`, `≤`;
* `lean_veir_litMatch3`: a `match` on the literals `0`, `2`, `5` at the argument `3`, which is none of them.
  At an argument that is one of the literals the branch is a cast (`Eq.ndrec`, that is `Eq.rec` at a proof),
  which runs by the rule `recProof` of `SrcEvalMA`: `Iface19/EndLit.lean`;
* `lean_veir_sort`, `lean_veir_rbLt`, `lean_veir_constFold`: programs that compare in a recursive function.
  `constFoldMain` is the benchmark `const_fold` with one-level matches (`Progs.lean`), not the benchmark,
  which is in `Iface19/EndCF.lean`.

Counterpart: none (test programs).
-/

namespace Middle.ComposeK.Iface18

open Middle.ComposeK.Iface16

/-! Each theorem below has no hypotheses. `LeanVeirValue s n₀ n` says: the source `s` is a typed program,
Lean evaluates it to `n`, the compiler with parameter `n₀` succeeds on it, and for every heap limit and every
runtime, if the emitter gives a module whose start memory lies below `2 ^ 64` and whose parsed form is
validated, then the VeIR run returns a representation of `n` or the model of the run fails at every
fuel. -/

/-- **`if n < 3 then n else 3` at `n = 2`** (`ltIf`) has the value `2` in Lean and, under the conditions on the
emitted module in `LeanVeirValue`, in VeIR. No hypotheses. -/
theorem lean_veir_ltIf : LeanVeirValue (cmpS (atN ``ltIf 2)) 3 2 := cmp_value_of ltIf_test

/-- **`if n == 3 then 1 else 0` at `n = 2`** (`beqIf`) has the value `0` in Lean and, under the conditions on the
emitted module in `LeanVeirValue`, in VeIR. No hypotheses. -/
theorem lean_veir_beqIf : LeanVeirValue (cmpS (atN ``beqIf 2)) 3 0 := cmp_value_of beqIf_test

/-- **`if n ≤ 3 then n else 3` at `n = 2`** (`leIf`) has the value `2` in Lean and, under the conditions on the
emitted module in `LeanVeirValue`, in VeIR. No hypotheses. -/
theorem lean_veir_leIf : LeanVeirValue (cmpS (atN ``leIf 2)) 3 2 := cmp_value_of leIf_test

/-- **The match `| 0 => 5 | 2 => 7 | 5 => 1 | _ => 0` at `3`** (`litMatch`), the default branch, has the value `0` in
Lean and, under the conditions on the emitted module in `LeanVeirValue`, in VeIR. No hypotheses. -/
theorem lean_veir_litMatch3 : LeanVeirValue (cmpS (atN ``litMatch 3)) 3 0 :=
  cmp_value_of litMatch3_test

/-- **The least element of the list `2, 1`, by insertion sort with `≤`** (`sortMain 2`) has the value `1` in Lean and,
under the conditions on the emitted module in `LeanVeirValue`, in VeIR. No hypotheses. -/
theorem lean_veir_sort : LeanVeirValue (cmpS (atN ``sortMain 2)) 3 1 := cmp_value_of sort_test

/-- **The sum of the keys of the red-black tree with the keys `1, 2`**, built by insertion with `<` (`rbLtMain 2`), has
the value `3` in Lean and, under the conditions on the emitted module in `LeanVeirValue`, in VeIR. No hypotheses. -/
theorem lean_veir_rbLt : LeanVeirValue rbP 3 3 := value_of_test rfl rbLt_test

/-- **Constant folding of an arithmetic expression with one-level matches** (`constFoldMain 1`: the value of the
expression plus that of the folded one) has the value `4` in Lean and, under the conditions on the emitted module in
`LeanVeirValue`, in VeIR. No hypotheses. -/
theorem lean_veir_constFold : LeanVeirValue cfP 3 4 := value_of_test rfl constFold_test

end Middle.ComposeK.Iface18
