import Middle.ComposeK.Iface18.Env.LitMatch3
import Middle.ComposeK.Iface19.LitMatch
import Middle.ComposeK.Iface19.LitMatch0
import Middle.ComposeK.Iface19.LitMatch5

/-!
# The compiler theorem at a match that hits a literal

`litMatch` (`Iface16/Progs2.lean`) has three literal cases and a default:
`match n with | 0 => 5 | 2 => 7 | 5 => 1 | _ => 0`. With `lean_veir_litMatch3` (`Iface18/EndCmp.lean`, the
default) the theorems below cover each branch. Each theorem gives the value of the Lean program
(`LeanVeirValue`), so none of them holds for want of a value.

Counterpart: none (a test program).
-/

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface16 Middle.ComposeK.Iface18

/-- **`litMatch 2`, the second literal case**, has the value `7` in Lean and, under the conditions on the emitted module
in `LeanVeirValue`, in VeIR. No hypotheses. -/
theorem lean_veir_litMatch2 : LeanVeirValue (cmpS (atN ``litMatch 2)) 3 7 :=
  cmp_value_of litMatch2_test

/-- **`litMatch 5`, the third literal case**, has the value `1` in Lean and, under the conditions on the emitted module
in `LeanVeirValue`, in VeIR. No hypotheses. -/
theorem lean_veir_litMatch5 : LeanVeirValue (cmpS (atN ``litMatch 5)) 3 1 :=
  cmp_value_of litMatch5_test

/-- **`litMatch 0`, the first literal case**, has the value `5` in Lean and, under the conditions on the emitted module
in `LeanVeirValue`, in VeIR. No hypotheses. -/
theorem lean_veir_litMatch0 : LeanVeirValue (cmpS (atN ``litMatch 0)) 3 5 :=
  cmp_value_of litMatch0_test

/-- **A function with three literal cases and a default, at each of its branches**: `litMatch` at `0`, `2`, `5` and `3`
has the values `5`, `7`, `1` and `0` in Lean and, under the conditions on the emitted module in `LeanVeirValue`, in VeIR.
No hypotheses. -/
theorem lean_veir_litMatch_all :
    LeanVeirValue (cmpS (atN ``litMatch 0)) 3 5 ∧ LeanVeirValue (cmpS (atN ``litMatch 2)) 3 7 ∧
    LeanVeirValue (cmpS (atN ``litMatch 5)) 3 1 ∧ LeanVeirValue (cmpS (atN ``litMatch 3)) 3 0 :=
  ⟨lean_veir_litMatch0, lean_veir_litMatch2, lean_veir_litMatch5, cmp_value_of litMatch3_test⟩

end Middle.ComposeK.Iface19
