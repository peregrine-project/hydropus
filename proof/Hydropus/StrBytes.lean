import Hydropus.StrView
import Middle.Inline.Arr.ImplS

/-!
# The string of an expansion, and its bytes

`strTerm s` is the term with which the class reads the literal `s`, and `ImplS.litNs s` are the numbers from which the code of the array route builds the object of `s`. Both are
the same string: `readStr` gives the string that a term of this form names, with Lean's own `String.ofList` and `Char.ofNat`.

* `readStr_strTerm`: the expansion of `s` names `s`, so two literals with the same expansion are equal (`strTerm_inj`);
* `lits_of_strTerm`: the code of the literal gives the bytes of the string that its expansion names.
-/

set_option autoImplicit false

namespace Hydropus

open Lean
open Middle.Inline.Arr (ImplS.litNs ImplS.litB ImplS.lits_eq)

/-- The characters that a term of the form of `charsTerm` names. -/
def readChars : Lean.Expr → Option (List Char)
  | .app (.const ``List.nil _) _ => some .nil
  | .app (.app (.app (.const ``List.cons _) _) (.app (.const ``Char.ofNat _) (.lit (.natVal n)))) l => (readChars l).map (Char.ofNat n :: ·)
  | _ => none

/-- The string that a term of the form of `strTerm` names. -/
def readStr : Lean.Expr → Option String
  | .app (.const ``String.ofList _) l => (readChars l).map String.ofList
  | _ => none

theorem readChars_charsTerm (cs : List Char) : readChars (charsTerm cs) = some cs := by
  induction cs with
  | nil => simp [charsTerm, readChars]
  | cons c cs ih => simp [charsTerm, readChars, ih, Char.ofNat_toNat]

/-- **The expansion of `s` names `s`.** -/
theorem readStr_strTerm (s : String) : readStr (strTerm s) = some s := by
  simp [strTerm, readStr, readChars_charsTerm, String.ofList_toList]

/-- Different literals have different expansions. -/
theorem strTerm_inj {s t : String} (h : strTerm s = strTerm t) : s = t := by
  have := congrArg readStr h
  rwa [readStr_strTerm, readStr_strTerm, Option.some.injEq] at this

/-- **The code of the literal `s` gives the bytes of the string that the expansion of `s` names.** -/
theorem lits_of_strTerm {s t : String} (h : readStr (strTerm s) = some t) :
    (ImplS.litNs s).foldl (fun b q => ImplS.litB b q.1 q.2) (ByteArray.emptyWithCapacity 0) = t.toByteArray := by
  rw [readStr_strTerm, Option.some.injEq] at h
  rw [ImplS.lits_eq, h]

end Hydropus
