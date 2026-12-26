import Middle.RouteRR.RcM.Build
import Batteries.Tactic.OpenPrivate

/-!
# VeIR reads the emitter's symbols back

In the public VeIR a reference is the printed text, and `getName?` decodes it. `opD` refers to a symbol by `refOf`, which
is `none` if the decoded name is another one. This never happens for a symbol without a backslash (`refOf_eq`), so
for no name that the emitter mangles (`refOf_mangle`): `buildModule` refuses no program for the name of a declaration.

Counterpart: none.
-/

open Veir PureVeir.Compiler
open private Veir.decodeSymbolEscapes from Veir.IR.SymbolRef

namespace Middle.RouteRR.RcM

theorem decode_plain : ∀ (l : List Char) (acc : ByteArray), '\\' ∉ l →
    Veir.decodeSymbolEscapes acc l = some (acc ++ (String.ofList l).toUTF8)
  | [], acc, _ => by rw [Veir.decodeSymbolEscapes]; simp
  | c :: l, acc, h => by
    simp only [List.mem_cons, not_or] at h
    have hc : c ≠ '\\' := fun e => h.1 e.symm
    rw [Veir.decodeSymbolEscapes.eq_8 _ _ _ (fun _ e => absurd e hc) (fun _ e => absurd e hc)
      (fun _ e => absurd e hc) (fun _ e => absurd e hc) (fun _ _ _ e => absurd e hc) hc,
      decode_plain l _ h.2]
    have : String.ofList (c :: l) = c.toString ++ String.ofList l := by
      apply String.toList_inj.1; simp
    rw [this]
    simp [ByteArray.append_assoc]

theorem getName_symRef {f : String} (h : '\\' ∉ f.toList) :
    (⟨symRef f⟩ : FlatSymbolRefAttr).getName? = some (sym f) := by
  unfold FlatSymbolRefAttr.getName?
  have h1 : ∃ s, (symRef f).dropPrefix? "@" = some s ∧ s.toString = "\"" ++ f ++ "\"" := by
    cases hd : (symRef f).dropPrefix? "@" with
    | none =>
      rw [String.dropPrefix?_eq_dropPrefix?_toSlice, String.Slice.dropPrefix?_eq_none_iff,
        ← String.startsWith_eq_startsWith_toSlice, String.startsWith_string_eq_false_iff] at hd
      exact absurd (by simp [symRef]) hd
    | some s =>
      refine ⟨s, rfl, ?_⟩
      have := congrArg String.toList (String.eq_append_of_dropPrefix?_string_eq_some hd)
      rw [String.Slice.toString_eq]
      apply String.toList_inj.1
      simpa [symRef] using this.symm
  obtain ⟨s, hs, ht⟩ := h1
  simp only [hs, ht]
  have h2 : ("\"" ++ f ++ "\"").startsWith "\"" = true := by
    rw [String.startsWith_string_iff]; simp
  have h3 : ("\"" ++ f ++ "\"").endsWith "\"" = true := by
    rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_iff]; simp
  have h4 : ((("\"" ++ f ++ "\"").drop 1).dropEnd 1).toString.toList = f.toList := by
    rw [String.Slice.toString_eq, String.Slice.toList_copy_dropEnd, String.toList_copy_drop]
    simp
  rw [ite_eq_left h2]
  simp only [h3, h4, decode_plain _ _ h]
  simp [sym]

/-- **`refOf` accepts every symbol without a backslash.** -/
theorem refOf_eq {f : String} (h : '\\' ∉ f.toList) : refOf f = some ⟨symRef f⟩ := by
  unfold refOf; rw [ite_eq_left (getName_symRef h)]

theorem toDigits_plain (n : Nat) : '\\' ∉ Nat.toDigits 16 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hd : ∀ k < 16, '\\' ≠ Nat.digitChar k := by decide
    by_cases hn : n < 16
    · rw [Nat.toDigits_of_lt_base hn]; simp [hd n hn]
    · rw [Nat.toDigits_of_base_le (by decide) (by omega)]
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨ih _ (by omega), hd _ (by omega)⟩

theorem mangleL_plain : ∀ l : List Char, '\\' ∉ mangleL l
  | [] => by simp [mangleL]
  | c :: l => by
    have ih := mangleL_plain l
    simp only [mangleL, List.mem_append, not_or]
    refine ⟨?_, ih⟩
    unfold mangleChar
    split
    · rename_i hc
      simp only [List.mem_singleton]
      rintro rfl
      revert hc; decide
    · simp [toDigits_plain]

/-- **No program is refused for the name of a declaration**, or for that of its closure. -/
theorem refOf_mangle (s : String) : refOf (mangle s) = some ⟨symRef (mangle s)⟩ ∧
    refOf (mangle s ++ "._clo") = some ⟨symRef (mangle s ++ "._clo")⟩ := by
  have h : '\\' ∉ (mangle s).toList := by unfold mangle; simpa using mangleL_plain s.toList
  exact ⟨refOf_eq h, refOf_eq (by simp [h])⟩

end Middle.RouteRR.RcM
