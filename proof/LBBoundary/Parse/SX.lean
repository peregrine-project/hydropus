import LeanToLambdaBox.Printing

/-!
# S-expressions with typed atoms and their rendering

`SX` is the S-expression type of Ceres (`CeresS.sexp`) without the number atom: an atom is a bare
word (`raw`, Ceres's `Raw`; numbers are bare words here and are read by the decoder,
`LBBoundary/Parse/Decode.lean`) or a string (`str`, Ceres's `Str`), which the renderer quotes and
escapes as `quote_atom` (`LeanToLambdaBox/Printing.lean`) does.

* `SX.toSexpr` maps an `SX` to the printer's `sexpr`; `render x := x.toSexpr.toString` is the
  text the printer writes.
* `renderL` is the same text as a list of characters, by structural recursion
  (`toList_render`), for the proofs about the lexer.
* `Good x`: every bare word of `x` is a nonempty word of Ceres's atom characters (`isAtomChar`,
  `is_atom_char` of `CeresParserUtils.v`); the reader inverts `render` on these
  (`LBBoundary.Parse.parseSX_render`).
-/

namespace LBBoundary.Parse

/-- S-expressions with typed atoms: bare words, strings (unescaped content), lists. -/
inductive SX where
  | raw (s : String)
  | str (s : String)
  | list (l : List SX)
  deriving Inhabited, Repr

mutual
/-- The printer's S-expression of an `SX`: a string atom is quoted by `quote_atom`. -/
def SX.toSexpr : SX → sexpr
  | .raw s => .atom s
  | .str s => quote_atom s
  | .list l => .list (SX.toSexprs l)

/-- `List.map SX.toSexpr`. -/
def SX.toSexprs : List SX → List sexpr
  | [] => []
  | x :: xs => SX.toSexpr x :: SX.toSexprs xs
end

theorem SX.toSexprs_eq_map (l : List SX) : SX.toSexprs l = l.map SX.toSexpr := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [SX.toSexprs, ih]

/-- The text of an S-expression, as the printer writes it. -/
def render (x : SX) : String := x.toSexpr.toString

/-- The escaped content of a string atom, as characters. -/
def escL (cs : List Char) : List Char := cs.flatMap fun c => (ceresEscapeChar c).toList

mutual
/-- `render` as a list of characters. -/
def renderL : SX → List Char
  | .raw s => s.toList
  | .str s => '"' :: escL s.toList ++ ['"']
  | .list [] => ['(', ')']
  | .list (x :: xs) => '(' :: renderL x ++ renderTail xs

/-- The rest of a nonempty list after its first element: ` x` per element, then `)`. -/
def renderTail : List SX → List Char
  | [] => [')']
  | x :: xs => ' ' :: renderL x ++ renderTail xs
end

theorem toList_quote_atom (s : String) :
    (sexpr.toString (quote_atom s)).toList = '"' :: escL s.toList ++ ['"'] := by
  simp [quote_atom, sexpr.toString, escL, String.toList_join, List.flatMap_map]

theorem renderL_cons_eq (x : SX) (xs : List SX) :
    renderL x ++ renderTail xs =
      (List.intercalate [' '] ((x :: xs).map renderL)) ++ [')'] := by
  induction xs generalizing x with
  | nil => simp [renderTail]
  | cons y ys ih =>
    simp only [renderTail, List.cons_append]
    rw [ih y]
    simp [List.intercalate_cons_cons]

mutual
theorem toList_render (x : SX) : (render x).toList = renderL x := by
  match x with
  | .raw s => simp [render, SX.toSexpr, sexpr.toString, renderL]
  | .str s => simp only [render, SX.toSexpr, renderL]; exact toList_quote_atom s
  | .list [] => simp [render, SX.toSexpr, SX.toSexprs, sexpr.toString, renderL]
  | .list (y :: ys) =>
    have h := toList_renders (y :: ys)
    simp only [render, SX.toSexpr, renderL, sexpr.toString, List.cons_append]
    rw [renderL_cons_eq]
    simp only [String.toList_append, String.toList_intercalate]
    rw [← h]
    simp [SX.toSexprs_eq_map, render, Function.comp_def]

theorem toList_renders (l : List SX) :
    (l.map fun x => (render x).toList) = l.map renderL := by
  match l with
  | [] => rfl
  | x :: xs => simp only [List.map_cons, toList_render x, toList_renders xs]
end

/-! ## Atom characters and good S-expressions -/

/-- Ceres's atom characters (`is_atom_char`, `CeresParserUtils.v`): ASCII letters and digits and
``'=-+*/:!?@#$%^&_<>.,|~``. -/
def isAtomChar (c : Char) : Bool :=
  c.isAlphanum || "'=-+*/:!?@#$%^&_<>.,|~".toList.contains c

mutual
/-- Every bare word is a nonempty word of atom characters. -/
def Good : SX → Prop
  | .raw s => s.toList ≠ [] ∧ ∀ c ∈ s.toList, isAtomChar c = true
  | .str _ => True
  | .list l => GoodL l

/-- `Good` for every element. -/
def GoodL : List SX → Prop
  | [] => True
  | x :: xs => Good x ∧ GoodL xs
end

end LBBoundary.Parse
