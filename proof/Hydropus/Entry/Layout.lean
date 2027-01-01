import Hydropus.Config
import Hydropus.Entry.Types

/-!
# The types of a program for its driver in C

From the table of the types (`Signature`): the file `hydropus_types.h` of the driver, and the header of a library. The driver uses the names of the constructors for
the text of a value; the compiled program does not use them. No theorem is about this file.
-/

open Lean

namespace Hydropus.Entry

/-- A string literal of C. The text is in UTF-8. -/
def cString (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c => if c == '"' || c == '\\' then "\\" ++ c.toString else if c == '\n' then "\\n" else c.toString) ++ "\""

/-- The rows of a table as arrays of C with the prefix `p`. The array of the rows has the name `p`. -/
def Table.toC (T : Table) (p : String) : String := Id.run do
  let mut out := ""
  let mut rows : Array String := #[]
  for h : i in [0:T.size] do
    let (name, cs) := match T[i] with
      | .nat => (none, List.nil)
      | .data n _ cs => (some n, cs)
      | .special n _ => (some n, List.nil)
    let mut ctors : Array String := #[]
    for c in cs do
      let fs := c.fields.map fun
        | (_, .erased) => "-1"
        | (_, .row j) => toString j
      let field := s!"{p}_{i}_{ctors.size}"
      unless fs.isEmpty do out := out ++ s!"static const int {field}[] = \{{", ".intercalate fs}};\n"
      ctors := ctors.push s!"\{{cString (toString c.name)}, {fs.length}, {if fs.isEmpty then "NULL" else field}}"
    unless ctors.isEmpty do out := out ++ s!"static const io_ctor {p}_{i}[] = \{{", ".intercalate ctors.toList}};\n"
    rows := rows.push s!"\{{(name.map fun n => cString (toString n)).getD "NULL"}, {ctors.size}, {if ctors.isEmpty then "NULL" else s!"{p}_{i}"}}"
  return out ++ s!"static const io_row {p}[] = \{{", ".intercalate rows.toList}};\n"

/-- The file `hydropus_types.h` of an executable. -/
def Signature.toC (s : Signature) : String := Id.run do
  let mut out := s!"#define IO_ARGS {s.args.length}\n"
  let mut types : Array String := #[]
  for (n, T) in s.args ++ List.cons (`result, s.res) List.nil do
    let p := s!"io_types_{types.size}"
    out := out ++ T.toC p
    types := types.push s!"\{{cString (toString n.eraseMacroScopes)}, {p}}"
  return out ++ s!"static const io_type io_arg[] = \{{", ".intercalate types.toList}};\n"

/-- The layout of an executable. -/
def Signature.layout (s : Signature) : Layout := { types := s.toC }

/-! ## Libraries -/

/-- The name in C: `hydropus_` and the parts of the name, with `_` between them and for each character that C does not allow. -/
def cName (n : Name) : String :=
  let s := toString n.eraseMacroScopes
  "hydropus_" ++ String.ofList (s.toList.filterMap fun c => if c == '«' || c == '»' then none else some (if c.isAlphanum then c else '_'))

private def inComment (s : String) : String := s.replace "*/" "* /"

/-- The name of a row for a reader. -/
private def Table.nameOf (T : Table) (i : Nat) : String := match T[i]? with
  | some (.data n _ _) | some (.special n _) => toString n
  | _ => "Nat"

/-- The constructors of the types in a table, as lines of a comment: the number, the name, and the fields that are kept. The rows are numbered, since
a type at different parameters has several. -/
private def Table.comment (T : Table) : List String :=
  let name (i : Nat) := s!"{T.nameOf i}{if T.size > 1 then s!" [{i}]" else ""}"
  (List.range T.size).flatMap fun i => match (T[i]? : Option Row) with
    | some (.data _ _ cs) =>
      s!"     type {name i}" :: cs.zipIdx.map fun (c, k) =>
        let fs := c.fields.filterMap fun
          | (_, .erased) => none
          | (n, .row j) => some s!"({n.eraseMacroScopes} : {name j})"
        " ".intercalate (s!"       {k}  {c.name}" :: fs)
    | some .nat => if T.size > 1 then List.nil else List.cons "     type Nat: a natural number" List.nil
    | _ => List.nil

private def convention : String := "/* The calling convention. A function has the type

     int f(const uint64_t *args, size_t nargs, uint64_t **res, size_t *nres);

   `args` are the words of the arguments, one argument after the other. The function returns 0 and gives the words of the result in `*res`, which
   the caller frees with `free`. Otherwise it returns 7 if the words are no arguments of the function (a word is 2^62 or more, a value is not of its
   type, or a proof in a constructor does not hold), 5 if the program cannot start, 6 or 9 for an error of the program, and `*res` is NULL. The process ends if the
   heap is full or the stack overflows. Calls from several threads run one after the other.

   The words of a value build it on a stack:
     HYDROPUS_NUMBER(d)       push the number d, for d < 2^60
     HYDROPUS_DIGIT(d)        the number n on the top becomes n * 2^60 + d, for d < 2^60
     HYDROPUS_NIL             push the empty list of fields
     HYDROPUS_CONS            pop a field and the list of the fields after it, and push the list with the field before the others
     HYDROPUS_CONSTRUCTOR(c)  the list of fields on the top becomes the constructor number c with these fields
   So the last field comes first: the constructor 0 at the numbers 3 and 4 is NIL, NUMBER(4), CONS, NUMBER(3), CONS, CONSTRUCTOR(0).
   Fields that are proofs or types are left out. */
#ifndef HYDROPUS_NUMBER
#define HYDROPUS_NUMBER(d) (4 * (uint64_t)(d))
#define HYDROPUS_DIGIT(d) (4 * (uint64_t)(d) + 1)
#define HYDROPUS_CONSTRUCTOR(c) (4 * (uint64_t)(c) + 2)
#define HYDROPUS_NIL ((uint64_t)3)
#define HYDROPUS_CONS ((uint64_t)7)
#endif
"

/-- **The layout of a library**: the functions in C for the object file, the header, and the symbols. Two functions with one name in C are refused. -/
def libraryLayout (fs : List (Name × Signature)) : Except String Layout := do
  let names := fs.map fun f => cName f.1
  if let some n := names.find? fun n => names.count n > 1 then throw s!"two functions of the library have the name `{n}` in C"
  let type := "(const uint64_t *args, size_t nargs, uint64_t **res, size_t *nres)"
  let types := String.join <| (names.zipIdx).map fun (n, k) => s!"int {n}{type} \{ return library_call({k}, args, nargs, res, nres); }\n"
  let doc (n : Name) (s : Signature) : String :=
    let part (what : String) (T : Table) := s!"   {what}:" :: T.comment
    let args := s.args.zipIdx.flatMap fun ((a, T), k) => part s!"argument {k + 1}, {a.eraseMacroScopes}" T
    "/* " ++ inComment ("\n".intercalate (toString n :: args ++ part "result" s.res)) ++ " */\n"
  let decls := (fs.zip names).map fun ((n, s), c) => "\n" ++ doc n s ++ s!"int {c}{type};\n"
  let header := "/* Written by Hydropus. */\n#pragma once\n#include <stddef.h>\n#include <stdint.h>\n\n" ++ convention ++
    "\n#ifdef __cplusplus\nextern \"C\" {\n#endif\n" ++ String.join decls ++ "\n#ifdef __cplusplus\n}\n#endif\n"
  return { types, header, symbols := names }

end Hydropus.Entry
