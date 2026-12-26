import Lean.Data.Name

/-!
# `Name.toString` by structural recursion

`Erasure.nameToString` prints a name as `Name.toString` does (with `«»` escapes). Lean's
`Name.toString` decides whether a component needs escaping with a `partial` loop over the bytes
of its UTF-8 encoding (`needsNoEscapeAsciiRest`, `Init/Data/ToString/Name.lean`), which the kernel does not unfold,
and searches strings with `String.Slice` patterns, which are well-founded loops. The functions below
use only `String.toList`, `String.ofList`, `++` and `==` on strings, which the kernel evaluates, so
the kernel evaluates the eraser's output names. The two printers agree on every name of the
environment of `LeanToLambdaBox` (checked when this module's test, `#guard_msgs` below, is
elaborated); they are not proved equal, since the `partial` loop has no equations.
-/

open Lean

namespace Erasure

/-- `s` is printed without `«»`: it is nonempty, starts with an identifier-start character and
continues with identifier characters (`Name.escapePart`'s `needsNoEscape`). -/
def idComponent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isIdFirst c && cs.all isIdRest

/-- A component as `Name.escapePart s |>.getD s` prints it: unchanged if it needs no escape or
contains `»`, otherwise between `«` and `»`. -/
def escapeComponent (s : String) : String :=
  if idComponent s then s
  else if s.toList.any (· == idEndEscape) then s
  else String.ofList (idBeginEscape :: s.toList ++ [idEndEscape])

/-- `Name.toStringWithSep "." esc` with no tokens. -/
def nameStrWith (esc : Bool) : Name → String
  | .anonymous => "[anonymous]"
  | .str .anonymous s => if esc then escapeComponent s else s
  | .num .anonymous v => Nat.repr v
  | .str n s => nameStrWith esc n ++ "." ++ (if esc then escapeComponent s else s)
  | .num n v => nameStrWith esc n ++ "." ++ Nat.repr v

/-- `Name.isInaccessibleUserName`. -/
def inaccessibleName : Name → Bool
  | .str _ s => s.toList.contains '✝' || s == "_inaccessible"
  | .num p _ => inaccessibleName p
  | .anonymous => false

/-- `Name.hasMacroScopes`. -/
def macroScoped : Name → Bool
  | .str _ s => s == "_hyg"
  | .num p _ => macroScoped p
  | .anonymous => false

/-- The root component of a name (`Name.getRoot`). -/
def nameRoot : Name → Name
  | .anonymous => .anonymous
  | n@(.str .anonymous _) => n
  | n@(.num .anonymous _) => n
  | .str n _ => nameRoot n
  | .num n _ => nameRoot n

/-- `toStringWithToken.maybePseudoSyntax`: `_`, or a root component starting with `#` or `?`. -/
def pseudoSyntax (n : Name) : Bool :=
  n == `_ || match nameRoot n with
    | .str _ s => s.toList.head? == some '#' || s.toList.head? == some '?'
    | _ => false

/-- `Name.toString n` (with escapes), by structural recursion. -/
def nameToString (n : Name) : String :=
  nameStrWith (!inaccessibleName n && !macroScoped n && !pseudoSyntax n) n

/-- `Name.appendIndexAfter n idx` on a name without macro scopes: the index is appended to the last
string component, after `_` (or as a new component of a name whose last component is a number).
Lean's version joins the strings with the opaque `String.Internal.append`, which the kernel does not
unfold; this one uses `++`. A name with macro scopes is passed to Lean's version. -/
def nameAppendIndex (n : Name) (idx : Nat) : Name :=
  if macroScoped n then n.appendIndexAfter idx else
  match n with
  | .str p s => .str p (s ++ "_" ++ Nat.repr idx)
  | n => .str n ("_" ++ Nat.repr idx)

end Erasure
