import LeanToLambdaBox.Basic

inductive sexpr: Type where
  | atom (a: String)
  | list (l: List sexpr)
deriving Inhabited

def sexpr.toString: sexpr -> String
  | atom a => a
  | list l => "(" ++ (l.map sexpr.toString |> String.intercalate " ") ++ ")"

instance : ToString sexpr where
  toString := sexpr.toString

class Serialize (α: Type): Type where
  to_sexpr: α → sexpr

open Serialize

/-- The escape of one character in a string atom, as Ceres prints it (its function
`_escape_string`, `CeresBS/CeresString.v`): TAB, LF, CR, `"` and `\` as `\t`, `\n`, `\r`, `\"`, `\\`; the other
bytes below 32 and the byte 127 as `\` and three decimal digits; everything else as it is. Ceres
works on bytes; the UTF-8 encoding of a character above 127 consists of bytes 128 to 244, which
Ceres prints unchanged, so escaping by character gives the same bytes. -/
def ceresEscapeChar (c : Char) : String :=
  if c = '\t' then "\\t"
  else if c = '\n' then "\\n"
  else if c = '\r' then "\\r"
  else if c = '"' then "\\\""
  else if c = '\\' then "\\\\"
  else if c.toNat < 32 || c.toNat = 127 then
    "\\" ++ toString (c.toNat / 100) ++ toString (c.toNat / 10 % 10) ++ toString (c.toNat % 10)
  else c.toString

/-- A string atom: the string between double quotes, escaped as Ceres's `escape_string` does, so
that the atom is the one Peregrine's printer `string_of_PAst` prints and its parser reads back. -/
def quote_atom (s: String): sexpr := "\"" ++ String.join (s.toList.map ceresEscapeChar) ++ "\"" |> .atom

instance : Serialize Nat where
  to_sexpr | n => .atom n.repr

instance : Serialize BinderName where
  to_sexpr
  | .named name => .list [ .atom "nNamed", quote_atom name ]
  | .anon => .atom "nAnon"

instance : Serialize Ident where
  to_sexpr := quote_atom

instance [Serialize α]: Serialize (List α) where
  to_sexpr | l => l |>.map to_sexpr |> .list

def modpath.to_sexpr: ModPath -> sexpr
  | .MPfile dp => .list [ .atom "MPfile", Serialize.to_sexpr dp ]
  | .MPdot mp id => .list [ .atom "MPdot", to_sexpr mp, Serialize.to_sexpr id ]

instance : Serialize ModPath where to_sexpr := modpath.to_sexpr

instance : Serialize Kername where
  to_sexpr
  | ⟨mp, id⟩ => .list [ to_sexpr mp, to_sexpr id ]

instance: Serialize InductiveId where
  to_sexpr | ⟨kn, idx⟩  => .list [ .atom "inductive", to_sexpr kn, to_sexpr idx ]

instance [Serialize α] [Serialize β]: Serialize (α × β) where
  to_sexpr | (a, b)  => .list [ to_sexpr a, to_sexpr b ]

instance: Serialize ProjectionInfo where
  to_sexpr | ⟨indinfo, npars, idx⟩ => .list [ .atom "projection", to_sexpr indinfo, to_sexpr npars, to_sexpr idx ]

instance [Serialize α] [Serialize β]: Serialize (α × β) where
  to_sexpr | (a, b) => .list [ to_sexpr a, to_sexpr b ]

instance: Serialize PrimTag where
  to_sexpr | .primInt => .atom "primInt"

/-- A signed decimal numeral, as Ceres's `string_of_Z` prints a `Z`: `-` and the digits of the
absolute value for a negative number, the digits otherwise. -/
def intRepr (i : Int) : String :=
  if i < 0 then "-" ++ i.natAbs.repr else i.natAbs.repr

/-- A primitive integer as its signed value (`BitVec.toInt`), in `[-2^62, 2^62)` for `BitVec 63`:
Peregrine reads the atom with Ceres's `SemiIntegral_sint`, which accepts exactly this range and
maps it to Rocq's `PrimInt63.int` by Rocq's `Uint63.of_Z`. On a value below `2^62` it prints the same digits as
the unsigned value. -/
instance: Serialize (BitVec n) where
  to_sexpr b := .atom (intRepr b.toInt)

instance: Serialize PrimVal where
  to_sexpr | ⟨.primInt, i⟩ => to_sexpr (PrimTag.primInt, (i: BitVec 63))

mutual
  /-- The printer of terms, by structural recursion (with `LBTerm.to_sexprs`, `LBTerm.to_sexprBrs`
  and `LBTerm.to_sexprDefs` for the nested lists). A free variable has no λ□ form; the eraser emits
  closed terms, and `LBBoundary.Parse.printProgram?` refuses a program with one. -/
  def LBTerm.to_sexpr: LBTerm -> sexpr
    | .box => .atom "tBox"
    | .bvar n => .list [ .atom "tRel", Serialize.to_sexpr n ]
    | .lambda na t => .list [ .atom "tLambda", Serialize.to_sexpr na, LBTerm.to_sexpr t ]
    | .letIn na b t => .list [ .atom "tLetIn", Serialize.to_sexpr na, LBTerm.to_sexpr b, LBTerm.to_sexpr t ]
    | .app u v => .list [ .atom "tApp", LBTerm.to_sexpr u, LBTerm.to_sexpr v ]
    | .const k => .list [ .atom "tConst", Serialize.to_sexpr k ]
    | .construct ind n args => .list [ .atom "tConstruct", Serialize.to_sexpr ind, Serialize.to_sexpr n, .list (LBTerm.to_sexprs args)  ]
    | .case indn c brs => .list [
        .atom "tCase",
        Serialize.to_sexpr indn,
        LBTerm.to_sexpr c,
        .list (LBTerm.to_sexprBrs brs)
        ]
    | .proj p c => .list [ .atom "tProj", Serialize.to_sexpr p, LBTerm.to_sexpr c ]
    | .fix mfix idx => .list [ .atom "tFix", .list (LBTerm.to_sexprDefs mfix), Serialize.to_sexpr idx ]
    | .fvar .. => unreachable!
    | .prim p => .list [ .atom "tPrim", Serialize.to_sexpr p]

  /-- `List.map LBTerm.to_sexpr`. -/
  def LBTerm.to_sexprs: List LBTerm -> List sexpr
    | [] => []
    | t :: ts => LBTerm.to_sexpr t :: LBTerm.to_sexprs ts

  /-- The branches of a `case`: each as the list of its binder names and its body. -/
  def LBTerm.to_sexprBrs: List (List BinderName × LBTerm) -> List sexpr
    | [] => []
    | (names, branch) :: brs => .list [ Serialize.to_sexpr names, LBTerm.to_sexpr branch ] :: LBTerm.to_sexprBrs brs

  /-- `List.map edef.to_sexpr`, inlined. -/
  def LBTerm.to_sexprDefs: List (@FixDef LBTerm) -> List sexpr
    | [] => []
    | ⟨name, body, principal⟩ :: ds => .list [ .atom "def", Serialize.to_sexpr name, LBTerm.to_sexpr body, Serialize.to_sexpr principal ] :: LBTerm.to_sexprDefs ds
end

/-- One fixpoint definition. -/
def edef.to_sexpr: @FixDef LBTerm -> sexpr
  | ⟨name, body, principal⟩ => .list [ .atom "def", Serialize.to_sexpr name, LBTerm.to_sexpr body, Serialize.to_sexpr principal ]

instance : Serialize LBTerm where to_sexpr := LBTerm.to_sexpr

instance : Serialize ConstructorBody where
  to_sexpr | ⟨name, nargs⟩  => .list [ .atom "constructor_body", to_sexpr name, to_sexpr nargs ]

instance : Serialize ProjectionBody where
  to_sexpr | ⟨proj_name⟩ => .list [ .atom "projection_body", to_sexpr proj_name ]

instance : Serialize AllowedEliminations where
  to_sexpr
  | .IntoSProp => .atom "IntoSProp"
  | .IntoPropSProp => .atom "IntoPropSProp"
  | .IntoSetPropSProp => .atom "IntoSetPropSProp"
  | .IntoAny => .atom "IntoAny"

instance : Serialize Bool where
  to_sexpr
  | .true => .atom "true"
  | .false => .atom "false"

instance : Serialize OneInductiveBody where
  to_sexpr | ⟨name, prop, kelim, ctors, projs⟩ => .list [ .atom "one_inductive_body", to_sexpr name, to_sexpr prop, to_sexpr kelim, to_sexpr ctors, to_sexpr projs ]

instance : Serialize RecursivityKind where
  to_sexpr
  | .finite => .atom "Finite"
  | .cofinite => .atom "CoFinite"
  | .bifinite => .atom "BiFinite"

instance : Serialize MutualInductiveBody where
  to_sexpr | ⟨reckind, nparams, bodies⟩ => .list [ .atom "mutual_inductive_body", to_sexpr reckind, to_sexpr nparams, to_sexpr bodies ]

instance : [Serialize α] -> Serialize (Option α) where
  to_sexpr
  | .none => .atom "None"
  | .some a => .list [.atom "Some", to_sexpr a]

instance : Serialize ConstantBody where
  to_sexpr | ⟨cb⟩ => .list [.atom "constant_body", to_sexpr cb]

instance : Serialize GlobalDecl where
  to_sexpr
  | .constantDecl cb => .list [ .atom "ConstantDecl", to_sexpr cb ]
  | .inductiveDecl mib => .list [ .atom "InductiveDecl", to_sexpr mib ]

instance : Serialize ASTType where
  to_sexpr
  | .untyped env t => .list [ .atom "Untyped", to_sexpr env, to_sexpr t ]

instance: Serialize RemappedInductive where
  to_sexpr | ⟨reIndName, reIndCtors, reIndMatch⟩ => .list [.atom "remapped_inductive", to_sexpr reIndName, to_sexpr reIndCtors, to_sexpr reIndMatch]

instance: Serialize ExtractInductive where
  to_sexpr | ⟨cstrs, elim⟩ => .list [.atom "extract_inductive", to_sexpr cstrs, to_sexpr elim]

instance: Serialize remapInductive where
  to_sexpr
  | .knIndRemap r => .list [ .atom "KnIndRemap", to_sexpr r ]
  | .stringIndRemap r => .list [ .atom "StringIndRemap", to_sexpr r ]

instance: Serialize InductiveMapping where
  to_sexpr | ⟨indMapKn, indMapS, indMapN⟩ => .list [.atom "inductive_mapping", to_sexpr indMapKn, to_sexpr indMapS, to_sexpr indMapN]

instance: Serialize RemappedConstant where
  to_sexpr | ⟨reExt, reArity, reGC, reInl, reS⟩ => .list [.atom "remapped_constant", to_sexpr reExt, to_sexpr reArity, to_sexpr reGC, to_sexpr reInl, to_sexpr reS ]

instance: Serialize AttributesConfig where
  to_sexpr | ⟨inls, c_rmps, i_rmps, cstrs, cattrs⟩ => .list [.atom "attributes_config", to_sexpr inls, to_sexpr c_rmps, to_sexpr i_rmps, to_sexpr cstrs, to_sexpr cattrs]

/-- The Rocq/Coq lexer expects `"` characters in string literals to be represented by the sequence `""`. This is cursed. -/
def rocq_escape (s: String): String :=
  s.toList |>.map (fun c: Char => if c = '"' then [c, c] else [c]) |>.flatten |> String.ofList

/-- Print with surrounding `"` characters and internal `"` characters doubled, for copy-pasting into Rocq. -/
def rocq_print (s: String): IO Unit := do
  IO.print '"'
  IO.print <| rocq_escape s
  IO.print '"'
