import Front.Lcnf.Instance4

/-!
# The LCNF front on a recursive program over `Nat`

`evenEx := evenB 3`, with `evenB : Nat → Bool` by structural recursion (`0 ↦ true`,
`n + 1 ↦ Bool.casesOn (evenB n) true false`). The code of `evenB` is a `cases` on its number
parameter (rule `natCases`, the parameter in `N`), and in the `succ` alternative a `let` of the
recursive call (`recCall` on the field, which `natCases` adds to `N` and to the smaller variables)
followed by a `cases` whose discriminant is that call (`letPre_of_strict` with the `casesOn` rule
of `StrictArg`). The argument `3` is an LCNF literal against the kernel's raw literal (the literal
rule of `NatConv`). The kernel
evaluation reads the literal major premises by `casesLitSucc`/`casesLitZero`. The translation
compiles the `cases` on `Nat` with the builtins `Nat.beq` and `Nat.sub`, axioms of the λ□
environment realized by `natRealizer`; the instance is therefore stated for the front to λ□
(`front5_run`), not for `noAxBridge`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline

namespace Front.Lcnf.Ex5

/-- Parity by structural recursion. -/
def evenB : Nat → Bool
  | .zero => true
  | .succ n => Bool.casesOn (motive := fun _ => Bool) (evenB n) true false

/-- The program. -/
def evenEx : Bool := evenB (nat_lit 3)

end Front.Lcnf.Ex5

#erase_lcnf_certify Front.Lcnf.Ex5.evenEx

namespace Front.Lcnf.Ex5

/-- The kernel declarations of `evenB`, `evenEx`, `evenB.match_1`, `evenB._unsafe_rec`,
`Nat.casesOn`, `Nat.rec`, `Bool.casesOn`, `Bool.rec`, `Unit.unit`, `PUnit`, `PUnit.unit`. -/
def kdecls : List ConstantInfo := [
    Lean.ConstantInfo.defnInfo
    { toConstantVal := { name := `Front.Lcnf.Ex5.evenB,
                         levelParams := [],
                         type := Lean.Expr.forallE
                                   (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                   (Lean.Expr.const `Nat [])
                                   (Lean.Expr.const `Bool [])
                                   (Lean.BinderInfo.default) },
      value := Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 4155163995) "_hygCtx") "_hyg") 5)
                 (Lean.Expr.const `Nat [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.const `Nat.brecOn [Lean.Level.succ (Lean.Level.zero)])
                       (Lean.Expr.lam
                         (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 4155163995) "_hygCtx") "_hyg") 5)
                         (Lean.Expr.const `Nat [])
                         (Lean.Expr.const `Bool [])
                         (Lean.BinderInfo.default)))
                     (Lean.Expr.bvar 0))
                   (Lean.Expr.const `Front.Lcnf.Ex5.evenB._f []))
                 (Lean.BinderInfo.default),
      hints := Lean.ReducibilityHints.regular 1,
      safety := Lean.DefinitionSafety.safe,
      all := [`Front.Lcnf.Ex5.evenB] },
    Lean.ConstantInfo.defnInfo
    { toConstantVal := { name := `Front.Lcnf.Ex5.evenEx, levelParams := [], type := Lean.Expr.const `Bool [] },
      value := Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex5.evenB []) (Lean.Expr.lit (Lean.Literal.natVal 3)),
      hints := Lean.ReducibilityHints.regular 2,
      safety := Lean.DefinitionSafety.safe,
      all := [`Front.Lcnf.Ex5.evenEx] },
    Lean.ConstantInfo.defnInfo
    { toConstantVal := { name := `Front.Lcnf.Ex5.evenB.match_1,
                         levelParams := [`u_1],
                         type := Lean.Expr.forallE
                                   `motive
                                   (Lean.Expr.forallE
                                     (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 4155163995) "_hygCtx") 5) "_stdin") 4155163995) "_hygCtx") "_hyg") 16)
                                     (Lean.Expr.const `Nat [])
                                     (Lean.Expr.sort (Lean.Level.param `u_1))
                                     (Lean.BinderInfo.default))
                                   (Lean.Expr.forallE
                                     (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 4155163995) "_hygCtx") 5) "_stdin") 4155163995) "_hygCtx") "_hyg") 16)
                                     (Lean.Expr.const `Nat [])
                                     (Lean.Expr.forallE
                                       `h_1
                                       (Lean.Expr.forallE
                                         `_
                                         (Lean.Expr.const `Unit [])
                                         (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Nat.zero []))
                                         (Lean.BinderInfo.default))
                                       (Lean.Expr.forallE
                                         `h_2
                                         (Lean.Expr.forallE
                                           `n
                                           (Lean.Expr.const `Nat [])
                                           (Lean.Expr.app
                                             (Lean.Expr.bvar 3)
                                             (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 0)))
                                           (Lean.BinderInfo.default))
                                         (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 2))
                                         (Lean.BinderInfo.default))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default) },
      value := Lean.Expr.lam
                 `motive
                 (Lean.Expr.forallE
                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 4155163995) "_hygCtx") 5) "_stdin") 4155163995) "_hygCtx") "_hyg") 16)
                   (Lean.Expr.const `Nat [])
                   (Lean.Expr.sort (Lean.Level.param `u_1))
                   (Lean.BinderInfo.default))
                 (Lean.Expr.lam
                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 4155163995) "_hygCtx") 5) "_stdin") 4155163995) "_hygCtx") "_hyg") 16)
                   (Lean.Expr.const `Nat [])
                   (Lean.Expr.lam
                     `h_1
                     (Lean.Expr.forallE
                       `_
                       (Lean.Expr.const `Unit [])
                       (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Nat.zero []))
                       (Lean.BinderInfo.default))
                     (Lean.Expr.lam
                       `h_2
                       (Lean.Expr.forallE
                         `n
                         (Lean.Expr.const `Nat [])
                         (Lean.Expr.app
                           (Lean.Expr.bvar 3)
                           (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 0)))
                         (Lean.BinderInfo.default))
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.app
                               (Lean.Expr.const `Nat.casesOn [Lean.Level.param `u_1])
                               (Lean.Expr.lam
                                 `x
                                 (Lean.Expr.const `Nat [])
                                 (Lean.Expr.app (Lean.Expr.bvar 4) (Lean.Expr.bvar 0))
                                 (Lean.BinderInfo.default)))
                             (Lean.Expr.bvar 2))
                           (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Unit.unit [])))
                         (Lean.Expr.lam
                           (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `n.«_@»._stdin 4155163995) "_hygCtx") "_hyg") 38)
                           (Lean.Expr.const `Nat [])
                           (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.bvar 0))
                           (Lean.BinderInfo.default)))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.default),
      hints := Lean.ReducibilityHints.abbrev,
      safety := Lean.DefinitionSafety.safe,
      all := [`Front.Lcnf.Ex5.evenB.match_1] },
    Lean.ConstantInfo.defnInfo
    { toConstantVal := { name := `Front.Lcnf.Ex5.evenB._unsafe_rec,
                         levelParams := [],
                         type := Lean.Expr.forallE
                                   (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                   (Lean.Expr.const `Nat [])
                                   (Lean.Expr.const `Bool [])
                                   (Lean.BinderInfo.default) },
      value := Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 4155163995) "_hygCtx") "_hyg") 5)
                 (Lean.Expr.const `Nat [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.const `Front.Lcnf.Ex5.evenB.match_1 [Lean.Level.succ (Lean.Level.zero)])
                         (Lean.Expr.lam
                           (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 4155163995) "_hygCtx") 5) "_stdin") 4155163995) "_hygCtx") "_hyg") 16)
                           (Lean.Expr.const `Nat [])
                           (Lean.Expr.const `Bool [])
                           (Lean.BinderInfo.default)))
                       (Lean.Expr.bvar 0))
                     (Lean.Expr.lam
                       `_
                       (Lean.Expr.const `Unit [])
                       (Lean.Expr.const `Bool.true [])
                       (Lean.BinderInfo.default)))
                   (Lean.Expr.lam
                     `n
                     (Lean.Expr.const `Nat [])
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.const `Bool.casesOn [Lean.Level.succ (Lean.Level.zero)])
                             (Lean.Expr.lam
                               (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 4155163995) "_hygCtx") "_hyg") 29)
                               (Lean.Expr.const `Bool [])
                               (Lean.Expr.const `Bool [])
                               (Lean.BinderInfo.default)))
                           (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex5.evenB._unsafe_rec []) (Lean.Expr.bvar 0)))
                         (Lean.Expr.const `Bool.true []))
                       (Lean.Expr.const `Bool.false []))
                     (Lean.BinderInfo.default)))
                 (Lean.BinderInfo.default),
      hints := Lean.ReducibilityHints.opaque,
      safety := Lean.DefinitionSafety.partial,
      all := [`Front.Lcnf.Ex5.evenB._unsafe_rec] },
    Lean.ConstantInfo.defnInfo
    { toConstantVal := { name := `Nat.casesOn,
                         levelParams := [`u],
                         type := Lean.Expr.forallE
                                   `motive
                                   (Lean.Expr.forallE
                                     `t
                                     (Lean.Expr.const `Nat [])
                                     (Lean.Expr.sort (Lean.Level.param `u))
                                     (Lean.BinderInfo.default))
                                   (Lean.Expr.forallE
                                     `t
                                     (Lean.Expr.const `Nat [])
                                     (Lean.Expr.forallE
                                       `zero
                                       (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Nat.zero []))
                                       (Lean.Expr.forallE
                                         `succ
                                         (Lean.Expr.forallE
                                           `n
                                           (Lean.Expr.const `Nat [])
                                           (Lean.Expr.app
                                             (Lean.Expr.bvar 3)
                                             (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 0)))
                                           (Lean.BinderInfo.default))
                                         (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 2))
                                         (Lean.BinderInfo.default))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.implicit) },
      value := Lean.Expr.lam
                 `motive
                 (Lean.Expr.forallE
                   `t
                   (Lean.Expr.const `Nat [])
                   (Lean.Expr.sort (Lean.Level.param `u))
                   (Lean.BinderInfo.default))
                 (Lean.Expr.lam
                   `t
                   (Lean.Expr.const `Nat [])
                   (Lean.Expr.lam
                     `zero
                     (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Nat.zero []))
                     (Lean.Expr.lam
                       `succ
                       (Lean.Expr.forallE
                         `n
                         (Lean.Expr.const `Nat [])
                         (Lean.Expr.app
                           (Lean.Expr.bvar 3)
                           (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 0)))
                         (Lean.BinderInfo.default))
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.app (Lean.Expr.const `Nat.rec [Lean.Level.param `u]) (Lean.Expr.bvar 3))
                             (Lean.Expr.bvar 1))
                           (Lean.Expr.lam
                             `n
                             (Lean.Expr.const `Nat [])
                             (Lean.Expr.lam
                               `n_ih
                               (Lean.Expr.app (Lean.Expr.bvar 4) (Lean.Expr.bvar 0))
                               (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.bvar 1))
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default)))
                         (Lean.Expr.bvar 2))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.implicit),
      hints := Lean.ReducibilityHints.abbrev,
      safety := Lean.DefinitionSafety.safe,
      all := [`Nat.casesOn] },
    Lean.ConstantInfo.recInfo
    { toConstantVal := { name := `Nat.rec,
                         levelParams := [`u],
                         type := Lean.Expr.forallE
                                   `motive
                                   (Lean.Expr.forallE
                                     `t
                                     (Lean.Expr.const `Nat [])
                                     (Lean.Expr.sort (Lean.Level.param `u))
                                     (Lean.BinderInfo.default))
                                   (Lean.Expr.forallE
                                     `zero
                                     (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Nat.zero []))
                                     (Lean.Expr.forallE
                                       `succ
                                       (Lean.Expr.forallE
                                         `n
                                         (Lean.Expr.const `Nat [])
                                         (Lean.Expr.forallE
                                           `n_ih
                                           (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.bvar 0))
                                           (Lean.Expr.app
                                             (Lean.Expr.bvar 3)
                                             (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 1)))
                                           (Lean.BinderInfo.default))
                                         (Lean.BinderInfo.default))
                                       (Lean.Expr.forallE
                                         `t
                                         (Lean.Expr.const `Nat [])
                                         (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0))
                                         (Lean.BinderInfo.default))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.implicit) },
      all := [`Nat],
      numParams := 0,
      numIndices := 0,
      numMotives := 1,
      numMinors := 2,
      rules := [{ ctor := `Nat.zero,
                  nfields := 0,
                  rhs := Lean.Expr.lam
                           `motive
                           (Lean.Expr.forallE
                             `t
                             (Lean.Expr.const `Nat [])
                             (Lean.Expr.sort (Lean.Level.param `u))
                             (Lean.BinderInfo.default))
                           (Lean.Expr.lam
                             `zero
                             (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Nat.zero []))
                             (Lean.Expr.lam
                               `succ
                               (Lean.Expr.forallE
                                 `n
                                 (Lean.Expr.const `Nat [])
                                 (Lean.Expr.forallE
                                   `n_ih
                                   (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.bvar 0))
                                   (Lean.Expr.app
                                     (Lean.Expr.bvar 3)
                                     (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 1)))
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default))
                               (Lean.Expr.bvar 1)
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default) },
                { ctor := `Nat.succ,
                  nfields := 1,
                  rhs := Lean.Expr.lam
                           `motive
                           (Lean.Expr.forallE
                             `t
                             (Lean.Expr.const `Nat [])
                             (Lean.Expr.sort (Lean.Level.param `u))
                             (Lean.BinderInfo.default))
                           (Lean.Expr.lam
                             `zero
                             (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Nat.zero []))
                             (Lean.Expr.lam
                               `succ
                               (Lean.Expr.forallE
                                 `n
                                 (Lean.Expr.const `Nat [])
                                 (Lean.Expr.forallE
                                   `n_ih
                                   (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.bvar 0))
                                   (Lean.Expr.app
                                     (Lean.Expr.bvar 3)
                                     (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 1)))
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default))
                               (Lean.Expr.lam
                                 `n
                                 (Lean.Expr.const `Nat [])
                                 (Lean.Expr.app
                                   (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.bvar 0))
                                   (Lean.Expr.app
                                     (Lean.Expr.app
                                       (Lean.Expr.app
                                         (Lean.Expr.app
                                           (Lean.Expr.const `Nat.rec [Lean.Level.param `u])
                                           (Lean.Expr.bvar 3))
                                         (Lean.Expr.bvar 2))
                                       (Lean.Expr.bvar 1))
                                     (Lean.Expr.bvar 0)))
                                 (Lean.BinderInfo.default))
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default) }],
      k := false,
      isUnsafe := false },
    Lean.ConstantInfo.defnInfo
    { toConstantVal := { name := `Bool.casesOn,
                         levelParams := [`u],
                         type := Lean.Expr.forallE
                                   `motive
                                   (Lean.Expr.forallE
                                     `t
                                     (Lean.Expr.const `Bool [])
                                     (Lean.Expr.sort (Lean.Level.param `u))
                                     (Lean.BinderInfo.default))
                                   (Lean.Expr.forallE
                                     `t
                                     (Lean.Expr.const `Bool [])
                                     (Lean.Expr.forallE
                                       `false
                                       (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Bool.false []))
                                       (Lean.Expr.forallE
                                         `true
                                         (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Bool.true []))
                                         (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 2))
                                         (Lean.BinderInfo.default))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.implicit) },
      value := Lean.Expr.lam
                 `motive
                 (Lean.Expr.forallE
                   `t
                   (Lean.Expr.const `Bool [])
                   (Lean.Expr.sort (Lean.Level.param `u))
                   (Lean.BinderInfo.default))
                 (Lean.Expr.lam
                   `t
                   (Lean.Expr.const `Bool [])
                   (Lean.Expr.lam
                     `false
                     (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Bool.false []))
                     (Lean.Expr.lam
                       `true
                       (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Bool.true []))
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.app (Lean.Expr.const `Bool.rec [Lean.Level.param `u]) (Lean.Expr.bvar 3))
                             (Lean.Expr.bvar 1))
                           (Lean.Expr.bvar 0))
                         (Lean.Expr.bvar 2))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.implicit),
      hints := Lean.ReducibilityHints.abbrev,
      safety := Lean.DefinitionSafety.safe,
      all := [`Bool.casesOn] },
    Lean.ConstantInfo.recInfo
    { toConstantVal := { name := `Bool.rec,
                         levelParams := [`u],
                         type := Lean.Expr.forallE
                                   `motive
                                   (Lean.Expr.forallE
                                     `t
                                     (Lean.Expr.const `Bool [])
                                     (Lean.Expr.sort (Lean.Level.param `u))
                                     (Lean.BinderInfo.default))
                                   (Lean.Expr.forallE
                                     `false
                                     (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Bool.false []))
                                     (Lean.Expr.forallE
                                       `true
                                       (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Bool.true []))
                                       (Lean.Expr.forallE
                                         `t
                                         (Lean.Expr.const `Bool [])
                                         (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0))
                                         (Lean.BinderInfo.default))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.implicit) },
      all := [`Bool],
      numParams := 0,
      numIndices := 0,
      numMotives := 1,
      numMinors := 2,
      rules := [{ ctor := `Bool.false,
                  nfields := 0,
                  rhs := Lean.Expr.lam
                           `motive
                           (Lean.Expr.forallE
                             `t
                             (Lean.Expr.const `Bool [])
                             (Lean.Expr.sort (Lean.Level.param `u))
                             (Lean.BinderInfo.default))
                           (Lean.Expr.lam
                             `false
                             (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Bool.false []))
                             (Lean.Expr.lam
                               `true
                               (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Bool.true []))
                               (Lean.Expr.bvar 1)
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default) },
                { ctor := `Bool.true,
                  nfields := 0,
                  rhs := Lean.Expr.lam
                           `motive
                           (Lean.Expr.forallE
                             `t
                             (Lean.Expr.const `Bool [])
                             (Lean.Expr.sort (Lean.Level.param `u))
                             (Lean.BinderInfo.default))
                           (Lean.Expr.lam
                             `false
                             (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Bool.false []))
                             (Lean.Expr.lam
                               `true
                               (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Bool.true []))
                               (Lean.Expr.bvar 0)
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default) }],
      k := false,
      isUnsafe := false },
    Lean.ConstantInfo.defnInfo
    { toConstantVal := { name := `Unit.unit, levelParams := [], type := Lean.Expr.const `Unit [] },
      value := Lean.Expr.const `PUnit.unit [Lean.Level.succ (Lean.Level.zero)],
      hints := Lean.ReducibilityHints.abbrev,
      safety := Lean.DefinitionSafety.safe,
      all := [`Unit.unit] },
    Lean.ConstantInfo.inductInfo
    { toConstantVal := { name := `PUnit, levelParams := [`u], type := Lean.Expr.sort (Lean.Level.param `u) },
      numParams := 0,
      numIndices := 0,
      all := [`PUnit],
      ctors := [`PUnit.unit],
      numNested := 0,
      isRec := false,
      isUnsafe := false,
      isReflexive := false },
    Lean.ConstantInfo.ctorInfo
    { toConstantVal := { name := `PUnit.unit, levelParams := [`u], type := Lean.Expr.const `PUnit [Lean.Level.param `u] },
      induct := `PUnit,
      cidx := 0,
      numParams := 0,
      numFields := 0,
      isUnsafe := false }
  ]

-- `kdecls` are the declarations of the environment (types, values, recursor rules).
run_meta do
  for ci in kdecls do
    let some ci' := (← getEnv).find? ci.name | throwError "{ci.name} not found"
    let same := ci'.type == ci.type && ci'.levelParams == ci.levelParams &&
      ci'.value? (allowOpaque := true) == ci.value? (allowOpaque := true) &&
      (match ci', ci with
        | .recInfo r', .recInfo r => r'.rules.map (·.rhs) == r.rules.map (·.rhs) &&
            r'.rules.map (·.nfields) == r.rules.map (·.nfields) && r'.all == r.all &&
            r'.numParams == r.numParams && r'.numMinors == r.numMinors &&
            r'.numMotives == r.numMotives && r'.numIndices == r.numIndices
        | .recInfo _, _ | _, .recInfo _ => false
        | _, _ => true)
    unless same do throwError "{ci.name} differs from the environment"

noncomputable def decls5 : List ConstantInfo := evenEx.lcnf_decls ++ kdecls

/-- The compiled pre-definition of `evenB`. -/
noncomputable def preV : Expr :=
  match findDecl decls5 `Front.Lcnf.Ex5.evenB._unsafe_rec with
  | some (.defnInfo d) => renameUnsafeRec d.value
  | _ => default

noncomputable def recPre5 (ci : ConstantInfo) : Option Expr :=
  if ci.name == `Front.Lcnf.Ex5.evenB then some preV else none

noncomputable def pc5 : PureCtx := { decls := decls5, view := viewOf decls5 evenEx.lcnf_externs }

noncomputable def σ5 : EvalEnv := ⟨decls5, fun _ => false, recPre5⟩

noncomputable def prog5 (C : Expr → Expr → Prop) : LcnfProg :=
  ⟨σ5, C, pc5, evenEx.lcnf_comps, `Front.Lcnf.Ex5.evenEx, 100⟩

theorem check0 : lcnfCheckD pc5 evenEx.lcnf_comps `Front.Lcnf.Ex5.evenEx 100 = true := by
  decide +kernel

theorem check5 (C : Expr → Expr → Prop) : lcnfCheck (prog5 C) = true := check0

/-- The λ□ program of `evenEx`. -/
def lenv0 : GlobalDeclarations :=
  [({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex5", id := "evenEx" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.letIn
                      (BinderName.named "_x.1")
                      (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000003#63⟩)
                      (LBTerm.letIn
                        (BinderName.named "_x.2")
                        (LBTerm.app
                          (LBTerm.const
                            { mp := ModPath.MPdot
                                      (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf")
                                      "Ex5",
                              id := "evenB" })
                          (LBTerm.bvar 0))
                        (LBTerm.bvar 0))) }),
   ({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex5", id := "evenB" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.fix
                      [{ name := BinderName.named "Front.Lcnf.Ex5.evenB",
                         body := LBTerm.lambda
                                   (BinderName.named "x.1")
                                   (LBTerm.case
                                     ({ mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 }, 0)
                                     (LBTerm.app
                                       (LBTerm.app
                                         (LBTerm.const { mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "beq" })
                                         (LBTerm.bvar 0))
                                       (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000000#63⟩))
                                     [([],
                                       LBTerm.letIn
                                         (BinderName.named "n.3")
                                         (LBTerm.app
                                           (LBTerm.app
                                             (LBTerm.const { mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "sub" })
                                             (LBTerm.bvar 0))
                                           (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000001#63⟩))
                                         (LBTerm.letIn
                                           (BinderName.named "_x.4")
                                           (LBTerm.app (LBTerm.bvar 2) (LBTerm.bvar 0))
                                           (LBTerm.case
                                             ({ mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 },
                                              0)
                                             (LBTerm.bvar 0)
                                             [([],
                                               LBTerm.letIn
                                                 (BinderName.named "_x.5")
                                                 (LBTerm.construct
                                                   { mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" },
                                                     idx := 0 }
                                                   1
                                                   [])
                                                 (LBTerm.bvar 0)),
                                              ([],
                                               LBTerm.letIn
                                                 (BinderName.named "_x.6")
                                                 (LBTerm.construct
                                                   { mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" },
                                                     idx := 0 }
                                                   0
                                                   [])
                                                 (LBTerm.bvar 0))]))),
                                      ([],
                                       LBTerm.letIn
                                         (BinderName.named "_x.2")
                                         (LBTerm.construct
                                           { mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 }
                                           1
                                           [])
                                         (LBTerm.bvar 0))]),
                         principalArgIdx := 0 }]
                      0) }),
   ({ mp := ModPath.MPfile [], id := "Bool" },
    GlobalDecl.inductiveDecl
      { finite := RecursivityKind.finite,
        npars := 0,
        bodies := [{ name := "Bool",
                     propositional := false,
                     kelim := AllowedEliminations.IntoAny,
                     ctors := [{ name := "Bool.false", nargs := 0 }, { name := "Bool.true", nargs := 0 }],
                     projs := [] }] }),
   ({ mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "sub" }, GlobalDecl.constantDecl { cst_body := none }),
   ({ mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "beq" }, GlobalDecl.constantDecl { cst_body := none })]

def main0 : LBTerm :=
  LBTerm.const
    { mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex5", id := "evenEx" }

/-! ### The code -/

noncomputable def dE : Decl .pure :=
  match evenEx.lcnf_comps with | [_, _, [(_, some d)], _] => d | _ => default
noncomputable def dX : Decl .pure :=
  match evenEx.lcnf_comps with | [_, _, _, [(_, some d)]] => d | _ => default
noncomputable def bodyE : Code .pure := match dE.value with | .code b => b | _ => .return default
noncomputable def bodyX : Code .pure := match dX.value with | .code b => b | _ => .return default
noncomputable def csN : Cases .pure := match bodyE with | .cases c => c | _ => default
noncomputable def codeZ : Code .pure :=
  match csN.alts.toList with | [.alt _ _ c _, _] => c | _ => .return default
noncomputable def codeS : Code .pure :=
  match csN.alts.toList with | [_, .alt _ _ c _] => c | _ => .return default
noncomputable def lZ : LetDecl .pure := match codeZ with | .let d _ => d | _ => default
noncomputable def lC : LetDecl .pure := match codeS with | .let d _ => d | _ => default
noncomputable def csB : Cases .pure := match codeS with | .let _ (.cases c) => c | _ => default
noncomputable def codeF : Code .pure :=
  match csB.alts.toList with | [.alt _ _ c _, _] => c | _ => .return default
noncomputable def codeT : Code .pure :=
  match csB.alts.toList with | [_, .alt _ _ c _] => c | _ => .return default
noncomputable def l5 : LetDecl .pure := match codeF with | .let d _ => d | _ => default
noncomputable def l6 : LetDecl .pure := match codeT with | .let d _ => d | _ => default
noncomputable def x1 : LetDecl .pure := match bodyX with | .let d _ => d | _ => default
noncomputable def x2 : LetDecl .pure :=
  match bodyX with | .let _ (.let d _) => d | _ => default

def u (i : Nat) : FVarId := ⟨.num `_uniq i⟩

theorem bodyE_eq : bodyE = .cases csN := rfl
theorem codeZ_eq : codeZ = .let lZ (.return (u 2)) := rfl
theorem codeS_eq : codeS = .let lC (.cases csB) := rfl
theorem codeF_eq : codeF = .let l5 (.return (u 5)) := rfl
theorem codeT_eq : codeT = .let l6 (.return (u 6)) := rfl
theorem bodyX_eq : bodyX = .let x1 (.let x2 (.return (u 2))) := rfl
theorem csN_discr : csN.discr = u 1 := rfl
theorem csB_discr : csB.discr = u 4 := rfl
theorem params_E : declParams dE = [u 1] := rfl
theorem fv_lZ : lZ.fvarId = u 2 := rfl
theorem fv_lC : lC.fvarId = u 4 := rfl
theorem fv_l5 : l5.fvarId = u 5 := rfl
theorem fv_l6 : l6.fvarId = u 6 := rfl
theorem fv_x1 : x1.fvarId = u 1 := rfl
theorem fv_x2 : x2.fvarId = u 2 := rfl
theorem altN_zero : altFor csN.alts.toList `Nat.zero = some ([], codeZ) := rfl
theorem altN_succ : altFor csN.alts.toList `Nat.succ = some ([u 3], codeS) := rfl

theorem altFor_N : ∀ k ps code, altFor csN.alts.toList k = some (ps, code) →
    (k = `Nat.zero ∧ ps = [] ∧ code = codeZ) ∨ (k = `Nat.succ ∧ ps = [u 3] ∧ code = codeS) := by
  intro k ps code h
  by_cases h1 : k = `Nat.zero
  · subst h1; rw [altN_zero] at h; cases h; exact .inl ⟨rfl, rfl, rfl⟩
  · by_cases h2 : k = `Nat.succ
    · subst h2; rw [altN_succ] at h; cases h; exact .inr ⟨rfl, rfl, rfl⟩
    · exfalso
      have e1 : (`Nat.zero == k) = false := by simpa using Ne.symm h1
      have e2 : (`Nat.succ == k) = false := by simpa using Ne.symm h2
      revert h
      show (((csN.alts.toList.findSome? fun
        | .alt n ps code _ => if n == k then some (ps.toList.map (·.fvarId), code) else none
        | _ => none).orElse fun _ => csN.alts.toList.findSome? fun
        | .default code => some ([], code)
        | _ => none) = some (ps, code)) → False
      have hl : csN.alts.toList.map (fun a => match a with | .alt n _ _ _ => some n | _ => none) =
        [some `Nat.zero, some `Nat.succ] := rfl
      cases hc : csN.alts.toList with
      | nil => rw [hc] at hl; simp at hl
      | cons a1 r =>
        cases r with
        | nil => rw [hc] at hl; simp at hl
        | cons a2 r =>
          cases r with
          | cons => rw [hc] at hl; simp at hl
          | nil =>
            rw [hc] at hl
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
            obtain ⟨ha1, ha2⟩ := hl
            cases a1 <;> simp at ha1
            cases a2 <;> simp at ha2
            subst ha1 ha2
            simp [List.findSome?, e1, e2, Option.orElse]

theorem altFor_B : ∀ k ps code, altFor csB.alts.toList k = some (ps, code) →
    (k = `Bool.false ∧ ps = [] ∧ code = codeF) ∨ (k = `Bool.true ∧ ps = [] ∧ code = codeT) := by
  intro k ps code h
  by_cases h1 : k = `Bool.false
  · subst h1
    have : altFor csB.alts.toList `Bool.false = some ([], codeF) := rfl
    rw [this] at h; cases h; exact .inl ⟨rfl, rfl, rfl⟩
  · by_cases h2 : k = `Bool.true
    · subst h2
      have : altFor csB.alts.toList `Bool.true = some ([], codeT) := rfl
      rw [this] at h; cases h; exact .inr ⟨rfl, rfl, rfl⟩
    · exfalso
      have e1 : (`Bool.false == k) = false := by simpa using Ne.symm h1
      have e2 : (`Bool.true == k) = false := by simpa using Ne.symm h2
      revert h
      show (((csB.alts.toList.findSome? fun
        | .alt n ps code _ => if n == k then some (ps.toList.map (·.fvarId), code) else none
        | _ => none).orElse fun _ => csB.alts.toList.findSome? fun
        | .default code => some ([], code)
        | _ => none) = some (ps, code)) → False
      have hl : csB.alts.toList.map (fun a => match a with | .alt n _ _ _ => some n | _ => none) =
        [some `Bool.false, some `Bool.true] := rfl
      cases hc : csB.alts.toList with
      | nil => rw [hc] at hl; simp at hl
      | cons a1 r =>
        cases r with
        | nil => rw [hc] at hl; simp at hl
        | cons a2 r =>
          cases r with
          | cons => rw [hc] at hl; simp at hl
          | nil =>
            rw [hc] at hl
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
            obtain ⟨ha1, ha2⟩ := hl
            cases a1 <;> simp at ha1
            cases a2 <;> simp at ha2
            subst ha1 ha2
            simp [List.findSome?, e1, e2, Option.orElse]

/-! ### The kernel terms -/

noncomputable def kE : ConstantInfo :=
  match findDecl decls5 `Front.Lcnf.Ex5.evenB with | some ci => ci | none => default
noncomputable def kX : ConstantInfo :=
  match findDecl decls5 `Front.Lcnf.Ex5.evenEx with | some ci => ci | none => default
noncomputable def kM : ConstantInfo :=
  match findDecl decls5 `Front.Lcnf.Ex5.evenB.match_1 with | some ci => ci | none => default
noncomputable def vX : Expr := match kX with | .defnInfo v => v.value | _ => default
noncomputable def vM : Expr := match kM with | .defnInfo v => v.value | _ => default

def l1 : Level := .succ .zero

noncomputable def E0 : Expr := betaN (Pure.instLevels kE.levelParams [] preV) [.fvar (u 1)]
noncomputable def argsM : List Expr :=
  match E0 with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem E0_eq : E0 = mkAppN (.const `Front.Lcnf.Ex5.evenB.match_1 [l1]) argsM.toArray := rfl

noncomputable def E1 : Expr := betaN (Pure.instLevels kM.levelParams [l1] vM) argsM
noncomputable def asN : List Expr :=
  match E1 with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem E1_eq : E1 = mkAppN (.const `Nat.casesOn [l1]) asN.toArray := rfl

noncomputable def zParts : Name × Expr × BinderInfo :=
  match asN with | [_, _, .app (.lam n A _ bi) _, _] => (n, A, bi) | _ => default
noncomputable def minor0 : Expr :=
  .app (.lam zParts.1 zParts.2.1 (.const `Bool.true []) zParts.2.2) (.const `Unit.unit [])
noncomputable def minor1 : Expr := match asN with | [_, _, _, m] => m | _ => default
noncomputable def h2 : Expr := match argsM with | [_, _, _, h] => h | _ => default
theorem asN_major : asN[0 + 1 + 0]? = some (.fvar (u 1)) := rfl
theorem asN_zero : asN[0 + 1 + 0 + 1]? = some minor0 := rfl
theorem asN_succ : asN[0 + 1 + 0 + 2]? = some minor1 := rfl
theorem minor1_beta : betaN minor1 [.fvar (u 3)] = mkAppN h2 [.fvar (u 3)].toArray := rfl

noncomputable def E2 : Expr := betaN h2 [.fvar (u 3)]
noncomputable def asB : List Expr :=
  match E2 with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem E2_eq : E2 = mkAppN (.const `Bool.casesOn [l1]) asB.toArray := rfl
theorem asB_major : asB[1]? = some (.app (.const `Front.Lcnf.Ex5.evenB []) (.fvar (u 3))) := rfl
theorem asB_F : asB[1 + 1 + 0]? = some (.const `Bool.true []) := rfl
theorem asB_T : asB[1 + 1 + 1]? = some (.const `Bool.false []) := rfl

theorem vX_eq : Pure.instLevels kX.levelParams [] vX =
    .app (.const `Front.Lcnf.Ex5.evenB []) (.lit (.natVal 3)) := rfl

/-! ### The environment, by kernel evaluation -/

theorem findE : findDecl σ5.decls `Front.Lcnf.Ex5.evenB = some kE := rfl
theorem preE : σ5.recPre? kE = some preV := rfl
theorem unfoldM : σ5.unfold? `Front.Lcnf.Ex5.evenB.match_1 = some (kM, vM) := rfl
theorem unfoldX : σ5.unfold? `Front.Lcnf.Ex5.evenEx = some (kX, vX) := rfl

theorem env_facts : (kE.isDefinition && (σ5.casesOn? `Front.Lcnf.Ex5.evenB).isNone &&
    !σ5.isAtom `Front.Lcnf.Ex5.evenB && lamArity preV == 1 && kE.levelParams.isEmpty &&
    argsM.length == 4 && asN.length == 4 && asB.length == 4 && lamArity minor1 == 1 &&
    lamArity h2 == 1) = true := by
  decide +kernel

theorem argsM_fixed : argsM.all Ex3.fixedShape = true := by decide +kernel

theorem findCasesN : findDecl σ5.decls `Nat.casesOn =
    some (.defnInfo (match findDecl decls5 `Nat.casesOn with
      | some (.defnInfo d) => d | _ => default)) := rfl
theorem findCasesB : findDecl σ5.decls `Bool.casesOn =
    some (.defnInfo (match findDecl decls5 `Bool.casesOn with
      | some (.defnInfo d) => d | _ => default)) := rfl
theorem someN : (σ5.casesOn? `Nat.casesOn).isSome = true := by decide +kernel
theorem someB : (σ5.casesOn? `Bool.casesOn).isSome = true := by decide +kernel
noncomputable def ivN : InductiveVal := (σ5.casesOn? `Nat.casesOn).get someN
noncomputable def ivB : InductiveVal := (σ5.casesOn? `Bool.casesOn).get someB
theorem casesN : σ5.casesOn? `Nat.casesOn = some ivN := (Option.some_get someN).symm
theorem casesB : σ5.casesOn? `Bool.casesOn = some ivB := (Option.some_get someB).symm

/-- The facts of the `cases` on `Nat`. -/
theorem factsN : (asN.length == casesArity ivN && ivN.name == `Nat &&
    (casesSortLevel ivN [l1]).all (fun l => !EvidentZero l) && casesMajor ivN == 1) = true := by
  decide +kernel
theorem factsB : Ex3.casesFactsB σ5 ivB [l1] asB `Bool 1 = true := by decide +kernel
theorem ctorsB : Ex3.ctorsInB decls5 `Bool [`Bool.false, `Bool.true] = true := by decide +kernel

noncomputable def cvOf (c : Name) : ConstructorVal :=
  match findDecl decls5 c with | some (.ctorInfo cv) => cv | _ => default
theorem findF : findDecl decls5 `Bool.false = some (.ctorInfo (cvOf `Bool.false)) := rfl
theorem findT : findDecl decls5 `Bool.true = some (.ctorInfo (cvOf `Bool.true)) := rfl
theorem shF : Ex3.cvShape (cvOf `Bool.false) 0 0 0 = true := by decide +kernel
theorem shT : Ex3.cvShape (cvOf `Bool.true) 1 0 0 = true := by decide +kernel

/-! ### The code of `evenB` -/

noncomputable def sE : RSelf :=
  ⟨`Front.Lcnf.Ex5.evenB, [], Pure.instLevels kE.levelParams [] preV, declParams dE, [u 1], 0, [], []⟩
noncomputable def R0 : RCtx := ⟨some sE, [u 1], [], [], []⟩
noncomputable def R1 : RCtx := ⟨some sE, [u 1], [u 3], [], []⟩

section
variable (C : Expr → Expr → Prop)

theorem okC (c : Name) (np nf : Nat)
    (h : ctorOK σ5 (progOfComps (findConst decls5) evenEx.lcnf_comps).withSucc c np nf = true) :
    ctorOK σ5 (prog5 C).progS c np nf = true := h

theorem vC0 {N : List FVarId} {R : RCtx} (c : Name) (hz : c ≠ `Nat.zero) (hs : c ≠ `Nat.succ)
    (h : ctorOK σ5 (progOfComps (findConst decls5) evenEx.lcnf_comps).withSucc c 0 0 = true) :
    VConv σ5 C (prog5 C).progS N R (.const c []) (.const c []) :=
  vconv_ctorOK (us := []) (es := []) (okC C c 0 0 h) hz hs rfl .nil

theorem evC0 (c : Name)
    (h : ctorOK σ5 (progOfComps (findConst decls5) evenEx.lcnf_comps).withSucc c 0 0 = true) :
    SrcEval σ5 C (.const c []) (.const c []) :=
  srcEval_ctorOK (us := []) (as := []) (vs := []) (okC C c 0 0 h) rfl rfl (by simp)

/-- An alternative `let x := c; return x` against the constructor `c`, in any environment. -/
theorem codeAlt5 {N : List FVarId} {R : RCtx} {δ : DEnv} {la : LetDecl .pure} {x : FVarId}
    {c : Name} (hx : la.fvarId = x) (hv : letDen δ la.value = .const c [])
    (hnf : ∀ f args, la.value ≠ .fvar f args)
    (hc : ∀ {N' : List FVarId} {R' : RCtx},
      VConv σ5 C (prog5 C).progS N' R' (.const c []) (.const c []))
    (he : SrcEval σ5 C (.const c []) (.const c [])) :
    VCode σ5 C (prog5 C).progS N R [] δ (.const c []) (.let la (.return x)) := by
  refine VCode.let_ (e' := .const c []) hnf ?_ ?_ ?_
  · rw [hv]; exact hc
  · intro θ ρ _ _ _; rw [substF_const]; exact ⟨_, he⟩
  · refine VCode.ret ?_
    rw [hx, look_cons_eq, hv]
    exact hc

/-- The recursive call on the field of `succ` (rule `recCall`). -/
theorem vRec : VConv σ5 C (prog5 C).progS [u 3, u 1] R1
    (.const `Front.Lcnf.Ex5.evenB [.var (u 3)])
    (mkAppN (.const `Front.Lcnf.Ex5.evenB []) [.fvar (u 3)].toArray) := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  refine VConv.recCall (s := sE) (ci := kE) (pre := preV) (y := u 3) rfl rfl rfl (by simp [R1])
    ?_ findE hdef hcs hat preE rfl har (.cons .var .nil)
  intro q hq
  simp only [sE, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  exact ⟨0, .var (u 3), rfl, rfl, .inl (.var (by simp))⟩

/-- **The code of `evenB` implements its pre-definition at its parameter** (rules `conv`,
`natCases`, `let_` with a strict `cases` major, `recCall`, `cases`). -/
theorem codeE : VCode σ5 C (prog5 C).progS [u 1] R0 [] [] E0 bodyE := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hlM⟩, -⟩, -⟩, hl1⟩, hlh⟩ := hf
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  obtain ⟨⟨⟨hlN, hnN⟩, hsN⟩, hmN⟩ := hN
  obtain ⟨hlB, hnB, hpB, hsB, hmB, hiB⟩ := Ex3.casesFacts_spec factsB
  refine VCode.conv (e' := E1) ?_ ?_
  · rw [E0_eq]
    exact conv_delta unfoldM (by rw [hlM]; decide +kernel) (fun q => rfl)
      (fun a ha => Ex3.fixedArg_of_shape (List.all_eq_true.mp argsM_fixed a ha))
  rw [E1_eq, bodyE_eq]
  refine VCode.natCases (c := `Nat.casesOn) (us := [l1]) (as := asN) (iv := ivN)
    (m := .fvar (u 1)) (minor0 := minor0) (minor1 := minor1) (y := u 3) findCasesN casesN hlN hnN
    (fun l hl => by rw [hl] at hsN; simpa using hsN) (by rw [hmN]; exact asN_major) ?_ ?_
    (by rw [hmN]; exact asN_zero) (by rw [hmN]; exact asN_succ) altN_zero altN_succ
    (by rw [hl1]) rfl rfl (fun _ _ _ hj => by simp at hj) ?_ ?_
  · rw [csN_discr]; exact VConv.var
  · rw [csN_discr]; exact .var (by simp)
  · -- `zero`: β on the unused variable, then `true`
    refine VCode.conv (e' := .const `Bool.true []) (conv_beta_unused rfl) ?_
    rw [codeZ_eq]
    exact codeAlt5 C fv_lZ rfl (fun _ _ h => by cases h)
      (vC0 C `Bool.true (by decide) (by decide) (by decide +kernel))
      (evC0 C `Bool.true (by decide +kernel))
  · -- `succ`: β on the field, the recursive call, `cases` on its value
    have hR : R0.ext (.fvar (u 1)) [u 3] = R1 := rfl
    rw [hR, minor1_beta]
    refine VCode.conv (e' := E2) (conv_beta (by rw [hlh]; decide) ?_) ?_
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; exact fixedArg_fvar _
    rw [E2_eq, codeS_eq]
    refine VCode.let_ (e' := .app (.const `Front.Lcnf.Ex5.evenB []) (.fvar (u 3)))
      (fun _ _ h => by cases h) ?_
      (letPre_of_strict (.cases findCasesB casesB hlB hnB hsB (by rw [hmB]; exact asB_major) .refl))
      ?_
    · exact vRec C
    rw [fv_lC]
    refine VCode.cases (c := `Bool.casesOn) (us := [l1]) (as := asB)
      (m := .app (.const `Front.Lcnf.Ex5.evenB []) (.fvar (u 3)))
      findCasesB casesB hlB hnB hpB hsB (by rw [hmB]; exact asB_major) ?_ ?_ ?_
    · rw [csB_discr]
      show VConv σ5 C (prog5 C).progS [u 3, u 1] R1
        (look ((u 4, .const `Front.Lcnf.Ex5.evenB [.var (u 3)]) :: []) (u 4)) _
      rw [look_cons_eq]
      exact vRec C
    · intro k cv hk hi'
      rw [hiB] at hi'
      have hmem := Ex3.ctor_mem ctorsB hk hi'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · have := hk.symm.trans findF; cases this
        obtain ⟨hi0, hp0, hf0⟩ := Ex3.cvShape_spec shF
        refine ⟨by decide, by decide, ?_, .const `Bool.true [], [], codeF, ?_, rfl,
          by rw [hf0]; rfl, .nil, by rw [hf0]; exact Nat.zero_le _, by simp, by simp,
          fun _ _ _ hj => by simp at hj⟩
        · rw [hp0, hf0]
          show (progOfComps (findConst decls5) evenEx.lcnf_comps).withSucc.ctor? `Bool.false =
            some (0, 0)
          decide +kernel
        · rw [hmB, hi0]; exact asB_F
      · have := hk.symm.trans findT; cases this
        obtain ⟨hi0, hp0, hf0⟩ := Ex3.cvShape_spec shT
        refine ⟨by decide, by decide, ?_, .const `Bool.false [], [], codeT, ?_, rfl,
          by rw [hf0]; rfl, .nil, by rw [hf0]; exact Nat.zero_le _, by simp, by simp,
          fun _ _ _ hj => by simp at hj⟩
        · rw [hp0, hf0]
          show (progOfComps (findConst decls5) evenEx.lcnf_comps).withSucc.ctor? `Bool.true =
            some (0, 0)
          decide +kernel
        · rw [hmB, hi0]; exact asB_T
    · intro k cv minor ps code hk hi' hmin halt
      rw [hiB] at hi'
      have hR' : R1.ext (.app (.const `Front.Lcnf.Ex5.evenB []) (.fvar (u 3))) [] = R1 := rfl
      rcases altFor_B k ps code halt with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have := hk.symm.trans findF; cases this
        obtain ⟨hi0, -, -⟩ := Ex3.cvShape_spec shF
        rw [hmB, hi0, asB_F] at hmin
        cases hmin
        rw [List.map_nil, betaN_nil, hR', codeF_eq]
        exact codeAlt5 C fv_l5 rfl (fun _ _ h => by cases h)
          (vC0 C `Bool.true (by decide) (by decide) (by decide +kernel))
          (evC0 C `Bool.true (by decide +kernel))
      · have := hk.symm.trans findT; cases this
        obtain ⟨hi0, -, -⟩ := Ex3.cvShape_spec shT
        rw [hmB, hi0, asB_T] at hmin
        cases hmin
        rw [List.map_nil, betaN_nil, hR', codeT_eq]
        exact codeAlt5 C fv_l6 rfl (fun _ _ h => by cases h)
          (vC0 C `Bool.false (by decide) (by decide) (by decide +kernel))
          (evC0 C `Bool.false (by decide +kernel))

end

/-! ### `evenEx`: the call through the pre-definition -/

theorem freshE : ∀ ws, LetFresh (bindParams [] (declParams dE) ws) bodyE := by
  intro ws
  rw [params_E, bodyE_eq]
  refine .cases ?_ ?_
  · intro k ps code h y hy
    rcases altFor_N k ps code h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · simp at hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy; rcases ws with _ | ⟨w, _⟩ <;> rfl
  · intro k ps code h ws'
    rcases altFor_N k ps code h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [codeZ_eq]
      refine .let_ ?_ fun _ => .ret
      rw [fv_lZ]; rcases ws with _ | ⟨w, _⟩ <;> rfl
    · rw [codeS_eq]
      refine .let_ ?_ fun _ => .cases ?_ ?_
      · rw [fv_lC]; rcases ws with _ | ⟨w, _⟩ <;> rcases ws' with _ | ⟨a, _⟩ <;> rfl
      · intro k ps code h y hy
        rcases altFor_B k ps code h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp at hy
      · intro k ps code h _
        rcases altFor_B k ps code h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
        · rw [codeF_eq]
          refine .let_ ?_ fun _ => .ret
          rw [fv_l5]; rcases ws with _ | ⟨w, _⟩ <;> rcases ws' with _ | ⟨a, _⟩ <;> rfl
        · rw [codeT_eq]
          refine .let_ ?_ fun _ => .ret
          rw [fv_l6]; rcases ws with _ | ⟨w, _⟩ <;> rcases ws' with _ | ⟨a, _⟩ <;> rfl

section
variable (C : Expr → Expr → Prop)

/-- The call of `evenB` on the literal `3` (rule `appRec`, the parameter a number). -/
theorem vCall : VConv σ5 C (prog5 C).progS [] RCtx.none
    (.const `Front.Lcnf.Ex5.evenB [.lit (.nat 3)])
    (mkAppN (.const `Front.Lcnf.Ex5.evenB []) [.lit (.natVal 3)].toArray) := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  refine VConv.appRec (Ng := [u 1]) (dg := dE) (body := bodyE) (ci := kE) (pre := preV)
    (p := u 1) (i := 0) ?_ rfl rfl findE hdef hcs hat preE rfl (by decide) (by rw [har]; rfl) ?_
    (by rw [params_E]; simp) (fun q => rfl) freshE ?_ (by rw [params_E]; rfl) ?_
    (.cons (.nat (.lit 3)) .nil)
  · show (progOfComps (findConst decls5) evenEx.lcnf_comps).withSucc.ctor? `Front.Lcnf.Ex5.evenB =
      none
    decide +kernel
  · show 1 ≤ lamArity (Pure.instLevels kE.levelParams [] preV)
    decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨0, .lit (.nat 3), by rw [params_E]; rfl, rfl, .inl (.lit 3)⟩
  · exact codeE C

/-- **The code of `evenEx` implements `evenB 3`.** -/
theorem codeX : VCode σ5 C (prog5 C).progS [] RCtx.none [] []
    (Pure.instLevels kX.levelParams [] vX) bodyX := by
  rw [vX_eq, bodyX_eq]
  refine VCode.let_ (e' := .lit (.natVal 3)) (fun _ _ h => by cases h) (.nat (.lit 3)) ?_ ?_
  · intro θ ρ _ _ _; exact ⟨_, .lit⟩
  rw [fv_x1]
  refine VCode.let_ (e' := .app (.const `Front.Lcnf.Ex5.evenB []) (.lit (.natVal 3)))
    (fun _ _ h => by cases h) ?_ (letPre_of_strict .refl) ?_
  · exact vCall C
  · refine VCode.ret ?_
    rw [fv_x2]
    exact vCall C

end

theorem freshX : LetFresh [] bodyX := by
  rw [bodyX_eq]
  refine .let_ rfl fun _ => .let_ ?_ fun _ => .ret
  rw [fv_x2, fv_x1]; rfl

theorem ctorsWF5 : ctorsWFB decls5 = true := by decide +kernel
theorem natZero5 : Ex.natCtorB decls5 `Nat.zero 0 0 0 = true := by decide +kernel
theorem natSucc5 : Ex.natCtorB decls5 `Nat.succ 0 1 1 = true := by decide +kernel

theorem natOK5 (C : Expr → Expr → Prop) : NatOK σ5 (prog5 C).progS where
  zero := (Ex.natCtorB_spec natZero5).1
  succ := (Ex.natCtorB_spec natSucc5).1
  zeroCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  succCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  pzero := by
    show (progOfComps (findConst decls5) evenEx.lcnf_comps).withSucc.ctor? `Nat.zero = some (0, 0)
    decide +kernel
  psucc := withSucc_psucc (P := progOfComps (findConst decls5) evenEx.lcnf_comps)
    (by simp [progOfComps]) (Option.isNone_iff_eq_none.mp (by decide +kernel))
  zeroIdx := (Ex.natCtorB_spec natZero5).2
  succIdx := (Ex.natCtorB_spec natSucc5).2

/-- **`LcnfHyp` of `evenEx`.** -/
theorem hyp5 (C : Expr → Expr → Prop) : LcnfHyp (prog5 C) where
  hdecls _ := rfl
  hwf := ctorsWF_of ctorsWF5
  hN := natOK5 C
  hcode := ⟨dX, bodyX, kX, vX, rfl, rfl, rfl, unfoldX, codeX C, freshX⟩

/-! ### The kernel evaluation of `evenEx` (for the trivial conversion) -/

theorem specialM : specialArity σ5 `Front.Lcnf.Ex5.evenB.match_1 = none := by decide +kernel

noncomputable def kU : ConstantInfo :=
  match findDecl decls5 `Unit.unit with | some ci => ci | none => default
noncomputable def vU : Expr := match kU with | .defnInfo v => v.value | _ => default
theorem unfoldU : σ5.unfold? `Unit.unit = some (kU, vU) := rfl
theorem vU_eq : Pure.instLevels kU.levelParams [] vU = .const `PUnit.unit [l1] := rfl

theorem evUnit : SrcEval σ5 Ex3.Ctriv (.const `Unit.unit []) (.const `PUnit.unit [l1]) := by
  refine .delta unfoldU ?_
  rw [vU_eq]
  have hc : findDecl σ5.decls `PUnit.unit = some (.ctorInfo (cvOf `PUnit.unit)) := rfl
  have h0 : (cvOf `PUnit.unit).numParams + (cvOf `PUnit.unit).numFields = 0 := by decide +kernel
  exact SrcEval.ctor (as := []) (vs := []) hc h0.symm rfl (by simp)

/-- The pieces at a literal `k`: the matcher's arguments and the `Nat.casesOn` spine. -/
noncomputable def mArgs (k : Nat) : List Expr :=
  match betaN preV [.lit (.natVal k)] with
  | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
noncomputable def nArgs (k : Nat) : List Expr :=
  match betaN (Pure.instLevels kM.levelParams [l1] vM) (mArgs k) with
  | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []

noncomputable def pP : Ex3.LamParts := Ex3.lamOf preV
theorem preV_lam : preV = pP.toExpr := rfl
theorem preV_ar : lamArity (Expr.lam pP.n pP.A pP.b pP.bi) = 1 := by decide +kernel

/-- `evenB k` evaluates as the `Nat.casesOn` of its matcher at `k`. -/
theorem evCall (k : Nat) {v : Expr}
    (h : SrcEval σ5 Ex3.Ctriv (mkAppN (.const `Nat.casesOn [l1]) (nArgs k).toArray) v) :
    SrcEval σ5 Ex3.Ctriv (.app (.const `Front.Lcnf.Ex5.evenB []) (.lit (.natVal k))) v := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  refine SrcEval.deltaRec (as := [.lit (.natVal k)]) (vs := [.lit (.natVal k)]) findE hdef hcs hat
    rfl preE (by rw [har]; decide) (by rw [har]; rfl) rfl (fun i a w ha hw => ?_) trivial ?_
  · match i, ha, hw with
    | 0, ha, hw => cases ha; cases hw; exact .lit
  · show SrcEval σ5 Ex3.Ctriv (mkAppN preV [.lit (.natVal k)].toArray) v
    rw [preV_lam]
    refine srcEval_mkAppN_lam (n := pP.n) (A := pP.A) (b := pP.b) (bi := pP.bi) _
      (by rw [preV_ar]; simp) (by simpa using SrcEval.lit) v ?_
    show SrcEval σ5 Ex3.Ctriv (betaN preV [.lit (.natVal k)]) v
    have hb : betaN preV [.lit (.natVal k)] =
        mkAppN (.const `Front.Lcnf.Ex5.evenB.match_1 [l1]) (mArgs k).toArray := rfl
    rw [hb]
    have hlm : (mArgs k).length ≤ lamArity (Pure.instLevels kM.levelParams [l1] vM) := by
      show [(Ex3.lamOf (mArgs k)[0]!).toExpr, Expr.lit (.natVal k),
        (Ex3.lamOf (mArgs k)[2]!).toExpr, (Ex3.lamOf (mArgs k)[3]!).toExpr].length ≤ _
      have : lamArity (Pure.instLevels kM.levelParams [l1] vM) = 4 := by decide +kernel
      rw [this]; simp
    refine srcEval_mkAppN_delta unfoldM specialM (mArgs k) hlm ?_ v ?_
    · intro f hf
      have hm : mArgs k = [(Ex3.lamOf (mArgs k)[0]!).toExpr, .lit (.natVal k),
          (Ex3.lamOf (mArgs k)[2]!).toExpr, (Ex3.lamOf (mArgs k)[3]!).toExpr] := rfl
      rw [hm] at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact .atom trivial
      · exact .lit
      · exact .atom trivial
      · exact .atom trivial
    · have hc : betaN (Pure.instLevels kM.levelParams [l1] vM) (mArgs k) =
          mkAppN (.const `Nat.casesOn [l1]) (nArgs k).toArray := rfl
      rw [hc]; exact h

theorem factsNk (k : Nat) : (nArgs k).length = casesArity ivN := by
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  rw [← hN.1.1.1]; rfl

/-- `evenB 0` evaluates to `true`. -/
theorem evZero : SrcEval σ5 Ex3.Ctriv (.app (.const `Front.Lcnf.Ex5.evenB []) (.lit (.natVal 0)))
    (.const `Bool.true []) := by
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  refine evCall 0 ?_
  refine SrcEval.casesLitZero (iv := ivN) (m := .lit (.natVal 0))
    (alt := .app (Ex3.lamOf ((nArgs 0)[2]!.appFn!)).toExpr (.const `Unit.unit []))
    casesN hN.1.1.2 (factsNk 0) (by rw [hN.2]; rfl) .lit (by rw [hN.2]; rfl) ?_
  refine SrcEval.beta (n := (Ex3.lamOf ((nArgs 0)[2]!.appFn!)).n)
    (A := (Ex3.lamOf ((nArgs 0)[2]!.appFn!)).A) (b := (Ex3.lamOf ((nArgs 0)[2]!.appFn!)).b)
    (bi := (Ex3.lamOf ((nArgs 0)[2]!.appFn!)).bi) ?_ (.atom trivial) evUnit ?_
  · rintro ⟨c, us, ar, hfn, -, -⟩; cases hfn
  · show SrcEval σ5 Ex3.Ctriv (.const `Bool.true []) (.const `Bool.true [])
    exact evC0 Ex3.Ctriv `Bool.true (by decide +kernel)

/-- The step: `evenB (k + 1)` evaluates as `Bool.casesOn (evenB k) true false`. -/
theorem evSucc (k : Nat) {b v : Expr} {i : Nat} {alt : Expr}
    (hk : SrcEval σ5 Ex3.Ctriv (.app (.const `Front.Lcnf.Ex5.evenB []) (.lit (.natVal k))) b)
    (hcv : CtorValue σ5 ivB.name b i [])
    (halt : [asB[0]!, .app (.const `Front.Lcnf.Ex5.evenB []) (.lit (.natVal k)),
      .const `Bool.true [], .const `Bool.false []][1 + 1 + i]? = some alt)
    (hv : SrcEval σ5 Ex3.Ctriv alt v) :
    SrcEval σ5 Ex3.Ctriv (.app (.const `Front.Lcnf.Ex5.evenB []) (.lit (.natVal (k + 1)))) v := by
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  obtain ⟨hlB, -, -, -, hmB, -⟩ := Ex3.casesFacts_spec factsB
  refine evCall (k + 1) ?_
  refine SrcEval.casesLitSucc (iv := ivN) (m := .lit (.natVal (k + 1))) (alt := (nArgs (k + 1))[3]!)
    casesN hN.1.1.2 (factsNk _) (by rw [hN.2]; rfl) .lit (by rw [hN.2]; rfl) ?_
  -- the second alternative of the matcher at the field `k`
  have hm1 : (nArgs (k + 1))[3]! = (Ex3.lamOf (nArgs (k + 1))[3]!).toExpr := rfl
  rw [hm1]
  refine SrcEval.beta (n := (Ex3.lamOf (nArgs (k + 1))[3]!).n) (A := (Ex3.lamOf (nArgs (k + 1))[3]!).A)
    (b := (Ex3.lamOf (nArgs (k + 1))[3]!).b) (bi := (Ex3.lamOf (nArgs (k + 1))[3]!).bi) ?_
    (.atom trivial) .lit ?_
  · rintro ⟨c, us, ar, hfn, -, -⟩; cases hfn
  have hh2 : (Ex3.lamOf (nArgs (k + 1))[3]!).b.instantiate1' (.lit (.natVal k)) =
      .app (Ex3.lamOf h2).toExpr (.lit (.natVal k)) := rfl
  rw [hh2]
  refine SrcEval.beta (n := (Ex3.lamOf h2).n) (A := (Ex3.lamOf h2).A) (b := (Ex3.lamOf h2).b)
    (bi := (Ex3.lamOf h2).bi) ?_ (.atom trivial) .lit ?_
  · rintro ⟨c, us, ar, hfn, -, -⟩; cases hfn
  have hB : (Ex3.lamOf h2).b.instantiate1' (.lit (.natVal k)) =
      mkAppN (.const `Bool.casesOn [l1]) #[asB[0]!,
        .app (.const `Front.Lcnf.Ex5.evenB []) (.lit (.natVal k)), .const `Bool.true [],
        .const `Bool.false []] := rfl
  rw [hB]
  exact SrcEval.casesIota (iv := ivB) (i := i) (fs := []) casesB (by rw [← hlB]; rfl)
    (by rw [hmB]; rfl) hk hcv (by rw [hmB]; exact halt) hv

theorem cvB_ind : (cvOf `Bool.false).induct = ivB.name ∧ (cvOf `Bool.true).induct = ivB.name := by
  obtain ⟨-, -, -, -, -, hiB⟩ := Ex3.casesFacts_spec factsB
  rw [hiB]
  have h : ((cvOf `Bool.false).induct == `Bool && (cvOf `Bool.true).induct == `Bool) = true := by
    decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem cvTrue : CtorValue σ5 ivB.name (.const `Bool.true []) 1 [] := by
  obtain ⟨hi0, hp0, hf0⟩ := Ex3.cvShape_spec shT
  exact ⟨`Bool.true, [], cvOf `Bool.true, [], findT, cvB_ind.2, hi0, by rw [hp0]; rfl,
    by rw [hf0]; rfl, rfl⟩

theorem cvFalse : CtorValue σ5 ivB.name (.const `Bool.false []) 0 [] := by
  obtain ⟨hi0, hp0, hf0⟩ := Ex3.cvShape_spec shF
  exact ⟨`Bool.false, [], cvOf `Bool.false, [], findF, cvB_ind.1, hi0, by rw [hp0]; rfl,
    by rw [hf0]; rfl, rfl⟩

theorem evT : SrcEval σ5 Ex3.Ctriv (.const `Bool.true []) (.const `Bool.true []) :=
  evC0 Ex3.Ctriv `Bool.true (by decide +kernel)
theorem evF : SrcEval σ5 Ex3.Ctriv (.const `Bool.false []) (.const `Bool.false []) :=
  evC0 Ex3.Ctriv `Bool.false (by decide +kernel)

theorem evOne : SrcEval σ5 Ex3.Ctriv (.app (.const `Front.Lcnf.Ex5.evenB []) (.lit (.natVal 1)))
    (.const `Bool.false []) := evSucc 0 evZero cvTrue rfl evF
theorem evTwo : SrcEval σ5 Ex3.Ctriv (.app (.const `Front.Lcnf.Ex5.evenB []) (.lit (.natVal 2)))
    (.const `Bool.true []) := evSucc 1 evOne cvFalse rfl evT
theorem evThree : SrcEval σ5 Ex3.Ctriv (.app (.const `Front.Lcnf.Ex5.evenB []) (.lit (.natVal 3)))
    (.const `Bool.false []) := evSucc 2 evTwo cvTrue rfl evF

/-- The kernel semantics evaluates `evenEx` to `false`. -/
theorem ev5 : SrcEval σ5 Ex3.Ctriv (.const `Front.Lcnf.Ex5.evenEx []) (.const `Bool.false []) :=
  .delta unfoldX (by rw [vX_eq]; exact evThree)

/-! ### The front -/

noncomputable def src5 (C : Expr → Expr → Prop) : LeanLcnf.Prog := ⟨prog5 C, hyp5 C⟩

theorem foFalse5 : Ex.foCtorB σ5 `Bool.false 0 0 = true := by decide +kernel

/-- **The LCNF front on `evenEx`** (trivial conversion): for every result of the translation, the
λ□ program evaluates, with the builtins `Nat.beq`, `Nat.sub` realized (`natRealizer`), to the
reading of the kernel value `false`. The λ□ environment declares these builtins as axioms, so the
composite to λpure goes through pass B with `Nat` primitives, whose theorem is
stated for `LBEvalS RNatS`; that bridge is not proved here. -/
theorem front5_run {q : LBoxPT.Prog} (hq : lcnfFront.compile (src5 Ex3.Ctriv) = .ok q) :
    ∃ w, LBoxPT.Eval q w ∧ w = srcErase σ5 (.const `Bool.false []) [] :=
  lcnfFront.correct (p := src5 Ex3.Ctriv) (check5 Ex3.Ctriv) hq
    ⟨ev5, Ex.firstOrder_ctor (us := []) (as := []) foFalse5 rfl (by simp)⟩

-- The translation of `pc5` returns `lenv0` and `main0` (an execution), with two axioms.
run_meta do
  let f := `Front.Lcnf.Ex5.evenEx
  let env ← getEnv
  let comps ← componentsOf .base {} f
  let decls := declsOf env comps
  let externs := externsOf env comps decls
  let decls1 := decls ++ kdecls
  let pc : PureCtx := ⟨decls1, viewOf decls1 externs⟩
  match eraseLcnfPure pc {} .base comps f with
  | .ok (.untyped lenv (some main), _) =>
    unless toString (repr lenv) == toString (repr lenv0) &&
        toString (repr main) == toString (repr main0) do
      throwError "the translation differs from lenv0, main0"
  | _ => throwError "the translation fails"

theorem hasAxioms0 : noAxioms lenv0 = false := by decide +kernel

end Front.Lcnf.Ex5
