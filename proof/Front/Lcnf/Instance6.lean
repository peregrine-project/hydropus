import Front.Lcnf.Instance5
import LcnfProof.Keq.Numeral

/-!
# The LCNF front on addition by structural recursion

`addEx := add 2 Nat.zero`, with `add` the addition of `LcnfProof/Keq/Perf/Prelude.lean`,
restated here. The code of `add` is a `cases` on its first parameter (rule `natCases`);
in the `succ` alternative it binds the recursive call (`recCall`) and returns `Nat.succ` of it
(`VConv.succV`). The premise of `succV`, that the kernel value of the recursive call is a numeral,
is `add_numeral`: `add` applied to numerals evaluates only to numerals.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline

namespace Front.Lcnf.Ex6

/-- Addition by structural recursion on the first argument. -/
def add : Nat → Nat → Nat
  | .zero,   m => m
  | .succ n, m => .succ (add n m)

/-- The program. -/
def addEx : Nat := add (nat_lit 2) .zero

end Front.Lcnf.Ex6

#erase_lcnf_certify Front.Lcnf.Ex6.addEx

namespace Front.Lcnf.Ex6

/-- The kernel declarations of `add`, `addEx`, `add.match_1`, `add._unsafe_rec`, `Nat.casesOn`,
`Nat.rec`. -/
def kdecls : List ConstantInfo := [
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex6.add,
                       levelParams := [],
                       type := Lean.Expr.forallE
                                 (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                 (Lean.Expr.const `Nat [])
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                   (Lean.Expr.const `Nat [])
                                   (Lean.Expr.const `Nat [])
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2314059840) "_hygCtx") "_hyg") 7)
               (Lean.Expr.const `Nat [])
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2314059840) "_hygCtx") "_hyg") 8)
                 (Lean.Expr.const `Nat [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.const `Nat.brecOn [Lean.Level.succ (Lean.Level.zero)])
                         (Lean.Expr.lam
                           (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2314059840) "_hygCtx") "_hyg") 7)
                           (Lean.Expr.const `Nat [])
                           (Lean.Expr.forallE
                             (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2314059840) "_hygCtx") "_hyg") 8)
                             (Lean.Expr.const `Nat [])
                             (Lean.Expr.const `Nat [])
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default)))
                       (Lean.Expr.bvar 1))
                     (Lean.Expr.const `Front.Lcnf.Ex6.add._f []))
                   (Lean.Expr.bvar 0))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.regular 1,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex6.add] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex6.addEx, levelParams := [], type := Lean.Expr.const `Nat [] },
    value := Lean.Expr.app
               (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex6.add []) (Lean.Expr.lit (Lean.Literal.natVal 2)))
               (Lean.Expr.const `Nat.zero []),
    hints := Lean.ReducibilityHints.regular 2,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex6.addEx] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex6.add.match_1,
                       levelParams := [`u_1],
                       type := Lean.Expr.forallE
                                 `motive
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2314059840) "_hygCtx") 7) "_stdin") 2314059840) "_hygCtx") "_hyg") 26)
                                   (Lean.Expr.const `Nat [])
                                   (Lean.Expr.forallE
                                     (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2314059840) "_hygCtx") 8) "_stdin") 2314059840) "_hygCtx") "_hyg") 29)
                                     (Lean.Expr.const `Nat [])
                                     (Lean.Expr.sort (Lean.Level.param `u_1))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default))
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2314059840) "_hygCtx") 7) "_stdin") 2314059840) "_hygCtx") "_hyg") 26)
                                   (Lean.Expr.const `Nat [])
                                   (Lean.Expr.forallE
                                     (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2314059840) "_hygCtx") 8) "_stdin") 2314059840) "_hygCtx") "_hyg") 29)
                                     (Lean.Expr.const `Nat [])
                                     (Lean.Expr.forallE
                                       `h_1
                                       (Lean.Expr.forallE
                                         `m
                                         (Lean.Expr.const `Nat [])
                                         (Lean.Expr.app
                                           (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.const `Nat.zero []))
                                           (Lean.Expr.bvar 0))
                                         (Lean.BinderInfo.default))
                                       (Lean.Expr.forallE
                                         `h_2
                                         (Lean.Expr.forallE
                                           `n
                                           (Lean.Expr.const `Nat [])
                                           (Lean.Expr.forallE
                                             `m
                                             (Lean.Expr.const `Nat [])
                                             (Lean.Expr.app
                                               (Lean.Expr.app
                                                 (Lean.Expr.bvar 5)
                                                 (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 1)))
                                               (Lean.Expr.bvar 0))
                                             (Lean.BinderInfo.default))
                                           (Lean.BinderInfo.default))
                                         (Lean.Expr.app
                                           (Lean.Expr.app (Lean.Expr.bvar 4) (Lean.Expr.bvar 3))
                                           (Lean.Expr.bvar 2))
                                         (Lean.BinderInfo.default))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               `motive
               (Lean.Expr.forallE
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2314059840) "_hygCtx") 7) "_stdin") 2314059840) "_hygCtx") "_hyg") 26)
                 (Lean.Expr.const `Nat [])
                 (Lean.Expr.forallE
                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2314059840) "_hygCtx") 8) "_stdin") 2314059840) "_hygCtx") "_hyg") 29)
                   (Lean.Expr.const `Nat [])
                   (Lean.Expr.sort (Lean.Level.param `u_1))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.default))
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2314059840) "_hygCtx") 7) "_stdin") 2314059840) "_hygCtx") "_hyg") 26)
                 (Lean.Expr.const `Nat [])
                 (Lean.Expr.lam
                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2314059840) "_hygCtx") 8) "_stdin") 2314059840) "_hygCtx") "_hyg") 29)
                   (Lean.Expr.const `Nat [])
                   (Lean.Expr.lam
                     `h_1
                     (Lean.Expr.forallE
                       `m
                       (Lean.Expr.const `Nat [])
                       (Lean.Expr.app
                         (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.const `Nat.zero []))
                         (Lean.Expr.bvar 0))
                       (Lean.BinderInfo.default))
                     (Lean.Expr.lam
                       `h_2
                       (Lean.Expr.forallE
                         `n
                         (Lean.Expr.const `Nat [])
                         (Lean.Expr.forallE
                           `m
                           (Lean.Expr.const `Nat [])
                           (Lean.Expr.app
                             (Lean.Expr.app
                               (Lean.Expr.bvar 5)
                               (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 1)))
                             (Lean.Expr.bvar 0))
                           (Lean.BinderInfo.default))
                         (Lean.BinderInfo.default))
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.app
                               (Lean.Expr.const `Nat.casesOn [Lean.Level.param `u_1])
                               (Lean.Expr.lam
                                 `x
                                 (Lean.Expr.const `Nat [])
                                 (Lean.Expr.app
                                   (Lean.Expr.app (Lean.Expr.bvar 5) (Lean.Expr.bvar 0))
                                   (Lean.Expr.bvar 3))
                                 (Lean.BinderInfo.default)))
                             (Lean.Expr.bvar 3))
                           (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.bvar 2)))
                         (Lean.Expr.lam
                           (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `n.«_@»._stdin 2314059840) "_hygCtx") "_hyg") 51)
                           (Lean.Expr.const `Nat [])
                           (Lean.Expr.app (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.bvar 0)) (Lean.Expr.bvar 3))
                           (Lean.BinderInfo.default)))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.abbrev,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex6.add.match_1] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex6.add._unsafe_rec,
                       levelParams := [],
                       type := Lean.Expr.forallE
                                 (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                 (Lean.Expr.const `Nat [])
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                   (Lean.Expr.const `Nat [])
                                   (Lean.Expr.const `Nat [])
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2314059840) "_hygCtx") "_hyg") 7)
               (Lean.Expr.const `Nat [])
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2314059840) "_hygCtx") "_hyg") 8)
                 (Lean.Expr.const `Nat [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.const `Front.Lcnf.Ex6.add.match_1 [Lean.Level.succ (Lean.Level.zero)])
                           (Lean.Expr.lam
                             (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2314059840) "_hygCtx") 7) "_stdin") 2314059840) "_hygCtx") "_hyg") 26)
                             (Lean.Expr.const `Nat [])
                             (Lean.Expr.lam
                               (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2314059840) "_hygCtx") 8) "_stdin") 2314059840) "_hygCtx") "_hyg") 29)
                               (Lean.Expr.const `Nat [])
                               (Lean.Expr.const `Nat [])
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default)))
                         (Lean.Expr.bvar 1))
                       (Lean.Expr.bvar 0))
                     (Lean.Expr.lam `m (Lean.Expr.const `Nat []) (Lean.Expr.bvar 0) (Lean.BinderInfo.default)))
                   (Lean.Expr.lam
                     `n
                     (Lean.Expr.const `Nat [])
                     (Lean.Expr.lam
                       `m
                       (Lean.Expr.const `Nat [])
                       (Lean.Expr.app
                         (Lean.Expr.const `Nat.succ [])
                         (Lean.Expr.app
                           (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex6.add._unsafe_rec []) (Lean.Expr.bvar 1))
                           (Lean.Expr.bvar 0)))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default)))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.opaque,
    safety := Lean.DefinitionSafety.partial,
    all := [`Front.Lcnf.Ex6.add._unsafe_rec] },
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
    isUnsafe := false }]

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


noncomputable def decls6 : List ConstantInfo := addEx.lcnf_decls ++ kdecls

/-- The compiled pre-definition of `add`. -/
noncomputable def preV : Expr :=
  match findDecl decls6 `Front.Lcnf.Ex6.add._unsafe_rec with
  | some (.defnInfo d) => renameUnsafeRec d.value
  | _ => default

noncomputable def recPre6 (ci : ConstantInfo) : Option Expr :=
  if ci.name == `Front.Lcnf.Ex6.add then some preV else none

noncomputable def pc6 : PureCtx := { decls := decls6, view := viewOf decls6 addEx.lcnf_externs }

noncomputable def σ6 : EvalEnv := ⟨decls6, fun _ => false, recPre6⟩

noncomputable def prog6 (C : Expr → Expr → Prop) : LcnfProg :=
  ⟨σ6, C, pc6, addEx.lcnf_comps, `Front.Lcnf.Ex6.addEx, 100⟩

theorem check0 : lcnfCheckD pc6 addEx.lcnf_comps `Front.Lcnf.Ex6.addEx 100 = true := by
  decide +kernel

theorem check6 (C : Expr → Expr → Prop) : lcnfCheck (prog6 C) = true := check0

/-- The λ□ program of `addEx`. -/
def lenv0 : GlobalDeclarations :=
  [({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex6", id := "addEx" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.letIn
                      (BinderName.named "_x.1")
                      (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000002#63⟩)
                      (LBTerm.letIn
                        (BinderName.named "_x.2")
                        (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000000#63⟩)
                        (LBTerm.letIn
                          (BinderName.named "_x.3")
                          (LBTerm.app
                            (LBTerm.app
                              (LBTerm.const
                                { mp := ModPath.MPdot
                                          (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf")
                                          "Ex6",
                                  id := "add" })
                              (LBTerm.bvar 1))
                            (LBTerm.bvar 0))
                          (LBTerm.bvar 0)))) }),
   ({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex6", id := "add" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.fix
                      [{ name := BinderName.named "Front.Lcnf.Ex6.add",
                         body := LBTerm.lambda
                                   (BinderName.named "x.1")
                                   (LBTerm.lambda
                                     (BinderName.named "x.2")
                                     (LBTerm.case
                                       ({ mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 }, 0)
                                       (LBTerm.app
                                         (LBTerm.app
                                           (LBTerm.const { mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "beq" })
                                           (LBTerm.bvar 1))
                                         (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000000#63⟩))
                                       [([],
                                         LBTerm.letIn
                                           (BinderName.named "n.3")
                                           (LBTerm.app
                                             (LBTerm.app
                                               (LBTerm.const
                                                 { mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "sub" })
                                               (LBTerm.bvar 1))
                                             (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000001#63⟩))
                                           (LBTerm.letIn
                                             (BinderName.named "_x.4")
                                             (LBTerm.app (LBTerm.app (LBTerm.bvar 3) (LBTerm.bvar 0)) (LBTerm.bvar 1))
                                             (LBTerm.letIn
                                               (BinderName.named "_x.5")
                                               (LBTerm.app
                                                 (LBTerm.app
                                                   (LBTerm.const
                                                     { mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "add" })
                                                   (LBTerm.bvar 0))
                                                 (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000001#63⟩))
                                               (LBTerm.bvar 0)))),
                                        ([], LBTerm.bvar 0)])),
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
   ({ mp := ModPath.MPfile [], id := "Nat" },
    GlobalDecl.inductiveDecl
      { finite := RecursivityKind.finite,
        npars := 0,
        bodies := [{ name := "Nat",
                     propositional := false,
                     kelim := AllowedEliminations.IntoAny,
                     ctors := [{ name := "Nat.zero", nargs := 0 }, { name := "Nat.succ", nargs := 1 }],
                     projs := [] }] }),
   ({ mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "add" }, GlobalDecl.constantDecl { cst_body := none }),
   ({ mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "sub" }, GlobalDecl.constantDecl { cst_body := none }),
   ({ mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "beq" }, GlobalDecl.constantDecl { cst_body := none })]

def main0 : LBTerm :=
  LBTerm.const
    { mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex6", id := "addEx" }

/-! ### The code -/

noncomputable def dA : Decl .pure :=
  match addEx.lcnf_comps with | [_, _, _, [(_, some d)], _] => d | _ => default
noncomputable def dX : Decl .pure :=
  match addEx.lcnf_comps with | [_, _, _, _, [(_, some d)]] => d | _ => default
noncomputable def bodyA : Code .pure := match dA.value with | .code b => b | _ => .return default
noncomputable def bodyX : Code .pure := match dX.value with | .code b => b | _ => .return default
noncomputable def csN : Cases .pure := match bodyA with | .cases c => c | _ => default
noncomputable def codeZ : Code .pure :=
  match csN.alts.toList with | [.alt _ _ c _, _] => c | _ => .return default
noncomputable def codeS : Code .pure :=
  match csN.alts.toList with | [_, .alt _ _ c _] => c | _ => .return default
noncomputable def l4 : LetDecl .pure := match codeS with | .let d _ => d | _ => default
noncomputable def l5 : LetDecl .pure := match codeS with | .let _ (.let d _) => d | _ => default
noncomputable def x1 : LetDecl .pure := match bodyX with | .let d _ => d | _ => default
noncomputable def x2 : LetDecl .pure := match bodyX with | .let _ (.let d _) => d | _ => default
noncomputable def x3 : LetDecl .pure :=
  match bodyX with | .let _ (.let _ (.let d _)) => d | _ => default

def u (i : Nat) : FVarId := ⟨.num `_uniq i⟩

theorem bodyA_eq : bodyA = .cases csN := rfl
theorem codeZ_eq : codeZ = .return (u 2) := rfl
theorem codeS_eq : codeS = .let l4 (.let l5 (.return (u 5))) := rfl
theorem bodyX_eq : bodyX = .let x1 (.let x2 (.let x3 (.return (u 3)))) := rfl
theorem csN_discr : csN.discr = u 1 := rfl
theorem params_A : declParams dA = [u 1, u 2] := rfl
theorem fv_l4 : l4.fvarId = u 4 := rfl
theorem fv_l5 : l5.fvarId = u 5 := rfl
theorem fv_x1 : x1.fvarId = u 1 := rfl
theorem fv_x2 : x2.fvarId = u 2 := rfl
theorem fv_x3 : x3.fvarId = u 3 := rfl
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

noncomputable def kA : ConstantInfo :=
  match findDecl decls6 `Front.Lcnf.Ex6.add with | some ci => ci | none => default
noncomputable def kX : ConstantInfo :=
  match findDecl decls6 `Front.Lcnf.Ex6.addEx with | some ci => ci | none => default
noncomputable def kM : ConstantInfo :=
  match findDecl decls6 `Front.Lcnf.Ex6.add.match_1 with | some ci => ci | none => default
noncomputable def vX : Expr := match kX with | .defnInfo v => v.value | _ => default
noncomputable def vM : Expr := match kM with | .defnInfo v => v.value | _ => default

def l1 : Level := .succ .zero

noncomputable def E0 : Expr :=
  betaN (Pure.instLevels kA.levelParams [] preV) [.fvar (u 1), .fvar (u 2)]
noncomputable def argsM : List Expr :=
  match E0 with | .app (.app (.app (.app (.app _ a) b) c) d) e => [a, b, c, d, e] | _ => []
theorem E0_eq : E0 = mkAppN (.const `Front.Lcnf.Ex6.add.match_1 [l1]) argsM.toArray := rfl

noncomputable def E1 : Expr := betaN (Pure.instLevels kM.levelParams [l1] vM) argsM
noncomputable def asN : List Expr :=
  match E1 with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem E1_eq : E1 = mkAppN (.const `Nat.casesOn [l1]) asN.toArray := rfl

noncomputable def h1 : Expr := match argsM with | [_, _, _, h, _] => h | _ => default
noncomputable def h2 : Expr := match argsM with | [_, _, _, _, h] => h | _ => default
noncomputable def minor0 : Expr := .app h1 (.fvar (u 2))
noncomputable def minor1 : Expr := match asN with | [_, _, _, m] => m | _ => default
theorem asN_major : asN[0 + 1 + 0]? = some (.fvar (u 1)) := rfl
theorem asN_zero : asN[0 + 1 + 0 + 1]? = some minor0 := rfl
theorem asN_succ : asN[0 + 1 + 0 + 2]? = some minor1 := rfl
theorem minor0_beta : betaN h1 [.fvar (u 2)] = .fvar (u 2) := rfl
theorem minor1_beta : betaN minor1 [.fvar (u 3)] = mkAppN h2 [.fvar (u 3), .fvar (u 2)].toArray :=
  rfl

/-- The recursive call on the field. -/
noncomputable def callR : Expr :=
  mkAppN (.const `Front.Lcnf.Ex6.add []) [.fvar (u 3), .fvar (u 2)].toArray
theorem E2_eq : betaN h2 [.fvar (u 3), .fvar (u 2)] = .app (.const `Nat.succ []) callR := rfl

theorem vX_eq : Pure.instLevels kX.levelParams [] vX =
    mkAppN (.const `Front.Lcnf.Ex6.add []) [.lit (.natVal 2), .const `Nat.zero []].toArray := rfl

/-! ### The environment, by kernel evaluation -/

theorem findA : findDecl σ6.decls `Front.Lcnf.Ex6.add = some kA := rfl
theorem preA : σ6.recPre? kA = some preV := rfl
theorem unfoldM : σ6.unfold? `Front.Lcnf.Ex6.add.match_1 = some (kM, vM) := rfl
theorem unfoldX : σ6.unfold? `Front.Lcnf.Ex6.addEx = some (kX, vX) := rfl

theorem env_facts : (kA.isDefinition && (σ6.casesOn? `Front.Lcnf.Ex6.add).isNone &&
    !σ6.isAtom `Front.Lcnf.Ex6.add && lamArity preV == 2 && kA.levelParams.isEmpty &&
    argsM.length == 5 && asN.length == 4 && lamArity minor1 == 1 && lamArity h1 == 1 &&
    lamArity h2 == 2) = true := by
  decide +kernel

theorem argsM_fixed : argsM.all Ex3.fixedShape = true := by decide +kernel

theorem findCasesN : findDecl σ6.decls `Nat.casesOn =
    some (.defnInfo (match findDecl decls6 `Nat.casesOn with
      | some (.defnInfo d) => d | _ => default)) := rfl
theorem someN : (σ6.casesOn? `Nat.casesOn).isSome = true := by decide +kernel
noncomputable def ivN : InductiveVal := (σ6.casesOn? `Nat.casesOn).get someN
theorem casesN : σ6.casesOn? `Nat.casesOn = some ivN := (Option.some_get someN).symm

/-- The facts of the `cases` on `Nat`. -/
theorem factsN : (asN.length == casesArity ivN && ivN.name == `Nat &&
    (casesSortLevel ivN [l1]).all (fun l => !EvidentZero l) && casesMajor ivN == 1) = true := by
  decide +kernel

noncomputable def cvOf (c : Name) : ConstructorVal :=
  match findDecl decls6 c with | some (.ctorInfo cv) => cv | _ => default
theorem ctorsWF6 : ctorsWFB decls6 = true := by decide +kernel
theorem natZero6 : Ex.natCtorB decls6 `Nat.zero 0 0 0 = true := by decide +kernel
theorem natSucc6 : Ex.natCtorB decls6 `Nat.succ 0 1 1 = true := by decide +kernel

theorem findSucc : findDecl σ6.decls `Nat.succ = some (.ctorInfo (cvOf `Nat.succ)) := rfl
theorem succFacts : ((σ6.casesOn? `Nat.succ).isNone && (cvOf `Nat.succ).numParams == 0 &&
    (cvOf `Nat.succ).numFields == 1) = true := by decide +kernel

/-! ### The code of `add` -/

noncomputable def sA : RSelf :=
  ⟨`Front.Lcnf.Ex6.add, [], Pure.instLevels kA.levelParams [] preV, declParams dA, [u 1, u 2], 0, [], []⟩
noncomputable def R0 : RCtx := ⟨some sA, [u 1], [], [], []⟩
noncomputable def R1 : RCtx := ⟨some sA, [u 1], [u 3], [], []⟩

section
variable (C : Expr → Expr → Prop)

theorem succOK6 : SuccOK (prog6 C).progS :=
  withSucc_succOK (P := progOfComps (findConst decls6) addEx.lcnf_comps)
    (by simp [progOfComps]) (Option.isNone_iff_eq_none.mp (by decide +kernel))

/-- The recursive call on the field of `succ` (rule `recCall`). -/
theorem vRec : VConv σ6 C (prog6 C).progS [u 3, u 1, u 2] R1
    (.const `Front.Lcnf.Ex6.add [.var (u 3), .var (u 2)]) callR := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  refine VConv.recCall (s := sA) (ci := kA) (pre := preV) (y := u 3) rfl rfl rfl (by simp [R1])
    ?_ findA hdef hcs hat preA rfl (by rw [har]; rfl) (.cons .var (.cons .var .nil))
  intro q hq
  simp only [sA, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨0, .var (u 3), rfl, rfl, .inl (.var (by simp))⟩
  · exact ⟨1, .var (u 2), rfl, rfl, .inl (.var (by simp))⟩

theorem natOK6 : NatOK σ6 (prog6 C).progS where
  zero := (Ex.natCtorB_spec natZero6).1
  succ := (Ex.natCtorB_spec natSucc6).1
  zeroCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  succCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  pzero := by
    show (progOfComps (findConst decls6) addEx.lcnf_comps).withSucc.ctor? `Nat.zero = some (0, 0)
    decide +kernel
  psucc := withSucc_psucc (P := progOfComps (findConst decls6) addEx.lcnf_comps)
    (by simp [progOfComps]) (Option.isNone_iff_eq_none.mp (by decide +kernel))
  zeroIdx := (Ex.natCtorB_spec natZero6).2
  succIdx := (Ex.natCtorB_spec natSucc6).2

/-! ### `add` on numerals evaluates only to numerals -/

/-- The numerals `x`, `a`, `b` for the field and the two parameters. -/
def θ3 (x a b : Expr) : List (FVarId × Expr) := [(u 3, x), (u 1, a), (u 2, b)]

theorem res3 {x a b : Expr} (hx : NatShape x) (ha : NatShape a) (hb : NatShape b) :
    ResSubst σ6 C (θ3 x a b) := by
  intro p e h
  obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hpr
  simp only [θ3, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact numeral_res (natOK6 C) hx
  · exact numeral_res (natOK6 C) ha
  · exact numeral_res (natOK6 C) hb

theorem subst3_3 (x a b : Expr) : substF (θ3 x a b) 0 (.fvar (u 3)) = x := substF_fvar_some rfl
theorem subst3_1 (x a b : Expr) : substF (θ3 x a b) 0 (.fvar (u 1)) = a := substF_fvar_some rfl
theorem subst3_2 (x a b : Expr) : substF (θ3 x a b) 0 (.fvar (u 2)) = b := substF_fvar_some rfl

theorem fixed3 {x a b : Expr} (hx : NatShape x) (ha : NatShape a) (hb : NatShape b) :
    ∀ e ∈ argsM, SimIota.Fixed σ6 C (substF (θ3 x a b) 0 e) :=
  fun e he => Ex3.fixedArg_of_shape (List.all_eq_true.mp argsM_fixed e he) _ (res3 C hx ha hb)

theorem minor1_ext (x y a b : Expr) :
    substF (θ3 y a b) 0 minor1 = substF (θ3 x a b) 0 minor1 := by
  refine substF_ext _ 0 fun q hq => ?_
  have h3 : q ≠ u 3 := by
    rintro rfl
    exact absurd hq (by decide +kernel)
  have : (u 3 == q) = false := by simpa using Ne.symm h3
  simp [θ3, sfind, List.find?, this]

theorem arity_facts : (lamArity (Pure.instLevels kA.levelParams [] preV) == 2 &&
    lamArity (Pure.instLevels kM.levelParams [l1] vM) == 5) = true := by decide +kernel

/-- `add a b` evaluates as the `Nat.casesOn` of its matcher at `a`, `b`. -/
theorem add_unfold {a b v : Expr} (ha : NatShape a) (hb : NatShape b)
    (h : SrcEval σ6 C (mkAppN (.const `Front.Lcnf.Ex6.add []) [a, b].toArray) v) :
    SrcEval σ6 C (mkAppN (.const `Nat.casesOn [l1]) (asN.map (substF (θ3 a a b) 0)).toArray) v := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, hlM⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have ha2 := arity_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at ha2
  obtain ⟨hA2, hM5⟩ := ha2
  obtain ⟨vs, hl, hargs, hv⟩ := srcEval_app_deltaRec_inv findA hdef hcs hat preA
    (by rw [har]; rfl) h
  have hvs : vs = [a, b] := eq_of_fixed (fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact numeral_fixed (natOK6 C) ha
    · exact numeral_fixed (natOK6 C) hb) hl hargs
  subst hvs
  have h1 := srcEval_betaN (M := Pure.instLevels kA.levelParams [] preV) [a, b]
    (by rw [hA2]; simp) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact numeral_fixed (natOK6 C) ha
      · exact numeral_fixed (natOK6 C) hb) v hv
  have hab : [a, b] = [Expr.fvar (u 1), .fvar (u 2)].map (substF (θ3 a a b) 0) := by
    simp [subst3_1, subst3_2]
  rw [hab, ← substF_closed (M := Pure.instLevels kA.levelParams [] preV) (fun q => rfl)
    (θ3 a a b) 0, ← substF_betaN_gen _ _ _ (by rw [hA2]; decide)] at h1
  change SrcEval σ6 C (substF (θ3 a a b) 0 E0) v at h1
  rw [E0_eq, substF_mkAppN, substF_const] at h1
  obtain ⟨vs', hl', hargs', hv'⟩ := srcEval_app_delta unfoldM _ (by rw [hM5]; simp [hlM]) v h1
  have hvs' : vs' = argsM.map (substF (θ3 a a b) 0) := eq_of_fixed (fun e he => by
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact fixed3 C ha ha hb e0 he0) hl' hargs'
  subst hvs'
  rw [← substF_closed (M := Pure.instLevels kM.levelParams [l1] vM) (fun q => rfl) (θ3 a a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hM5, hlM])] at hv'
  change SrcEval σ6 C (substF (θ3 a a b) 0 E1) v at hv'
  rw [E1_eq, substF_mkAppN, substF_const] at hv'
  exact hv'

/-- The `succ` alternative at a numeral field `x`: `Nat.succ` of `add x b`. -/
theorem add_step {x y a b v : Expr} (hx : NatShape x) (hb : NatShape b)
    (h : SrcEval σ6 C (.app (substF (θ3 y a b) 0 minor1) x) v) :
    ∃ v', v = .app (.const `Nat.succ []) v' ∧
      SrcEval σ6 C (mkAppN (.const `Front.Lcnf.Ex6.add []) [x, b].toArray) v' := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hl1⟩, -⟩, hlh2⟩ := hf
  have hS := succFacts
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hS
  obtain ⟨⟨hcsS, hpS⟩, hfS⟩ := hS
  rw [minor1_ext x y a b] at h
  have h' : SrcEval σ6 C (mkAppN (substF (θ3 x a b) 0 minor1) [x].toArray) v := h
  have h1 := srcEval_betaN (M := substF (θ3 x a b) 0 minor1) [x]
    (le_trans (by rw [hl1]; simp) (lamArity_substF _ minor1 0)) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; exact numeral_fixed (natOK6 C) hx) v h'
  have hx1 : [x] = [Expr.fvar (u 3)].map (substF (θ3 x a b) 0) := by simp [subst3_3]
  rw [hx1, ← substF_betaN_gen _ _ _ (by rw [hl1]; decide), minor1_beta, substF_mkAppN,
    substF_closed (M := h2) (fun q => rfl)] at h1
  simp only [List.map_cons, List.map_nil, subst3_3, subst3_2] at h1
  have h2' := srcEval_betaN (M := h2) [x, b] (by rw [hlh2]; simp) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact numeral_fixed (natOK6 C) hx
      · exact numeral_fixed (natOK6 C) hb) v h1
  have hxb : [x, b] = [Expr.fvar (u 3), .fvar (u 2)].map (substF (θ3 x a b) 0) := by
    simp [subst3_3, subst3_2]
  rw [hxb, ← substF_closed (M := h2) (fun q => rfl) (θ3 x a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hlh2]; decide), E2_eq] at h2'
  change SrcEval σ6 C (.app (.const `Nat.succ []) (substF (θ3 x a b) 0 callR)) v at h2'
  simp only [callR, substF_mkAppN, substF_const, List.map_cons, List.map_nil, subst3_3,
    subst3_2] at h2'
  have h3 : SrcEval σ6 C (mkAppN (.const `Nat.succ []) [mkAppN (.const `Front.Lcnf.Ex6.add [])
      [x, b].toArray].toArray) v := h2'
  obtain ⟨vs, hl, hargs, rfl⟩ := srcEval_ctor_inv findSucc hcsS (by rw [hpS, hfS]; rfl) h3
  match vs, hl with
  | [v'], _ => exact ⟨v', rfl, hargs 0 _ _ rfl rfl⟩

theorem findZero : findDecl σ6.decls `Nat.zero = some (.ctorInfo (cvOf `Nat.zero)) := rfl
theorem cvFacts : ((cvOf `Nat.zero).cidx == 0 && (cvOf `Nat.succ).cidx == 1 &&
    (cvOf `Nat.zero).numParams == 0 && (cvOf `Nat.zero).numFields == 0) = true := by
  decide +kernel

theorem evZ : SrcEval σ6 C (.const `Nat.zero []) (.const `Nat.zero []) := by
  have hcf := cvFacts
  simp only [Bool.and_eq_true, beq_iff_eq] at hcf
  obtain ⟨⟨⟨-, -⟩, hzp⟩, hzf⟩ := hcf
  exact SrcEval.ctor (as := []) (vs := []) findZero (by rw [hzp, hzf]; rfl) rfl (by simp)

theorem minor0_subst (x a b : Expr) : substF (θ3 x a b) 0 minor0 = .app h1 b := by
  show Expr.app (substF (θ3 x a b) 0 h1) (substF (θ3 x a b) 0 (.fvar (u 2))) = _
  rw [subst3_2, substF_closed (M := h1) (fun q => rfl)]

/-- **`add` on numerals evaluates only to numerals.** -/
theorem add_numeral : ∀ (n : Nat) (a b : Expr), numVal a = n → NatShape a → NatShape b →
    ∀ v, SrcEval σ6 C (mkAppN (.const `Front.Lcnf.Ex6.add []) [a, b].toArray) v → NatShape v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn ha hb v h
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hlh1⟩, -⟩ := hf
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  obtain ⟨⟨⟨hlN, hnN⟩, hsN⟩, hmN⟩ := hN
  have hv := add_unfold C ha hb h
  obtain ⟨m, mv, hm, hmv, hcase⟩ := srcEval_natCases_inv findCasesN casesN
    (by rw [List.length_map, hlN]) hnN (fun l hl => by rw [hl] at hsN; simpa using hsN) hv
  rw [hmN, List.getElem?_map, show asN[1]? = some (.fvar (u 1)) from asN_major] at hm
  cases hm
  rw [subst3_1] at hmv
  have hma := numeral_fixed (natOK6 C) ha _ hmv
  subst hma
  -- the `zero` alternative: `b`
  have hzero : ∀ alt, (asN.map (substF (θ3 mv mv b) 0))[1 + 1]? = some alt →
      SrcEval σ6 C alt v → NatShape v := by
    intro alt halt hev
    rw [List.getElem?_map, show asN[1 + 1]? = some minor0 from asN_zero] at halt
    cases halt
    rw [minor0_subst] at hev
    have hev' : SrcEval σ6 C (mkAppN h1 [b].toArray) v := hev
    have hb1 := srcEval_betaN (M := h1) [b] (by rw [hlh1]; simp)
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; exact numeral_fixed (natOK6 C) hb) v hev'
    have hb' : [b] = [Expr.fvar (u 2)].map (substF (θ3 mv mv b) 0) := by simp [subst3_2]
    rw [hb', ← substF_closed (M := h1) (fun q => rfl) (θ3 mv mv b) 0,
      ← substF_betaN_gen _ _ _ (by rw [hlh1]; decide), minor0_beta, subst3_2] at hb1
    rw [numeral_fixed (natOK6 C) hb _ hb1]
    exact hb
  -- the `succ` alternative at the field `x`
  have hsucc : ∀ x alt, NatShape x → numVal x < n →
      (asN.map (substF (θ3 mv mv b) 0))[1 + 2]? = some alt →
      SrcEval σ6 C (.app alt x) v → NatShape v := by
    intro x alt hx hlt halt hev
    rw [List.getElem?_map, show asN[1 + 2]? = some minor1 from asN_succ] at halt
    cases halt
    obtain ⟨v', rfl, hv'⟩ := add_step C hx hb hev
    exact .succ (ih _ hlt x b rfl hx hb v' hv')
  rcases hcase with ⟨rfl, alt, halt, hev⟩ | ⟨k, rfl, alt, halt, hev⟩ | ⟨i, fs, alt, hcv, halt, hev⟩
  · exact hzero alt halt hev
  · exact hsucc _ alt (.lit k) (by rw [← hn]; simp [numVal]) halt hev
  · obtain ⟨c, us, cv, ps, hc, -, hi, hps, hfs, hmv⟩ := hcv
    have hcf := cvFacts
    simp only [Bool.and_eq_true, beq_iff_eq] at hcf
    obtain ⟨⟨⟨hz0, hs1⟩, hzp⟩, hzf⟩ := hcf
    have hS := succFacts
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hS
    obtain ⟨⟨-, hpS⟩, hfS⟩ := hS
    cases ha with
    | lit k =>
      exact absurd hmv (mkAppN_const_ne (fun _ _ h => by cases h))
    | zero =>
      obtain ⟨rfl, -, hpf⟩ := SimIota.mkAppN_inj (as := []) hmv
      have := hc.symm.trans findZero; cases this
      rw [hz0] at hi; subst hi
      have hf0 : fs = [] := by
        have := congrArg List.length hpf; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
      subst hf0
      exact hzero alt (by rw [hmN] at halt; exact halt) hev
    | @succ _ a' ha' =>
      obtain ⟨rfl, -, hpf⟩ := SimIota.mkAppN_inj (as := [a']) hmv
      have := hc.symm.trans findSucc; cases this
      rw [hs1] at hi; subst hi
      have hp0 : ps = [] := List.eq_nil_of_length_eq_zero (by rw [hps, hpS])
      subst hp0
      simp only [List.nil_append] at hpf
      subst hpf
      exact hsucc a' alt ha' (by rw [← hn]; simp [numVal]) (by rw [hmN] at halt; exact halt) hev

/-- The premise of `succV`: under results that are numerals at the number variables, the
recursive call evaluates only to numerals. -/
theorem callR_numeral : ∀ θ, ResSubst σ6 C θ →
    (∀ q ∈ [u 3, u 1, u 2], ∀ s, sfind θ q = some s → NatShape s) →
    ∀ v, SrcEval σ6 C (substF θ 0 callR) v → NatShape v := by
  intro θ _ hnum v h
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  simp only [callR, substF_mkAppN, substF_const, List.map_cons, List.map_nil] at h
  obtain ⟨vs, hl, hargs, -⟩ := srcEval_app_deltaRec_inv findA hdef hcs hat preA
    (by rw [har]; rfl) h
  have hval : ∀ q, q ∈ [u 3, u 1, u 2] → (∃ w, SrcEval σ6 C (substF θ 0 (.fvar q)) w) →
      ∃ s, substF θ 0 (.fvar q) = s ∧ NatShape s := by
    intro q hq ⟨w, hw⟩
    cases hs : sfind θ q with
    | none => rw [substF_fvar_none hs] at hw; exact (srcEval_fvar_inv hw).elim
    | some s => exact ⟨s, substF_fvar_some hs, hnum q hq s hs⟩
  match vs, hl with
  | [w3, w2], _ =>
    obtain ⟨s3, e3, h3⟩ := hval (u 3) (by simp) ⟨w3, hargs 0 _ _ rfl rfl⟩
    obtain ⟨s2, e2, h2⟩ := hval (u 2) (by simp) ⟨w2, hargs 1 _ _ rfl rfl⟩
    rw [e3, e2] at h
    exact add_numeral C _ s3 s2 rfl h3 h2 v h

theorem vSucc : VConv σ6 C (prog6 C).progS [u 3, u 1, u 2] R1
    (.const `Nat.succ [.const `Front.Lcnf.Ex6.add [.var (u 3), .var (u 2)]])
    (.app (.const `Nat.succ []) callR) :=
  VConv.succV (succOK6 C) (vRec C) (callR_numeral C)

/-- **The code of `add` implements its pre-definition at its parameters** (rules `conv`,
`natCases`, `let_` with the call strict under `Nat.succ`, `recCall`, `succV`). -/
theorem codeA : VCode σ6 C (prog6 C).progS [u 1, u 2] R0 [] [] E0 bodyA := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hlM⟩, -⟩, hl1⟩, hlh1⟩, hlh2⟩ := hf
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  obtain ⟨⟨⟨hlN, hnN⟩, hsN⟩, hmN⟩ := hN
  have hS := succFacts
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hS
  obtain ⟨⟨hcsS, hpS⟩, hfS⟩ := hS
  refine VCode.conv (e' := E1) ?_ ?_
  · rw [E0_eq]
    exact conv_delta unfoldM (by rw [hlM]; decide +kernel) (fun q => rfl)
      (fun a ha => Ex3.fixedArg_of_shape (List.all_eq_true.mp argsM_fixed a ha))
  rw [E1_eq, bodyA_eq]
  refine VCode.natCases (c := `Nat.casesOn) (us := [l1]) (as := asN) (iv := ivN)
    (m := .fvar (u 1)) (minor0 := minor0) (minor1 := minor1) (y := u 3) findCasesN casesN hlN hnN
    (fun l hl => by rw [hl] at hsN; simpa using hsN) (by rw [hmN]; exact asN_major) ?_ ?_
    (by rw [hmN]; exact asN_zero) (by rw [hmN]; exact asN_succ) altN_zero altN_succ
    (by rw [hl1]) rfl rfl (fun _ _ _ hj => by simp at hj) ?_ ?_
  · rw [csN_discr]; exact VConv.var
  · rw [csN_discr]; exact .var (by simp)
  · -- `zero`: β on the second parameter, returned
    refine VCode.conv (e' := .fvar (u 2)) ?_ ?_
    · rw [← minor0_beta]
      exact conv_beta (M := h1) (es := [.fvar (u 2)]) (by rw [hlh1]; decide)
        (fun a ha => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                        subst ha; exact fixedArg_fvar _)
    rw [codeZ_eq]
    exact VCode.ret VConv.var
  · -- `succ`: β on the field and the second parameter, the call, `Nat.succ` of it
    have hR : R0.ext (.fvar (u 1)) [u 3] = R1 := rfl
    rw [hR, minor1_beta]
    refine VCode.conv (e' := .app (.const `Nat.succ []) callR) ?_ ?_
    · rw [← E2_eq]
      refine conv_beta (by rw [hlh2]; decide) ?_
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact fixedArg_fvar _
    rw [codeS_eq]
    refine VCode.let_ (e' := callR) (fun _ _ h => by cases h) ?_ ?_ ?_
    · exact vRec C
    · refine letPre_of_strict (StrictArg.ctor (es := [callR]) (us := []) findSucc hcsS
        (by rw [hpS, hfS]; rfl) (by simp) .refl)
    rw [fv_l4]
    refine VCode.let_ (e' := .app (.const `Nat.succ []) callR) (fun _ _ h => by cases h) ?_
      (letPre_of_strict .refl) ?_
    · exact vSucc C
    · refine VCode.ret ?_
      rw [fv_l5, look_cons_eq]
      exact vSucc C

end

/-! ### `addEx`: the call through the pre-definition -/

theorem freshA : ∀ ws, LetFresh (bindParams [] (declParams dA) ws) bodyA := by
  intro ws
  rw [params_A, bodyA_eq]
  refine .cases ?_ ?_
  · intro k ps code h y hy
    rcases altFor_N k ps code h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · simp at hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy; rcases ws with _ | ⟨w, _ | ⟨w2, _⟩⟩ <;> rfl
  · intro k ps code h ws'
    rcases altFor_N k ps code h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [codeZ_eq]; exact .ret
    · rw [codeS_eq]
      refine .let_ ?_ fun _ => .let_ ?_ fun _ => .ret
      · rw [fv_l4]
        rcases ws with _ | ⟨w, _ | ⟨w2, _⟩⟩ <;> rcases ws' with _ | ⟨a, _⟩ <;> rfl
      · rw [fv_l5]
        rcases ws with _ | ⟨w, _ | ⟨w2, _⟩⟩ <;> rcases ws' with _ | ⟨a, _⟩ <;> rfl

section
variable (C : Expr → Expr → Prop)

/-- The call of `add` on `2` and `Nat.zero` (rule `appRec`, both parameters numbers). -/
theorem vCall : VConv σ6 C (prog6 C).progS [] RCtx.none
    (.const `Front.Lcnf.Ex6.add [.lit (.nat 2), .const `Nat.zero []])
    (mkAppN (.const `Front.Lcnf.Ex6.add []) [.lit (.natVal 2), .const `Nat.zero []].toArray) := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have ha2 := arity_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at ha2
  refine VConv.appRec (Ng := [u 1, u 2]) (dg := dA) (body := bodyA) (ci := kA) (pre := preV)
    (p := u 1) (i := 0) ?_ rfl rfl findA hdef hcs hat preA rfl (by decide) (by rw [har]; rfl) ?_
    (by rw [params_A]; decide) (fun q => rfl) freshA ?_ (by rw [params_A]; rfl) ?_
    (.cons (.nat (.lit 2)) (.cons (.nat .zero) .nil))
  · show (progOfComps (findConst decls6) addEx.lcnf_comps).withSucc.ctor? `Front.Lcnf.Ex6.add =
      none
    decide +kernel
  · rw [ha2.1]; rfl
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, .lit (.nat 2), by rw [params_A]; rfl, rfl, .inl (.lit 2)⟩
    · exact ⟨1, .const `Nat.zero [], by rw [params_A]; rfl, rfl, .inl .zero⟩
  · exact codeA C

/-- **The code of `addEx` implements `add 2 Nat.zero`.** -/
theorem codeX : VCode σ6 C (prog6 C).progS [] RCtx.none [] []
    (Pure.instLevels kX.levelParams [] vX) bodyX := by
  rw [vX_eq, bodyX_eq]
  refine VCode.let_ (e' := .lit (.natVal 2)) (fun _ _ h => by cases h) (.nat (.lit 2)) ?_ ?_
  · intro θ ρ _ _ _; exact ⟨_, .lit⟩
  rw [fv_x1]
  refine VCode.let_ (e' := .const `Nat.zero []) (fun _ _ h => by cases h) (.nat .zero) ?_ ?_
  · intro θ ρ _ _ _; exact ⟨_, evZ C⟩
  rw [fv_x2]
  refine VCode.let_ (e' := mkAppN (.const `Front.Lcnf.Ex6.add [])
      [.lit (.natVal 2), .const `Nat.zero []].toArray)
    (fun _ _ h => by cases h) ?_ (letPre_of_strict .refl) ?_
  · exact vCall C
  · refine VCode.ret ?_
    rw [fv_x3]
    exact vCall C

end

theorem freshX : LetFresh [] bodyX := by
  rw [bodyX_eq]
  refine .let_ rfl fun _ => .let_ ?_ fun _ => .let_ ?_ fun _ => .ret
  · rw [fv_x2, fv_x1]; rfl
  · rw [fv_x3, fv_x2, fv_x1]; rfl

/-- **`LcnfHyp` of `addEx`.** -/
theorem hyp6 (C : Expr → Expr → Prop) : LcnfHyp (prog6 C) where
  hdecls _ := rfl
  hwf := ctorsWF_of ctorsWF6
  hN := natOK6 C
  hcode := ⟨dX, bodyX, kX, vX, rfl, rfl, rfl, unfoldX, codeX C, freshX⟩

/-! ### The kernel evaluation of `addEx` (for the trivial conversion) -/

theorem specialM : specialArity σ6 `Front.Lcnf.Ex6.add.match_1 = none := by decide +kernel

/-- The matcher's arguments and the `Nat.casesOn` spine at a literal `k` and `Nat.zero`. -/
noncomputable def mArgs (k : Nat) : List Expr :=
  match betaN preV [.lit (.natVal k), .const `Nat.zero []] with
  | .app (.app (.app (.app (.app _ a) b) c) d) e => [a, b, c, d, e] | _ => []
noncomputable def nArgs (k : Nat) : List Expr :=
  match betaN (Pure.instLevels kM.levelParams [l1] vM) (mArgs k) with
  | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []

noncomputable def pP : Ex3.LamParts := Ex3.lamOf preV
theorem preV_lam : preV = pP.toExpr := rfl
theorem preV_ar : lamArity (Expr.lam pP.n pP.A pP.b pP.bi) = 2 := by decide +kernel

/-- `add k Nat.zero` evaluates as the `Nat.casesOn` of its matcher. -/
theorem evCall (k : Nat) {v : Expr}
    (h : SrcEval σ6 Ex3.Ctriv (mkAppN (.const `Nat.casesOn [l1]) (nArgs k).toArray) v) :
    SrcEval σ6 Ex3.Ctriv
      (mkAppN (.const `Front.Lcnf.Ex6.add []) [.lit (.natVal k), .const `Nat.zero []].toArray) v := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  refine SrcEval.deltaRec (as := [.lit (.natVal k), .const `Nat.zero []])
    (vs := [.lit (.natVal k), .const `Nat.zero []]) findA hdef hcs hat
    rfl preA (by rw [har]; decide) (by rw [har]; rfl) rfl (fun i a w ha hw => ?_) trivial ?_
  · match i, ha, hw with
    | 0, ha, hw => cases ha; cases hw; exact .lit
    | 1, ha, hw => cases ha; cases hw; exact evZ Ex3.Ctriv
  · show SrcEval σ6 Ex3.Ctriv
      (mkAppN preV [.lit (.natVal k), .const `Nat.zero []].toArray) v
    rw [preV_lam]
    refine srcEval_mkAppN_lam (n := pP.n) (A := pP.A) (b := pP.b) (bi := pP.bi) _
      (by rw [preV_ar]; simp) (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact .lit
        · exact evZ Ex3.Ctriv) v ?_
    show SrcEval σ6 Ex3.Ctriv (betaN preV [.lit (.natVal k), .const `Nat.zero []]) v
    have hb : betaN preV [.lit (.natVal k), .const `Nat.zero []] =
        mkAppN (.const `Front.Lcnf.Ex6.add.match_1 [l1]) (mArgs k).toArray := rfl
    rw [hb]
    have hm : mArgs k = [(Ex3.lamOf (mArgs k)[0]!).toExpr, .lit (.natVal k), .const `Nat.zero [],
        (Ex3.lamOf (mArgs k)[3]!).toExpr, (Ex3.lamOf (mArgs k)[4]!).toExpr] := rfl
    have hlm : (mArgs k).length ≤ lamArity (Pure.instLevels kM.levelParams [l1] vM) := by
      have : lamArity (Pure.instLevels kM.levelParams [l1] vM) = 5 := by decide +kernel
      rw [this, hm]; simp
    refine srcEval_mkAppN_delta unfoldM specialM (mArgs k) hlm ?_ v ?_
    · intro f hf
      rw [hm] at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact .atom trivial
      · exact .lit
      · exact evZ Ex3.Ctriv
      · exact .atom trivial
      · exact .atom trivial
    · have hc : betaN (Pure.instLevels kM.levelParams [l1] vM) (mArgs k) =
          mkAppN (.const `Nat.casesOn [l1]) (nArgs k).toArray := rfl
      rw [hc]; exact h

theorem factsNk (k : Nat) : (nArgs k).length = casesArity ivN := by
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  rw [← hN.1.1.1]; rfl

/-- `add 0 Nat.zero` evaluates to `Nat.zero`. -/
theorem evAdd0 : SrcEval σ6 Ex3.Ctriv
    (mkAppN (.const `Front.Lcnf.Ex6.add []) [.lit (.natVal 0), .const `Nat.zero []].toArray)
    (.const `Nat.zero []) := by
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  refine evCall 0 ?_
  refine SrcEval.casesLitZero (iv := ivN) (m := .lit (.natVal 0))
    (alt := .app (Ex3.lamOf ((nArgs 0)[2]!.appFn!)).toExpr (.const `Nat.zero []))
    casesN hN.1.1.2 (factsNk 0) (by rw [hN.2]; rfl) .lit (by rw [hN.2]; rfl) ?_
  refine SrcEval.beta (n := (Ex3.lamOf ((nArgs 0)[2]!.appFn!)).n)
    (A := (Ex3.lamOf ((nArgs 0)[2]!.appFn!)).A) (b := (Ex3.lamOf ((nArgs 0)[2]!.appFn!)).b)
    (bi := (Ex3.lamOf ((nArgs 0)[2]!.appFn!)).bi) ?_ (.atom trivial) (evZ Ex3.Ctriv) ?_
  · rintro ⟨c, us, ar, hfn, -, -⟩; cases hfn
  · show SrcEval σ6 Ex3.Ctriv (.const `Nat.zero []) (.const `Nat.zero [])
    exact evZ Ex3.Ctriv

/-- The step: `add (k + 1) Nat.zero` evaluates to `Nat.succ` of the value of `add k Nat.zero`. -/
theorem evAddS (k : Nat) {w : Expr}
    (hk : SrcEval σ6 Ex3.Ctriv
      (mkAppN (.const `Front.Lcnf.Ex6.add []) [.lit (.natVal k), .const `Nat.zero []].toArray) w) :
    SrcEval σ6 Ex3.Ctriv
      (mkAppN (.const `Front.Lcnf.Ex6.add []) [.lit (.natVal (k + 1)), .const `Nat.zero []].toArray)
      (.app (.const `Nat.succ []) w) := by
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  have hS := succFacts
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hS
  obtain ⟨⟨-, hpS⟩, hfS⟩ := hS
  refine evCall (k + 1) ?_
  refine SrcEval.casesLitSucc (iv := ivN) (m := .lit (.natVal (k + 1))) (alt := (nArgs (k + 1))[3]!)
    casesN hN.1.1.2 (factsNk _) (by rw [hN.2]; rfl) .lit (by rw [hN.2]; rfl) ?_
  have hm1 : (nArgs (k + 1))[3]! = (Ex3.lamOf (nArgs (k + 1))[3]!).toExpr := rfl
  rw [hm1]
  refine SrcEval.beta (n := (Ex3.lamOf (nArgs (k + 1))[3]!).n) (A := (Ex3.lamOf (nArgs (k + 1))[3]!).A)
    (b := (Ex3.lamOf (nArgs (k + 1))[3]!).b) (bi := (Ex3.lamOf (nArgs (k + 1))[3]!).bi) ?_
    (.atom trivial) .lit ?_
  · rintro ⟨c, us, ar, hfn, -, -⟩; cases hfn
  have hh2 : (Ex3.lamOf (nArgs (k + 1))[3]!).b.instantiate1' (.lit (.natVal k)) =
      mkAppN (Ex3.lamOf h2).toExpr [.lit (.natVal k), .const `Nat.zero []].toArray := rfl
  rw [hh2]
  have har2 : lamArity (Ex3.lamOf h2).toExpr = 2 := by decide +kernel
  refine srcEval_mkAppN_lam (n := (Ex3.lamOf h2).n) (A := (Ex3.lamOf h2).A)
    (b := (Ex3.lamOf h2).b) (bi := (Ex3.lamOf h2).bi) _ (by
      show _ ≤ lamArity (Ex3.lamOf h2).toExpr
      rw [har2]; simp) (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact .lit
        · exact evZ Ex3.Ctriv) _ ?_
  have hB : betaN (.lam (Ex3.lamOf h2).n (Ex3.lamOf h2).A (Ex3.lamOf h2).b (Ex3.lamOf h2).bi)
      [.lit (.natVal k), .const `Nat.zero []] =
      mkAppN (.const `Nat.succ []) [mkAppN (.const `Front.Lcnf.Ex6.add [])
        [.lit (.natVal k), .const `Nat.zero []].toArray].toArray := rfl
  rw [hB]
  refine SrcEval.ctor (as := [_]) (vs := [w]) findSucc (by rw [hpS, hfS]; rfl) rfl ?_
  intro i a v ha hv
  match i, ha, hv with
  | 0, ha, hv => cases ha; cases hv; exact hk

/-- The kernel semantics evaluates `addEx` to `Nat.succ (Nat.succ Nat.zero)`. -/
theorem ev6 : SrcEval σ6 Ex3.Ctriv (.const `Front.Lcnf.Ex6.addEx [])
    (.app (.const `Nat.succ []) (.app (.const `Nat.succ []) (.const `Nat.zero []))) :=
  .delta unfoldX (by rw [vX_eq]; exact evAddS 1 (evAddS 0 evAdd0))

/-! ### The front -/

noncomputable def src6 (C : Expr → Expr → Prop) : LeanLcnf.Prog := ⟨prog6 C, hyp6 C⟩

theorem foZero6 : Ex.foCtorB σ6 `Nat.zero 0 0 = true := by decide +kernel
theorem foSucc6 : Ex.foCtorB σ6 `Nat.succ 0 1 = true := by decide +kernel

theorem fo6 : FirstOrderValue σ6
    (.app (.const `Nat.succ []) (.app (.const `Nat.succ []) (.const `Nat.zero []))) := by
  have h0 : FirstOrderValue σ6 (.const `Nat.zero []) :=
    Ex.firstOrder_ctor (us := []) (as := []) foZero6 rfl (by simp)
  have h1 : FirstOrderValue σ6 (.app (.const `Nat.succ []) (.const `Nat.zero [])) :=
    Ex.firstOrder_ctor (us := []) (as := [.const `Nat.zero []]) foSucc6 rfl (by simpa using h0)
  exact Ex.firstOrder_ctor (us := []) (as := [_]) foSucc6 rfl (by simpa using h1)

/-- **The LCNF front on `addEx`** (trivial conversion): for every result of the translation, the
λ□ program evaluates, with the builtins realized (`natRealizer`), to the reading of the kernel
value `Nat.succ (Nat.succ Nat.zero)`. As for `evenEx`, the λ□ environment declares the builtins
`Nat.beq`, `Nat.sub` and `Nat.add` as axioms, so the composite to λpure is not instantiated. -/
theorem front6_run {q : LBoxPT.Prog} (hq : lcnfFront.compile (src6 Ex3.Ctriv) = .ok q) :
    ∃ w, LBoxPT.Eval q w ∧
      w = srcErase σ6 (.app (.const `Nat.succ []) (.app (.const `Nat.succ []) (.const `Nat.zero [])))
        [] :=
  lcnfFront.correct (p := src6 Ex3.Ctriv) (check6 Ex3.Ctriv) hq ⟨ev6, fo6⟩

-- The translation of `pc6` returns `lenv0` and `main0` (an execution).
run_meta do
  let f := `Front.Lcnf.Ex6.addEx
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

end Front.Lcnf.Ex6
