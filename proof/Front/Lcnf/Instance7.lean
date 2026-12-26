import Front.Lcnf.Instance6
import LcnfProof.Keq.Numeral

/-!
# The LCNF front on multiplication by structural recursion

`addEx := add 2 Nat.zero`, with `add` the addition of `LcnfProof/Keq/Perf/Prelude.lean`,
restated here. The code of `add` is a `cases` on its first parameter (rule `natCases`);
in the `succ` alternative it binds the recursive call (`recCall`) and returns `Nat.succ` of it
(`VConv.succV`). The premise of `succV`, that the kernel value of the recursive call is a numeral,
is `add_numeral`: `add` applied to numerals evaluates only to numerals.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline

namespace Front.Lcnf.Ex7

/-- Addition by structural recursion on the first argument. -/
def add : Nat → Nat → Nat
  | .zero,   m => m
  | .succ n, m => .succ (add n m)

/-- Multiplication by structural recursion on the second argument. -/
def mul (n : Nat) : Nat → Nat
  | .zero   => .zero
  | .succ m => add n (mul n m)

/-- The program. -/
def mulEx : Nat := mul (nat_lit 1) (nat_lit 1)

end Front.Lcnf.Ex7

#erase_lcnf_certify Front.Lcnf.Ex7.mulEx

namespace Front.Lcnf.Ex7

/-- The kernel declarations of `add`, `addEx`, `add.match_1`, `add._unsafe_rec`, `Nat.casesOn`,
`Nat.rec`. -/
def kdecls : List ConstantInfo := [
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex7.add,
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
                     (Lean.Expr.const `Front.Lcnf.Ex7.add._f []))
                   (Lean.Expr.bvar 0))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.regular 1,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex7.add] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex7.mul,
                       levelParams := [],
                       type := Lean.Expr.forallE
                                 `n
                                 (Lean.Expr.const `Nat [])
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                   (Lean.Expr.const `Nat [])
                                   (Lean.Expr.const `Nat [])
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               `n
               (Lean.Expr.const `Nat [])
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2075127268) "_hygCtx") "_hyg") 6)
                 (Lean.Expr.const `Nat [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.const `Nat.brecOn [Lean.Level.succ (Lean.Level.zero)])
                       (Lean.Expr.lam
                         (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2075127268) "_hygCtx") "_hyg") 6)
                         (Lean.Expr.const `Nat [])
                         (Lean.Expr.const `Nat [])
                         (Lean.BinderInfo.default)))
                     (Lean.Expr.bvar 0))
                   (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex7.mul._f []) (Lean.Expr.bvar 1)))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.regular 2,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex7.mul] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex7.mulEx, levelParams := [], type := Lean.Expr.const `Nat [] },
    value := Lean.Expr.app
               (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex7.mul []) (Lean.Expr.lit (Lean.Literal.natVal 1)))
               (Lean.Expr.lit (Lean.Literal.natVal 1)),
    hints := Lean.ReducibilityHints.regular 3,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex7.mulEx] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex7.add.match_1,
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
    all := [`Front.Lcnf.Ex7.add.match_1] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex7.mul.match_1,
                       levelParams := [`u_1],
                       type := Lean.Expr.forallE
                                 `motive
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2075127268) "_hygCtx") 6) "_stdin") 2075127268) "_hygCtx") "_hyg") 17)
                                   (Lean.Expr.const `Nat [])
                                   (Lean.Expr.sort (Lean.Level.param `u_1))
                                   (Lean.BinderInfo.default))
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2075127268) "_hygCtx") 6) "_stdin") 2075127268) "_hygCtx") "_hyg") 17)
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
                                         `m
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
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2075127268) "_hygCtx") 6) "_stdin") 2075127268) "_hygCtx") "_hyg") 17)
                 (Lean.Expr.const `Nat [])
                 (Lean.Expr.sort (Lean.Level.param `u_1))
                 (Lean.BinderInfo.default))
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2075127268) "_hygCtx") 6) "_stdin") 2075127268) "_hygCtx") "_hyg") 17)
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
                       `m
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
                         (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `n.«_@»._stdin 2075127268) "_hygCtx") "_hyg") 34)
                         (Lean.Expr.const `Nat [])
                         (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.bvar 0))
                         (Lean.BinderInfo.default)))
                     (Lean.BinderInfo.default))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.abbrev,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex7.mul.match_1] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex7.add._unsafe_rec,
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
                           (Lean.Expr.const `Front.Lcnf.Ex7.add.match_1 [Lean.Level.succ (Lean.Level.zero)])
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
                           (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex7.add._unsafe_rec []) (Lean.Expr.bvar 1))
                           (Lean.Expr.bvar 0)))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default)))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.opaque,
    safety := Lean.DefinitionSafety.partial,
    all := [`Front.Lcnf.Ex7.add._unsafe_rec] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex7.mul._unsafe_rec,
                       levelParams := [],
                       type := Lean.Expr.forallE
                                 `n
                                 (Lean.Expr.const `Nat [])
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                   (Lean.Expr.const `Nat [])
                                   (Lean.Expr.const `Nat [])
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               `n
               (Lean.Expr.const `Nat [])
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2075127268) "_hygCtx") "_hyg") 6)
                 (Lean.Expr.const `Nat [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.const `Front.Lcnf.Ex7.mul.match_1 [Lean.Level.succ (Lean.Level.zero)])
                         (Lean.Expr.lam
                           (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 2075127268) "_hygCtx") 6) "_stdin") 2075127268) "_hygCtx") "_hyg") 17)
                           (Lean.Expr.const `Nat [])
                           (Lean.Expr.const `Nat [])
                           (Lean.BinderInfo.default)))
                       (Lean.Expr.bvar 0))
                     (Lean.Expr.lam
                       `_
                       (Lean.Expr.const `Unit [])
                       (Lean.Expr.const `Nat.zero [])
                       (Lean.BinderInfo.default)))
                   (Lean.Expr.lam
                     `m
                     (Lean.Expr.const `Nat [])
                     (Lean.Expr.app
                       (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex7.add []) (Lean.Expr.bvar 2))
                       (Lean.Expr.app
                         (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex7.mul._unsafe_rec []) (Lean.Expr.bvar 2))
                         (Lean.Expr.bvar 0)))
                     (Lean.BinderInfo.default)))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.opaque,
    safety := Lean.DefinitionSafety.partial,
    all := [`Front.Lcnf.Ex7.mul._unsafe_rec] },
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


noncomputable def decls7 : List ConstantInfo := mulEx.lcnf_decls ++ kdecls

/-- The compiled pre-definition of `add`. -/
noncomputable def preV : Expr :=
  match findDecl decls7 `Front.Lcnf.Ex7.add._unsafe_rec with
  | some (.defnInfo d) => renameUnsafeRec d.value
  | _ => default

/-- The compiled pre-definition of `mul`. -/
noncomputable def preMul : Expr :=
  match findDecl decls7 `Front.Lcnf.Ex7.mul._unsafe_rec with
  | some (.defnInfo d) => renameUnsafeRec d.value
  | _ => default

noncomputable def recPre7 (ci : ConstantInfo) : Option Expr :=
  if ci.name == `Front.Lcnf.Ex7.add then some preV
  else if ci.name == `Front.Lcnf.Ex7.mul then some preMul else none

noncomputable def pc7 : PureCtx := { decls := decls7, view := viewOf decls7 mulEx.lcnf_externs }

noncomputable def σ7 : EvalEnv := ⟨decls7, fun _ => false, recPre7⟩

noncomputable def prog7 (C : Expr → Expr → Prop) : LcnfProg :=
  ⟨σ7, C, pc7, mulEx.lcnf_comps, `Front.Lcnf.Ex7.mulEx, 100⟩

theorem check0 : lcnfCheckD pc7 mulEx.lcnf_comps `Front.Lcnf.Ex7.mulEx 100 = true := by
  decide +kernel

theorem check7 (C : Expr → Expr → Prop) : lcnfCheck (prog7 C) = true := check0

/-- The λ□ program of `addEx`. -/
def lenv0 : GlobalDeclarations :=
  [({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex7", id := "mulEx" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.letIn
                      (BinderName.named "_x.1")
                      (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000001#63⟩)
                      (LBTerm.letIn
                        (BinderName.named "_x.2")
                        (LBTerm.app
                          (LBTerm.app
                            (LBTerm.const
                              { mp := ModPath.MPdot
                                        (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf")
                                        "Ex7",
                                id := "mul" })
                            (LBTerm.bvar 0))
                          (LBTerm.bvar 0))
                        (LBTerm.bvar 0))) }),
   ({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex7", id := "mul" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.fix
                      [{ name := BinderName.named "Front.Lcnf.Ex7.mul",
                         body := LBTerm.lambda
                                   (BinderName.named "n")
                                   (LBTerm.lambda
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
                                           (BinderName.named "n.2")
                                           (LBTerm.app
                                             (LBTerm.app
                                               (LBTerm.const
                                                 { mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "sub" })
                                               (LBTerm.bvar 0))
                                             (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000001#63⟩))
                                           (LBTerm.letIn
                                             (BinderName.named "_x.3")
                                             (LBTerm.app (LBTerm.app (LBTerm.bvar 3) (LBTerm.bvar 2)) (LBTerm.bvar 0))
                                             (LBTerm.letIn
                                               (BinderName.named "_x.4")
                                               (LBTerm.app
                                                 (LBTerm.app
                                                   (LBTerm.const
                                                     { mp := ModPath.MPdot
                                                               (ModPath.MPdot
                                                                 (ModPath.MPdot (ModPath.MPfile []) "Front")
                                                                 "Lcnf")
                                                               "Ex7",
                                                       id := "add" })
                                                   (LBTerm.bvar 3))
                                                 (LBTerm.bvar 0))
                                               (LBTerm.bvar 0)))),
                                        ([], LBTerm.bvar 0)])),
                         principalArgIdx := 0 }]
                      0) }),
   ({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex7", id := "add" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.fix
                      [{ name := BinderName.named "Front.Lcnf.Ex7.add",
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
    { mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex7", id := "mulEx" }

/-! ### The code -/

noncomputable def dA : Decl .pure :=
  match mulEx.lcnf_comps with | [_, _, _, [(_, some d)], _, _] => d | _ => default
noncomputable def dM : Decl .pure :=
  match mulEx.lcnf_comps with | [_, _, _, _, [(_, some d)], _] => d | _ => default
noncomputable def dX : Decl .pure :=
  match mulEx.lcnf_comps with | [_, _, _, _, _, [(_, some d)]] => d | _ => default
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

def u (i : Nat) : FVarId := ⟨.num `_uniq i⟩

theorem bodyA_eq : bodyA = .cases csN := rfl
theorem codeZ_eq : codeZ = .return (u 2) := rfl
theorem codeS_eq : codeS = .let l4 (.let l5 (.return (u 5))) := rfl
theorem bodyX_eq : bodyX = .let x1 (.let x2 (.return (u 2))) := rfl
theorem csN_discr : csN.discr = u 1 := rfl
theorem params_A : declParams dA = [u 1, u 2] := rfl
theorem fv_l4 : l4.fvarId = u 4 := rfl
theorem fv_l5 : l5.fvarId = u 5 := rfl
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

noncomputable def kA : ConstantInfo :=
  match findDecl decls7 `Front.Lcnf.Ex7.add with | some ci => ci | none => default
noncomputable def kX : ConstantInfo :=
  match findDecl decls7 `Front.Lcnf.Ex7.mulEx with | some ci => ci | none => default
noncomputable def kM : ConstantInfo :=
  match findDecl decls7 `Front.Lcnf.Ex7.add.match_1 with | some ci => ci | none => default
noncomputable def vX : Expr := match kX with | .defnInfo v => v.value | _ => default
noncomputable def vM : Expr := match kM with | .defnInfo v => v.value | _ => default

def l1 : Level := .succ .zero

noncomputable def E0 : Expr :=
  betaN (Pure.instLevels kA.levelParams [] preV) [.fvar (u 1), .fvar (u 2)]
noncomputable def argsM : List Expr :=
  match E0 with | .app (.app (.app (.app (.app _ a) b) c) d) e => [a, b, c, d, e] | _ => []
theorem E0_eq : E0 = mkAppN (.const `Front.Lcnf.Ex7.add.match_1 [l1]) argsM.toArray := rfl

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
  mkAppN (.const `Front.Lcnf.Ex7.add []) [.fvar (u 3), .fvar (u 2)].toArray
theorem E2_eq : betaN h2 [.fvar (u 3), .fvar (u 2)] = .app (.const `Nat.succ []) callR := rfl

theorem vX_eq : Pure.instLevels kX.levelParams [] vX =
    mkAppN (.const `Front.Lcnf.Ex7.mul []) [.lit (.natVal 1), .lit (.natVal 1)].toArray := rfl

/-! ### The environment, by kernel evaluation -/

theorem findA : findDecl σ7.decls `Front.Lcnf.Ex7.add = some kA := rfl
theorem preA : σ7.recPre? kA = some preV := rfl
theorem unfoldM : σ7.unfold? `Front.Lcnf.Ex7.add.match_1 = some (kM, vM) := rfl
theorem unfoldX : σ7.unfold? `Front.Lcnf.Ex7.mulEx = some (kX, vX) := rfl

theorem env_facts : (kA.isDefinition && (σ7.casesOn? `Front.Lcnf.Ex7.add).isNone &&
    !σ7.isAtom `Front.Lcnf.Ex7.add && lamArity preV == 2 && kA.levelParams.isEmpty &&
    argsM.length == 5 && asN.length == 4 && lamArity minor1 == 1 && lamArity h1 == 1 &&
    lamArity h2 == 2) = true := by
  decide +kernel

theorem argsM_fixed : argsM.all Ex3.fixedShape = true := by decide +kernel

theorem findCasesN : findDecl σ7.decls `Nat.casesOn =
    some (.defnInfo (match findDecl decls7 `Nat.casesOn with
      | some (.defnInfo d) => d | _ => default)) := rfl
theorem someN : (σ7.casesOn? `Nat.casesOn).isSome = true := by decide +kernel
noncomputable def ivN : InductiveVal := (σ7.casesOn? `Nat.casesOn).get someN
theorem casesN : σ7.casesOn? `Nat.casesOn = some ivN := (Option.some_get someN).symm

/-- The facts of the `cases` on `Nat`. -/
theorem factsN : (asN.length == casesArity ivN && ivN.name == `Nat &&
    (casesSortLevel ivN [l1]).all (fun l => !EvidentZero l) && casesMajor ivN == 1) = true := by
  decide +kernel

noncomputable def cvOf (c : Name) : ConstructorVal :=
  match findDecl decls7 c with | some (.ctorInfo cv) => cv | _ => default
theorem ctorsWF7 : ctorsWFB decls7 = true := by decide +kernel
theorem natZero7 : Ex.natCtorB decls7 `Nat.zero 0 0 0 = true := by decide +kernel
theorem natSucc7 : Ex.natCtorB decls7 `Nat.succ 0 1 1 = true := by decide +kernel

theorem findSucc : findDecl σ7.decls `Nat.succ = some (.ctorInfo (cvOf `Nat.succ)) := rfl
theorem succFacts : ((σ7.casesOn? `Nat.succ).isNone && (cvOf `Nat.succ).numParams == 0 &&
    (cvOf `Nat.succ).numFields == 1) = true := by decide +kernel

/-! ### The code of `add` -/

noncomputable def sA : RSelf :=
  ⟨`Front.Lcnf.Ex7.add, [], Pure.instLevels kA.levelParams [] preV, declParams dA, [u 1, u 2], 0, [], []⟩
noncomputable def R0 : RCtx := ⟨some sA, [u 1], [], [], []⟩
noncomputable def R1 : RCtx := ⟨some sA, [u 1], [u 3], [], []⟩

section
variable (C : Expr → Expr → Prop)

theorem succOK7 : SuccOK (prog7 C).progS :=
  withSucc_succOK (P := progOfComps (findConst decls7) mulEx.lcnf_comps)
    (by simp [progOfComps]) (Option.isNone_iff_eq_none.mp (by decide +kernel))

/-- The recursive call on the field of `succ` (rule `recCall`). -/
theorem vRec : VConv σ7 C (prog7 C).progS [u 3, u 1, u 2] R1
    (.const `Front.Lcnf.Ex7.add [.var (u 3), .var (u 2)]) callR := by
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

theorem natOK7 : NatOK σ7 (prog7 C).progS where
  zero := (Ex.natCtorB_spec natZero7).1
  succ := (Ex.natCtorB_spec natSucc7).1
  zeroCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  succCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  pzero := by
    show (progOfComps (findConst decls7) mulEx.lcnf_comps).withSucc.ctor? `Nat.zero = some (0, 0)
    decide +kernel
  psucc := withSucc_psucc (P := progOfComps (findConst decls7) mulEx.lcnf_comps)
    (by simp [progOfComps]) (Option.isNone_iff_eq_none.mp (by decide +kernel))
  zeroIdx := (Ex.natCtorB_spec natZero7).2
  succIdx := (Ex.natCtorB_spec natSucc7).2

/-! ### `add` on numerals evaluates only to numerals -/

/-- The numerals `x`, `a`, `b` for the field and the two parameters. -/
def θ3 (x a b : Expr) : List (FVarId × Expr) := [(u 3, x), (u 1, a), (u 2, b)]

theorem res3 {x a b : Expr} (hx : NatShape x) (ha : NatShape a) (hb : NatShape b) :
    ResSubst σ7 C (θ3 x a b) := by
  intro p e h
  obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hpr
  simp only [θ3, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact numeral_res (natOK7 C) hx
  · exact numeral_res (natOK7 C) ha
  · exact numeral_res (natOK7 C) hb

theorem subst3_3 (x a b : Expr) : substF (θ3 x a b) 0 (.fvar (u 3)) = x := substF_fvar_some rfl
theorem subst3_1 (x a b : Expr) : substF (θ3 x a b) 0 (.fvar (u 1)) = a := substF_fvar_some rfl
theorem subst3_2 (x a b : Expr) : substF (θ3 x a b) 0 (.fvar (u 2)) = b := substF_fvar_some rfl

theorem fixed3 {x a b : Expr} (hx : NatShape x) (ha : NatShape a) (hb : NatShape b) :
    ∀ e ∈ argsM, SimIota.Fixed σ7 C (substF (θ3 x a b) 0 e) :=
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

/-- A call of `add` on a numeral and any argument: the argument's value and the unfolding. -/
theorem add_call_inv {a e v : Expr} (ha : NatShape a)
    (h : SrcEval σ7 C (mkAppN (.const `Front.Lcnf.Ex7.add []) [a, e].toArray) v) :
    ∃ w, SrcEval σ7 C e w ∧
      SrcEval σ7 C (mkAppN (Pure.instLevels kA.levelParams [] preV) [a, w].toArray) v := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  obtain ⟨vs, hl, hargs, hv⟩ := srcEval_app_deltaRec_inv findA hdef hcs hat preA
    (by rw [har]; rfl) h
  match vs, hl with
  | [a', w], _ =>
    have ha' := numeral_fixed (natOK7 C) ha _ (hargs 0 _ _ rfl rfl)
    subst ha'
    exact ⟨w, hargs 1 _ _ rfl rfl, hv⟩

/-- `add a b` evaluates as the `Nat.casesOn` of its matcher at `a`, `b`. -/
theorem add_unfold {a b v : Expr} (ha : NatShape a) (hb : NatShape b)
    (hv : SrcEval σ7 C (mkAppN (Pure.instLevels kA.levelParams [] preV) [a, b].toArray) v) :
    SrcEval σ7 C (mkAppN (.const `Nat.casesOn [l1]) (asN.map (substF (θ3 a a b) 0)).toArray) v := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, hlM⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have ha2 := arity_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at ha2
  obtain ⟨hA2, hM5⟩ := ha2
  have h1 := srcEval_betaN (M := Pure.instLevels kA.levelParams [] preV) [a, b]
    (by rw [hA2]; simp) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact numeral_fixed (natOK7 C) ha
      · exact numeral_fixed (natOK7 C) hb) v hv
  have hab : [a, b] = [Expr.fvar (u 1), .fvar (u 2)].map (substF (θ3 a a b) 0) := by
    simp [subst3_1, subst3_2]
  rw [hab, ← substF_closed (M := Pure.instLevels kA.levelParams [] preV) (fun q => rfl)
    (θ3 a a b) 0, ← substF_betaN_gen _ _ _ (by rw [hA2]; decide)] at h1
  change SrcEval σ7 C (substF (θ3 a a b) 0 E0) v at h1
  rw [E0_eq, substF_mkAppN, substF_const] at h1
  obtain ⟨vs', hl', hargs', hv'⟩ := srcEval_app_delta unfoldM _ (by rw [hM5]; simp [hlM]) v h1
  have hvs' : vs' = argsM.map (substF (θ3 a a b) 0) := eq_of_fixed (fun e he => by
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact fixed3 C ha ha hb e0 he0) hl' hargs'
  subst hvs'
  rw [← substF_closed (M := Pure.instLevels kM.levelParams [l1] vM) (fun q => rfl) (θ3 a a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hM5, hlM])] at hv'
  change SrcEval σ7 C (substF (θ3 a a b) 0 E1) v at hv'
  rw [E1_eq, substF_mkAppN, substF_const] at hv'
  exact hv'

/-- The `succ` alternative at a numeral field `x`: `Nat.succ` of `add x b`. -/
theorem add_step {x y a b v : Expr} (hx : NatShape x) (hb : NatShape b)
    (h : SrcEval σ7 C (.app (substF (θ3 y a b) 0 minor1) x) v) :
    ∃ v', v = .app (.const `Nat.succ []) v' ∧
      SrcEval σ7 C (mkAppN (.const `Front.Lcnf.Ex7.add []) [x, b].toArray) v' := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hl1⟩, -⟩, hlh2⟩ := hf
  have hS := succFacts
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hS
  obtain ⟨⟨hcsS, hpS⟩, hfS⟩ := hS
  rw [minor1_ext x y a b] at h
  have h' : SrcEval σ7 C (mkAppN (substF (θ3 x a b) 0 minor1) [x].toArray) v := h
  have h1 := srcEval_betaN (M := substF (θ3 x a b) 0 minor1) [x]
    (le_trans (by rw [hl1]; simp) (lamArity_substF _ minor1 0)) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; exact numeral_fixed (natOK7 C) hx) v h'
  have hx1 : [x] = [Expr.fvar (u 3)].map (substF (θ3 x a b) 0) := by simp [subst3_3]
  rw [hx1, ← substF_betaN_gen _ _ _ (by rw [hl1]; decide), minor1_beta, substF_mkAppN,
    substF_closed (M := h2) (fun q => rfl)] at h1
  simp only [List.map_cons, List.map_nil, subst3_3, subst3_2] at h1
  have h2' := srcEval_betaN (M := h2) [x, b] (by rw [hlh2]; simp) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact numeral_fixed (natOK7 C) hx
      · exact numeral_fixed (natOK7 C) hb) v h1
  have hxb : [x, b] = [Expr.fvar (u 3), .fvar (u 2)].map (substF (θ3 x a b) 0) := by
    simp [subst3_3, subst3_2]
  rw [hxb, ← substF_closed (M := h2) (fun q => rfl) (θ3 x a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hlh2]; decide), E2_eq] at h2'
  change SrcEval σ7 C (.app (.const `Nat.succ []) (substF (θ3 x a b) 0 callR)) v at h2'
  simp only [callR, substF_mkAppN, substF_const, List.map_cons, List.map_nil, subst3_3,
    subst3_2] at h2'
  have h3 : SrcEval σ7 C (mkAppN (.const `Nat.succ []) [mkAppN (.const `Front.Lcnf.Ex7.add [])
      [x, b].toArray].toArray) v := h2'
  obtain ⟨vs, hl, hargs, rfl⟩ := srcEval_ctor_inv findSucc hcsS (by rw [hpS, hfS]; rfl) h3
  match vs, hl with
  | [v'], _ => exact ⟨v', rfl, hargs 0 _ _ rfl rfl⟩

theorem findZero : findDecl σ7.decls `Nat.zero = some (.ctorInfo (cvOf `Nat.zero)) := rfl
theorem cvFacts : ((cvOf `Nat.zero).cidx == 0 && (cvOf `Nat.succ).cidx == 1 &&
    (cvOf `Nat.zero).numParams == 0 && (cvOf `Nat.zero).numFields == 0) = true := by
  decide +kernel

theorem evZ : SrcEval σ7 C (.const `Nat.zero []) (.const `Nat.zero []) := by
  have hcf := cvFacts
  simp only [Bool.and_eq_true, beq_iff_eq] at hcf
  obtain ⟨⟨⟨-, -⟩, hzp⟩, hzf⟩ := hcf
  exact SrcEval.ctor (as := []) (vs := []) findZero (by rw [hzp, hzf]; rfl) rfl (by simp)

theorem minor0_subst (x a b : Expr) : substF (θ3 x a b) 0 minor0 = .app h1 b := by
  show Expr.app (substF (θ3 x a b) 0 h1) (substF (θ3 x a b) 0 (.fvar (u 2))) = _
  rw [subst3_2, substF_closed (M := h1) (fun q => rfl)]

/-- **The unfolding of `add` on numerals evaluates only to numerals.** -/
theorem add_numeral : ∀ (n : Nat) (a b : Expr), numVal a = n → NatShape a → NatShape b →
    ∀ v, SrcEval σ7 C (mkAppN (Pure.instLevels kA.levelParams [] preV) [a, b].toArray) v →
      NatShape v := by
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
  have hma := numeral_fixed (natOK7 C) ha _ hmv
  subst hma
  -- the `zero` alternative: `b`
  have hzero : ∀ alt, (asN.map (substF (θ3 mv mv b) 0))[1 + 1]? = some alt →
      SrcEval σ7 C alt v → NatShape v := by
    intro alt halt hev
    rw [List.getElem?_map, show asN[1 + 1]? = some minor0 from asN_zero] at halt
    cases halt
    rw [minor0_subst] at hev
    have hev' : SrcEval σ7 C (mkAppN h1 [b].toArray) v := hev
    have hb1 := srcEval_betaN (M := h1) [b] (by rw [hlh1]; simp)
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; exact numeral_fixed (natOK7 C) hb) v hev'
    have hb' : [b] = [Expr.fvar (u 2)].map (substF (θ3 mv mv b) 0) := by simp [subst3_2]
    rw [hb', ← substF_closed (M := h1) (fun q => rfl) (θ3 mv mv b) 0,
      ← substF_betaN_gen _ _ _ (by rw [hlh1]; decide), minor0_beta, subst3_2] at hb1
    rw [numeral_fixed (natOK7 C) hb _ hb1]
    exact hb
  -- the `succ` alternative at the field `x`
  have hsucc : ∀ x alt, NatShape x → numVal x < n →
      (asN.map (substF (θ3 mv mv b) 0))[1 + 2]? = some alt →
      SrcEval σ7 C (.app alt x) v → NatShape v := by
    intro x alt hx hlt halt hev
    rw [List.getElem?_map, show asN[1 + 2]? = some minor1 from asN_succ] at halt
    cases halt
    obtain ⟨v', rfl, hv'⟩ := add_step C hx hb hev
    obtain ⟨w, hw, hv''⟩ := add_call_inv C hx hv'
    rw [numeral_fixed (natOK7 C) hb _ hw] at hv''
    exact .succ (ih _ hlt x b rfl hx hb v' hv'')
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

/-- **`add` on a numeral and an argument whose values are numerals evaluates only to
numerals.** -/
theorem add_numeral_gen {a e v : Expr} (ha : NatShape a) (he : ∀ w, SrcEval σ7 C e w → NatShape w)
    (h : SrcEval σ7 C (mkAppN (.const `Front.Lcnf.Ex7.add []) [a, e].toArray) v) : NatShape v := by
  obtain ⟨w, hw, hv⟩ := add_call_inv C ha h
  exact add_numeral C _ a w rfl ha (he w hw) v hv

/-- The premise of `succV`: under results that are numerals at the number variables, the
recursive call evaluates only to numerals. -/
theorem callR_numeral : ∀ θ, ResSubst σ7 C θ →
    (∀ q ∈ [u 3, u 1, u 2], ∀ s, sfind θ q = some s → NatShape s) →
    ∀ v, SrcEval σ7 C (substF θ 0 callR) v → NatShape v := by
  intro θ _ hnum v h
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  simp only [callR, substF_mkAppN, substF_const, List.map_cons, List.map_nil] at h
  obtain ⟨vs, hl, hargs, -⟩ := srcEval_app_deltaRec_inv findA hdef hcs hat preA
    (by rw [har]; rfl) h
  have hval : ∀ q, q ∈ [u 3, u 1, u 2] → (∃ w, SrcEval σ7 C (substF θ 0 (.fvar q)) w) →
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
    exact add_numeral_gen C h3 (fun w hw => by rw [numeral_fixed (natOK7 C) h2 _ hw]; exact h2) h

theorem vSucc : VConv σ7 C (prog7 C).progS [u 3, u 1, u 2] R1
    (.const `Nat.succ [.const `Front.Lcnf.Ex7.add [.var (u 3), .var (u 2)]])
    (.app (.const `Nat.succ []) callR) :=
  VConv.succV (succOK7 C) (vRec C) (callR_numeral C)

/-- **The code of `add` implements its pre-definition at its parameters** (rules `conv`,
`natCases`, `let_` with the call strict under `Nat.succ`, `recCall`, `succV`). -/
theorem codeA : VCode σ7 C (prog7 C).progS [u 1, u 2] R0 [] [] E0 bodyA := by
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


/-! ### The code of `mul` -/

noncomputable def bodyM : Code .pure := match dM.value with | .code b => b | _ => .return default
noncomputable def csM : Cases .pure := match bodyM with | .cases c => c | _ => default
noncomputable def codeMZ : Code .pure :=
  match csM.alts.toList with | [.alt _ _ c _, _] => c | _ => .return default
noncomputable def codeMS : Code .pure :=
  match csM.alts.toList with | [_, .alt _ _ c _] => c | _ => .return default
noncomputable def m4 : LetDecl .pure := match codeMS with | .let d _ => d | _ => default
noncomputable def m5 : LetDecl .pure := match codeMS with | .let _ (.let d _) => d | _ => default

theorem bodyM_eq : bodyM = .cases csM := rfl
theorem codeMZ_eq : codeMZ = .return (u 2) := rfl
theorem codeMS_eq : codeMS = .let m4 (.let m5 (.return (u 5))) := rfl
theorem csM_discr : csM.discr = u 2 := rfl
theorem params_M : declParams dM = [u 1, u 2] := rfl
theorem fv_m4 : m4.fvarId = u 4 := rfl
theorem fv_m5 : m5.fvarId = u 5 := rfl
theorem altM_zero : altFor csM.alts.toList `Nat.zero = some ([], codeMZ) := rfl
theorem altM_succ : altFor csM.alts.toList `Nat.succ = some ([u 3], codeMS) := rfl
theorem altFor_M : ∀ k ps code, altFor csM.alts.toList k = some (ps, code) →
    (k = `Nat.zero ∧ ps = [] ∧ code = codeMZ) ∨ (k = `Nat.succ ∧ ps = [u 3] ∧ code = codeMS) := by
  intro k ps code h
  by_cases h1 : k = `Nat.zero
  · subst h1; rw [altM_zero] at h; cases h; exact .inl ⟨rfl, rfl, rfl⟩
  · by_cases h2 : k = `Nat.succ
    · subst h2; rw [altM_succ] at h; cases h; exact .inr ⟨rfl, rfl, rfl⟩
    · exfalso
      have e1 : (`Nat.zero == k) = false := by simpa using Ne.symm h1
      have e2 : (`Nat.succ == k) = false := by simpa using Ne.symm h2
      revert h
      show (((csM.alts.toList.findSome? fun
        | .alt n ps code _ => if n == k then some (ps.toList.map (·.fvarId), code) else none
        | _ => none).orElse fun _ => csM.alts.toList.findSome? fun
        | .default code => some ([], code)
        | _ => none) = some (ps, code)) → False
      have hl : csM.alts.toList.map (fun a => match a with | .alt n _ _ _ => some n | _ => none) =
        [some `Nat.zero, some `Nat.succ] := rfl
      cases hc : csM.alts.toList with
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

noncomputable def kMul : ConstantInfo :=
  match findDecl decls7 `Front.Lcnf.Ex7.mul with | some ci => ci | none => default
noncomputable def kMm : ConstantInfo :=
  match findDecl decls7 `Front.Lcnf.Ex7.mul.match_1 with | some ci => ci | none => default
noncomputable def vMm : Expr := match kMm with | .defnInfo v => v.value | _ => default

noncomputable def E0M : Expr :=
  betaN (Pure.instLevels kMul.levelParams [] preMul) [.fvar (u 1), .fvar (u 2)]
noncomputable def argsMm : List Expr :=
  match E0M with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem E0M_eq : E0M = mkAppN (.const `Front.Lcnf.Ex7.mul.match_1 [l1]) argsMm.toArray := rfl

noncomputable def E1M : Expr := betaN (Pure.instLevels kMm.levelParams [l1] vMm) argsMm
noncomputable def asNM : List Expr :=
  match E1M with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem E1M_eq : E1M = mkAppN (.const `Nat.casesOn [l1]) asNM.toArray := rfl

noncomputable def h1M : Expr := match argsMm with | [_, _, h, _] => h | _ => default
noncomputable def h2M : Expr := match argsMm with | [_, _, _, h] => h | _ => default
noncomputable def minor0M : Expr := .app h1M (.const `Unit.unit [])
noncomputable def minor1M : Expr := match asNM with | [_, _, _, m] => m | _ => default
theorem asNM_major : asNM[0 + 1 + 0]? = some (.fvar (u 2)) := rfl
theorem asNM_zero : asNM[0 + 1 + 0 + 1]? = some minor0M := rfl
theorem asNM_succ : asNM[0 + 1 + 0 + 2]? = some minor1M := rfl
theorem h1M_lam : h1M = (Ex3.lamOf h1M).toExpr := rfl
theorem h1M_body : (Ex3.lamOf h1M).b = .const `Nat.zero [] := rfl
theorem minor1M_beta : betaN minor1M [.fvar (u 3)] = mkAppN h2M [.fvar (u 3)].toArray := rfl

/-- The recursive call of `mul` on the field. -/
noncomputable def callM : Expr :=
  mkAppN (.const `Front.Lcnf.Ex7.mul []) [.fvar (u 1), .fvar (u 3)].toArray
/-- The call of `add` on the first parameter and the recursive call. -/
noncomputable def callAM : Expr :=
  mkAppN (.const `Front.Lcnf.Ex7.add []) [.fvar (u 1), callM].toArray
theorem E2M_eq : betaN h2M [.fvar (u 3)] = callAM := rfl

theorem findMul : findDecl σ7.decls `Front.Lcnf.Ex7.mul = some kMul := rfl
theorem preMul_eq : σ7.recPre? kMul = some preMul := rfl
theorem unfoldMm : σ7.unfold? `Front.Lcnf.Ex7.mul.match_1 = some (kMm, vMm) := rfl

theorem env_factsM : (kMul.isDefinition && (σ7.casesOn? `Front.Lcnf.Ex7.mul).isNone &&
    !σ7.isAtom `Front.Lcnf.Ex7.mul && lamArity preMul == 2 && kMul.levelParams.isEmpty &&
    argsMm.length == 4 && asNM.length == 4 && lamArity minor1M == 1 && lamArity h1M == 1 &&
    lamArity h2M == 1) = true := by
  decide +kernel

theorem arity_factsM : (lamArity (Pure.instLevels kMul.levelParams [] preMul) == 2 &&
    lamArity (Pure.instLevels kMm.levelParams [l1] vMm) == 4) = true := by decide +kernel

theorem argsMm_fixed : argsMm.all Ex3.fixedShape = true := by decide +kernel

theorem factsNM : (asNM.length == casesArity ivN) = true := by decide +kernel

section
variable (C : Expr → Expr → Prop)

/-! ### `mul` on numerals evaluates only to numerals -/

theorem minor1M_ext (x y a b : Expr) :
    substF (θ3 y a b) 0 minor1M = substF (θ3 x a b) 0 minor1M := by
  refine substF_ext _ 0 fun q hq => ?_
  have h3 : q ≠ u 3 := by
    rintro rfl
    exact absurd hq (by decide +kernel)
  have : (u 3 == q) = false := by simpa using Ne.symm h3
  simp [θ3, sfind, List.find?, this]

/-- A call of `mul` on numerals evaluates as its pre-definition on them. -/
theorem mul_call_inv {a b v : Expr} (ha : NatShape a) (hb : NatShape b)
    (h : SrcEval σ7 C (mkAppN (.const `Front.Lcnf.Ex7.mul []) [a, b].toArray) v) :
    SrcEval σ7 C (mkAppN (Pure.instLevels kMul.levelParams [] preMul) [a, b].toArray) v := by
  have hf := env_factsM
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  obtain ⟨vs, hl, hargs, hv⟩ := srcEval_app_deltaRec_inv findMul hdef hcs hat preMul_eq
    (by rw [har]; rfl) h
  have hvs : vs = [a, b] := eq_of_fixed (fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact numeral_fixed (natOK7 C) ha
    · exact numeral_fixed (natOK7 C) hb) hl hargs
  subst hvs
  exact hv

/-- The pre-definition of `mul` on numerals evaluates as the `Nat.casesOn` of its matcher. -/
theorem mul_unfold {a b v : Expr} (ha : NatShape a) (hb : NatShape b)
    (hv : SrcEval σ7 C (mkAppN (Pure.instLevels kMul.levelParams [] preMul) [a, b].toArray) v) :
    SrcEval σ7 C (mkAppN (.const `Nat.casesOn [l1]) (asNM.map (substF (θ3 b a b) 0)).toArray) v := by
  have hf := env_factsM
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hlM⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have ha2 := arity_factsM
  simp only [Bool.and_eq_true, beq_iff_eq] at ha2
  obtain ⟨hA2, hM4⟩ := ha2
  have h1 := srcEval_betaN (M := Pure.instLevels kMul.levelParams [] preMul) [a, b]
    (by rw [hA2]; simp) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact numeral_fixed (natOK7 C) ha
      · exact numeral_fixed (natOK7 C) hb) v hv
  have hab : [a, b] = [Expr.fvar (u 1), .fvar (u 2)].map (substF (θ3 b a b) 0) := by
    simp [subst3_1, subst3_2]
  rw [hab, ← substF_closed (M := Pure.instLevels kMul.levelParams [] preMul) (fun q => rfl)
    (θ3 b a b) 0, ← substF_betaN_gen _ _ _ (by rw [hA2]; decide)] at h1
  change SrcEval σ7 C (substF (θ3 b a b) 0 E0M) v at h1
  rw [E0M_eq, substF_mkAppN, substF_const] at h1
  obtain ⟨vs', hl', hargs', hv'⟩ := srcEval_app_delta unfoldMm _ (by rw [hM4]; simp [hlM]) v h1
  have hvs' : vs' = argsMm.map (substF (θ3 b a b) 0) := eq_of_fixed (fun e he => by
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact Ex3.fixedArg_of_shape (List.all_eq_true.mp argsMm_fixed e0 he0) _
      (res3 C hb ha hb)) hl' hargs'
  subst hvs'
  rw [← substF_closed (M := Pure.instLevels kMm.levelParams [l1] vMm) (fun q => rfl) (θ3 b a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hM4, hlM])] at hv'
  change SrcEval σ7 C (substF (θ3 b a b) 0 E1M) v at hv'
  rw [E1M_eq, substF_mkAppN, substF_const] at hv'
  exact hv'

/-- The `succ` alternative of `mul` at a numeral field `x`: `add a (mul a x)`. -/
theorem mul_step {x y a b v : Expr} (hx : NatShape x)
    (h : SrcEval σ7 C (.app (substF (θ3 y a b) 0 minor1M) x) v) :
    SrcEval σ7 C (mkAppN (.const `Front.Lcnf.Ex7.add [])
      [a, mkAppN (.const `Front.Lcnf.Ex7.mul []) [a, x].toArray].toArray) v := by
  have hf := env_factsM
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hl1⟩, -⟩, hlh2⟩ := hf
  rw [minor1M_ext x y a b] at h
  have h' : SrcEval σ7 C (mkAppN (substF (θ3 x a b) 0 minor1M) [x].toArray) v := h
  have hfx : ∀ e ∈ [x], SimIota.Fixed σ7 C e := fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; exact numeral_fixed (natOK7 C) hx
  have h1 := srcEval_betaN (M := substF (θ3 x a b) 0 minor1M) [x]
    (le_trans (by rw [hl1]; simp) (lamArity_substF _ minor1M 0)) hfx v h'
  have hx1 : [x] = [Expr.fvar (u 3)].map (substF (θ3 x a b) 0) := by simp [subst3_3]
  rw [hx1, ← substF_betaN_gen _ _ _ (by rw [hl1]; decide), minor1M_beta, substF_mkAppN] at h1
  rw [← hx1] at h1
  have h2 := srcEval_betaN (M := substF (θ3 x a b) 0 h2M) [x]
    (le_trans (by rw [hlh2]; simp) (lamArity_substF _ h2M 0)) hfx v h1
  rw [hx1, ← substF_betaN_gen _ _ _ (by rw [hlh2]; decide), E2M_eq] at h2
  simpa only [callAM, callM, substF_mkAppN, substF_const, List.map_cons, List.map_nil, subst3_3,
    subst3_1] using h2

/-- The `zero` alternative of `mul`: `Nat.zero`. -/
theorem mul_zero {v : Expr} (h : SrcEval σ7 C minor0M v) : v = .const `Nat.zero [] := by
  have h' : SrcEval σ7 C (.app (Expr.lam (Ex3.lamOf h1M).n (Ex3.lamOf h1M).A (Ex3.lamOf h1M).b
    (Ex3.lamOf h1M).bi) (.const `Unit.unit [])) v := h
  obtain ⟨s', -, hb⟩ := srcEval_app_lam_inv h'
  rw [h1M_body] at hb
  exact numeral_fixed (natOK7 C) .zero _ hb

theorem minor0M_subst (θ : List (FVarId × Expr)) : substF θ 0 minor0M = minor0M :=
  substF_closed (fun q => rfl) θ 0

/-- **`mul` on numerals evaluates only to numerals.** -/
theorem mul_numeral : ∀ (n : Nat) (a b : Expr), numVal b = n → NatShape a → NatShape b →
    ∀ v, SrcEval σ7 C (mkAppN (.const `Front.Lcnf.Ex7.mul []) [a, b].toArray) v → NatShape v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn ha hb v h
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  obtain ⟨⟨⟨-, hnN⟩, hsN⟩, hmN⟩ := hN
  have hlNM : asNM.length = casesArity ivN := by simpa using factsNM
  have hv := mul_unfold C ha hb (mul_call_inv C ha hb h)
  obtain ⟨m, mv, hm, hmv, hcase⟩ := srcEval_natCases_inv findCasesN casesN
    (by rw [List.length_map, hlNM]) hnN (fun l hl => by rw [hl] at hsN; simpa using hsN) hv
  rw [hmN, List.getElem?_map, show asNM[1]? = some (.fvar (u 2)) from asNM_major] at hm
  cases hm
  rw [subst3_2] at hmv
  have hmb := numeral_fixed (natOK7 C) hb _ hmv
  subst hmb
  have hzero : ∀ alt, (asNM.map (substF (θ3 mv a mv) 0))[1 + 1]? = some alt →
      SrcEval σ7 C alt v → NatShape v := by
    intro alt halt hev
    rw [List.getElem?_map, show asNM[1 + 1]? = some minor0M from asNM_zero] at halt
    cases halt
    rw [minor0M_subst] at hev
    rw [mul_zero C hev]
    exact .zero
  have hsucc : ∀ x alt, NatShape x → numVal x < n →
      (asNM.map (substF (θ3 mv a mv) 0))[1 + 2]? = some alt →
      SrcEval σ7 C (.app alt x) v → NatShape v := by
    intro x alt hx hlt halt hev
    rw [List.getElem?_map, show asNM[1 + 2]? = some minor1M from asNM_succ] at halt
    cases halt
    exact add_numeral_gen C ha (fun w hw => ih _ hlt a x rfl ha hx w hw) (mul_step C hx hev)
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
    cases hb with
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
    | @succ _ b' hb' =>
      obtain ⟨rfl, -, hpf⟩ := SimIota.mkAppN_inj (as := [b']) hmv
      have := hc.symm.trans findSucc; cases this
      rw [hs1] at hi; subst hi
      have hp0 : ps = [] := List.eq_nil_of_length_eq_zero (by rw [hps, hpS])
      subst hp0
      simp only [List.nil_append] at hpf
      subst hpf
      exact hsucc b' alt hb' (by rw [← hn]; simp [numVal]) (by rw [hmN] at halt; exact halt) hev

end

/-! ### The code of `mul`: the call of `add` on the recursive call -/

noncomputable def sM : RSelf :=
  ⟨`Front.Lcnf.Ex7.mul, [], Pure.instLevels kMul.levelParams [] preMul, declParams dM, [u 1, u 2], 1, [], []⟩
noncomputable def R0M : RCtx := ⟨some sM, [u 2], [], [], []⟩
noncomputable def R1M : RCtx := ⟨some sM, [u 2], [u 3], [], []⟩

section
variable (C : Expr → Expr → Prop)

/-- The kernel values of the recursive call are numerals (the premise `NumE` of the number
parameter of `add`). -/
theorem callM_numE : NumE σ7 C [u 3, u 1, u 2] callM := by
  intro θ _ hnum v h
  have hf := env_factsM
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  simp only [callM, substF_mkAppN, substF_const, List.map_cons, List.map_nil] at h
  obtain ⟨vs, hl, hargs, -⟩ := srcEval_app_deltaRec_inv findMul hdef hcs hat preMul_eq
    (by rw [har]; rfl) h
  have hval : ∀ q, q ∈ [u 3, u 1, u 2] → (∃ w, SrcEval σ7 C (substF θ 0 (.fvar q)) w) →
      ∃ s, substF θ 0 (.fvar q) = s ∧ NatShape s := by
    intro q hq ⟨w, hw⟩
    cases hs : sfind θ q with
    | none => rw [substF_fvar_none hs] at hw; exact (srcEval_fvar_inv hw).elim
    | some s => exact ⟨s, substF_fvar_some hs, hnum q hq s hs⟩
  match vs, hl with
  | [w1, w3], _ =>
    obtain ⟨s1, e1, h1⟩ := hval (u 1) (by simp) ⟨w1, hargs 0 _ _ rfl rfl⟩
    obtain ⟨s3, e3, h3⟩ := hval (u 3) (by simp) ⟨w3, hargs 1 _ _ rfl rfl⟩
    rw [e1, e3] at h
    exact mul_numeral C _ s1 s3 rfl h1 h3 v h

/-- The recursive call of `mul` on the field (rule `recCall`). -/
theorem vRecM : VConv σ7 C (prog7 C).progS [u 3, u 1, u 2] R1M
    (.const `Front.Lcnf.Ex7.mul [.var (u 1), .var (u 3)]) callM := by
  have hf := env_factsM
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  refine VConv.recCall (s := sM) (ci := kMul) (pre := preMul) (y := u 3) rfl rfl rfl
    (by simp [R1M]) ?_ findMul hdef hcs hat preMul_eq rfl (by rw [har]; rfl)
    (.cons .var (.cons .var .nil))
  intro q hq
  simp only [sM, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨0, .var (u 1), rfl, rfl, .inl (.var (by simp))⟩
  · exact ⟨1, .var (u 3), rfl, rfl, .inl (.var (by simp))⟩

/-- The call of `add` on the first parameter and the recursive call (rule `appRec`; the second
parameter of `add` is a number by `NumE`). -/
theorem vAddM : VConv σ7 C (prog7 C).progS [u 3, u 1, u 2] R1M
    (.const `Front.Lcnf.Ex7.add [.var (u 1), .const `Front.Lcnf.Ex7.mul [.var (u 1), .var (u 3)]])
    callAM := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have ha2 := arity_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at ha2
  refine VConv.appRec (Ng := [u 1, u 2]) (dg := dA) (body := bodyA) (ci := kA) (pre := preV)
    (p := u 1) (i := 0) ?_ rfl rfl findA hdef hcs hat preA rfl (by decide) (by rw [har]; rfl) ?_
    (by rw [params_A]; decide) (fun q => rfl) freshA ?_ (by rw [params_A]; rfl) (codeA C)
    (.cons .var (.cons (vRecM C) .nil))
  · show (progOfComps (findConst decls7) mulEx.lcnf_comps).withSucc.ctor? `Front.Lcnf.Ex7.add =
      none
    decide +kernel
  · rw [ha2.1]; rfl
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, .var (u 1), by rw [params_A]; rfl, rfl, .inl (.var (by simp))⟩
    · exact ⟨1, _, by rw [params_A]; rfl, rfl, .inr (.inl ⟨callM, rfl, callM_numE C⟩)⟩

/-- **The code of `mul` implements its pre-definition at its parameters** (rules `conv`,
`natCases` with the discriminant returned in the `zero` alternative, `recCall`, `appRec` of
`add` with `NumE`, `let_` with `StrictArg.deltaRec`). -/
theorem codeM : VCode σ7 C (prog7 C).progS [u 1, u 2] R0M [] [] E0M bodyM := by
  have hf := env_factsM
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hlM⟩, -⟩, hl1⟩, -⟩, hlh2⟩ := hf
  have hfA := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hfA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdefA, hcsA⟩, hatA⟩, harA⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hfA
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  obtain ⟨⟨⟨-, hnN⟩, hsN⟩, hmN⟩ := hN
  have hlNM : asNM.length = casesArity ivN := by simpa using factsNM
  refine VCode.conv (e' := E1M) ?_ ?_
  · rw [E0M_eq]
    exact conv_delta unfoldMm (by rw [hlM]; decide +kernel) (fun q => rfl)
      (fun a ha => Ex3.fixedArg_of_shape (List.all_eq_true.mp argsMm_fixed a ha))
  rw [E1M_eq, bodyM_eq]
  refine VCode.natCases (c := `Nat.casesOn) (us := [l1]) (as := asNM) (iv := ivN)
    (m := .fvar (u 2)) (minor0 := minor0M) (minor1 := minor1M) (y := u 3) findCasesN casesN hlNM
    hnN (fun l hl => by rw [hl] at hsN; simpa using hsN) (by rw [hmN]; exact asNM_major) ?_ ?_
    (by rw [hmN]; exact asNM_zero) (by rw [hmN]; exact asNM_succ) altM_zero altM_succ
    (by rw [hl1]) rfl rfl (fun _ _ _ hj => by simp at hj) ?_ ?_
  · rw [csM_discr]; exact VConv.var
  · rw [csM_discr]; exact .var (by simp)
  · -- `zero`: β on the unused `Unit` argument; the code returns the discriminant
    refine VCode.conv (e' := .const `Nat.zero []) (conv_beta_unused rfl) ?_
    rw [codeMZ_eq, csM_discr]
    refine VCode.ret ?_
    rw [look_cons_eq]
    exact VConv.nat .zero
  · -- `succ`: β on the field, the recursive call, `add` of the parameter and the call
    have hR : R0M.ext (.fvar (u 2)) [u 3] = R1M := rfl
    rw [hR, minor1M_beta]
    refine VCode.conv (e' := callAM) ?_ ?_
    · rw [← E2M_eq]
      refine conv_beta (by rw [hlh2]; decide) ?_
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; exact fixedArg_fvar _
    rw [codeMS_eq]
    refine VCode.let_ (e' := callM) (fun _ _ h => by cases h) ?_ ?_ ?_
    · exact vRecM C
    · exact letPre_of_strict (StrictArg.deltaRec (es := [.fvar (u 1), callM]) (us := []) findA
        hdefA hcsA hatA preA (by rw [harA]; rfl) (by simp) .refl)
    rw [fv_m4]
    refine VCode.let_ (e' := callAM) (fun _ _ h => by cases h) ?_ (letPre_of_strict .refl) ?_
    · exact vAddM C
    · refine VCode.ret ?_
      rw [fv_m5, look_cons_eq]
      exact vAddM C

end

theorem freshM : ∀ ws, LetFresh (bindParams [] (declParams dM) ws) bodyM := by
  intro ws
  rw [params_M, bodyM_eq]
  refine .cases ?_ ?_
  · intro k ps code h y hy
    rcases altFor_M k ps code h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · simp at hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy; rcases ws with _ | ⟨w, _ | ⟨w2, _⟩⟩ <;> rfl
  · intro k ps code h ws'
    rcases altFor_M k ps code h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [codeMZ_eq]; exact .ret
    · rw [codeMS_eq]
      refine .let_ ?_ fun _ => .let_ ?_ fun _ => .ret
      · rw [fv_m4]
        rcases ws with _ | ⟨w, _ | ⟨w2, _⟩⟩ <;> rcases ws' with _ | ⟨a, _⟩ <;> rfl
      · rw [fv_m5]
        rcases ws with _ | ⟨w, _ | ⟨w2, _⟩⟩ <;> rcases ws' with _ | ⟨a, _⟩ <;> rfl


section
variable (C : Expr → Expr → Prop)

/-- The call of `mul` on `1` and `1` (rule `appRec`, both parameters numbers). -/
theorem vCall : VConv σ7 C (prog7 C).progS [] RCtx.none
    (.const `Front.Lcnf.Ex7.mul [.lit (.nat 1), .lit (.nat 1)])
    (mkAppN (.const `Front.Lcnf.Ex7.mul []) [.lit (.natVal 1), .lit (.natVal 1)].toArray) := by
  have hf := env_factsM
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have ha2 := arity_factsM
  simp only [Bool.and_eq_true, beq_iff_eq] at ha2
  refine VConv.appRec (Ng := [u 1, u 2]) (dg := dM) (body := bodyM) (ci := kMul) (pre := preMul)
    (p := u 2) (i := 1) ?_ rfl rfl findMul hdef hcs hat preMul_eq rfl (by decide)
    (by rw [har]; rfl) ?_ (by rw [params_M]; decide) (fun q => rfl) freshM ?_
    (by rw [params_M]; rfl) (codeM C) (.cons (.nat (.lit 1)) (.cons (.nat (.lit 1)) .nil))
  · show (progOfComps (findConst decls7) mulEx.lcnf_comps).withSucc.ctor? `Front.Lcnf.Ex7.mul =
      none
    decide +kernel
  · rw [ha2.1]; rfl
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, .lit (.nat 1), by rw [params_M]; rfl, rfl, .inl (.lit 1)⟩
    · exact ⟨1, .lit (.nat 1), by rw [params_M]; rfl, rfl, .inl (.lit 1)⟩

/-- **The code of `mulEx` implements `mul 1 1`.** -/
theorem codeX : VCode σ7 C (prog7 C).progS [] RCtx.none [] []
    (Pure.instLevels kX.levelParams [] vX) bodyX := by
  rw [vX_eq, bodyX_eq]
  refine VCode.let_ (e' := .lit (.natVal 1)) (fun _ _ h => by cases h) (.nat (.lit 1)) ?_ ?_
  · intro θ ρ _ _ _; exact ⟨_, .lit⟩
  rw [fv_x1]
  refine VCode.let_ (e' := mkAppN (.const `Front.Lcnf.Ex7.mul [])
      [.lit (.natVal 1), .lit (.natVal 1)].toArray)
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

/-- **`LcnfHyp` of `mulEx`.** -/
theorem hyp7 (C : Expr → Expr → Prop) : LcnfHyp (prog7 C) where
  hdecls _ := rfl
  hwf := ctorsWF_of ctorsWF7
  hN := natOK7 C
  hcode := ⟨dX, bodyX, kX, vX, rfl, rfl, rfl, unfoldX, codeX C, freshX⟩

/-! ### The kernel evaluation of `mulEx` (for the trivial conversion) -/

theorem specialM : specialArity σ7 `Front.Lcnf.Ex7.add.match_1 = none := by decide +kernel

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
    (h : SrcEval σ7 Ex3.Ctriv (mkAppN (.const `Nat.casesOn [l1]) (nArgs k).toArray) v) :
    SrcEval σ7 Ex3.Ctriv
      (mkAppN (.const `Front.Lcnf.Ex7.add []) [.lit (.natVal k), .const `Nat.zero []].toArray) v := by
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
  · show SrcEval σ7 Ex3.Ctriv
      (mkAppN preV [.lit (.natVal k), .const `Nat.zero []].toArray) v
    rw [preV_lam]
    refine srcEval_mkAppN_lam (n := pP.n) (A := pP.A) (b := pP.b) (bi := pP.bi) _
      (by rw [preV_ar]; simp) (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact .lit
        · exact evZ Ex3.Ctriv) v ?_
    show SrcEval σ7 Ex3.Ctriv (betaN preV [.lit (.natVal k), .const `Nat.zero []]) v
    have hb : betaN preV [.lit (.natVal k), .const `Nat.zero []] =
        mkAppN (.const `Front.Lcnf.Ex7.add.match_1 [l1]) (mArgs k).toArray := rfl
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
theorem evAdd0 : SrcEval σ7 Ex3.Ctriv
    (mkAppN (.const `Front.Lcnf.Ex7.add []) [.lit (.natVal 0), .const `Nat.zero []].toArray)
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
  · show SrcEval σ7 Ex3.Ctriv (.const `Nat.zero []) (.const `Nat.zero [])
    exact evZ Ex3.Ctriv

/-- The step: `add (k + 1) Nat.zero` evaluates to `Nat.succ` of the value of `add k Nat.zero`. -/
theorem evAddS (k : Nat) {w : Expr}
    (hk : SrcEval σ7 Ex3.Ctriv
      (mkAppN (.const `Front.Lcnf.Ex7.add []) [.lit (.natVal k), .const `Nat.zero []].toArray) w) :
    SrcEval σ7 Ex3.Ctriv
      (mkAppN (.const `Front.Lcnf.Ex7.add []) [.lit (.natVal (k + 1)), .const `Nat.zero []].toArray)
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
      mkAppN (.const `Nat.succ []) [mkAppN (.const `Front.Lcnf.Ex7.add [])
        [.lit (.natVal k), .const `Nat.zero []].toArray].toArray := rfl
  rw [hB]
  refine SrcEval.ctor (as := [_]) (vs := [w]) findSucc (by rw [hpS, hfS]; rfl) rfl ?_
  intro i a v ha hv
  match i, ha, hv with
  | 0, ha, hv => cases ha; cases hv; exact hk

noncomputable def kU : ConstantInfo :=
  match findDecl decls7 `Unit.unit with | some ci => ci | none => default
noncomputable def vU : Expr := match kU with | .defnInfo v => v.value | _ => default
theorem unfoldU : σ7.unfold? `Unit.unit = some (kU, vU) := rfl
theorem vU_eq : Pure.instLevels kU.levelParams [] vU = .const `PUnit.unit [l1] := rfl

theorem evUnit : SrcEval σ7 Ex3.Ctriv (.const `Unit.unit []) (.const `PUnit.unit [l1]) := by
  refine .delta unfoldU ?_
  rw [vU_eq]
  have hc : findDecl σ7.decls `PUnit.unit = some (.ctorInfo (cvOf `PUnit.unit)) := rfl
  have h0 : (cvOf `PUnit.unit).numParams + (cvOf `PUnit.unit).numFields = 0 := by decide +kernel
  exact SrcEval.ctor (as := []) (vs := []) hc h0.symm rfl (by simp)

theorem specialMm : specialArity σ7 `Front.Lcnf.Ex7.mul.match_1 = none := by decide +kernel

/-- The matcher's arguments and the `Nat.casesOn` spine of `mul 1 k`. -/
noncomputable def mArgsM (k : Nat) : List Expr :=
  match betaN preMul [.lit (.natVal 1), .lit (.natVal k)] with
  | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
noncomputable def nArgsM (k : Nat) : List Expr :=
  match betaN (Pure.instLevels kMm.levelParams [l1] vMm) (mArgsM k) with
  | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []

noncomputable def pPM : Ex3.LamParts := Ex3.lamOf preMul
theorem preMul_lam : preMul = pPM.toExpr := rfl
theorem preMul_ar : lamArity (Expr.lam pPM.n pPM.A pPM.b pPM.bi) = 2 := by decide +kernel

/-- `mul 1 k` evaluates as the `Nat.casesOn` of its matcher. -/
theorem evCallM (k : Nat) {v : Expr}
    (h : SrcEval σ7 Ex3.Ctriv (mkAppN (.const `Nat.casesOn [l1]) (nArgsM k).toArray) v) :
    SrcEval σ7 Ex3.Ctriv
      (mkAppN (.const `Front.Lcnf.Ex7.mul []) [.lit (.natVal 1), .lit (.natVal k)].toArray) v := by
  have hf := env_factsM
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  refine SrcEval.deltaRec (as := [.lit (.natVal 1), .lit (.natVal k)])
    (vs := [.lit (.natVal 1), .lit (.natVal k)]) findMul hdef hcs hat
    rfl preMul_eq (by rw [har]; decide) (by rw [har]; rfl) rfl (fun i a w ha hw => ?_) trivial ?_
  · match i, ha, hw with
    | 0, ha, hw => cases ha; cases hw; exact .lit
    | 1, ha, hw => cases ha; cases hw; exact .lit
  · show SrcEval σ7 Ex3.Ctriv
      (mkAppN preMul [.lit (.natVal 1), .lit (.natVal k)].toArray) v
    rw [preMul_lam]
    refine srcEval_mkAppN_lam (n := pPM.n) (A := pPM.A) (b := pPM.b) (bi := pPM.bi) _
      (by rw [preMul_ar]; simp) (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> exact .lit) v ?_
    show SrcEval σ7 Ex3.Ctriv (betaN preMul [.lit (.natVal 1), .lit (.natVal k)]) v
    have hb : betaN preMul [.lit (.natVal 1), .lit (.natVal k)] =
        mkAppN (.const `Front.Lcnf.Ex7.mul.match_1 [l1]) (mArgsM k).toArray := rfl
    rw [hb]
    have hm : mArgsM k = [(Ex3.lamOf (mArgsM k)[0]!).toExpr, .lit (.natVal k),
        (Ex3.lamOf (mArgsM k)[2]!).toExpr, (Ex3.lamOf (mArgsM k)[3]!).toExpr] := rfl
    have hlm : (mArgsM k).length ≤ lamArity (Pure.instLevels kMm.levelParams [l1] vMm) := by
      have : lamArity (Pure.instLevels kMm.levelParams [l1] vMm) = 4 := by decide +kernel
      rw [this, hm]; simp
    refine srcEval_mkAppN_delta unfoldMm specialMm (mArgsM k) hlm ?_ v ?_
    · intro f hf
      rw [hm] at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact .atom trivial
      · exact .lit
      · exact .atom trivial
      · exact .atom trivial
    · have hc : betaN (Pure.instLevels kMm.levelParams [l1] vMm) (mArgsM k) =
          mkAppN (.const `Nat.casesOn [l1]) (nArgsM k).toArray := rfl
      rw [hc]; exact h

theorem factsNMk (k : Nat) : (nArgsM k).length = casesArity ivN := by
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  rw [← hN.1.1.1]; rfl

/-- `mul 1 0` evaluates to `Nat.zero`. -/
theorem evMul0 : SrcEval σ7 Ex3.Ctriv
    (mkAppN (.const `Front.Lcnf.Ex7.mul []) [.lit (.natVal 1), .lit (.natVal 0)].toArray)
    (.const `Nat.zero []) := by
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  refine evCallM 0 ?_
  refine SrcEval.casesLitZero (iv := ivN) (m := .lit (.natVal 0))
    (alt := .app (Ex3.lamOf ((nArgsM 0)[2]!.appFn!)).toExpr (.const `Unit.unit []))
    casesN hN.1.1.2 (factsNMk 0) (by rw [hN.2]; rfl) .lit (by rw [hN.2]; rfl) ?_
  refine SrcEval.beta (n := (Ex3.lamOf ((nArgsM 0)[2]!.appFn!)).n)
    (A := (Ex3.lamOf ((nArgsM 0)[2]!.appFn!)).A) (b := (Ex3.lamOf ((nArgsM 0)[2]!.appFn!)).b)
    (bi := (Ex3.lamOf ((nArgsM 0)[2]!.appFn!)).bi) ?_ (.atom trivial) evUnit ?_
  · rintro ⟨c, us, ar, hfn, -, -⟩; cases hfn
  · show SrcEval σ7 Ex3.Ctriv (.const `Nat.zero []) (.const `Nat.zero [])
    exact evZ Ex3.Ctriv

/-- `add 1 (mul 1 0)` evaluates to `Nat.succ Nat.zero`. -/
theorem evAddMul : SrcEval σ7 Ex3.Ctriv
    (mkAppN (.const `Front.Lcnf.Ex7.add []) [.lit (.natVal 1),
      mkAppN (.const `Front.Lcnf.Ex7.mul []) [.lit (.natVal 1), .lit (.natVal 0)].toArray].toArray)
    (.app (.const `Nat.succ []) (.const `Nat.zero [])) := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  obtain ⟨w, hw, hpre⟩ := add_call_inv Ex3.Ctriv (.lit 1) (evAddS 0 evAdd0)
  rw [numeral_fixed (natOK7 Ex3.Ctriv) .zero _ hw] at hpre
  refine SrcEval.deltaRec (as := [.lit (.natVal 1), _])
    (vs := [.lit (.natVal 1), .const `Nat.zero []]) findA hdef hcs hat
    rfl preA (by rw [har]; decide) (by rw [har]; rfl) rfl (fun i a w ha hw => ?_) trivial hpre
  match i, ha, hw with
  | 0, ha, hw => cases ha; cases hw; exact .lit
  | 1, ha, hw => cases ha; cases hw; exact evMul0

/-- `mul 1 1` evaluates to `Nat.succ Nat.zero`. -/
theorem evMul1 : SrcEval σ7 Ex3.Ctriv
    (mkAppN (.const `Front.Lcnf.Ex7.mul []) [.lit (.natVal 1), .lit (.natVal 1)].toArray)
    (.app (.const `Nat.succ []) (.const `Nat.zero [])) := by
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  refine evCallM 1 ?_
  refine SrcEval.casesLitSucc (iv := ivN) (m := .lit (.natVal 1)) (alt := (nArgsM 1)[3]!)
    casesN hN.1.1.2 (factsNMk _) (by rw [hN.2]; rfl) .lit (by rw [hN.2]; rfl) ?_
  have hm1 : (nArgsM 1)[3]! = (Ex3.lamOf (nArgsM 1)[3]!).toExpr := rfl
  rw [hm1]
  refine SrcEval.beta (n := (Ex3.lamOf (nArgsM 1)[3]!).n) (A := (Ex3.lamOf (nArgsM 1)[3]!).A)
    (b := (Ex3.lamOf (nArgsM 1)[3]!).b) (bi := (Ex3.lamOf (nArgsM 1)[3]!).bi) ?_
    (.atom trivial) .lit ?_
  · rintro ⟨c, us, ar, hfn, -, -⟩; cases hfn
  have hh : (Ex3.lamOf (nArgsM 1)[3]!).b.instantiate1' (.lit (.natVal 0)) =
      .app (Ex3.lamOf (mArgsM 1)[3]!).toExpr (.lit (.natVal 0)) := rfl
  rw [hh]
  refine SrcEval.beta (n := (Ex3.lamOf (mArgsM 1)[3]!).n) (A := (Ex3.lamOf (mArgsM 1)[3]!).A)
    (b := (Ex3.lamOf (mArgsM 1)[3]!).b) (bi := (Ex3.lamOf (mArgsM 1)[3]!).bi) ?_
    (.atom trivial) .lit ?_
  · rintro ⟨c, us, ar, hfn, -, -⟩; cases hfn
  have hb : (Ex3.lamOf (mArgsM 1)[3]!).b.instantiate1' (.lit (.natVal 0)) =
      mkAppN (.const `Front.Lcnf.Ex7.add []) [.lit (.natVal 1),
        mkAppN (.const `Front.Lcnf.Ex7.mul []) [.lit (.natVal 1), .lit (.natVal 0)].toArray].toArray :=
    rfl
  rw [hb]
  exact evAddMul

/-- The kernel semantics evaluates `mulEx` to `Nat.succ Nat.zero`. -/
theorem ev7 : SrcEval σ7 Ex3.Ctriv (.const `Front.Lcnf.Ex7.mulEx [])
    (.app (.const `Nat.succ []) (.const `Nat.zero [])) :=
  .delta unfoldX (by rw [vX_eq]; exact evMul1)

/-! ### The front -/

noncomputable def src7 (C : Expr → Expr → Prop) : LeanLcnf.Prog := ⟨prog7 C, hyp7 C⟩

theorem foZero7 : Ex.foCtorB σ7 `Nat.zero 0 0 = true := by decide +kernel
theorem foSucc7 : Ex.foCtorB σ7 `Nat.succ 0 1 = true := by decide +kernel

theorem fo7 : FirstOrderValue σ7 (.app (.const `Nat.succ []) (.const `Nat.zero [])) := by
  have h0 : FirstOrderValue σ7 (.const `Nat.zero []) :=
    Ex.firstOrder_ctor (us := []) (as := []) foZero7 rfl (by simp)
  exact Ex.firstOrder_ctor (us := []) (as := [.const `Nat.zero []]) foSucc7 rfl (by simpa using h0)

/-- **The LCNF front on `mulEx`** (trivial conversion): for every result of the translation, the
λ□ program evaluates, with the builtins realized (`natRealizer`), to the reading of the kernel
value `Nat.succ Nat.zero`. The code of `mul` passes the result of its recursive call to `add`
(`NumE`, discharged by `mul_numeral`). -/
theorem front7_run {q : LBoxPT.Prog} (hq : lcnfFront.compile (src7 Ex3.Ctriv) = .ok q) :
    ∃ w, LBoxPT.Eval q w ∧
      w = srcErase σ7 (.app (.const `Nat.succ []) (.const `Nat.zero [])) [] :=
  lcnfFront.correct (p := src7 Ex3.Ctriv) (check7 Ex3.Ctriv) hq ⟨ev7, fo7⟩

-- The translation of `pc7` returns `lenv0` and `main0` (an execution).
run_meta do
  let f := `Front.Lcnf.Ex7.mulEx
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

end Front.Lcnf.Ex7
