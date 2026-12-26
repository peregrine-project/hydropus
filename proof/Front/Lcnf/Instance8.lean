import Front.Lcnf.Instance7
import LcnfProof.Keq.Numeral

/-!
# The LCNF front on arithmetic by structural recursion

`addEx := add 2 Nat.zero`, with `add` the addition of `LcnfProof/Keq/Perf/Prelude.lean`,
restated here. The code of `add` is a `cases` on its first parameter (rule `natCases`);
in the `succ` alternative it binds the recursive call (`recCall`) and returns `Nat.succ` of it
(`VConv.succV`). The premise of `succV`, that the kernel value of the recursive call is a numeral,
is `add_numeral`: `add` applied to numerals evaluates only to numerals.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline

namespace Front.Lcnf.Ex8

/-- Addition by structural recursion on the first argument. -/
def add : Nat → Nat → Nat
  | .zero,   m => m
  | .succ n, m => .succ (add n m)

/-- Multiplication by structural recursion on the second argument. -/
def mul (n : Nat) : Nat → Nat
  | .zero   => .zero
  | .succ m => add n (mul n m)

/-- Truncated subtraction. -/
def sub : Nat → Nat → Nat
  | n,       .zero   => n
  | .zero,   .succ _ => .zero
  | .succ n, .succ m => sub n m

/-- Exponentiation by structural recursion on the exponent. -/
def pow (b : Nat) : Nat → Nat
  | .zero   => .succ .zero
  | .succ e => mul (pow b e) b

/-- The benchmark program `Arith`. -/
def benchArith (n : Nat) : Nat :=
  pow (nat_lit 2) (add (sub (mul (nat_lit 3) n) n) (nat_lit 3))

/-- The program. -/
def arithEx : Nat := benchArith (nat_lit 0)

end Front.Lcnf.Ex8

#erase_lcnf_certify Front.Lcnf.Ex8.arithEx

namespace Front.Lcnf.Ex8

/-- The kernel declarations of `add`, `addEx`, `add.match_1`, `add._unsafe_rec`, `Nat.casesOn`,
`Nat.rec`. -/
def kdecls : List ConstantInfo := [
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex8.add,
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
                     (Lean.Expr.const `Front.Lcnf.Ex8.add._f []))
                   (Lean.Expr.bvar 0))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.regular 1,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex8.add] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex8.mul,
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
                   (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex8.mul._f []) (Lean.Expr.bvar 1)))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.regular 2,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex8.mul] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex8.add.match_1,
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
    all := [`Front.Lcnf.Ex8.add.match_1] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex8.mul.match_1,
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
    all := [`Front.Lcnf.Ex8.mul.match_1] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex8.add._unsafe_rec,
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
                           (Lean.Expr.const `Front.Lcnf.Ex8.add.match_1 [Lean.Level.succ (Lean.Level.zero)])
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
                           (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex8.add._unsafe_rec []) (Lean.Expr.bvar 1))
                           (Lean.Expr.bvar 0)))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default)))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.opaque,
    safety := Lean.DefinitionSafety.partial,
    all := [`Front.Lcnf.Ex8.add._unsafe_rec] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex8.mul._unsafe_rec,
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
                         (Lean.Expr.const `Front.Lcnf.Ex8.mul.match_1 [Lean.Level.succ (Lean.Level.zero)])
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
                       (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex8.add []) (Lean.Expr.bvar 2))
                       (Lean.Expr.app
                         (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex8.mul._unsafe_rec []) (Lean.Expr.bvar 2))
                         (Lean.Expr.bvar 0)))
                     (Lean.BinderInfo.default)))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.opaque,
    safety := Lean.DefinitionSafety.partial,
    all := [`Front.Lcnf.Ex8.mul._unsafe_rec] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex8.sub,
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
               (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 462884191) "_hygCtx") "_hyg") 7)
               (Lean.Expr.const `Nat [])
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 462884191) "_hygCtx") "_hyg") 8)
                 (Lean.Expr.const `Nat [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.const `Nat.brecOn [Lean.Level.succ (Lean.Level.zero)])
                         (Lean.Expr.lam
                           (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 462884191) "_hygCtx") "_hyg") 7)
                           (Lean.Expr.const `Nat [])
                           (Lean.Expr.forallE
                             (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 462884191) "_hygCtx") "_hyg") 8)
                             (Lean.Expr.const `Nat [])
                             (Lean.Expr.const `Nat [])
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default)))
                       (Lean.Expr.bvar 1))
                     (Lean.Expr.const `Front.Lcnf.Ex8.sub._f []))
                   (Lean.Expr.bvar 0))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.regular 1,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex8.sub] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex8.sub.match_1,
                       levelParams := [`u_1],
                       type := Lean.Expr.forallE
                                 `motive
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 462884191) "_hygCtx") 7) "_stdin") 462884191) "_hygCtx") "_hyg") 26)
                                   (Lean.Expr.const `Nat [])
                                   (Lean.Expr.forallE
                                     (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 462884191) "_hygCtx") 8) "_stdin") 462884191) "_hygCtx") "_hyg") 29)
                                     (Lean.Expr.const `Nat [])
                                     (Lean.Expr.sort (Lean.Level.param `u_1))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default))
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 462884191) "_hygCtx") 7) "_stdin") 462884191) "_hygCtx") "_hyg") 26)
                                   (Lean.Expr.const `Nat [])
                                   (Lean.Expr.forallE
                                     (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 462884191) "_hygCtx") 8) "_stdin") 462884191) "_hygCtx") "_hyg") 29)
                                     (Lean.Expr.const `Nat [])
                                     (Lean.Expr.forallE
                                       `h_1
                                       (Lean.Expr.forallE
                                         `n
                                         (Lean.Expr.const `Nat [])
                                         (Lean.Expr.app
                                           (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0))
                                           (Lean.Expr.const `Nat.zero []))
                                         (Lean.BinderInfo.default))
                                       (Lean.Expr.forallE
                                         `h_2
                                         (Lean.Expr.forallE
                                           (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `n.«_@»._stdin 462884191) "_hygCtx") "_hyg") 44)
                                           (Lean.Expr.const `Nat [])
                                           (Lean.Expr.app
                                             (Lean.Expr.app (Lean.Expr.bvar 4) (Lean.Expr.const `Nat.zero []))
                                             (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 0)))
                                           (Lean.BinderInfo.default))
                                         (Lean.Expr.forallE
                                           `h_3
                                           (Lean.Expr.forallE
                                             `n
                                             (Lean.Expr.const `Nat [])
                                             (Lean.Expr.forallE
                                               `m
                                               (Lean.Expr.const `Nat [])
                                               (Lean.Expr.app
                                                 (Lean.Expr.app
                                                   (Lean.Expr.bvar 6)
                                                   (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 1)))
                                                 (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 0)))
                                               (Lean.BinderInfo.default))
                                             (Lean.BinderInfo.default))
                                           (Lean.Expr.app
                                             (Lean.Expr.app (Lean.Expr.bvar 5) (Lean.Expr.bvar 4))
                                             (Lean.Expr.bvar 3))
                                           (Lean.BinderInfo.default))
                                         (Lean.BinderInfo.default))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               `motive
               (Lean.Expr.forallE
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 462884191) "_hygCtx") 7) "_stdin") 462884191) "_hygCtx") "_hyg") 26)
                 (Lean.Expr.const `Nat [])
                 (Lean.Expr.forallE
                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 462884191) "_hygCtx") 8) "_stdin") 462884191) "_hygCtx") "_hyg") 29)
                   (Lean.Expr.const `Nat [])
                   (Lean.Expr.sort (Lean.Level.param `u_1))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.default))
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 462884191) "_hygCtx") 7) "_stdin") 462884191) "_hygCtx") "_hyg") 26)
                 (Lean.Expr.const `Nat [])
                 (Lean.Expr.lam
                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 462884191) "_hygCtx") 8) "_stdin") 462884191) "_hygCtx") "_hyg") 29)
                   (Lean.Expr.const `Nat [])
                   (Lean.Expr.lam
                     `h_1
                     (Lean.Expr.forallE
                       `n
                       (Lean.Expr.const `Nat [])
                       (Lean.Expr.app
                         (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0))
                         (Lean.Expr.const `Nat.zero []))
                       (Lean.BinderInfo.default))
                     (Lean.Expr.lam
                       `h_2
                       (Lean.Expr.forallE
                         (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `n.«_@»._stdin 462884191) "_hygCtx") "_hyg") 44)
                         (Lean.Expr.const `Nat [])
                         (Lean.Expr.app
                           (Lean.Expr.app (Lean.Expr.bvar 4) (Lean.Expr.const `Nat.zero []))
                           (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 0)))
                         (Lean.BinderInfo.default))
                       (Lean.Expr.lam
                         `h_3
                         (Lean.Expr.forallE
                           `n
                           (Lean.Expr.const `Nat [])
                           (Lean.Expr.forallE
                             `m
                             (Lean.Expr.const `Nat [])
                             (Lean.Expr.app
                               (Lean.Expr.app
                                 (Lean.Expr.bvar 6)
                                 (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 1)))
                               (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 0)))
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
                                     (Lean.Expr.app (Lean.Expr.bvar 6) (Lean.Expr.bvar 5))
                                     (Lean.Expr.bvar 0))
                                   (Lean.BinderInfo.default)))
                               (Lean.Expr.bvar 3))
                             (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.bvar 4)))
                           (Lean.Expr.lam
                             (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `n.«_@»._stdin 462884191) "_hygCtx") "_hyg") 61)
                             (Lean.Expr.const `Nat [])
                             (Lean.Expr.app
                               (Lean.Expr.app
                                 (Lean.Expr.app
                                   (Lean.Expr.app
                                     (Lean.Expr.const `Nat.casesOn [Lean.Level.param `u_1])
                                     (Lean.Expr.lam
                                       `x
                                       (Lean.Expr.const `Nat [])
                                       (Lean.Expr.app
                                         (Lean.Expr.app (Lean.Expr.bvar 7) (Lean.Expr.bvar 0))
                                         (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.bvar 1)))
                                       (Lean.BinderInfo.default)))
                                   (Lean.Expr.bvar 5))
                                 (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.bvar 0)))
                               (Lean.Expr.lam
                                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `n.«_@»._stdin 462884191) "_hygCtx") "_hyg") 62)
                                 (Lean.Expr.const `Nat [])
                                 (Lean.Expr.app
                                   (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.bvar 0))
                                   (Lean.Expr.bvar 1))
                                 (Lean.BinderInfo.default)))
                             (Lean.BinderInfo.default)))
                         (Lean.BinderInfo.default))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.abbrev,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex8.sub.match_1] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex8.sub._unsafe_rec,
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
               (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 462884191) "_hygCtx") "_hyg") 7)
               (Lean.Expr.const `Nat [])
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 462884191) "_hygCtx") "_hyg") 8)
                 (Lean.Expr.const `Nat [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.const `Front.Lcnf.Ex8.sub.match_1 [Lean.Level.succ (Lean.Level.zero)])
                             (Lean.Expr.lam
                               (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 462884191) "_hygCtx") 7) "_stdin") 462884191) "_hygCtx") "_hyg") 26)
                               (Lean.Expr.const `Nat [])
                               (Lean.Expr.lam
                                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 462884191) "_hygCtx") 8) "_stdin") 462884191) "_hygCtx") "_hyg") 29)
                                 (Lean.Expr.const `Nat [])
                                 (Lean.Expr.const `Nat [])
                                 (Lean.BinderInfo.default))
                               (Lean.BinderInfo.default)))
                           (Lean.Expr.bvar 1))
                         (Lean.Expr.bvar 0))
                       (Lean.Expr.lam `n (Lean.Expr.const `Nat []) (Lean.Expr.bvar 0) (Lean.BinderInfo.default)))
                     (Lean.Expr.lam
                       (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `n.«_@»._stdin 462884191) "_hygCtx") "_hyg") 44)
                       (Lean.Expr.const `Nat [])
                       (Lean.Expr.const `Nat.zero [])
                       (Lean.BinderInfo.default)))
                   (Lean.Expr.lam
                     `n
                     (Lean.Expr.const `Nat [])
                     (Lean.Expr.lam
                       `m
                       (Lean.Expr.const `Nat [])
                       (Lean.Expr.app
                         (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex8.sub._unsafe_rec []) (Lean.Expr.bvar 1))
                         (Lean.Expr.bvar 0))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default)))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.opaque,
    safety := Lean.DefinitionSafety.partial,
    all := [`Front.Lcnf.Ex8.sub._unsafe_rec] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex8.pow,
                       levelParams := [],
                       type := Lean.Expr.forallE
                                 `b
                                 (Lean.Expr.const `Nat [])
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                   (Lean.Expr.const `Nat [])
                                   (Lean.Expr.const `Nat [])
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               `b
               (Lean.Expr.const `Nat [])
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 427477602) "_hygCtx") "_hyg") 6)
                 (Lean.Expr.const `Nat [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.const `Nat.brecOn [Lean.Level.succ (Lean.Level.zero)])
                       (Lean.Expr.lam
                         (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 427477602) "_hygCtx") "_hyg") 6)
                         (Lean.Expr.const `Nat [])
                         (Lean.Expr.const `Nat [])
                         (Lean.BinderInfo.default)))
                     (Lean.Expr.bvar 0))
                   (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex8.pow._f []) (Lean.Expr.bvar 1)))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.regular 3,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex8.pow] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex8.pow._unsafe_rec,
                       levelParams := [],
                       type := Lean.Expr.forallE
                                 `b
                                 (Lean.Expr.const `Nat [])
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                   (Lean.Expr.const `Nat [])
                                   (Lean.Expr.const `Nat [])
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               `b
               (Lean.Expr.const `Nat [])
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 427477602) "_hygCtx") "_hyg") 6)
                 (Lean.Expr.const `Nat [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.const `Front.Lcnf.Ex8.mul.match_1 [Lean.Level.succ (Lean.Level.zero)])
                         (Lean.Expr.lam
                           (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 427477602) "_hygCtx") 6) "_stdin") 427477602) "_hygCtx") "_hyg") 17)
                           (Lean.Expr.const `Nat [])
                           (Lean.Expr.const `Nat [])
                           (Lean.BinderInfo.default)))
                       (Lean.Expr.bvar 0))
                     (Lean.Expr.lam
                       `_
                       (Lean.Expr.const `Unit [])
                       (Lean.Expr.app (Lean.Expr.const `Nat.succ []) (Lean.Expr.const `Nat.zero []))
                       (Lean.BinderInfo.default)))
                   (Lean.Expr.lam
                     `e
                     (Lean.Expr.const `Nat [])
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.const `Front.Lcnf.Ex8.mul [])
                         (Lean.Expr.app
                           (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex8.pow._unsafe_rec []) (Lean.Expr.bvar 2))
                           (Lean.Expr.bvar 0)))
                       (Lean.Expr.bvar 2))
                     (Lean.BinderInfo.default)))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.opaque,
    safety := Lean.DefinitionSafety.partial,
    all := [`Front.Lcnf.Ex8.pow._unsafe_rec] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex8.benchArith,
                       levelParams := [],
                       type := Lean.Expr.forallE
                                 `n
                                 (Lean.Expr.const `Nat [])
                                 (Lean.Expr.const `Nat [])
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               `n
               (Lean.Expr.const `Nat [])
               (Lean.Expr.app
                 (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex8.pow []) (Lean.Expr.lit (Lean.Literal.natVal 2)))
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.const `Front.Lcnf.Ex8.add [])
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.const `Front.Lcnf.Ex8.sub [])
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.const `Front.Lcnf.Ex8.mul [])
                             (Lean.Expr.lit (Lean.Literal.natVal 3)))
                           (Lean.Expr.bvar 0)))
                       (Lean.Expr.bvar 0)))
                   (Lean.Expr.lit (Lean.Literal.natVal 3))))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.regular 4,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex8.benchArith] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex8.arithEx, levelParams := [], type := Lean.Expr.const `Nat [] },
    value := Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex8.benchArith []) (Lean.Expr.lit (Lean.Literal.natVal 0)),
    hints := Lean.ReducibilityHints.regular 5,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex8.arithEx] },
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


noncomputable def decls8 : List ConstantInfo := arithEx.lcnf_decls ++ kdecls

/-- The compiled pre-definition of `add`. -/
noncomputable def preV : Expr :=
  match findDecl decls8 `Front.Lcnf.Ex8.add._unsafe_rec with
  | some (.defnInfo d) => renameUnsafeRec d.value
  | _ => default

/-- The compiled pre-definition of `mul`. -/
noncomputable def preMul : Expr :=
  match findDecl decls8 `Front.Lcnf.Ex8.mul._unsafe_rec with
  | some (.defnInfo d) => renameUnsafeRec d.value
  | _ => default

/-- The compiled pre-definitions of `pow` and `sub`. -/
noncomputable def preP : Expr :=
  match findDecl decls8 `Front.Lcnf.Ex8.pow._unsafe_rec with
  | some (.defnInfo d) => renameUnsafeRec d.value
  | _ => default
noncomputable def preS : Expr :=
  match findDecl decls8 `Front.Lcnf.Ex8.sub._unsafe_rec with
  | some (.defnInfo d) => renameUnsafeRec d.value
  | _ => default

noncomputable def recPre8 (ci : ConstantInfo) : Option Expr :=
  if ci.name == `Front.Lcnf.Ex8.add then some preV
  else if ci.name == `Front.Lcnf.Ex8.mul then some preMul
  else if ci.name == `Front.Lcnf.Ex8.pow then some preP
  else if ci.name == `Front.Lcnf.Ex8.sub then some preS else none

noncomputable def pc8 : PureCtx := { decls := decls8, view := viewOf decls8 arithEx.lcnf_externs }

noncomputable def σ8 : EvalEnv := ⟨decls8, fun _ => false, recPre8⟩

noncomputable def prog8 (C : Expr → Expr → Prop) : LcnfProg :=
  ⟨σ8, C, pc8, arithEx.lcnf_comps, `Front.Lcnf.Ex8.arithEx, 100⟩

theorem check0 : lcnfCheckD pc8 arithEx.lcnf_comps `Front.Lcnf.Ex8.arithEx 100 = true := by
  decide +kernel

theorem check8 (C : Expr → Expr → Prop) : lcnfCheck (prog8 C) = true := check0

/-- The λ□ program of `addEx`. -/
def lenv0 : GlobalDeclarations :=
  [({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex8", id := "arithEx" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.letIn
                      (BinderName.named "_x.1")
                      (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000000#63⟩)
                      (LBTerm.letIn
                        (BinderName.named "_x.2")
                        (LBTerm.app
                          (LBTerm.const
                            { mp := ModPath.MPdot
                                      (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf")
                                      "Ex8",
                              id := "benchArith" })
                          (LBTerm.bvar 0))
                        (LBTerm.bvar 0))) }),
   ({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex8", id := "benchArith" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.lambda
                      (BinderName.named "n")
                      (LBTerm.letIn
                        (BinderName.named "_x.1")
                        (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000002#63⟩)
                        (LBTerm.letIn
                          (BinderName.named "_x.2")
                          (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000003#63⟩)
                          (LBTerm.letIn
                            (BinderName.named "_x.3")
                            (LBTerm.app
                              (LBTerm.app
                                (LBTerm.const
                                  { mp := ModPath.MPdot
                                            (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf")
                                            "Ex8",
                                    id := "mul" })
                                (LBTerm.bvar 0))
                              (LBTerm.bvar 2))
                            (LBTerm.letIn
                              (BinderName.named "_x.4")
                              (LBTerm.app
                                (LBTerm.app
                                  (LBTerm.const
                                    { mp := ModPath.MPdot
                                              (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf")
                                              "Ex8",
                                      id := "sub" })
                                  (LBTerm.bvar 0))
                                (LBTerm.bvar 3))
                              (LBTerm.letIn
                                (BinderName.named "_x.5")
                                (LBTerm.app
                                  (LBTerm.app
                                    (LBTerm.const
                                      { mp := ModPath.MPdot
                                                (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf")
                                                "Ex8",
                                        id := "add" })
                                    (LBTerm.bvar 0))
                                  (LBTerm.bvar 2))
                                (LBTerm.letIn
                                  (BinderName.named "_x.6")
                                  (LBTerm.app
                                    (LBTerm.app
                                      (LBTerm.const
                                        { mp := ModPath.MPdot
                                                  (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf")
                                                  "Ex8",
                                          id := "pow" })
                                      (LBTerm.bvar 4))
                                    (LBTerm.bvar 0))
                                  (LBTerm.bvar 0)))))))) }),
   ({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex8", id := "sub" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.fix
                      [{ name := BinderName.named "Front.Lcnf.Ex8.sub",
                         body := LBTerm.lambda
                                   (BinderName.named "x.1")
                                   (LBTerm.lambda
                                     (BinderName.named "x.2")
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
                                               (LBTerm.const
                                                 { mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "sub" })
                                               (LBTerm.bvar 0))
                                             (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000001#63⟩))
                                           (LBTerm.case
                                             ({ mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 },
                                              0)
                                             (LBTerm.app
                                               (LBTerm.app
                                                 (LBTerm.const
                                                   { mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "beq" })
                                                 (LBTerm.bvar 2))
                                               (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000000#63⟩))
                                             [([],
                                               LBTerm.letIn
                                                 (BinderName.named "n.4")
                                                 (LBTerm.app
                                                   (LBTerm.app
                                                     (LBTerm.const
                                                       { mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "sub" })
                                                     (LBTerm.bvar 2))
                                                   (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000001#63⟩))
                                                 (LBTerm.letIn
                                                   (BinderName.named "_x.5")
                                                   (LBTerm.app
                                                     (LBTerm.app (LBTerm.bvar 4) (LBTerm.bvar 0))
                                                     (LBTerm.bvar 1))
                                                   (LBTerm.bvar 0))),
                                              ([], LBTerm.bvar 2)])),
                                        ([], LBTerm.bvar 1)])),
                         principalArgIdx := 0 }]
                      0) }),
   ({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex8", id := "pow" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.fix
                      [{ name := BinderName.named "Front.Lcnf.Ex8.pow",
                         body := LBTerm.lambda
                                   (BinderName.named "b")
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
                                           (BinderName.named "n.3")
                                           (LBTerm.app
                                             (LBTerm.app
                                               (LBTerm.const
                                                 { mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "sub" })
                                               (LBTerm.bvar 0))
                                             (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000001#63⟩))
                                           (LBTerm.letIn
                                             (BinderName.named "_x.4")
                                             (LBTerm.app (LBTerm.app (LBTerm.bvar 3) (LBTerm.bvar 2)) (LBTerm.bvar 0))
                                             (LBTerm.letIn
                                               (BinderName.named "_x.5")
                                               (LBTerm.app
                                                 (LBTerm.app
                                                   (LBTerm.const
                                                     { mp := ModPath.MPdot
                                                               (ModPath.MPdot
                                                                 (ModPath.MPdot (ModPath.MPfile []) "Front")
                                                                 "Lcnf")
                                                               "Ex8",
                                                       id := "mul" })
                                                   (LBTerm.bvar 0))
                                                 (LBTerm.bvar 3))
                                               (LBTerm.bvar 0)))),
                                        ([],
                                         LBTerm.letIn
                                           (BinderName.named "_x.2")
                                           (LBTerm.app
                                             (LBTerm.app
                                               (LBTerm.const
                                                 { mp := ModPath.MPdot (ModPath.MPfile []) "Nat", id := "add" })
                                               (LBTerm.bvar 0))
                                             (LBTerm.prim ⟨PrimTag.primInt, 0x0000000000000001#63⟩))
                                           (LBTerm.bvar 0))])),
                         principalArgIdx := 0 }]
                      0) }),
   ({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex8", id := "mul" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.fix
                      [{ name := BinderName.named "Front.Lcnf.Ex8.mul",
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
                                                               "Ex8",
                                                       id := "add" })
                                                   (LBTerm.bvar 3))
                                                 (LBTerm.bvar 0))
                                               (LBTerm.bvar 0)))),
                                        ([], LBTerm.bvar 0)])),
                         principalArgIdx := 0 }]
                      0) }),
   ({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex8", id := "add" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.fix
                      [{ name := BinderName.named "Front.Lcnf.Ex8.add",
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
    { mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex8", id := "arithEx" }

/-! ### The code -/

noncomputable def dA : Decl .pure :=
  match arithEx.lcnf_comps with | [_, _, _, [(_, some d)], _, _, _, _, _] => d | _ => default
noncomputable def dM : Decl .pure :=
  match arithEx.lcnf_comps with | [_, _, _, _, [(_, some d)], _, _, _, _] => d | _ => default
noncomputable def dP : Decl .pure :=
  match arithEx.lcnf_comps with | [_, _, _, _, _, [(_, some d)], _, _, _] => d | _ => default
noncomputable def dS : Decl .pure :=
  match arithEx.lcnf_comps with | [_, _, _, _, _, _, [(_, some d)], _, _] => d | _ => default
noncomputable def dB : Decl .pure :=
  match arithEx.lcnf_comps with | [_, _, _, _, _, _, _, [(_, some d)], _] => d | _ => default
noncomputable def dX : Decl .pure :=
  match arithEx.lcnf_comps with | [_, _, _, _, _, _, _, _, [(_, some d)]] => d | _ => default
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
  match findDecl decls8 `Front.Lcnf.Ex8.add with | some ci => ci | none => default
noncomputable def kX : ConstantInfo :=
  match findDecl decls8 `Front.Lcnf.Ex8.arithEx with | some ci => ci | none => default
noncomputable def kM : ConstantInfo :=
  match findDecl decls8 `Front.Lcnf.Ex8.add.match_1 with | some ci => ci | none => default
noncomputable def vX : Expr := match kX with | .defnInfo v => v.value | _ => default
noncomputable def vM : Expr := match kM with | .defnInfo v => v.value | _ => default

def l1 : Level := .succ .zero

noncomputable def E0 : Expr :=
  betaN (Pure.instLevels kA.levelParams [] preV) [.fvar (u 1), .fvar (u 2)]
noncomputable def argsM : List Expr :=
  match E0 with | .app (.app (.app (.app (.app _ a) b) c) d) e => [a, b, c, d, e] | _ => []
theorem E0_eq : E0 = mkAppN (.const `Front.Lcnf.Ex8.add.match_1 [l1]) argsM.toArray := rfl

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
  mkAppN (.const `Front.Lcnf.Ex8.add []) [.fvar (u 3), .fvar (u 2)].toArray
theorem E2_eq : betaN h2 [.fvar (u 3), .fvar (u 2)] = .app (.const `Nat.succ []) callR := rfl

theorem vX_eq : Pure.instLevels kX.levelParams [] vX =
    .app (.const `Front.Lcnf.Ex8.benchArith []) (.lit (.natVal 0)) := rfl

/-! ### The environment, by kernel evaluation -/

theorem findA : findDecl σ8.decls `Front.Lcnf.Ex8.add = some kA := rfl
theorem preA : σ8.recPre? kA = some preV := rfl
theorem unfoldM : σ8.unfold? `Front.Lcnf.Ex8.add.match_1 = some (kM, vM) := rfl
theorem unfoldX : σ8.unfold? `Front.Lcnf.Ex8.arithEx = some (kX, vX) := rfl

theorem env_facts : (kA.isDefinition && (σ8.casesOn? `Front.Lcnf.Ex8.add).isNone &&
    !σ8.isAtom `Front.Lcnf.Ex8.add && lamArity preV == 2 && kA.levelParams.isEmpty &&
    argsM.length == 5 && asN.length == 4 && lamArity minor1 == 1 && lamArity h1 == 1 &&
    lamArity h2 == 2) = true := by
  decide +kernel

theorem argsM_fixed : argsM.all Ex3.fixedShape = true := by decide +kernel

theorem findCasesN : findDecl σ8.decls `Nat.casesOn =
    some (.defnInfo (match findDecl decls8 `Nat.casesOn with
      | some (.defnInfo d) => d | _ => default)) := rfl
theorem someN : (σ8.casesOn? `Nat.casesOn).isSome = true := by decide +kernel
noncomputable def ivN : InductiveVal := (σ8.casesOn? `Nat.casesOn).get someN
theorem casesN : σ8.casesOn? `Nat.casesOn = some ivN := (Option.some_get someN).symm

/-- The facts of the `cases` on `Nat`. -/
theorem factsN : (asN.length == casesArity ivN && ivN.name == `Nat &&
    (casesSortLevel ivN [l1]).all (fun l => !EvidentZero l) && casesMajor ivN == 1) = true := by
  decide +kernel

noncomputable def cvOf (c : Name) : ConstructorVal :=
  match findDecl decls8 c with | some (.ctorInfo cv) => cv | _ => default
theorem ctorsWF8 : ctorsWFB decls8 = true := by decide +kernel
theorem natZero8 : Ex.natCtorB decls8 `Nat.zero 0 0 0 = true := by decide +kernel
theorem natSucc8 : Ex.natCtorB decls8 `Nat.succ 0 1 1 = true := by decide +kernel

theorem findSucc : findDecl σ8.decls `Nat.succ = some (.ctorInfo (cvOf `Nat.succ)) := rfl
theorem succFacts : ((σ8.casesOn? `Nat.succ).isNone && (cvOf `Nat.succ).numParams == 0 &&
    (cvOf `Nat.succ).numFields == 1) = true := by decide +kernel

/-! ### The code of `add` -/

noncomputable def sA : RSelf :=
  ⟨`Front.Lcnf.Ex8.add, [], Pure.instLevels kA.levelParams [] preV, declParams dA, [u 1, u 2], 0, [], []⟩
noncomputable def R0 : RCtx := ⟨some sA, [u 1], [], [], []⟩
noncomputable def R1 : RCtx := ⟨some sA, [u 1], [u 3], [], []⟩

section
variable (C : Expr → Expr → Prop)

theorem succOK8 : SuccOK (prog8 C).progS :=
  withSucc_succOK (P := progOfComps (findConst decls8) arithEx.lcnf_comps)
    (by simp [progOfComps]) (Option.isNone_iff_eq_none.mp (by decide +kernel))

/-- The recursive call on the field of `succ` (rule `recCall`). -/
theorem vRec : VConv σ8 C (prog8 C).progS [u 3, u 1, u 2] R1
    (.const `Front.Lcnf.Ex8.add [.var (u 3), .var (u 2)]) callR := by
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

theorem natOK8 : NatOK σ8 (prog8 C).progS where
  zero := (Ex.natCtorB_spec natZero8).1
  succ := (Ex.natCtorB_spec natSucc8).1
  zeroCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  succCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  pzero := by
    show (progOfComps (findConst decls8) arithEx.lcnf_comps).withSucc.ctor? `Nat.zero = some (0, 0)
    decide +kernel
  psucc := withSucc_psucc (P := progOfComps (findConst decls8) arithEx.lcnf_comps)
    (by simp [progOfComps]) (Option.isNone_iff_eq_none.mp (by decide +kernel))
  zeroIdx := (Ex.natCtorB_spec natZero8).2
  succIdx := (Ex.natCtorB_spec natSucc8).2

/-! ### `add` on numerals evaluates only to numerals -/

/-- The numerals `x`, `a`, `b` for the field and the two parameters. -/
def θ3 (x a b : Expr) : List (FVarId × Expr) := [(u 3, x), (u 1, a), (u 2, b)]

theorem res3 {x a b : Expr} (hx : NatShape x) (ha : NatShape a) (hb : NatShape b) :
    ResSubst σ8 C (θ3 x a b) := by
  intro p e h
  obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hpr
  simp only [θ3, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact numeral_res (natOK8 C) hx
  · exact numeral_res (natOK8 C) ha
  · exact numeral_res (natOK8 C) hb

theorem subst3_3 (x a b : Expr) : substF (θ3 x a b) 0 (.fvar (u 3)) = x := substF_fvar_some rfl
theorem subst3_1 (x a b : Expr) : substF (θ3 x a b) 0 (.fvar (u 1)) = a := substF_fvar_some rfl
theorem subst3_2 (x a b : Expr) : substF (θ3 x a b) 0 (.fvar (u 2)) = b := substF_fvar_some rfl

theorem fixed3 {x a b : Expr} (hx : NatShape x) (ha : NatShape a) (hb : NatShape b) :
    ∀ e ∈ argsM, SimIota.Fixed σ8 C (substF (θ3 x a b) 0 e) :=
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
    (h : SrcEval σ8 C (mkAppN (.const `Front.Lcnf.Ex8.add []) [a, e].toArray) v) :
    ∃ w, SrcEval σ8 C e w ∧
      SrcEval σ8 C (mkAppN (Pure.instLevels kA.levelParams [] preV) [a, w].toArray) v := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  obtain ⟨vs, hl, hargs, hv⟩ := srcEval_app_deltaRec_inv findA hdef hcs hat preA
    (by rw [har]; rfl) h
  match vs, hl with
  | [a', w], _ =>
    have ha' := numeral_fixed (natOK8 C) ha _ (hargs 0 _ _ rfl rfl)
    subst ha'
    exact ⟨w, hargs 1 _ _ rfl rfl, hv⟩

/-- `add a b` evaluates as the `Nat.casesOn` of its matcher at `a`, `b`. -/
theorem add_unfold {a b v : Expr} (ha : NatShape a) (hb : NatShape b)
    (hv : SrcEval σ8 C (mkAppN (Pure.instLevels kA.levelParams [] preV) [a, b].toArray) v) :
    SrcEval σ8 C (mkAppN (.const `Nat.casesOn [l1]) (asN.map (substF (θ3 a a b) 0)).toArray) v := by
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
      · exact numeral_fixed (natOK8 C) ha
      · exact numeral_fixed (natOK8 C) hb) v hv
  have hab : [a, b] = [Expr.fvar (u 1), .fvar (u 2)].map (substF (θ3 a a b) 0) := by
    simp [subst3_1, subst3_2]
  rw [hab, ← substF_closed (M := Pure.instLevels kA.levelParams [] preV) (fun q => rfl)
    (θ3 a a b) 0, ← substF_betaN_gen _ _ _ (by rw [hA2]; decide)] at h1
  change SrcEval σ8 C (substF (θ3 a a b) 0 E0) v at h1
  rw [E0_eq, substF_mkAppN, substF_const] at h1
  obtain ⟨vs', hl', hargs', hv'⟩ := srcEval_app_delta unfoldM _ (by rw [hM5]; simp [hlM]) v h1
  have hvs' : vs' = argsM.map (substF (θ3 a a b) 0) := eq_of_fixed (fun e he => by
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact fixed3 C ha ha hb e0 he0) hl' hargs'
  subst hvs'
  rw [← substF_closed (M := Pure.instLevels kM.levelParams [l1] vM) (fun q => rfl) (θ3 a a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hM5, hlM])] at hv'
  change SrcEval σ8 C (substF (θ3 a a b) 0 E1) v at hv'
  rw [E1_eq, substF_mkAppN, substF_const] at hv'
  exact hv'

/-- The `succ` alternative at a numeral field `x`: `Nat.succ` of `add x b`. -/
theorem add_step {x y a b v : Expr} (hx : NatShape x) (hb : NatShape b)
    (h : SrcEval σ8 C (.app (substF (θ3 y a b) 0 minor1) x) v) :
    ∃ v', v = .app (.const `Nat.succ []) v' ∧
      SrcEval σ8 C (mkAppN (.const `Front.Lcnf.Ex8.add []) [x, b].toArray) v' := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hl1⟩, -⟩, hlh2⟩ := hf
  have hS := succFacts
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hS
  obtain ⟨⟨hcsS, hpS⟩, hfS⟩ := hS
  rw [minor1_ext x y a b] at h
  have h' : SrcEval σ8 C (mkAppN (substF (θ3 x a b) 0 minor1) [x].toArray) v := h
  have h1 := srcEval_betaN (M := substF (θ3 x a b) 0 minor1) [x]
    (le_trans (by rw [hl1]; simp) (lamArity_substF _ minor1 0)) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; exact numeral_fixed (natOK8 C) hx) v h'
  have hx1 : [x] = [Expr.fvar (u 3)].map (substF (θ3 x a b) 0) := by simp [subst3_3]
  rw [hx1, ← substF_betaN_gen _ _ _ (by rw [hl1]; decide), minor1_beta, substF_mkAppN,
    substF_closed (M := h2) (fun q => rfl)] at h1
  simp only [List.map_cons, List.map_nil, subst3_3, subst3_2] at h1
  have h2' := srcEval_betaN (M := h2) [x, b] (by rw [hlh2]; simp) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact numeral_fixed (natOK8 C) hx
      · exact numeral_fixed (natOK8 C) hb) v h1
  have hxb : [x, b] = [Expr.fvar (u 3), .fvar (u 2)].map (substF (θ3 x a b) 0) := by
    simp [subst3_3, subst3_2]
  rw [hxb, ← substF_closed (M := h2) (fun q => rfl) (θ3 x a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hlh2]; decide), E2_eq] at h2'
  change SrcEval σ8 C (.app (.const `Nat.succ []) (substF (θ3 x a b) 0 callR)) v at h2'
  simp only [callR, substF_mkAppN, substF_const, List.map_cons, List.map_nil, subst3_3,
    subst3_2] at h2'
  have h3 : SrcEval σ8 C (mkAppN (.const `Nat.succ []) [mkAppN (.const `Front.Lcnf.Ex8.add [])
      [x, b].toArray].toArray) v := h2'
  obtain ⟨vs, hl, hargs, rfl⟩ := srcEval_ctor_inv findSucc hcsS (by rw [hpS, hfS]; rfl) h3
  match vs, hl with
  | [v'], _ => exact ⟨v', rfl, hargs 0 _ _ rfl rfl⟩

theorem findZero : findDecl σ8.decls `Nat.zero = some (.ctorInfo (cvOf `Nat.zero)) := rfl
theorem cvFacts : ((cvOf `Nat.zero).cidx == 0 && (cvOf `Nat.succ).cidx == 1 &&
    (cvOf `Nat.zero).numParams == 0 && (cvOf `Nat.zero).numFields == 0) = true := by
  decide +kernel

theorem evZ : SrcEval σ8 C (.const `Nat.zero []) (.const `Nat.zero []) := by
  have hcf := cvFacts
  simp only [Bool.and_eq_true, beq_iff_eq] at hcf
  obtain ⟨⟨⟨-, -⟩, hzp⟩, hzf⟩ := hcf
  exact SrcEval.ctor (as := []) (vs := []) findZero (by rw [hzp, hzf]; rfl) rfl (by simp)

theorem minor0_subst (x a b : Expr) : substF (θ3 x a b) 0 minor0 = .app h1 b := by
  show Expr.app (substF (θ3 x a b) 0 h1) (substF (θ3 x a b) 0 (.fvar (u 2))) = _
  rw [subst3_2, substF_closed (M := h1) (fun q => rfl)]

/-- **The unfolding of `add` on numerals evaluates only to numerals.** -/
theorem add_numeral : ∀ (n : Nat) (a b : Expr), numVal a = n → NatShape a → NatShape b →
    ∀ v, SrcEval σ8 C (mkAppN (Pure.instLevels kA.levelParams [] preV) [a, b].toArray) v →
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
  have hma := numeral_fixed (natOK8 C) ha _ hmv
  subst hma
  -- the `zero` alternative: `b`
  have hzero : ∀ alt, (asN.map (substF (θ3 mv mv b) 0))[1 + 1]? = some alt →
      SrcEval σ8 C alt v → NatShape v := by
    intro alt halt hev
    rw [List.getElem?_map, show asN[1 + 1]? = some minor0 from asN_zero] at halt
    cases halt
    rw [minor0_subst] at hev
    have hev' : SrcEval σ8 C (mkAppN h1 [b].toArray) v := hev
    have hb1 := srcEval_betaN (M := h1) [b] (by rw [hlh1]; simp)
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; exact numeral_fixed (natOK8 C) hb) v hev'
    have hb' : [b] = [Expr.fvar (u 2)].map (substF (θ3 mv mv b) 0) := by simp [subst3_2]
    rw [hb', ← substF_closed (M := h1) (fun q => rfl) (θ3 mv mv b) 0,
      ← substF_betaN_gen _ _ _ (by rw [hlh1]; decide), minor0_beta, subst3_2] at hb1
    rw [numeral_fixed (natOK8 C) hb _ hb1]
    exact hb
  -- the `succ` alternative at the field `x`
  have hsucc : ∀ x alt, NatShape x → numVal x < n →
      (asN.map (substF (θ3 mv mv b) 0))[1 + 2]? = some alt →
      SrcEval σ8 C (.app alt x) v → NatShape v := by
    intro x alt hx hlt halt hev
    rw [List.getElem?_map, show asN[1 + 2]? = some minor1 from asN_succ] at halt
    cases halt
    obtain ⟨v', rfl, hv'⟩ := add_step C hx hb hev
    obtain ⟨w, hw, hv''⟩ := add_call_inv C hx hv'
    rw [numeral_fixed (natOK8 C) hb _ hw] at hv''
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
theorem add_numeral_gen {a e v : Expr} (ha : NatShape a) (he : ∀ w, SrcEval σ8 C e w → NatShape w)
    (h : SrcEval σ8 C (mkAppN (.const `Front.Lcnf.Ex8.add []) [a, e].toArray) v) : NatShape v := by
  obtain ⟨w, hw, hv⟩ := add_call_inv C ha h
  exact add_numeral C _ a w rfl ha (he w hw) v hv

/-- The premise of `succV`: under results that are numerals at the number variables, the
recursive call evaluates only to numerals. -/
theorem callR_numeral : ∀ θ, ResSubst σ8 C θ →
    (∀ q ∈ [u 3, u 1, u 2], ∀ s, sfind θ q = some s → NatShape s) →
    ∀ v, SrcEval σ8 C (substF θ 0 callR) v → NatShape v := by
  intro θ _ hnum v h
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  simp only [callR, substF_mkAppN, substF_const, List.map_cons, List.map_nil] at h
  obtain ⟨vs, hl, hargs, -⟩ := srcEval_app_deltaRec_inv findA hdef hcs hat preA
    (by rw [har]; rfl) h
  have hval : ∀ q, q ∈ [u 3, u 1, u 2] → (∃ w, SrcEval σ8 C (substF θ 0 (.fvar q)) w) →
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
    exact add_numeral_gen C h3 (fun w hw => by rw [numeral_fixed (natOK8 C) h2 _ hw]; exact h2) h

theorem vSucc : VConv σ8 C (prog8 C).progS [u 3, u 1, u 2] R1
    (.const `Nat.succ [.const `Front.Lcnf.Ex8.add [.var (u 3), .var (u 2)]])
    (.app (.const `Nat.succ []) callR) :=
  VConv.succV (succOK8 C) (vRec C) (callR_numeral C)

/-- **The code of `add` implements its pre-definition at its parameters** (rules `conv`,
`natCases`, `let_` with the call strict under `Nat.succ`, `recCall`, `succV`). -/
theorem codeA : VCode σ8 C (prog8 C).progS [u 1, u 2] R0 [] [] E0 bodyA := by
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
  match findDecl decls8 `Front.Lcnf.Ex8.mul with | some ci => ci | none => default
noncomputable def kMm : ConstantInfo :=
  match findDecl decls8 `Front.Lcnf.Ex8.mul.match_1 with | some ci => ci | none => default
noncomputable def vMm : Expr := match kMm with | .defnInfo v => v.value | _ => default

noncomputable def E0M : Expr :=
  betaN (Pure.instLevels kMul.levelParams [] preMul) [.fvar (u 1), .fvar (u 2)]
noncomputable def argsMm : List Expr :=
  match E0M with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem E0M_eq : E0M = mkAppN (.const `Front.Lcnf.Ex8.mul.match_1 [l1]) argsMm.toArray := rfl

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
  mkAppN (.const `Front.Lcnf.Ex8.mul []) [.fvar (u 1), .fvar (u 3)].toArray
/-- The call of `add` on the first parameter and the recursive call. -/
noncomputable def callAM : Expr :=
  mkAppN (.const `Front.Lcnf.Ex8.add []) [.fvar (u 1), callM].toArray
theorem E2M_eq : betaN h2M [.fvar (u 3)] = callAM := rfl

theorem findMul : findDecl σ8.decls `Front.Lcnf.Ex8.mul = some kMul := rfl
theorem preMul_eq : σ8.recPre? kMul = some preMul := rfl
theorem unfoldMm : σ8.unfold? `Front.Lcnf.Ex8.mul.match_1 = some (kMm, vMm) := rfl

theorem env_factsM : (kMul.isDefinition && (σ8.casesOn? `Front.Lcnf.Ex8.mul).isNone &&
    !σ8.isAtom `Front.Lcnf.Ex8.mul && lamArity preMul == 2 && kMul.levelParams.isEmpty &&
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
    (h : SrcEval σ8 C (mkAppN (.const `Front.Lcnf.Ex8.mul []) [a, b].toArray) v) :
    SrcEval σ8 C (mkAppN (Pure.instLevels kMul.levelParams [] preMul) [a, b].toArray) v := by
  have hf := env_factsM
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  obtain ⟨vs, hl, hargs, hv⟩ := srcEval_app_deltaRec_inv findMul hdef hcs hat preMul_eq
    (by rw [har]; rfl) h
  have hvs : vs = [a, b] := eq_of_fixed (fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact numeral_fixed (natOK8 C) ha
    · exact numeral_fixed (natOK8 C) hb) hl hargs
  subst hvs
  exact hv

/-- The pre-definition of `mul` on numerals evaluates as the `Nat.casesOn` of its matcher. -/
theorem mul_unfold {a b v : Expr} (ha : NatShape a) (hb : NatShape b)
    (hv : SrcEval σ8 C (mkAppN (Pure.instLevels kMul.levelParams [] preMul) [a, b].toArray) v) :
    SrcEval σ8 C (mkAppN (.const `Nat.casesOn [l1]) (asNM.map (substF (θ3 b a b) 0)).toArray) v := by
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
      · exact numeral_fixed (natOK8 C) ha
      · exact numeral_fixed (natOK8 C) hb) v hv
  have hab : [a, b] = [Expr.fvar (u 1), .fvar (u 2)].map (substF (θ3 b a b) 0) := by
    simp [subst3_1, subst3_2]
  rw [hab, ← substF_closed (M := Pure.instLevels kMul.levelParams [] preMul) (fun q => rfl)
    (θ3 b a b) 0, ← substF_betaN_gen _ _ _ (by rw [hA2]; decide)] at h1
  change SrcEval σ8 C (substF (θ3 b a b) 0 E0M) v at h1
  rw [E0M_eq, substF_mkAppN, substF_const] at h1
  obtain ⟨vs', hl', hargs', hv'⟩ := srcEval_app_delta unfoldMm _ (by rw [hM4]; simp [hlM]) v h1
  have hvs' : vs' = argsMm.map (substF (θ3 b a b) 0) := eq_of_fixed (fun e he => by
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact Ex3.fixedArg_of_shape (List.all_eq_true.mp argsMm_fixed e0 he0) _
      (res3 C hb ha hb)) hl' hargs'
  subst hvs'
  rw [← substF_closed (M := Pure.instLevels kMm.levelParams [l1] vMm) (fun q => rfl) (θ3 b a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hM4, hlM])] at hv'
  change SrcEval σ8 C (substF (θ3 b a b) 0 E1M) v at hv'
  rw [E1M_eq, substF_mkAppN, substF_const] at hv'
  exact hv'

/-- The `succ` alternative of `mul` at a numeral field `x`: `add a (mul a x)`. -/
theorem mul_step {x y a b v : Expr} (hx : NatShape x)
    (h : SrcEval σ8 C (.app (substF (θ3 y a b) 0 minor1M) x) v) :
    SrcEval σ8 C (mkAppN (.const `Front.Lcnf.Ex8.add [])
      [a, mkAppN (.const `Front.Lcnf.Ex8.mul []) [a, x].toArray].toArray) v := by
  have hf := env_factsM
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hl1⟩, -⟩, hlh2⟩ := hf
  rw [minor1M_ext x y a b] at h
  have h' : SrcEval σ8 C (mkAppN (substF (θ3 x a b) 0 minor1M) [x].toArray) v := h
  have hfx : ∀ e ∈ [x], SimIota.Fixed σ8 C e := fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; exact numeral_fixed (natOK8 C) hx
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
theorem mul_zero {v : Expr} (h : SrcEval σ8 C minor0M v) : v = .const `Nat.zero [] := by
  have h' : SrcEval σ8 C (.app (Expr.lam (Ex3.lamOf h1M).n (Ex3.lamOf h1M).A (Ex3.lamOf h1M).b
    (Ex3.lamOf h1M).bi) (.const `Unit.unit [])) v := h
  obtain ⟨s', -, hb⟩ := srcEval_app_lam_inv h'
  rw [h1M_body] at hb
  exact numeral_fixed (natOK8 C) .zero _ hb

theorem minor0M_subst (θ : List (FVarId × Expr)) : substF θ 0 minor0M = minor0M :=
  substF_closed (fun q => rfl) θ 0

/-- **`mul` on numerals evaluates only to numerals.** -/
theorem mul_numeral : ∀ (n : Nat) (a b : Expr), numVal b = n → NatShape a → NatShape b →
    ∀ v, SrcEval σ8 C (mkAppN (Pure.instLevels kMul.levelParams [] preMul) [a, b].toArray) v →
      NatShape v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn ha hb v h
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  obtain ⟨⟨⟨-, hnN⟩, hsN⟩, hmN⟩ := hN
  have hlNM : asNM.length = casesArity ivN := by simpa using factsNM
  have hv := mul_unfold C ha hb h
  obtain ⟨m, mv, hm, hmv, hcase⟩ := srcEval_natCases_inv findCasesN casesN
    (by rw [List.length_map, hlNM]) hnN (fun l hl => by rw [hl] at hsN; simpa using hsN) hv
  rw [hmN, List.getElem?_map, show asNM[1]? = some (.fvar (u 2)) from asNM_major] at hm
  cases hm
  rw [subst3_2] at hmv
  have hmb := numeral_fixed (natOK8 C) hb _ hmv
  subst hmb
  have hzero : ∀ alt, (asNM.map (substF (θ3 mv a mv) 0))[1 + 1]? = some alt →
      SrcEval σ8 C alt v → NatShape v := by
    intro alt halt hev
    rw [List.getElem?_map, show asNM[1 + 1]? = some minor0M from asNM_zero] at halt
    cases halt
    rw [minor0M_subst] at hev
    rw [mul_zero C hev]
    exact .zero
  have hsucc : ∀ x alt, NatShape x → numVal x < n →
      (asNM.map (substF (θ3 mv a mv) 0))[1 + 2]? = some alt →
      SrcEval σ8 C (.app alt x) v → NatShape v := by
    intro x alt hx hlt halt hev
    rw [List.getElem?_map, show asNM[1 + 2]? = some minor1M from asNM_succ] at halt
    cases halt
    exact add_numeral_gen C ha (fun w hw => ih _ hlt a x rfl ha hx w (mul_call_inv C ha hx hw))
      (mul_step C hx hev)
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
  ⟨`Front.Lcnf.Ex8.mul, [], Pure.instLevels kMul.levelParams [] preMul, declParams dM, [u 1, u 2], 1, [], []⟩
noncomputable def R0M : RCtx := ⟨some sM, [u 2], [], [], []⟩
noncomputable def R1M : RCtx := ⟨some sM, [u 2], [u 3], [], []⟩

section
variable (C : Expr → Expr → Prop)

/-- The kernel values of the recursive call are numerals (the premise `NumE` of the number
parameter of `add`). -/
theorem callM_numE : NumE σ8 C [u 3, u 1, u 2] callM := by
  intro θ _ hnum v h
  have hf := env_factsM
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  simp only [callM, substF_mkAppN, substF_const, List.map_cons, List.map_nil] at h
  obtain ⟨vs, hl, hargs, -⟩ := srcEval_app_deltaRec_inv findMul hdef hcs hat preMul_eq
    (by rw [har]; rfl) h
  have hval : ∀ q, q ∈ [u 3, u 1, u 2] → (∃ w, SrcEval σ8 C (substF θ 0 (.fvar q)) w) →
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
    exact mul_numeral C _ s1 s3 rfl h1 h3 v (mul_call_inv C h1 h3 h)

/-- The recursive call of `mul` on the field (rule `recCall`). -/
theorem vRecM : VConv σ8 C (prog8 C).progS [u 3, u 1, u 2] R1M
    (.const `Front.Lcnf.Ex8.mul [.var (u 1), .var (u 3)]) callM := by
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
theorem vAddM : VConv σ8 C (prog8 C).progS [u 3, u 1, u 2] R1M
    (.const `Front.Lcnf.Ex8.add [.var (u 1), .const `Front.Lcnf.Ex8.mul [.var (u 1), .var (u 3)]])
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
  · show (progOfComps (findConst decls8) arithEx.lcnf_comps).withSucc.ctor? `Front.Lcnf.Ex8.add =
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
theorem codeM : VCode σ8 C (prog8 C).progS [u 1, u 2] R0M [] [] E0M bodyM := by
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



/-! ### A call whose arguments have numerals as values -/

/-- A call of a two-parameter declaration evaluated through its pre-definition, whose
pre-definition maps numerals to numerals, on arguments whose values are numerals, evaluates only
to numerals. -/
theorem numeral_gen2 {C : Expr → Expr → Prop} {g : Name} {ci : ConstantInfo} {pre : Expr}
    (hf : findDecl σ8.decls g = some ci) (hdef : ci.isDefinition = true)
    (hcs : σ8.casesOn? g = none) (hat : σ8.isAtom g = false) (hpre : σ8.recPre? ci = some pre)
    (har : lamArity pre = 2)
    (hP : ∀ a b v, NatShape a → NatShape b →
      SrcEval σ8 C (mkAppN (Pure.instLevels ci.levelParams [] pre) [a, b].toArray) v → NatShape v)
    {e1 e2 v : Expr} (h1 : ∀ w, SrcEval σ8 C e1 w → NatShape w)
    (h2 : ∀ w, SrcEval σ8 C e2 w → NatShape w)
    (h : SrcEval σ8 C (mkAppN (.const g []) [e1, e2].toArray) v) : NatShape v := by
  obtain ⟨vs, hl, hargs, hv⟩ := srcEval_app_deltaRec_inv hf hdef hcs hat hpre
    (by rw [har]; rfl) h
  match vs, hl with
  | [w1, w2], _ => exact hP w1 w2 v (h1 w1 (hargs 0 _ _ rfl rfl)) (h2 w2 (hargs 1 _ _ rfl rfl)) hv

/-- The values of a numeral are numerals. -/
theorem numeral_vals {C : Expr → Expr → Prop} {a : Expr} (ha : NatShape a) :
    ∀ w, SrcEval σ8 C a w → NatShape w := fun w hw => by
  rw [numeral_fixed (natOK8 C) ha w hw]; exact ha

/-! ### `pow` -/

noncomputable def bodyP : Code .pure := match dP.value with | .code b => b | _ => .return default
noncomputable def csP : Cases .pure := match bodyP with | .cases c => c | _ => default
noncomputable def codePZ : Code .pure :=
  match csP.alts.toList with | [.alt _ _ c _, _] => c | _ => .return default
noncomputable def codePS : Code .pure :=
  match csP.alts.toList with | [_, .alt _ _ c _] => c | _ => .return default
noncomputable def p3 : LetDecl .pure := match codePZ with | .let d _ => d | _ => default
noncomputable def p5 : LetDecl .pure := match codePS with | .let d _ => d | _ => default
noncomputable def p6 : LetDecl .pure := match codePS with | .let _ (.let d _) => d | _ => default

theorem bodyP_eq : bodyP = .cases csP := rfl
theorem codePZ_eq : codePZ = .let p3 (.return (u 3)) := rfl
theorem codePS_eq : codePS = .let p5 (.let p6 (.return (u 6))) := rfl
theorem csP_discr : csP.discr = u 2 := rfl
theorem params_P : declParams dP = [u 1, u 2] := rfl
theorem fv_p3 : p3.fvarId = u 3 := rfl
theorem fv_p5 : p5.fvarId = u 5 := rfl
theorem fv_p6 : p6.fvarId = u 6 := rfl
theorem altP_zero : altFor csP.alts.toList `Nat.zero = some ([], codePZ) := rfl
theorem altP_succ : altFor csP.alts.toList `Nat.succ = some ([u 4], codePS) := rfl

theorem altFor_P : ∀ k ps code, altFor csP.alts.toList k = some (ps, code) →
    (k = `Nat.zero ∧ ps = [] ∧ code = codePZ) ∨ (k = `Nat.succ ∧ ps = [u 4] ∧ code = codePS) := by
  intro k ps code h
  by_cases h1 : k = `Nat.zero
  · subst h1; rw [altP_zero] at h; cases h; exact .inl ⟨rfl, rfl, rfl⟩
  · by_cases h2 : k = `Nat.succ
    · subst h2; rw [altP_succ] at h; cases h; exact .inr ⟨rfl, rfl, rfl⟩
    · exfalso
      have e1 : (`Nat.zero == k) = false := by simpa using Ne.symm h1
      have e2 : (`Nat.succ == k) = false := by simpa using Ne.symm h2
      revert h
      show (((csP.alts.toList.findSome? fun
        | .alt n ps code _ => if n == k then some (ps.toList.map (·.fvarId), code) else none
        | _ => none).orElse fun _ => csP.alts.toList.findSome? fun
        | .default code => some ([], code)
        | _ => none) = some (ps, code)) → False
      have hl : csP.alts.toList.map (fun a => match a with | .alt n _ _ _ => some n | _ => none) =
        [some `Nat.zero, some `Nat.succ] := rfl
      cases hc : csP.alts.toList with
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

noncomputable def kPow : ConstantInfo :=
  match findDecl decls8 `Front.Lcnf.Ex8.pow with | some ci => ci | none => default

noncomputable def E0P : Expr :=
  betaN (Pure.instLevels kPow.levelParams [] preP) [.fvar (u 1), .fvar (u 2)]
noncomputable def argsP : List Expr :=
  match E0P with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem E0P_eq : E0P = mkAppN (.const `Front.Lcnf.Ex8.mul.match_1 [l1]) argsP.toArray := rfl

noncomputable def E1P : Expr := betaN (Pure.instLevels kMm.levelParams [l1] vMm) argsP
noncomputable def asNP : List Expr :=
  match E1P with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem E1P_eq : E1P = mkAppN (.const `Nat.casesOn [l1]) asNP.toArray := rfl

noncomputable def h1P : Expr := match argsP with | [_, _, h, _] => h | _ => default
noncomputable def h2P : Expr := match argsP with | [_, _, _, h] => h | _ => default
noncomputable def minor0P : Expr := .app h1P (.const `Unit.unit [])
noncomputable def minor1P : Expr := match asNP with | [_, _, _, m] => m | _ => default
theorem asNP_major : asNP[0 + 1 + 0]? = some (.fvar (u 2)) := rfl
theorem asNP_zero : asNP[0 + 1 + 0 + 1]? = some minor0P := rfl
theorem asNP_succ : asNP[0 + 1 + 0 + 2]? = some minor1P := rfl
theorem h1P_body : (Ex3.lamOf h1P).b = .app (.const `Nat.succ []) (.const `Nat.zero []) := rfl
theorem minor1P_beta : betaN minor1P [.fvar (u 4)] = mkAppN h2P [.fvar (u 4)].toArray := rfl

/-- The recursive call of `pow` on the field. -/
noncomputable def callP : Expr :=
  mkAppN (.const `Front.Lcnf.Ex8.pow []) [.fvar (u 1), .fvar (u 4)].toArray
/-- The call of `mul` on the recursive call and the base. -/
noncomputable def callMP : Expr :=
  mkAppN (.const `Front.Lcnf.Ex8.mul []) [callP, .fvar (u 1)].toArray
theorem E2P_eq : betaN h2P [.fvar (u 4)] = callMP := rfl

theorem findPow : findDecl σ8.decls `Front.Lcnf.Ex8.pow = some kPow := rfl
theorem preP_eq : σ8.recPre? kPow = some preP := rfl

theorem env_factsP : (kPow.isDefinition && (σ8.casesOn? `Front.Lcnf.Ex8.pow).isNone &&
    !σ8.isAtom `Front.Lcnf.Ex8.pow && lamArity preP == 2 && kPow.levelParams.isEmpty &&
    argsP.length == 4 && asNP.length == 4 && lamArity minor1P == 1 && lamArity h1P == 1 &&
    lamArity h2P == 1) = true := by
  decide +kernel

theorem arity_factsP : lamArity (Pure.instLevels kPow.levelParams [] preP) = 2 := by
  decide +kernel

theorem argsP_fixed : argsP.all Ex3.fixedShape = true := by decide +kernel
theorem factsNP : (asNP.length == casesArity ivN) = true := by decide +kernel

/-- The numerals `y`, `x`, `a`, `b` for two fields and the two parameters. -/
def θ4 (y x a b : Expr) : List (FVarId × Expr) := [(u 4, y), (u 3, x), (u 1, a), (u 2, b)]

section
variable (C : Expr → Expr → Prop)

theorem res4 {y x a b : Expr} (hy : NatShape y) (hx : NatShape x) (ha : NatShape a)
    (hb : NatShape b) : ResSubst σ8 C (θ4 y x a b) := by
  intro p e h
  obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hpr
  simp only [θ4, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact numeral_res (natOK8 C) hy
  · exact numeral_res (natOK8 C) hx
  · exact numeral_res (natOK8 C) ha
  · exact numeral_res (natOK8 C) hb

theorem subst4_4 (y x a b : Expr) : substF (θ4 y x a b) 0 (.fvar (u 4)) = y := substF_fvar_some rfl
theorem subst4_3 (y x a b : Expr) : substF (θ4 y x a b) 0 (.fvar (u 3)) = x := substF_fvar_some rfl
theorem subst4_1 (y x a b : Expr) : substF (θ4 y x a b) 0 (.fvar (u 1)) = a := substF_fvar_some rfl
theorem subst4_2 (y x a b : Expr) : substF (θ4 y x a b) 0 (.fvar (u 2)) = b := substF_fvar_some rfl

theorem minor1P_ext (x y a b : Expr) :
    substF (θ4 y y a b) 0 minor1P = substF (θ4 x x a b) 0 minor1P := by
  refine substF_ext _ 0 fun q hq => ?_
  have h4 : q ≠ u 4 := by
    rintro rfl
    exact absurd hq (by decide +kernel)
  have h3 : q ≠ u 3 := by
    rintro rfl
    exact absurd hq (by decide +kernel)
  have e4 : (u 4 == q) = false := by simpa using Ne.symm h4
  have e3 : (u 3 == q) = false := by simpa using Ne.symm h3
  simp [θ4, sfind, List.find?, e4, e3]

theorem pow_call_inv {a b v : Expr} (ha : NatShape a) (hb : NatShape b)
    (h : SrcEval σ8 C (mkAppN (.const `Front.Lcnf.Ex8.pow []) [a, b].toArray) v) :
    SrcEval σ8 C (mkAppN (Pure.instLevels kPow.levelParams [] preP) [a, b].toArray) v := by
  have hf := env_factsP
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  obtain ⟨vs, hl, hargs, hv⟩ := srcEval_app_deltaRec_inv findPow hdef hcs hat preP_eq
    (by rw [har]; rfl) h
  have hvs : vs = [a, b] := eq_of_fixed (fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact numeral_fixed (natOK8 C) ha
    · exact numeral_fixed (natOK8 C) hb) hl hargs
  subst hvs
  exact hv

theorem pow_unfold {a b v : Expr} (ha : NatShape a) (hb : NatShape b)
    (hv : SrcEval σ8 C (mkAppN (Pure.instLevels kPow.levelParams [] preP) [a, b].toArray) v) :
    SrcEval σ8 C (mkAppN (.const `Nat.casesOn [l1]) (asNP.map (substF (θ4 b b a b) 0)).toArray) v := by
  have hf := env_factsP
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hlP⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have hM4 : lamArity (Pure.instLevels kMm.levelParams [l1] vMm) = 4 := by
    have := arity_factsM
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.2
  have hA2 := arity_factsP
  have h1 := srcEval_betaN (M := Pure.instLevels kPow.levelParams [] preP) [a, b]
    (by rw [hA2]; simp) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact numeral_fixed (natOK8 C) ha
      · exact numeral_fixed (natOK8 C) hb) v hv
  have hab : [a, b] = [Expr.fvar (u 1), .fvar (u 2)].map (substF (θ4 b b a b) 0) := by
    simp [subst4_1, subst4_2]
  rw [hab, ← substF_closed (M := Pure.instLevels kPow.levelParams [] preP) (fun q => rfl)
    (θ4 b b a b) 0, ← substF_betaN_gen _ _ _ (by rw [hA2]; decide)] at h1
  change SrcEval σ8 C (substF (θ4 b b a b) 0 E0P) v at h1
  rw [E0P_eq, substF_mkAppN, substF_const] at h1
  obtain ⟨vs', hl', hargs', hv'⟩ := srcEval_app_delta unfoldMm _ (by rw [hM4]; simp [hlP]) v h1
  have hvs' : vs' = argsP.map (substF (θ4 b b a b) 0) := eq_of_fixed (fun e he => by
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact Ex3.fixedArg_of_shape (List.all_eq_true.mp argsP_fixed e0 he0) _
      (res4 C hb hb ha hb)) hl' hargs'
  subst hvs'
  rw [← substF_closed (M := Pure.instLevels kMm.levelParams [l1] vMm) (fun q => rfl) (θ4 b b a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hM4, hlP])] at hv'
  change SrcEval σ8 C (substF (θ4 b b a b) 0 E1P) v at hv'
  rw [E1P_eq, substF_mkAppN, substF_const] at hv'
  exact hv'

theorem pow_step {x y a b v : Expr} (hx : NatShape x)
    (h : SrcEval σ8 C (.app (substF (θ4 y y a b) 0 minor1P) x) v) :
    SrcEval σ8 C (mkAppN (.const `Front.Lcnf.Ex8.mul [])
      [mkAppN (.const `Front.Lcnf.Ex8.pow []) [a, x].toArray, a].toArray) v := by
  have hf := env_factsP
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hl1⟩, -⟩, hlh2⟩ := hf
  rw [minor1P_ext x y a b] at h
  have h' : SrcEval σ8 C (mkAppN (substF (θ4 x x a b) 0 minor1P) [x].toArray) v := h
  have hfx : ∀ e ∈ [x], SimIota.Fixed σ8 C e := fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; exact numeral_fixed (natOK8 C) hx
  have h1 := srcEval_betaN (M := substF (θ4 x x a b) 0 minor1P) [x]
    (le_trans (by rw [hl1]; simp) (lamArity_substF _ minor1P 0)) hfx v h'
  have hx1 : [x] = [Expr.fvar (u 4)].map (substF (θ4 x x a b) 0) := by simp [subst4_4]
  rw [hx1, ← substF_betaN_gen _ _ _ (by rw [hl1]; decide), minor1P_beta, substF_mkAppN] at h1
  rw [← hx1] at h1
  have h2 := srcEval_betaN (M := substF (θ4 x x a b) 0 h2P) [x]
    (le_trans (by rw [hlh2]; simp) (lamArity_substF _ h2P 0)) hfx v h1
  rw [hx1, ← substF_betaN_gen _ _ _ (by rw [hlh2]; decide), E2P_eq] at h2
  simpa only [callMP, callP, substF_mkAppN, substF_const, List.map_cons, List.map_nil, subst4_4,
    subst4_1] using h2

theorem minor0P_subst (θ : List (FVarId × Expr)) : substF θ 0 minor0P = minor0P :=
  substF_closed (fun q => rfl) θ 0

theorem pow_zero {v : Expr} (h : SrcEval σ8 C minor0P v) :
    v = .app (.const `Nat.succ []) (.const `Nat.zero []) := by
  have h' : SrcEval σ8 C (.app (Expr.lam (Ex3.lamOf h1P).n (Ex3.lamOf h1P).A (Ex3.lamOf h1P).b
    (Ex3.lamOf h1P).bi) (.const `Unit.unit [])) v := h
  obtain ⟨s', -, hb⟩ := srcEval_app_lam_inv h'
  rw [h1P_body] at hb
  exact numeral_fixed (natOK8 C) (.succ .zero) _ hb

/-- **The pre-definition of `pow` on numerals evaluates only to numerals.** -/
theorem pow_numeral : ∀ (n : Nat) (a b : Expr), numVal b = n → NatShape a → NatShape b →
    ∀ v, SrcEval σ8 C (mkAppN (Pure.instLevels kPow.levelParams [] preP) [a, b].toArray) v →
      NatShape v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn ha hb v h
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  obtain ⟨⟨⟨-, hnN⟩, hsN⟩, hmN⟩ := hN
  have hlNP : asNP.length = casesArity ivN := by simpa using factsNP
  have hfM := env_factsM
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hfM
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdefM, hcsM⟩, hatM⟩, harM⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hfM
  have hv := pow_unfold C ha hb h
  obtain ⟨m, mv, hm, hmv, hcase⟩ := srcEval_natCases_inv findCasesN casesN
    (by rw [List.length_map, hlNP]) hnN (fun l hl => by rw [hl] at hsN; simpa using hsN) hv
  rw [hmN, List.getElem?_map, show asNP[1]? = some (.fvar (u 2)) from asNP_major] at hm
  cases hm
  rw [subst4_2] at hmv
  have hmb := numeral_fixed (natOK8 C) hb _ hmv
  subst hmb
  have hzero : ∀ alt, (asNP.map (substF (θ4 mv mv a mv) 0))[1 + 1]? = some alt →
      SrcEval σ8 C alt v → NatShape v := by
    intro alt halt hev
    rw [List.getElem?_map, show asNP[1 + 1]? = some minor0P from asNP_zero] at halt
    cases halt
    rw [minor0P_subst] at hev
    rw [pow_zero C hev]
    exact .succ .zero
  have hsucc : ∀ x alt, NatShape x → numVal x < n →
      (asNP.map (substF (θ4 mv mv a mv) 0))[1 + 2]? = some alt →
      SrcEval σ8 C (.app alt x) v → NatShape v := by
    intro x alt hx hlt halt hev
    rw [List.getElem?_map, show asNP[1 + 2]? = some minor1P from asNP_succ] at halt
    cases halt
    refine numeral_gen2 findMul hdefM hcsM hatM preMul_eq harM
      (fun a' b' v' ha' hb' hv' => mul_numeral C _ a' b' rfl ha' hb' v' hv')
      (fun w hw => ih _ hlt a x rfl ha hx w (pow_call_inv C ha hx hw)) (numeral_vals ha)
      (pow_step C hx hev)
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

/-! ### The code of `pow` -/

noncomputable def sP : RSelf :=
  ⟨`Front.Lcnf.Ex8.pow, [], Pure.instLevels kPow.levelParams [] preP, declParams dP, [u 1, u 2], 1, [], []⟩
noncomputable def R0P : RCtx := ⟨some sP, [u 2], [], [], []⟩
noncomputable def R1P : RCtx := ⟨some sP, [u 2], [u 4], [], []⟩

theorem freshP : ∀ ws, LetFresh (bindParams [] (declParams dP) ws) bodyP := by
  intro ws
  rw [params_P, bodyP_eq]
  refine .cases ?_ ?_
  · intro k ps code h y hy
    rcases altFor_P k ps code h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · simp at hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy; rcases ws with _ | ⟨w, _ | ⟨w2, _⟩⟩ <;> rfl
  · intro k ps code h ws'
    rcases altFor_P k ps code h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [codePZ_eq]
      refine .let_ ?_ fun _ => .ret
      rw [fv_p3]; rcases ws with _ | ⟨w, _ | ⟨w2, _⟩⟩ <;> rfl
    · rw [codePS_eq]
      refine .let_ ?_ fun _ => .let_ ?_ fun _ => .ret
      · rw [fv_p5]
        rcases ws with _ | ⟨w, _ | ⟨w2, _⟩⟩ <;> rcases ws' with _ | ⟨a, _⟩ <;> rfl
      · rw [fv_p6]
        rcases ws with _ | ⟨w, _ | ⟨w2, _⟩⟩ <;> rcases ws' with _ | ⟨a, _⟩ <;> rfl

section
variable (C : Expr → Expr → Prop)

theorem callP_numE : NumE σ8 C [u 4, u 1, u 2] callP := by
  intro θ _ hnum v h
  have hf := env_factsP
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  simp only [callP, substF_mkAppN, substF_const, List.map_cons, List.map_nil] at h
  obtain ⟨vs, hl, hargs, -⟩ := srcEval_app_deltaRec_inv findPow hdef hcs hat preP_eq
    (by rw [har]; rfl) h
  have hval : ∀ q, q ∈ [u 4, u 1, u 2] → (∃ w, SrcEval σ8 C (substF θ 0 (.fvar q)) w) →
      ∃ s, substF θ 0 (.fvar q) = s ∧ NatShape s := by
    intro q hq ⟨w, hw⟩
    cases hs : sfind θ q with
    | none => rw [substF_fvar_none hs] at hw; exact (srcEval_fvar_inv hw).elim
    | some s => exact ⟨s, substF_fvar_some hs, hnum q hq s hs⟩
  match vs, hl with
  | [w1, w4], _ =>
    obtain ⟨s1, e1, h1⟩ := hval (u 1) (by simp) ⟨w1, hargs 0 _ _ rfl rfl⟩
    obtain ⟨s4, e4, h4⟩ := hval (u 4) (by simp) ⟨w4, hargs 1 _ _ rfl rfl⟩
    rw [e1, e4] at h
    exact pow_numeral C _ s1 s4 rfl h1 h4 v (pow_call_inv C h1 h4 h)

theorem vRecP : VConv σ8 C (prog8 C).progS [u 4, u 1, u 2] R1P
    (.const `Front.Lcnf.Ex8.pow [.var (u 1), .var (u 4)]) callP := by
  have hf := env_factsP
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  refine VConv.recCall (s := sP) (ci := kPow) (pre := preP) (y := u 4) rfl rfl rfl
    (by simp [R1P]) ?_ findPow hdef hcs hat preP_eq rfl (by rw [har]; rfl)
    (.cons .var (.cons .var .nil))
  intro q hq
  simp only [sP, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨0, .var (u 1), rfl, rfl, .inl (.var (by simp))⟩
  · exact ⟨1, .var (u 4), rfl, rfl, .inl (.var (by simp))⟩

theorem vMulP : VConv σ8 C (prog8 C).progS [u 4, u 1, u 2] R1P
    (.const `Front.Lcnf.Ex8.mul [.const `Front.Lcnf.Ex8.pow [.var (u 1), .var (u 4)], .var (u 1)])
    callMP := by
  have hf := env_factsM
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have ha2 := arity_factsM
  simp only [Bool.and_eq_true, beq_iff_eq] at ha2
  refine VConv.appRec (Ng := [u 1, u 2]) (dg := dM) (body := bodyM) (ci := kMul) (pre := preMul)
    (p := u 2) (i := 1) ?_ rfl rfl findMul hdef hcs hat preMul_eq rfl (by decide)
    (by rw [har]; rfl) ?_ (by rw [params_M]; decide) (fun q => rfl) freshM ?_
    (by rw [params_M]; rfl) (codeM C) (.cons (vRecP C) (.cons .var .nil))
  · show (progOfComps (findConst decls8) arithEx.lcnf_comps).withSucc.ctor? `Front.Lcnf.Ex8.mul =
      none
    decide +kernel
  · rw [ha2.1]; rfl
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, _, by rw [params_M]; rfl, rfl, .inr (.inl ⟨callP, rfl, callP_numE C⟩)⟩
    · exact ⟨1, .var (u 1), by rw [params_M]; rfl, rfl, .inl (.var (by simp))⟩

/-- **The code of `pow` implements its pre-definition at its parameters.** -/
theorem codeP : VCode σ8 C (prog8 C).progS [u 1, u 2] R0P [] [] E0P bodyP := by
  have hf := env_factsP
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hlP⟩, -⟩, hl1⟩, -⟩, hlh2⟩ := hf
  have hfM := env_factsM
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hfM
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdefM, hcsM⟩, hatM⟩, harM⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hfM
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  obtain ⟨⟨⟨-, hnN⟩, hsN⟩, hmN⟩ := hN
  have hlNP : asNP.length = casesArity ivN := by simpa using factsNP
  have hM4 : lamArity (Pure.instLevels kMm.levelParams [l1] vMm) = 4 := by
    have := arity_factsM
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.2
  refine VCode.conv (e' := E1P) ?_ ?_
  · rw [E0P_eq]
    exact conv_delta unfoldMm (by rw [hlP, hM4]) (fun q => rfl)
      (fun a ha => Ex3.fixedArg_of_shape (List.all_eq_true.mp argsP_fixed a ha))
  rw [E1P_eq, bodyP_eq]
  refine VCode.natCases (c := `Nat.casesOn) (us := [l1]) (as := asNP) (iv := ivN)
    (m := .fvar (u 2)) (minor0 := minor0P) (minor1 := minor1P) (y := u 4) findCasesN casesN hlNP
    hnN (fun l hl => by rw [hl] at hsN; simpa using hsN) (by rw [hmN]; exact asNP_major) ?_ ?_
    (by rw [hmN]; exact asNP_zero) (by rw [hmN]; exact asNP_succ) altP_zero altP_succ
    (by rw [hl1]) rfl rfl (fun _ _ _ hj => by simp at hj) ?_ ?_
  · rw [csP_discr]; exact VConv.var
  · rw [csP_discr]; exact .var (by simp)
  · -- `zero`: `Nat.succ` of the discriminant
    refine VCode.conv (e' := .app (.const `Nat.succ []) (.const `Nat.zero [])) (conv_beta_unused rfl) ?_
    rw [codePZ_eq, csP_discr]
    have hv : VConv σ8 C (prog8 C).progS [u 1, u 2] R0P
        (.const `Nat.succ [.const `Nat.zero []]) (.app (.const `Nat.succ []) (.const `Nat.zero [])) :=
      VConv.succ (succOK8 C) (VConv.nat .zero) .zero
    refine VCode.let_ (e' := .app (.const `Nat.succ []) (.const `Nat.zero []))
      (fun _ _ h => by cases h) ?_ (letPre_of_strict .refl) ?_
    · exact hv
    · refine VCode.ret ?_
      rw [fv_p3, look_cons_eq]
      exact hv
  · -- `succ`: the recursive call, `mul` of it and the base
    have hR : R0P.ext (.fvar (u 2)) [u 4] = R1P := rfl
    rw [hR, minor1P_beta]
    refine VCode.conv (e' := callMP) ?_ ?_
    · rw [← E2P_eq]
      refine conv_beta (by rw [hlh2]; decide) ?_
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; exact fixedArg_fvar _
    rw [codePS_eq]
    refine VCode.let_ (e' := callP) (fun _ _ h => by cases h) ?_ ?_ ?_
    · exact vRecP C
    · exact letPre_of_strict (StrictArg.deltaRec (es := [callP, .fvar (u 1)]) (us := []) findMul
        hdefM hcsM hatM preMul_eq (by rw [harM]; rfl) (by simp) .refl)
    rw [fv_p5]
    refine VCode.let_ (e' := callMP) (fun _ _ h => by cases h) ?_ (letPre_of_strict .refl) ?_
    · exact vMulP C
    · refine VCode.ret ?_
      rw [fv_p6, look_cons_eq]
      exact vMulP C

end

/-! ### `sub` -/

noncomputable def bodyS : Code .pure := match dS.value with | .code b => b | _ => .return default
noncomputable def csS : Cases .pure := match bodyS with | .cases c => c | _ => default
noncomputable def codeSZ : Code .pure :=
  match csS.alts.toList with | [.alt _ _ c _, _] => c | _ => .return default
noncomputable def codeSS : Code .pure :=
  match csS.alts.toList with | [_, .alt _ _ c _] => c | _ => .return default
noncomputable def csS2 : Cases .pure := match codeSS with | .cases c => c | _ => default
noncomputable def codeSZ2 : Code .pure :=
  match csS2.alts.toList with | [.alt _ _ c _, _] => c | _ => .return default
noncomputable def codeSS2 : Code .pure :=
  match csS2.alts.toList with | [_, .alt _ _ c _] => c | _ => .return default
noncomputable def s5 : LetDecl .pure := match codeSS2 with | .let d _ => d | _ => default

theorem bodyS_eq : bodyS = .cases csS := rfl
theorem codeSZ_eq : codeSZ = .return (u 1) := rfl
theorem codeSS_eq : codeSS = .cases csS2 := rfl
theorem codeSZ2_eq : codeSZ2 = .return (u 1) := rfl
theorem codeSS2_eq : codeSS2 = .let s5 (.return (u 5)) := rfl
theorem csS_discr : csS.discr = u 2 := rfl
theorem csS2_discr : csS2.discr = u 1 := rfl
theorem params_S : declParams dS = [u 1, u 2] := rfl
theorem fv_s5 : s5.fvarId = u 5 := rfl
theorem altS_zero : altFor csS.alts.toList `Nat.zero = some ([], codeSZ) := rfl
theorem altS_succ : altFor csS.alts.toList `Nat.succ = some ([u 3], codeSS) := rfl
theorem altS2_zero : altFor csS2.alts.toList `Nat.zero = some ([], codeSZ2) := rfl
theorem altS2_succ : altFor csS2.alts.toList `Nat.succ = some ([u 4], codeSS2) := rfl

theorem altFor_S : ∀ k ps code, altFor csS.alts.toList k = some (ps, code) →
    (k = `Nat.zero ∧ ps = [] ∧ code = codeSZ) ∨ (k = `Nat.succ ∧ ps = [u 3] ∧ code = codeSS) := by
  intro k ps code h
  by_cases h1 : k = `Nat.zero
  · subst h1; rw [altS_zero] at h; cases h; exact .inl ⟨rfl, rfl, rfl⟩
  · by_cases h2 : k = `Nat.succ
    · subst h2; rw [altS_succ] at h; cases h; exact .inr ⟨rfl, rfl, rfl⟩
    · exfalso
      have e1 : (`Nat.zero == k) = false := by simpa using Ne.symm h1
      have e2 : (`Nat.succ == k) = false := by simpa using Ne.symm h2
      revert h
      show (((csS.alts.toList.findSome? fun
        | .alt n ps code _ => if n == k then some (ps.toList.map (·.fvarId), code) else none
        | _ => none).orElse fun _ => csS.alts.toList.findSome? fun
        | .default code => some ([], code)
        | _ => none) = some (ps, code)) → False
      have hl : csS.alts.toList.map (fun a => match a with | .alt n _ _ _ => some n | _ => none) =
        [some `Nat.zero, some `Nat.succ] := rfl
      cases hc : csS.alts.toList with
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

theorem altFor_S2 : ∀ k ps code, altFor csS2.alts.toList k = some (ps, code) →
    (k = `Nat.zero ∧ ps = [] ∧ code = codeSZ2) ∨ (k = `Nat.succ ∧ ps = [u 4] ∧ code = codeSS2) := by
  intro k ps code h
  by_cases h1 : k = `Nat.zero
  · subst h1; rw [altS2_zero] at h; cases h; exact .inl ⟨rfl, rfl, rfl⟩
  · by_cases h2 : k = `Nat.succ
    · subst h2; rw [altS2_succ] at h; cases h; exact .inr ⟨rfl, rfl, rfl⟩
    · exfalso
      have e1 : (`Nat.zero == k) = false := by simpa using Ne.symm h1
      have e2 : (`Nat.succ == k) = false := by simpa using Ne.symm h2
      revert h
      show (((csS2.alts.toList.findSome? fun
        | .alt n ps code _ => if n == k then some (ps.toList.map (·.fvarId), code) else none
        | _ => none).orElse fun _ => csS2.alts.toList.findSome? fun
        | .default code => some ([], code)
        | _ => none) = some (ps, code)) → False
      have hl : csS2.alts.toList.map (fun a => match a with | .alt n _ _ _ => some n | _ => none) =
        [some `Nat.zero, some `Nat.succ] := rfl
      cases hc : csS2.alts.toList with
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

noncomputable def kSub : ConstantInfo :=
  match findDecl decls8 `Front.Lcnf.Ex8.sub with | some ci => ci | none => default
noncomputable def kSm : ConstantInfo :=
  match findDecl decls8 `Front.Lcnf.Ex8.sub.match_1 with | some ci => ci | none => default
noncomputable def vSm : Expr := match kSm with | .defnInfo v => v.value | _ => default

noncomputable def E0S : Expr :=
  betaN (Pure.instLevels kSub.levelParams [] preS) [.fvar (u 1), .fvar (u 2)]
noncomputable def argsS : List Expr :=
  match E0S with
  | .app (.app (.app (.app (.app (.app _ a) b) c) d) e) f => [a, b, c, d, e, f]
  | _ => []
theorem E0S_eq : E0S = mkAppN (.const `Front.Lcnf.Ex8.sub.match_1 [l1]) argsS.toArray := rfl

noncomputable def E1S : Expr := betaN (Pure.instLevels kSm.levelParams [l1] vSm) argsS
noncomputable def asNS : List Expr :=
  match E1S with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem E1S_eq : E1S = mkAppN (.const `Nat.casesOn [l1]) asNS.toArray := rfl

noncomputable def h1S : Expr := match argsS with | [_, _, _, h, _, _] => h | _ => default
noncomputable def h2S : Expr := match argsS with | [_, _, _, _, h, _] => h | _ => default
noncomputable def h3S : Expr := match argsS with | [_, _, _, _, _, h] => h | _ => default
noncomputable def minor0S : Expr := .app h1S (.fvar (u 1))
noncomputable def minor1S : Expr := match asNS with | [_, _, _, m] => m | _ => default
theorem asNS_major : asNS[0 + 1 + 0]? = some (.fvar (u 2)) := rfl
theorem asNS_zero : asNS[0 + 1 + 0 + 1]? = some minor0S := rfl
theorem asNS_succ : asNS[0 + 1 + 0 + 2]? = some minor1S := rfl
theorem minor0S_beta : betaN h1S [.fvar (u 1)] = .fvar (u 1) := rfl

noncomputable def E2S : Expr := betaN minor1S [.fvar (u 3)]
noncomputable def asNS2 : List Expr :=
  match E2S with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem E2S_eq : E2S = mkAppN (.const `Nat.casesOn [l1]) asNS2.toArray := rfl
noncomputable def minor0S2 : Expr := .app h2S (.fvar (u 3))
noncomputable def minor1S2 : Expr := match asNS2 with | [_, _, _, m] => m | _ => default
theorem asNS2_major : asNS2[0 + 1 + 0]? = some (.fvar (u 1)) := rfl
theorem asNS2_zero : asNS2[0 + 1 + 0 + 1]? = some minor0S2 := rfl
theorem asNS2_succ : asNS2[0 + 1 + 0 + 2]? = some minor1S2 := rfl
theorem minor0S2_beta : betaN h2S [.fvar (u 3)] = .const `Nat.zero [] := rfl
theorem minor1S2_beta : betaN minor1S2 [.fvar (u 4)] =
    mkAppN h3S [.fvar (u 4), .fvar (u 3)].toArray := rfl

/-- The recursive call of `sub` on the two fields. -/
noncomputable def callS : Expr :=
  mkAppN (.const `Front.Lcnf.Ex8.sub []) [.fvar (u 4), .fvar (u 3)].toArray
theorem E3S_eq : betaN h3S [.fvar (u 4), .fvar (u 3)] = callS := rfl

theorem findSub : findDecl σ8.decls `Front.Lcnf.Ex8.sub = some kSub := rfl
theorem preS_eq : σ8.recPre? kSub = some preS := rfl
theorem unfoldSm : σ8.unfold? `Front.Lcnf.Ex8.sub.match_1 = some (kSm, vSm) := rfl

theorem env_factsS : (kSub.isDefinition && (σ8.casesOn? `Front.Lcnf.Ex8.sub).isNone &&
    !σ8.isAtom `Front.Lcnf.Ex8.sub && lamArity preS == 2 && kSub.levelParams.isEmpty &&
    argsS.length == 6 && asNS.length == 4 && asNS2.length == 4 && lamArity minor1S == 1 &&
    lamArity minor1S2 == 1 && lamArity h1S == 1 && lamArity h2S == 1 && lamArity h3S == 2) = true := by
  decide +kernel

theorem arity_factsS : (lamArity (Pure.instLevels kSub.levelParams [] preS) == 2 &&
    lamArity (Pure.instLevels kSm.levelParams [l1] vSm) == 6) = true := by decide +kernel

theorem argsS_fixed : argsS.all Ex3.fixedShape = true := by decide +kernel
theorem factsNS : (asNS.length == casesArity ivN && asNS2.length == casesArity ivN) = true := by
  decide +kernel

section
variable (C : Expr → Expr → Prop)

/-- The three cases of `srcEval_natCases_inv` on a numeral major premise, as two: the `zero`
alternative, or the `succ` alternative at a smaller numeral. -/
theorem natCases_num {as : List Expr} {mv v : Expr} (hmv : NatShape mv)
    (h : (mv = .lit (.natVal 0) ∧ ∃ alt, as[casesMajor ivN + 1]? = some alt ∧ SrcEval σ8 C alt v) ∨
      (∃ k, mv = .lit (.natVal (k + 1)) ∧ ∃ alt, as[casesMajor ivN + 2]? = some alt ∧
        SrcEval σ8 C (.app alt (.lit (.natVal k))) v) ∨
      (∃ i fs alt, CtorValue σ8 ``Nat mv i fs ∧ as[casesMajor ivN + 1 + i]? = some alt ∧
        SrcEval σ8 C (mkAppN alt fs.toArray) v)) :
    (∃ alt, as[2]? = some alt ∧ SrcEval σ8 C alt v) ∨
    (∃ x alt, NatShape x ∧ numVal x < numVal mv ∧ as[3]? = some alt ∧
      SrcEval σ8 C (.app alt x) v) := by
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  have hmN := hN.2
  rw [hmN] at h
  rcases h with ⟨-, alt, halt, hev⟩ | ⟨k, rfl, alt, halt, hev⟩ | ⟨i, fs, alt, hcv, halt, hev⟩
  · exact .inl ⟨alt, halt, hev⟩
  · exact .inr ⟨_, alt, .lit k, by simp [numVal], halt, hev⟩
  · obtain ⟨c, us, cv, ps, hc, -, hi, hps, hfs, hmv'⟩ := hcv
    have hcf := cvFacts
    simp only [Bool.and_eq_true, beq_iff_eq] at hcf
    obtain ⟨⟨⟨hz0, hs1⟩, hzp⟩, hzf⟩ := hcf
    have hS := succFacts
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hS
    obtain ⟨⟨-, hpS⟩, hfS⟩ := hS
    cases hmv with
    | lit k => exact absurd hmv' (mkAppN_const_ne (fun _ _ h => by cases h))
    | zero =>
      obtain ⟨rfl, -, hpf⟩ := SimIota.mkAppN_inj (as := []) hmv'
      have := hc.symm.trans findZero; cases this
      rw [hz0] at hi; subst hi
      have hf0 : fs = [] := by
        have := congrArg List.length hpf; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
      subst hf0
      exact .inl ⟨alt, halt, hev⟩
    | @succ _ b' hb' =>
      obtain ⟨rfl, -, hpf⟩ := SimIota.mkAppN_inj (as := [b']) hmv'
      have := hc.symm.trans findSucc; cases this
      rw [hs1] at hi; subst hi
      have hp0 : ps = [] := List.eq_nil_of_length_eq_zero (by rw [hps, hpS])
      subst hp0
      simp only [List.nil_append] at hpf
      subst hpf
      exact .inr ⟨b', alt, hb', by simp [numVal], halt, hev⟩

theorem sub_call_inv {a b v : Expr} (ha : NatShape a) (hb : NatShape b)
    (h : SrcEval σ8 C (mkAppN (.const `Front.Lcnf.Ex8.sub []) [a, b].toArray) v) :
    SrcEval σ8 C (mkAppN (Pure.instLevels kSub.levelParams [] preS) [a, b].toArray) v := by
  have hf := env_factsS
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  obtain ⟨vs, hl, hargs, hv⟩ := srcEval_app_deltaRec_inv findSub hdef hcs hat preS_eq
    (by rw [har]; rfl) h
  have hvs : vs = [a, b] := eq_of_fixed (fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact numeral_fixed (natOK8 C) ha
    · exact numeral_fixed (natOK8 C) hb) hl hargs
  subst hvs
  exact hv

theorem sub_unfold {a b v : Expr} (ha : NatShape a) (hb : NatShape b)
    (hv : SrcEval σ8 C (mkAppN (Pure.instLevels kSub.levelParams [] preS) [a, b].toArray) v) :
    SrcEval σ8 C (mkAppN (.const `Nat.casesOn [l1]) (asNS.map (substF (θ4 b b a b) 0)).toArray) v := by
  have hf := env_factsS
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hlS⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have ha2 := arity_factsS
  simp only [Bool.and_eq_true, beq_iff_eq] at ha2
  obtain ⟨hA2, hM6⟩ := ha2
  have h1 := srcEval_betaN (M := Pure.instLevels kSub.levelParams [] preS) [a, b]
    (by rw [hA2]; simp) (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact numeral_fixed (natOK8 C) ha
      · exact numeral_fixed (natOK8 C) hb) v hv
  have hab : [a, b] = [Expr.fvar (u 1), .fvar (u 2)].map (substF (θ4 b b a b) 0) := by
    simp [subst4_1, subst4_2]
  rw [hab, ← substF_closed (M := Pure.instLevels kSub.levelParams [] preS) (fun q => rfl)
    (θ4 b b a b) 0, ← substF_betaN_gen _ _ _ (by rw [hA2]; decide)] at h1
  change SrcEval σ8 C (substF (θ4 b b a b) 0 E0S) v at h1
  rw [E0S_eq, substF_mkAppN, substF_const] at h1
  obtain ⟨vs', hl', hargs', hv'⟩ := srcEval_app_delta unfoldSm _ (by rw [hM6]; simp [hlS]) v h1
  have hvs' : vs' = argsS.map (substF (θ4 b b a b) 0) := eq_of_fixed (fun e he => by
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact Ex3.fixedArg_of_shape (List.all_eq_true.mp argsS_fixed e0 he0) _
      (res4 C hb hb ha hb)) hl' hargs'
  subst hvs'
  rw [← substF_closed (M := Pure.instLevels kSm.levelParams [l1] vSm) (fun q => rfl) (θ4 b b a b) 0,
    ← substF_betaN_gen _ _ _ (by rw [hM6, hlS])] at hv'
  change SrcEval σ8 C (substF (θ4 b b a b) 0 E1S) v at hv'
  rw [E1S_eq, substF_mkAppN, substF_const] at hv'
  exact hv'

theorem minor1S_ext (x y z a b : Expr) :
    substF (θ4 z y a b) 0 minor1S = substF (θ4 x x a b) 0 minor1S := by
  refine substF_ext _ 0 fun q hq => ?_
  have h4 : q ≠ u 4 := by
    rintro rfl
    exact absurd hq (by decide +kernel)
  have h3 : q ≠ u 3 := by
    rintro rfl
    exact absurd hq (by decide +kernel)
  have e4 : (u 4 == q) = false := by simpa using Ne.symm h4
  have e3 : (u 3 == q) = false := by simpa using Ne.symm h3
  simp [θ4, sfind, List.find?, e4, e3]

theorem minor1S2_ext (y z x a b : Expr) :
    substF (θ4 z x a b) 0 minor1S2 = substF (θ4 y x a b) 0 minor1S2 := by
  refine substF_ext _ 0 fun q hq => ?_
  have h4 : q ≠ u 4 := by
    rintro rfl
    exact absurd hq (by decide +kernel)
  have e4 : (u 4 == q) = false := by simpa using Ne.symm h4
  simp [θ4, sfind, List.find?, e4]

/-- **The pre-definition of `sub` on numerals evaluates only to numerals.** -/
theorem sub_numeral : ∀ (n : Nat) (a b : Expr), numVal b = n → NatShape a → NatShape b →
    ∀ v, SrcEval σ8 C (mkAppN (Pure.instLevels kSub.levelParams [] preS) [a, b].toArray) v →
      NatShape v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn ha hb v h
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  obtain ⟨⟨⟨-, hnN⟩, hsN⟩, hmN⟩ := hN
  have hNS := factsNS
  simp only [Bool.and_eq_true, beq_iff_eq] at hNS
  obtain ⟨hlNS, hlNS2⟩ := hNS
  have hf := env_factsS
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hl1⟩, hl12⟩, hlh1⟩, hlh2⟩, hlh3⟩ := hf
  have hv := sub_unfold C ha hb h
  obtain ⟨m, mv, hm, hmv, hcase⟩ := srcEval_natCases_inv findCasesN casesN
    (by rw [List.length_map, hlNS]) hnN (fun l hl => by rw [hl] at hsN; simpa using hsN) hv
  rw [hmN, List.getElem?_map, show asNS[1]? = some (.fvar (u 2)) from asNS_major] at hm
  cases hm
  rw [subst4_2] at hmv
  have hmb := numeral_fixed (natOK8 C) hb _ hmv
  subst hmb
  rcases natCases_num C hb hcase with ⟨alt, halt, hev⟩ | ⟨x, alt, hx, hlt, halt, hev⟩
  · -- `b = 0`: `a`
    rw [List.getElem?_map, show asNS[2]? = some minor0S from asNS_zero] at halt
    cases halt
    have hev' : SrcEval σ8 C (mkAppN h1S [a].toArray) v := by
      have : substF (θ4 mv mv a mv) 0 minor0S = .app h1S a := by
        show Expr.app (substF _ 0 h1S) (substF _ 0 (.fvar (u 1))) = _
        rw [subst4_1, substF_closed (M := h1S) (fun q => rfl)]
      rw [this] at hev; exact hev
    have hb1 := srcEval_betaN (M := h1S) [a] (by rw [hlh1]; simp)
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; exact numeral_fixed (natOK8 C) ha) v hev'
    have ha' : [a] = [Expr.fvar (u 1)].map (substF (θ4 mv mv a mv) 0) := by simp [subst4_1]
    rw [ha', ← substF_closed (M := h1S) (fun q => rfl) (θ4 mv mv a mv) 0,
      ← substF_betaN_gen _ _ _ (by rw [hlh1]; decide), minor0S_beta, subst4_1] at hb1
    rw [numeral_fixed (natOK8 C) ha _ hb1]
    exact ha
  · -- `b = x + 1`: the `cases` on `a`
    rw [List.getElem?_map, show asNS[3]? = some minor1S from asNS_succ] at halt
    cases halt
    rw [minor1S_ext x mv mv a mv] at hev
    have hfx : ∀ e ∈ [x], SimIota.Fixed σ8 C e := fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; exact numeral_fixed (natOK8 C) hx
    have hev1 : SrcEval σ8 C (mkAppN (substF (θ4 x x a mv) 0 minor1S) [x].toArray) v := hev
    have h1 := srcEval_betaN (M := substF (θ4 x x a mv) 0 minor1S) [x]
      (le_trans (by rw [hl1]; simp) (lamArity_substF _ minor1S 0)) hfx v hev1
    have hx1 : [x] = [Expr.fvar (u 3)].map (substF (θ4 x x a mv) 0) := by simp [subst4_3]
    rw [hx1, ← substF_betaN_gen _ _ _ (by rw [hl1]; decide)] at h1
    change SrcEval σ8 C (substF (θ4 x x a mv) 0 E2S) v at h1
    rw [E2S_eq, substF_mkAppN, substF_const] at h1
    obtain ⟨m2, mv2, hm2, hmv2, hcase2⟩ := srcEval_natCases_inv findCasesN casesN
      (by rw [List.length_map, hlNS2]) hnN (fun l hl => by rw [hl] at hsN; simpa using hsN) h1
    rw [hmN, List.getElem?_map, show asNS2[1]? = some (.fvar (u 1)) from asNS2_major] at hm2
    cases hm2
    rw [subst4_1] at hmv2
    have hma := numeral_fixed (natOK8 C) ha _ hmv2
    subst hma
    rcases natCases_num C ha hcase2 with ⟨alt, halt, hev⟩ | ⟨y, alt, hy, -, halt, hev⟩
    · -- `a = 0`: `Nat.zero`
      rw [List.getElem?_map, show asNS2[2]? = some minor0S2 from asNS2_zero] at halt
      cases halt
      have hev' : SrcEval σ8 C (mkAppN h2S [x].toArray) v := by
        have : substF (θ4 x x mv2 mv) 0 minor0S2 = .app h2S x := by
          show Expr.app (substF _ 0 h2S) (substF _ 0 (.fvar (u 3))) = _
          rw [subst4_3, substF_closed (M := h2S) (fun q => rfl)]
        rw [this] at hev; exact hev
      have hb1 := srcEval_betaN (M := h2S) [x] (by rw [hlh2]; simp) hfx v hev'
      rw [hx1, ← substF_closed (M := h2S) (fun q => rfl) (θ4 x x mv2 mv) 0,
        ← substF_betaN_gen _ _ _ (by rw [hlh2]; decide), minor0S2_beta, substF_const] at hb1
      rw [numeral_fixed (natOK8 C) .zero _ hb1]
      exact .zero
    · -- `a = y + 1`: `sub y x`
      rw [List.getElem?_map, show asNS2[3]? = some minor1S2 from asNS2_succ] at halt
      cases halt
      rw [minor1S2_ext y x x mv2 mv] at hev
      have hfy : ∀ e ∈ [y], SimIota.Fixed σ8 C e := fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; exact numeral_fixed (natOK8 C) hy
      have hev1 : SrcEval σ8 C (mkAppN (substF (θ4 y x mv2 mv) 0 minor1S2) [y].toArray) v := hev
      have h2 := srcEval_betaN (M := substF (θ4 y x mv2 mv) 0 minor1S2) [y]
        (le_trans (by rw [hl12]; simp) (lamArity_substF _ minor1S2 0)) hfy v hev1
      have hy1 : [y] = [Expr.fvar (u 4)].map (substF (θ4 y x mv2 mv) 0) := by simp [subst4_4]
      rw [hy1, ← substF_betaN_gen _ _ _ (by rw [hl12]; decide), minor1S2_beta, substF_mkAppN,
        substF_closed (M := h3S) (fun q => rfl)] at h2
      simp only [List.map_cons, List.map_nil, subst4_4, subst4_3] at h2
      have h3 := srcEval_betaN (M := h3S) [y, x] (by rw [hlh3]; simp) (fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact numeral_fixed (natOK8 C) hy
          · exact numeral_fixed (natOK8 C) hx) v h2
      have hyx : [y, x] = [Expr.fvar (u 4), .fvar (u 3)].map (substF (θ4 y x mv2 mv) 0) := by
        simp [subst4_4, subst4_3]
      rw [hyx, ← substF_closed (M := h3S) (fun q => rfl) (θ4 y x mv2 mv) 0,
        ← substF_betaN_gen _ _ _ (by rw [hlh3]; decide), E3S_eq] at h3
      simp only [callS, substF_mkAppN, substF_const, List.map_cons, List.map_nil, subst4_4,
        subst4_3] at h3
      exact ih _ (hn ▸ hlt) y x rfl hy hx v (sub_call_inv C hy hx h3)

end

/-! ### The code of `sub` -/

noncomputable def sS : RSelf :=
  ⟨`Front.Lcnf.Ex8.sub, [], Pure.instLevels kSub.levelParams [] preS, declParams dS, [u 1, u 2], 1, [], []⟩
noncomputable def R0S : RCtx := ⟨some sS, [u 2], [], [], []⟩
noncomputable def R1S : RCtx := ⟨some sS, [u 2], [u 3], [], []⟩

theorem freshS : ∀ ws, LetFresh (bindParams [] (declParams dS) ws) bodyS := by
  intro ws
  rw [params_S, bodyS_eq]
  refine .cases ?_ ?_
  · intro k ps code h y hy
    rcases altFor_S k ps code h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · simp at hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy; rcases ws with _ | ⟨w, _ | ⟨w2, _⟩⟩ <;> rfl
  · intro k ps code h ws'
    rcases altFor_S k ps code h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [codeSZ_eq]; exact .ret
    · rw [codeSS_eq]
      refine .cases ?_ ?_
      · intro k ps code h y hy
        rcases altFor_S2 k ps code h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
        · simp at hy
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy
          rcases ws with _ | ⟨w, _ | ⟨w2, _⟩⟩ <;> rcases ws' with _ | ⟨a, _⟩ <;> rfl
      · intro k ps code h ws''
        rcases altFor_S2 k ps code h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
        · rw [codeSZ2_eq]; exact .ret
        · rw [codeSS2_eq]
          refine .let_ ?_ fun _ => .ret
          rw [fv_s5]
          rcases ws with _ | ⟨w, _ | ⟨w2, _⟩⟩ <;> rcases ws' with _ | ⟨a, _⟩ <;>
            rcases ws'' with _ | ⟨b, _⟩ <;> rfl

section
variable (C : Expr → Expr → Prop)

theorem vRecS : VConv σ8 C (prog8 C).progS [u 4, u 3, u 1, u 2] R1S
    (.const `Front.Lcnf.Ex8.sub [.var (u 4), .var (u 3)]) callS := by
  have hf := env_factsS
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  refine VConv.recCall (s := sS) (ci := kSub) (pre := preS) (y := u 3) rfl rfl rfl
    (by simp [R1S]) ?_ findSub hdef hcs hat preS_eq rfl (by rw [har]; rfl)
    (.cons .var (.cons .var .nil))
  intro q hq
  simp only [sS, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨0, .var (u 4), rfl, rfl, .inl (.var (by simp))⟩
  · exact ⟨1, .var (u 3), rfl, rfl, .inl (.var (by simp))⟩

/-- **The code of `sub` implements its pre-definition at its parameters** (two nested
`natCases`, the discriminant returned in the inner `zero` alternative). -/
theorem codeSb : VCode σ8 C (prog8 C).progS [u 1, u 2] R0S [] [] E0S bodyS := by
  have hf := env_factsS
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hlS⟩, -⟩, -⟩, hl1⟩, hl12⟩, hlh1⟩, hlh2⟩, hlh3⟩ := hf
  have ha2 := arity_factsS
  simp only [Bool.and_eq_true, beq_iff_eq] at ha2
  have hN := factsN
  simp only [Bool.and_eq_true, beq_iff_eq] at hN
  obtain ⟨⟨⟨-, hnN⟩, hsN⟩, hmN⟩ := hN
  have hNS := factsNS
  simp only [Bool.and_eq_true, beq_iff_eq] at hNS
  obtain ⟨hlNS, hlNS2⟩ := hNS
  refine VCode.conv (e' := E1S) ?_ ?_
  · rw [E0S_eq]
    exact conv_delta unfoldSm (by rw [hlS, ha2.2]) (fun q => rfl)
      (fun a ha => Ex3.fixedArg_of_shape (List.all_eq_true.mp argsS_fixed a ha))
  rw [E1S_eq, bodyS_eq]
  refine VCode.natCases (c := `Nat.casesOn) (us := [l1]) (as := asNS) (iv := ivN)
    (m := .fvar (u 2)) (minor0 := minor0S) (minor1 := minor1S) (y := u 3) findCasesN casesN hlNS
    hnN (fun l hl => by rw [hl] at hsN; simpa using hsN) (by rw [hmN]; exact asNS_major) ?_ ?_
    (by rw [hmN]; exact asNS_zero) (by rw [hmN]; exact asNS_succ) altS_zero altS_succ
    (by rw [hl1]) rfl rfl (fun _ _ _ hj => by simp at hj) ?_ ?_
  · rw [csS_discr]; exact VConv.var
  · rw [csS_discr]; exact .var (by simp)
  · -- second argument `0`: the first
    refine VCode.conv (e' := .fvar (u 1)) ?_ ?_
    · rw [← minor0S_beta]
      exact conv_beta (M := h1S) (es := [.fvar (u 1)]) (by rw [hlh1]; decide)
        (fun a ha => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                        subst ha; exact fixedArg_fvar _)
    rw [codeSZ_eq]
    exact VCode.ret VConv.var
  · -- second argument `x + 1`: `cases` on the first
    have hR : R0S.ext (.fvar (u 2)) [u 3] = R1S := rfl
    rw [hR]
    change VCode σ8 C (prog8 C).progS [u 3, u 1, u 2] R1S [] [] E2S codeSS
    rw [E2S_eq, codeSS_eq]
    refine VCode.natCases (c := `Nat.casesOn) (us := [l1]) (as := asNS2) (iv := ivN)
      (m := .fvar (u 1)) (minor0 := minor0S2) (minor1 := minor1S2) (y := u 4) findCasesN casesN
      hlNS2 hnN (fun l hl => by rw [hl] at hsN; simpa using hsN) (by rw [hmN]; exact asNS2_major)
      ?_ ?_ (by rw [hmN]; exact asNS2_zero) (by rw [hmN]; exact asNS2_succ) altS2_zero altS2_succ
      (by rw [hl12]) rfl rfl (fun _ _ _ hj => by simp at hj) ?_ ?_
    · rw [csS2_discr]; exact VConv.var
    · rw [csS2_discr]; exact .var (by simp)
    · -- first argument `0`: `Nat.zero`, the discriminant
      refine VCode.conv (e' := .const `Nat.zero []) ?_ ?_
      · rw [← minor0S2_beta]
        exact conv_beta (M := h2S) (es := [.fvar (u 3)]) (by rw [hlh2]; decide)
          (fun a ha => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                          subst ha; exact fixedArg_fvar _)
      rw [codeSZ2_eq, csS2_discr]
      refine VCode.ret ?_
      rw [look_cons_eq]
      exact VConv.nat .zero
    · -- first argument `y + 1`: `sub y x`
      have hR2 : R1S.ext (.fvar (u 1)) [u 4] = R1S := rfl
      rw [hR2, minor1S2_beta]
      refine VCode.conv (e' := callS) ?_ ?_
      · rw [← E3S_eq]
        refine conv_beta (by rw [hlh3]; decide) ?_
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> exact fixedArg_fvar _
      rw [codeSS2_eq]
      refine VCode.let_ (e' := callS) (fun _ _ h => by cases h) ?_ (letPre_of_strict .refl) ?_
      · exact vRecS C
      · refine VCode.ret ?_
        rw [fv_s5, look_cons_eq]
        exact vRecS C

end

/-! ### The code of `benchArith` -/

noncomputable def bodyB : Code .pure := match dB.value with | .code b => b | _ => .return default
noncomputable def b2 : LetDecl .pure := match bodyB with | .let d _ => d | _ => default
noncomputable def b3 : LetDecl .pure := match bodyB with | .let _ (.let d _) => d | _ => default
noncomputable def b4 : LetDecl .pure :=
  match bodyB with | .let _ (.let _ (.let d _)) => d | _ => default
noncomputable def b5 : LetDecl .pure :=
  match bodyB with | .let _ (.let _ (.let _ (.let d _))) => d | _ => default
noncomputable def b6 : LetDecl .pure :=
  match bodyB with | .let _ (.let _ (.let _ (.let _ (.let d _)))) => d | _ => default
noncomputable def b7 : LetDecl .pure :=
  match bodyB with | .let _ (.let _ (.let _ (.let _ (.let _ (.let d _))))) => d | _ => default

theorem bodyB_eq : bodyB = .let b2 (.let b3 (.let b4 (.let b5 (.let b6 (.let b7 (.return (u 7))))))) :=
  rfl
theorem params_B : declParams dB = [u 1] := rfl
theorem fv_b2 : b2.fvarId = u 2 := rfl
theorem fv_b3 : b3.fvarId = u 3 := rfl
theorem fv_b4 : b4.fvarId = u 4 := rfl
theorem fv_b5 : b5.fvarId = u 5 := rfl
theorem fv_b6 : b6.fvarId = u 6 := rfl
theorem fv_b7 : b7.fvarId = u 7 := rfl

noncomputable def kB : ConstantInfo :=
  match findDecl decls8 `Front.Lcnf.Ex8.benchArith with | some ci => ci | none => default
noncomputable def vB : Expr := match kB with | .defnInfo v => v.value | _ => default
theorem unfoldB : σ8.unfold? `Front.Lcnf.Ex8.benchArith = some (kB, vB) := rfl

/-- The kernel calls of `benchArith`'s body at the parameter `u 1`. -/
noncomputable def cM : Expr :=
  mkAppN (.const `Front.Lcnf.Ex8.mul []) [.lit (.natVal 3), .fvar (u 1)].toArray
noncomputable def cS : Expr := mkAppN (.const `Front.Lcnf.Ex8.sub []) [cM, .fvar (u 1)].toArray
noncomputable def cA : Expr := mkAppN (.const `Front.Lcnf.Ex8.add []) [cS, .lit (.natVal 3)].toArray
noncomputable def cP : Expr := mkAppN (.const `Front.Lcnf.Ex8.pow []) [.lit (.natVal 2), cA].toArray
theorem EB_eq : betaN (Pure.instLevels kB.levelParams [] vB) [.fvar (u 1)] = cP := rfl
theorem lamB : lamArity (Pure.instLevels kB.levelParams [] vB) = 1 := by decide +kernel

theorem freshB : ∀ ws, LetFresh (bindParams [] (declParams dB) ws) bodyB := by
  intro ws
  rw [params_B, bodyB_eq]
  refine .let_ ?_ fun _ => .let_ ?_ fun _ => .let_ ?_ fun _ => .let_ ?_ fun _ => .let_ ?_ fun _ =>
    .let_ ?_ fun _ => .ret
  · rw [fv_b2]; rcases ws with _ | ⟨w, _⟩ <;> rfl
  · rw [fv_b3, fv_b2]; rcases ws with _ | ⟨w, _⟩ <;> rfl
  · rw [fv_b4, fv_b3, fv_b2]; rcases ws with _ | ⟨w, _⟩ <;> rfl
  · rw [fv_b5, fv_b4, fv_b3, fv_b2]; rcases ws with _ | ⟨w, _⟩ <;> rfl
  · rw [fv_b6, fv_b5, fv_b4, fv_b3, fv_b2]; rcases ws with _ | ⟨w, _⟩ <;> rfl
  · rw [fv_b7, fv_b6, fv_b5, fv_b4, fv_b3, fv_b2]; rcases ws with _ | ⟨w, _⟩ <;> rfl

theorem substF_lit' (θ : List (FVarId × Expr)) (k : Nat) (l : Literal) :
    substF θ k (.lit l) = .lit l := rfl

section
variable (C : Expr → Expr → Prop)

/-- A variable of `N` has numerals as values under a substitution of numerals at `N`. -/
theorem fvar_vals {N : List FVarId} {θ : List (FVarId × Expr)}
    (hnum : ∀ q ∈ N, ∀ s, sfind θ q = some s → NatShape s) {q : FVarId} (hq : q ∈ N) :
    ∀ w, SrcEval σ8 C (substF θ 0 (.fvar q)) w → NatShape w := by
  intro w hw
  cases hs : sfind θ q with
  | none => rw [substF_fvar_none hs] at hw; exact (srcEval_fvar_inv hw).elim
  | some s =>
    rw [substF_fvar_some hs] at hw
    exact numeral_vals (hnum q hq s hs) w hw

theorem mul_gen {e1 e2 v : Expr} (h1 : ∀ w, SrcEval σ8 C e1 w → NatShape w)
    (h2 : ∀ w, SrcEval σ8 C e2 w → NatShape w)
    (h : SrcEval σ8 C (mkAppN (.const `Front.Lcnf.Ex8.mul []) [e1, e2].toArray) v) : NatShape v := by
  have hf := env_factsM
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  exact numeral_gen2 findMul hdef hcs hat preMul_eq har
    (fun a b v ha hb hv => mul_numeral C _ a b rfl ha hb v hv) h1 h2 h

theorem sub_gen {e1 e2 v : Expr} (h1 : ∀ w, SrcEval σ8 C e1 w → NatShape w)
    (h2 : ∀ w, SrcEval σ8 C e2 w → NatShape w)
    (h : SrcEval σ8 C (mkAppN (.const `Front.Lcnf.Ex8.sub []) [e1, e2].toArray) v) : NatShape v := by
  have hf := env_factsS
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  exact numeral_gen2 findSub hdef hcs hat preS_eq har
    (fun a b v ha hb hv => sub_numeral C _ a b rfl ha hb v hv) h1 h2 h

theorem add_gen {e1 e2 v : Expr} (h1 : ∀ w, SrcEval σ8 C e1 w → NatShape w)
    (h2 : ∀ w, SrcEval σ8 C e2 w → NatShape w)
    (h : SrcEval σ8 C (mkAppN (.const `Front.Lcnf.Ex8.add []) [e1, e2].toArray) v) : NatShape v := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  exact numeral_gen2 findA hdef hcs hat preA har
    (fun a b v ha hb hv => add_numeral C _ a b rfl ha hb v hv) h1 h2 h

theorem numE_cM : NumE σ8 C [u 1] cM := by
  intro θ _ hnum v h
  simp only [cM, substF_mkAppN, substF_const, substF_lit', List.map_cons, List.map_nil] at h
  exact mul_gen C (numeral_vals (.lit 3)) (fvar_vals C hnum (by simp)) h

theorem numE_cS : NumE σ8 C [u 1] cS := by
  intro θ _ hnum v h
  simp only [cS, cM, substF_mkAppN, substF_const, substF_lit', List.map_cons, List.map_nil] at h
  exact sub_gen C (fun w hw => mul_gen C (numeral_vals (.lit 3)) (fvar_vals C hnum (by simp)) hw)
    (fvar_vals C hnum (by simp)) h

theorem numE_cA : NumE σ8 C [u 1] cA := by
  intro θ _ hnum v h
  simp only [cA, cS, cM, substF_mkAppN, substF_const, substF_lit', List.map_cons,
    List.map_nil] at h
  exact add_gen C (fun w hw => sub_gen C
      (fun w' hw' => mul_gen C (numeral_vals (.lit 3)) (fvar_vals C hnum (by simp)) hw')
      (fvar_vals C hnum (by simp)) hw) (numeral_vals (.lit 3)) h

theorem vMB : VConv σ8 C (prog8 C).progS [u 1] RCtx.none
    (.const `Front.Lcnf.Ex8.mul [.lit (.nat 3), .var (u 1)]) cM := by
  have hf := env_factsM
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have ha2 := arity_factsM
  simp only [Bool.and_eq_true, beq_iff_eq] at ha2
  refine VConv.appRec (Ng := [u 1, u 2]) (dg := dM) (body := bodyM) (ci := kMul) (pre := preMul)
    (p := u 2) (i := 1) ?_ rfl rfl findMul hdef hcs hat preMul_eq rfl (by decide)
    (by rw [har]; rfl) ?_ (by rw [params_M]; decide) (fun q => rfl) freshM ?_
    (by rw [params_M]; rfl) (codeM C) (.cons (.nat (.lit 3)) (.cons .var .nil))
  · show (progOfComps (findConst decls8) arithEx.lcnf_comps).withSucc.ctor? `Front.Lcnf.Ex8.mul =
      none
    decide +kernel
  · rw [ha2.1]; rfl
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, .lit (.nat 3), by rw [params_M]; rfl, rfl, .inl (.lit 3)⟩
    · exact ⟨1, .var (u 1), by rw [params_M]; rfl, rfl, .inl (.var (by simp))⟩

theorem vSB : VConv σ8 C (prog8 C).progS [u 1] RCtx.none
    (.const `Front.Lcnf.Ex8.sub [.const `Front.Lcnf.Ex8.mul [.lit (.nat 3), .var (u 1)], .var (u 1)])
    cS := by
  have hf := env_factsS
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have ha2 := arity_factsS
  simp only [Bool.and_eq_true, beq_iff_eq] at ha2
  refine VConv.appRec (Ng := [u 1, u 2]) (dg := dS) (body := bodyS) (ci := kSub) (pre := preS)
    (p := u 2) (i := 1) ?_ rfl rfl findSub hdef hcs hat preS_eq rfl (by decide)
    (by rw [har]; rfl) ?_ (by rw [params_S]; decide) (fun q => rfl) freshS ?_
    (by rw [params_S]; rfl) (codeSb C) (.cons (vMB C) (.cons .var .nil))
  · show (progOfComps (findConst decls8) arithEx.lcnf_comps).withSucc.ctor? `Front.Lcnf.Ex8.sub =
      none
    decide +kernel
  · rw [ha2.1]; rfl
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, _, by rw [params_S]; rfl, rfl, .inr (.inl ⟨cM, rfl, numE_cM C⟩)⟩
    · exact ⟨1, .var (u 1), by rw [params_S]; rfl, rfl, .inl (.var (by simp))⟩

theorem vAB : VConv σ8 C (prog8 C).progS [u 1] RCtx.none
    (.const `Front.Lcnf.Ex8.add [.const `Front.Lcnf.Ex8.sub
      [.const `Front.Lcnf.Ex8.mul [.lit (.nat 3), .var (u 1)], .var (u 1)], .lit (.nat 3)]) cA := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have ha2 := arity_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at ha2
  refine VConv.appRec (Ng := [u 1, u 2]) (dg := dA) (body := bodyA) (ci := kA) (pre := preV)
    (p := u 1) (i := 0) ?_ rfl rfl findA hdef hcs hat preA rfl (by decide) (by rw [har]; rfl) ?_
    (by rw [params_A]; decide) (fun q => rfl) freshA ?_ (by rw [params_A]; rfl) (codeA C)
    (.cons (vSB C) (.cons (.nat (.lit 3)) .nil))
  · show (progOfComps (findConst decls8) arithEx.lcnf_comps).withSucc.ctor? `Front.Lcnf.Ex8.add =
      none
    decide +kernel
  · rw [ha2.1]; rfl
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, _, by rw [params_A]; rfl, rfl, .inr (.inl ⟨cS, rfl, numE_cS C⟩)⟩
    · exact ⟨1, .lit (.nat 3), by rw [params_A]; rfl, rfl, .inl (.lit 3)⟩

theorem vPB : VConv σ8 C (prog8 C).progS [u 1] RCtx.none
    (.const `Front.Lcnf.Ex8.pow [.lit (.nat 2), .const `Front.Lcnf.Ex8.add [.const `Front.Lcnf.Ex8.sub
      [.const `Front.Lcnf.Ex8.mul [.lit (.nat 3), .var (u 1)], .var (u 1)], .lit (.nat 3)]]) cP := by
  have hf := env_factsP
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  refine VConv.appRec (Ng := [u 1, u 2]) (dg := dP) (body := bodyP) (ci := kPow) (pre := preP)
    (p := u 2) (i := 1) ?_ rfl rfl findPow hdef hcs hat preP_eq rfl (by decide)
    (by rw [har]; rfl) ?_ (by rw [params_P]; decide) (fun q => rfl) freshP ?_
    (by rw [params_P]; rfl) (codeP C) (.cons (.nat (.lit 2)) (.cons (vAB C) .nil))
  · show (progOfComps (findConst decls8) arithEx.lcnf_comps).withSucc.ctor? `Front.Lcnf.Ex8.pow =
      none
    decide +kernel
  · rw [arity_factsP]; rfl
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, .lit (.nat 2), by rw [params_P]; rfl, rfl, .inl (.lit 2)⟩
    · exact ⟨1, _, by rw [params_P]; rfl, rfl, .inr (.inl ⟨cA, rfl, numE_cA C⟩)⟩

/-- **The code of `benchArith` implements its unfolding at its parameter** (`let_` of literals
and of the four calls, each strict in the next; `appRec` with `NumE` for the call results). -/
theorem codeB : VCode σ8 C (prog8 C).progS [u 1] RCtx.none [] [] cP bodyB := by
  have hfP := env_factsP
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hfP
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdefP, hcsP⟩, hatP⟩, harP⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hfP
  have hfA := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hfA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdefA, hcsA⟩, hatA⟩, harA⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hfA
  have hfS := env_factsS
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hfS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdefS, hcsS⟩, hatS⟩, harS⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hfS
  have sA : StrictArg σ8 cA cP := StrictArg.deltaRec (es := [.lit (.natVal 2), cA]) (us := [])
    findPow hdefP hcsP hatP preP_eq (by rw [harP]; rfl) (.tail _ (.head _)) .refl
  have sS : StrictArg σ8 cS cP := StrictArg.deltaRec (es := [.lit (.natVal 2), cA]) (us := [])
    findPow hdefP hcsP hatP preP_eq (by rw [harP]; rfl) (.tail _ (.head _))
    (StrictArg.deltaRec (es := [cS, .lit (.natVal 3)]) (us := []) findA hdefA hcsA hatA preA
      (by rw [harA]; rfl) (.head _) .refl)
  have sM : StrictArg σ8 cM cP := StrictArg.deltaRec (es := [.lit (.natVal 2), cA]) (us := [])
    findPow hdefP hcsP hatP preP_eq (by rw [harP]; rfl) (.tail _ (.head _))
    (StrictArg.deltaRec (es := [cS, .lit (.natVal 3)]) (us := []) findA hdefA hcsA hatA preA
      (by rw [harA]; rfl) (.head _)
      (StrictArg.deltaRec (es := [cM, .fvar (u 1)]) (us := []) findSub hdefS hcsS hatS preS_eq
        (by rw [harS]; rfl) (.head _) .refl))
  rw [bodyB_eq]
  refine VCode.let_ (e' := .lit (.natVal 2)) (fun _ _ h => by cases h) (.nat (.lit 2)) ?_ ?_
  · intro θ ρ _ _ _; exact ⟨_, .lit⟩
  rw [fv_b2]
  refine VCode.let_ (e' := .lit (.natVal 3)) (fun _ _ h => by cases h) (.nat (.lit 3)) ?_ ?_
  · intro θ ρ _ _ _; exact ⟨_, .lit⟩
  rw [fv_b3]
  refine VCode.let_ (e' := cM) (fun _ _ h => by cases h) (vMB C) (letPre_of_strict sM) ?_
  rw [fv_b4]
  refine VCode.let_ (e' := cS) (fun _ _ h => by cases h) (vSB C) (letPre_of_strict sS) ?_
  rw [fv_b5]
  refine VCode.let_ (e' := cA) (fun _ _ h => by cases h) (vAB C) (letPre_of_strict sA) ?_
  rw [fv_b6]
  refine VCode.let_ (e' := cP) (fun _ _ h => by cases h) (vPB C) (letPre_of_strict .refl) ?_
  refine VCode.ret ?_
  rw [fv_b7, look_cons_eq]
  exact vPB C

/-- The call of `benchArith` on `0` (rule `app`). -/
theorem vCallB : VConv σ8 C (prog8 C).progS [] RCtx.none
    (.const `Front.Lcnf.Ex8.benchArith [.lit (.nat 0)])
    (mkAppN (.const `Front.Lcnf.Ex8.benchArith []) [.lit (.natVal 0)].toArray) := by
  refine VConv.app (Ng := [u 1]) (dg := dB) (body := bodyB) (ci := kB) (eg := vB) ?_ rfl rfl
    unfoldB rfl (by decide) (by rw [lamB]; decide) (by rw [params_B]; decide) (fun q => rfl) freshB
    ?_ (by rw [params_B, List.map_cons, List.map_nil, EB_eq]; exact codeB C) (.cons (.nat (.lit 0)) .nil)
  · show (progOfComps (findConst decls8) arithEx.lcnf_comps).withSucc.ctor?
      `Front.Lcnf.Ex8.benchArith = none
    decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨0, .lit (.nat 0), by rw [params_B]; rfl, rfl, .lit 0⟩

/-- **The code of `arithEx` implements `benchArith 0`.** -/
theorem codeX : VCode σ8 C (prog8 C).progS [] RCtx.none [] []
    (Pure.instLevels kX.levelParams [] vX) bodyX := by
  rw [vX_eq, bodyX_eq]
  refine VCode.let_ (e' := .lit (.natVal 0)) (fun _ _ h => by cases h) (.nat (.lit 0)) ?_ ?_
  · intro θ ρ _ _ _; exact ⟨_, .lit⟩
  rw [fv_x1]
  refine VCode.let_ (e' := .app (.const `Front.Lcnf.Ex8.benchArith []) (.lit (.natVal 0)))
    (fun _ _ h => by cases h) (vCallB C) (letPre_of_strict .refl) ?_
  refine VCode.ret ?_
  rw [fv_x2]
  exact vCallB C

end

theorem freshX : LetFresh [] bodyX := by
  rw [bodyX_eq]
  refine .let_ rfl fun _ => .let_ ?_ fun _ => .ret
  rw [fv_x2, fv_x1]; rfl

/-- **`LcnfHyp` of `arithEx`.** -/
theorem hyp8 (C : Expr → Expr → Prop) : LcnfHyp (prog8 C) where
  hdecls _ := rfl
  hwf := ctorsWF_of ctorsWF8
  hN := natOK8 C
  hcode := ⟨dX, bodyX, kX, vX, rfl, rfl, rfl, unfoldX, codeX C, freshX⟩

/-! ### The front on `arithEx` -/

noncomputable def src8 (C : Expr → Expr → Prop) : LeanLcnf.Prog := ⟨prog8 C, hyp8 C⟩

/-- **The LCNF front on `Arith`** (`benchArith 0`), for every conversion `C`: the check
holds by kernel evaluation and `LcnfHyp` is proved, so for every result of the translation and
every first-order kernel value `v` of `arithEx`, the λ□ program evaluates (builtins realized by
`natRealizer`) to the reading of `v`. -/
theorem front8 (C : Expr → Expr → Prop) {q : LBoxPT.Prog} (hq : lcnfFront.compile (src8 C) = .ok q)
    {v : Expr} (hv : LeanLcnf.Eval (src8 C) v) :
    ∃ w, LBoxPT.Eval q w ∧ w = srcErase σ8 v [] :=
  lcnfFront.correct (p := src8 C) (check8 C) hq hv

-- The translation of `pc8` returns `lenv0` and `main0` (an execution).
run_meta do
  let f := `Front.Lcnf.Ex8.arithEx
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

end Front.Lcnf.Ex8
