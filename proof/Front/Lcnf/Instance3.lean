import Front.Lcnf.Instance2
import LcnfProof.Keq.Strict
import LcnfProof.Keq.Expand

/-!
# The LCNF front on a recursive program

`noneTEx := noneT [false, false]`, with `noneT : List Bool → Bool` by structural recursion and a
match on the list (`noneT.match_1`, a matcher on `List.casesOn`) whose `cons` alternative is a
`Bool.casesOn` on the head with the recursive call on the tail. The kernel semantics evaluates
`noneT` through its compiled pre-definition (`σ3.recPre?`: the value of `noneT._unsafe_rec` with
`noneT` for the companion, `Erasure.renameUnsafeRec`, as `Erasure.preDef?` reads it). The code
relation uses the rules `appRec` (the call in `noneTEx`), `recCall` (the call on the tail, a field
of the decreasing argument), `cases` (on the list and on the head), `conv` with `conv_delta` (the
matcher), `conv_beta` (its `cons` alternative) and `conv_beta_unused` (its `nil` alternative,
applied to `Unit.unit`), and `let_` with `letPre_of_strict`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline

namespace Front.Lcnf.Ex3

/-- No `true` in the list. -/
def noneT : List Bool → Bool
  | [] => true
  | b :: bs => Bool.casesOn (motive := fun _ => Bool) b (noneT bs) false

/-- The program. -/
def noneTEx : Bool := noneT [false, false]

end Front.Lcnf.Ex3

#erase_lcnf_certify Front.Lcnf.Ex3.noneTEx

namespace Front.Lcnf.Ex3

/-- The kernel declarations of `noneT`, `noneTEx`, `noneT.match_1`, `noneT._unsafe_rec`,
`List.casesOn`, `List.rec`, `Bool.casesOn`, `Bool.rec`, `Unit.unit`, `PUnit`, `PUnit.unit`
(printed from the environment). -/
def kdecls : List ConstantInfo := [
    Lean.ConstantInfo.defnInfo
    { toConstantVal := { name := `Front.Lcnf.Ex3.noneT,
                         levelParams := [],
                         type := Lean.Expr.forallE
                                   (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                   (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Bool []))
                                   (Lean.Expr.const `Bool [])
                                   (Lean.BinderInfo.default) },
      value := Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 3556700151) "_hygCtx") "_hyg") 6)
                 (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Bool []))
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.const `List.brecOn [Lean.Level.succ (Lean.Level.zero), Lean.Level.zero])
                         (Lean.Expr.const `Bool []))
                       (Lean.Expr.lam
                         (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 3556700151) "_hygCtx") "_hyg") 6)
                         (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Bool []))
                         (Lean.Expr.const `Bool [])
                         (Lean.BinderInfo.default)))
                     (Lean.Expr.bvar 0))
                   (Lean.Expr.const `Front.Lcnf.Ex3.noneT._f []))
                 (Lean.BinderInfo.default),
      hints := Lean.ReducibilityHints.regular 1,
      safety := Lean.DefinitionSafety.safe,
      all := [`Front.Lcnf.Ex3.noneT] },
    Lean.ConstantInfo.defnInfo
    { toConstantVal := { name := `Front.Lcnf.Ex3.noneTEx, levelParams := [], type := Lean.Expr.const `Bool [] },
      value := Lean.Expr.app
                 (Lean.Expr.const `Front.Lcnf.Ex3.noneT [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Bool []))
                     (Lean.Expr.const `Bool.false []))
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Bool []))
                       (Lean.Expr.const `Bool.false []))
                     (Lean.Expr.app (Lean.Expr.const `List.nil [Lean.Level.zero]) (Lean.Expr.const `Bool [])))),
      hints := Lean.ReducibilityHints.regular 2,
      safety := Lean.DefinitionSafety.safe,
      all := [`Front.Lcnf.Ex3.noneTEx] },
    Lean.ConstantInfo.defnInfo
    { toConstantVal := { name := `Front.Lcnf.Ex3.noneT.match_1,
                         levelParams := [`u_1],
                         type := Lean.Expr.forallE
                                   `motive
                                   (Lean.Expr.forallE
                                     (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 3556700151) "_hygCtx") 6) "_stdin") 3556700151) "_hygCtx") "_hyg") 17)
                                     (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Bool []))
                                     (Lean.Expr.sort (Lean.Level.param `u_1))
                                     (Lean.BinderInfo.default))
                                   (Lean.Expr.forallE
                                     (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 3556700151) "_hygCtx") 6) "_stdin") 3556700151) "_hygCtx") "_hyg") 17)
                                     (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Bool []))
                                     (Lean.Expr.forallE
                                       `h_1
                                       (Lean.Expr.forallE
                                         `_
                                         (Lean.Expr.const `Unit [])
                                         (Lean.Expr.app
                                           (Lean.Expr.bvar 2)
                                           (Lean.Expr.app
                                             (Lean.Expr.const `List.nil [Lean.Level.zero])
                                             (Lean.Expr.const `Bool [])))
                                         (Lean.BinderInfo.default))
                                       (Lean.Expr.forallE
                                         `h_2
                                         (Lean.Expr.forallE
                                           `b
                                           (Lean.Expr.const `Bool [])
                                           (Lean.Expr.forallE
                                             `bs
                                             (Lean.Expr.app
                                               (Lean.Expr.const `List [Lean.Level.zero])
                                               (Lean.Expr.const `Bool []))
                                             (Lean.Expr.app
                                               (Lean.Expr.bvar 4)
                                               (Lean.Expr.app
                                                 (Lean.Expr.app
                                                   (Lean.Expr.app
                                                     (Lean.Expr.const `List.cons [Lean.Level.zero])
                                                     (Lean.Expr.const `Bool []))
                                                   (Lean.Expr.bvar 1))
                                                 (Lean.Expr.bvar 0)))
                                             (Lean.BinderInfo.default))
                                           (Lean.BinderInfo.default))
                                         (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 2))
                                         (Lean.BinderInfo.default))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default) },
      value := Lean.Expr.lam
                 `motive
                 (Lean.Expr.forallE
                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 3556700151) "_hygCtx") 6) "_stdin") 3556700151) "_hygCtx") "_hyg") 17)
                   (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Bool []))
                   (Lean.Expr.sort (Lean.Level.param `u_1))
                   (Lean.BinderInfo.default))
                 (Lean.Expr.lam
                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 3556700151) "_hygCtx") 6) "_stdin") 3556700151) "_hygCtx") "_hyg") 17)
                   (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Bool []))
                   (Lean.Expr.lam
                     `h_1
                     (Lean.Expr.forallE
                       `_
                       (Lean.Expr.const `Unit [])
                       (Lean.Expr.app
                         (Lean.Expr.bvar 2)
                         (Lean.Expr.app (Lean.Expr.const `List.nil [Lean.Level.zero]) (Lean.Expr.const `Bool [])))
                       (Lean.BinderInfo.default))
                     (Lean.Expr.lam
                       `h_2
                       (Lean.Expr.forallE
                         `b
                         (Lean.Expr.const `Bool [])
                         (Lean.Expr.forallE
                           `bs
                           (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Bool []))
                           (Lean.Expr.app
                             (Lean.Expr.bvar 4)
                             (Lean.Expr.app
                               (Lean.Expr.app
                                 (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Bool []))
                                 (Lean.Expr.bvar 1))
                               (Lean.Expr.bvar 0)))
                           (Lean.BinderInfo.default))
                         (Lean.BinderInfo.default))
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.app
                               (Lean.Expr.app
                                 (Lean.Expr.const `List.casesOn [Lean.Level.param `u_1, Lean.Level.zero])
                                 (Lean.Expr.const `Bool []))
                               (Lean.Expr.lam
                                 `x
                                 (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Bool []))
                                 (Lean.Expr.app (Lean.Expr.bvar 4) (Lean.Expr.bvar 0))
                                 (Lean.BinderInfo.default)))
                             (Lean.Expr.bvar 2))
                           (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Unit.unit [])))
                         (Lean.Expr.lam
                           (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `head.«_@»._stdin 3556700151) "_hygCtx") "_hyg") 45)
                           (Lean.Expr.const `Bool [])
                           (Lean.Expr.lam
                             (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `tail.«_@»._stdin 3556700151) "_hygCtx") "_hyg") 46)
                             (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Bool []))
                             (Lean.Expr.app (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.bvar 1)) (Lean.Expr.bvar 0))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default)))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.default),
      hints := Lean.ReducibilityHints.abbrev,
      safety := Lean.DefinitionSafety.safe,
      all := [`Front.Lcnf.Ex3.noneT.match_1] },
    Lean.ConstantInfo.defnInfo
    { toConstantVal := { name := `Front.Lcnf.Ex3.noneT._unsafe_rec,
                         levelParams := [],
                         type := Lean.Expr.forallE
                                   (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                   (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Bool []))
                                   (Lean.Expr.const `Bool [])
                                   (Lean.BinderInfo.default) },
      value := Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 3556700151) "_hygCtx") "_hyg") 6)
                 (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Bool []))
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.const `Front.Lcnf.Ex3.noneT.match_1 [Lean.Level.succ (Lean.Level.zero)])
                         (Lean.Expr.lam
                           (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 3556700151) "_hygCtx") 6) "_stdin") 3556700151) "_hygCtx") "_hyg") 17)
                           (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Bool []))
                           (Lean.Expr.const `Bool [])
                           (Lean.BinderInfo.default)))
                       (Lean.Expr.bvar 0))
                     (Lean.Expr.lam
                       `_
                       (Lean.Expr.const `Unit [])
                       (Lean.Expr.const `Bool.true [])
                       (Lean.BinderInfo.default)))
                   (Lean.Expr.lam
                     `b
                     (Lean.Expr.const `Bool [])
                     (Lean.Expr.lam
                       `bs
                       (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Bool []))
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.app
                               (Lean.Expr.const `Bool.casesOn [Lean.Level.succ (Lean.Level.zero)])
                               (Lean.Expr.lam
                                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@»._stdin 3556700151) "_hygCtx") "_hyg") 36)
                                 (Lean.Expr.const `Bool [])
                                 (Lean.Expr.const `Bool [])
                                 (Lean.BinderInfo.default)))
                             (Lean.Expr.bvar 1))
                           (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex3.noneT._unsafe_rec []) (Lean.Expr.bvar 0)))
                         (Lean.Expr.const `Bool.false []))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default)))
                 (Lean.BinderInfo.default),
      hints := Lean.ReducibilityHints.opaque,
      safety := Lean.DefinitionSafety.partial,
      all := [`Front.Lcnf.Ex3.noneT._unsafe_rec] },
    Lean.ConstantInfo.defnInfo
    { toConstantVal := { name := `List.casesOn,
                         levelParams := [`u_1, `u],
                         type := Lean.Expr.forallE
                                   `α
                                   (Lean.Expr.sort (Lean.Level.succ (Lean.Level.param `u)))
                                   (Lean.Expr.forallE
                                     `motive
                                     (Lean.Expr.forallE
                                       `t
                                       (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 0))
                                       (Lean.Expr.sort (Lean.Level.param `u_1))
                                       (Lean.BinderInfo.default))
                                     (Lean.Expr.forallE
                                       `t
                                       (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 1))
                                       (Lean.Expr.forallE
                                         `nil
                                         (Lean.Expr.app
                                           (Lean.Expr.bvar 1)
                                           (Lean.Expr.app
                                             (Lean.Expr.const `List.nil [Lean.Level.param `u])
                                             (Lean.Expr.bvar 2)))
                                         (Lean.Expr.forallE
                                           `cons
                                           (Lean.Expr.forallE
                                             `head
                                             (Lean.Expr.bvar 3)
                                             (Lean.Expr.forallE
                                               `tail
                                               (Lean.Expr.app
                                                 (Lean.Expr.const `List [Lean.Level.param `u])
                                                 (Lean.Expr.bvar 4))
                                               (Lean.Expr.app
                                                 (Lean.Expr.bvar 4)
                                                 (Lean.Expr.app
                                                   (Lean.Expr.app
                                                     (Lean.Expr.app
                                                       (Lean.Expr.const `List.cons [Lean.Level.param `u])
                                                       (Lean.Expr.bvar 5))
                                                     (Lean.Expr.bvar 1))
                                                   (Lean.Expr.bvar 0)))
                                               (Lean.BinderInfo.default))
                                             (Lean.BinderInfo.default))
                                           (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 2))
                                           (Lean.BinderInfo.default))
                                         (Lean.BinderInfo.default))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.implicit))
                                   (Lean.BinderInfo.implicit) },
      value := Lean.Expr.lam
                 `α
                 (Lean.Expr.sort (Lean.Level.succ (Lean.Level.param `u)))
                 (Lean.Expr.lam
                   `motive
                   (Lean.Expr.forallE
                     `t
                     (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 0))
                     (Lean.Expr.sort (Lean.Level.param `u_1))
                     (Lean.BinderInfo.default))
                   (Lean.Expr.lam
                     `t
                     (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 1))
                     (Lean.Expr.lam
                       `nil
                       (Lean.Expr.app
                         (Lean.Expr.bvar 1)
                         (Lean.Expr.app (Lean.Expr.const `List.nil [Lean.Level.param `u]) (Lean.Expr.bvar 2)))
                       (Lean.Expr.lam
                         `cons
                         (Lean.Expr.forallE
                           `head
                           (Lean.Expr.bvar 3)
                           (Lean.Expr.forallE
                             `tail
                             (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 4))
                             (Lean.Expr.app
                               (Lean.Expr.bvar 4)
                               (Lean.Expr.app
                                 (Lean.Expr.app
                                   (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.param `u]) (Lean.Expr.bvar 5))
                                   (Lean.Expr.bvar 1))
                                 (Lean.Expr.bvar 0)))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default))
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.app
                               (Lean.Expr.app
                                 (Lean.Expr.app
                                   (Lean.Expr.const `List.rec [Lean.Level.param `u_1, Lean.Level.param `u])
                                   (Lean.Expr.bvar 4))
                                 (Lean.Expr.bvar 3))
                               (Lean.Expr.bvar 1))
                             (Lean.Expr.lam
                               `head
                               (Lean.Expr.bvar 4)
                               (Lean.Expr.lam
                                 `tail
                                 (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 5))
                                 (Lean.Expr.lam
                                   `tail_ih
                                   (Lean.Expr.app (Lean.Expr.bvar 5) (Lean.Expr.bvar 0))
                                   (Lean.Expr.app
                                     (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 2))
                                     (Lean.Expr.bvar 1))
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default))
                               (Lean.BinderInfo.default)))
                           (Lean.Expr.bvar 2))
                         (Lean.BinderInfo.default))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default))
                   (Lean.BinderInfo.implicit))
                 (Lean.BinderInfo.implicit),
      hints := Lean.ReducibilityHints.abbrev,
      safety := Lean.DefinitionSafety.safe,
      all := [`List.casesOn] },
    Lean.ConstantInfo.recInfo
    { toConstantVal := { name := `List.rec,
                         levelParams := [`u_1, `u],
                         type := Lean.Expr.forallE
                                   `α
                                   (Lean.Expr.sort (Lean.Level.succ (Lean.Level.param `u)))
                                   (Lean.Expr.forallE
                                     `motive
                                     (Lean.Expr.forallE
                                       `t
                                       (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 0))
                                       (Lean.Expr.sort (Lean.Level.param `u_1))
                                       (Lean.BinderInfo.default))
                                     (Lean.Expr.forallE
                                       `nil
                                       (Lean.Expr.app
                                         (Lean.Expr.bvar 0)
                                         (Lean.Expr.app
                                           (Lean.Expr.const `List.nil [Lean.Level.param `u])
                                           (Lean.Expr.bvar 1)))
                                       (Lean.Expr.forallE
                                         `cons
                                         (Lean.Expr.forallE
                                           `head
                                           (Lean.Expr.bvar 2)
                                           (Lean.Expr.forallE
                                             `tail
                                             (Lean.Expr.app
                                               (Lean.Expr.const `List [Lean.Level.param `u])
                                               (Lean.Expr.bvar 3))
                                             (Lean.Expr.forallE
                                               `tail_ih
                                               (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0))
                                               (Lean.Expr.app
                                                 (Lean.Expr.bvar 4)
                                                 (Lean.Expr.app
                                                   (Lean.Expr.app
                                                     (Lean.Expr.app
                                                       (Lean.Expr.const `List.cons [Lean.Level.param `u])
                                                       (Lean.Expr.bvar 5))
                                                     (Lean.Expr.bvar 2))
                                                   (Lean.Expr.bvar 1)))
                                               (Lean.BinderInfo.default))
                                             (Lean.BinderInfo.default))
                                           (Lean.BinderInfo.default))
                                         (Lean.Expr.forallE
                                           `t
                                           (Lean.Expr.app
                                             (Lean.Expr.const `List [Lean.Level.param `u])
                                             (Lean.Expr.bvar 3))
                                           (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0))
                                           (Lean.BinderInfo.default))
                                         (Lean.BinderInfo.default))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.implicit))
                                   (Lean.BinderInfo.implicit) },
      all := [`List],
      numParams := 1,
      numIndices := 0,
      numMotives := 1,
      numMinors := 2,
      rules := [{ ctor := `List.nil,
                  nfields := 0,
                  rhs := Lean.Expr.lam
                           `α
                           (Lean.Expr.sort (Lean.Level.succ (Lean.Level.param `u)))
                           (Lean.Expr.lam
                             `motive
                             (Lean.Expr.forallE
                               `t
                               (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 0))
                               (Lean.Expr.sort (Lean.Level.param `u_1))
                               (Lean.BinderInfo.default))
                             (Lean.Expr.lam
                               `nil
                               (Lean.Expr.app
                                 (Lean.Expr.bvar 0)
                                 (Lean.Expr.app (Lean.Expr.const `List.nil [Lean.Level.param `u]) (Lean.Expr.bvar 1)))
                               (Lean.Expr.lam
                                 `cons
                                 (Lean.Expr.forallE
                                   `head
                                   (Lean.Expr.bvar 2)
                                   (Lean.Expr.forallE
                                     `tail
                                     (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 3))
                                     (Lean.Expr.forallE
                                       `tail_ih
                                       (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0))
                                       (Lean.Expr.app
                                         (Lean.Expr.bvar 4)
                                         (Lean.Expr.app
                                           (Lean.Expr.app
                                             (Lean.Expr.app
                                               (Lean.Expr.const `List.cons [Lean.Level.param `u])
                                               (Lean.Expr.bvar 5))
                                             (Lean.Expr.bvar 2))
                                           (Lean.Expr.bvar 1)))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default))
                                 (Lean.Expr.bvar 1)
                                 (Lean.BinderInfo.default))
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default) },
                { ctor := `List.cons,
                  nfields := 2,
                  rhs := Lean.Expr.lam
                           `α
                           (Lean.Expr.sort (Lean.Level.succ (Lean.Level.param `u)))
                           (Lean.Expr.lam
                             `motive
                             (Lean.Expr.forallE
                               `t
                               (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 0))
                               (Lean.Expr.sort (Lean.Level.param `u_1))
                               (Lean.BinderInfo.default))
                             (Lean.Expr.lam
                               `nil
                               (Lean.Expr.app
                                 (Lean.Expr.bvar 0)
                                 (Lean.Expr.app (Lean.Expr.const `List.nil [Lean.Level.param `u]) (Lean.Expr.bvar 1)))
                               (Lean.Expr.lam
                                 `cons
                                 (Lean.Expr.forallE
                                   `head
                                   (Lean.Expr.bvar 2)
                                   (Lean.Expr.forallE
                                     `tail
                                     (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 3))
                                     (Lean.Expr.forallE
                                       `tail_ih
                                       (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0))
                                       (Lean.Expr.app
                                         (Lean.Expr.bvar 4)
                                         (Lean.Expr.app
                                           (Lean.Expr.app
                                             (Lean.Expr.app
                                               (Lean.Expr.const `List.cons [Lean.Level.param `u])
                                               (Lean.Expr.bvar 5))
                                             (Lean.Expr.bvar 2))
                                           (Lean.Expr.bvar 1)))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default))
                                 (Lean.Expr.lam
                                   `head
                                   (Lean.Expr.bvar 3)
                                   (Lean.Expr.lam
                                     `tail
                                     (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.param `u]) (Lean.Expr.bvar 4))
                                     (Lean.Expr.app
                                       (Lean.Expr.app
                                         (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.bvar 1))
                                         (Lean.Expr.bvar 0))
                                       (Lean.Expr.app
                                         (Lean.Expr.app
                                           (Lean.Expr.app
                                             (Lean.Expr.app
                                               (Lean.Expr.app
                                                 (Lean.Expr.const `List.rec [Lean.Level.param `u_1, Lean.Level.param `u])
                                                 (Lean.Expr.bvar 5))
                                               (Lean.Expr.bvar 4))
                                             (Lean.Expr.bvar 3))
                                           (Lean.Expr.bvar 2))
                                         (Lean.Expr.bvar 0)))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default))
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

noncomputable def decls3 : List ConstantInfo := noneTEx.lcnf_decls ++ kdecls

/-- The compiled pre-definition of `noneT`. -/
noncomputable def preV : Expr :=
  match findDecl decls3 `Front.Lcnf.Ex3.noneT._unsafe_rec with
  | some (.defnInfo d) => renameUnsafeRec d.value
  | _ => default

noncomputable def recPre3 (ci : ConstantInfo) : Option Expr :=
  if ci.name == `Front.Lcnf.Ex3.noneT then some preV else none

noncomputable def pc3 : PureCtx := { decls := decls3, view := viewOf decls3 noneTEx.lcnf_externs }

noncomputable def σ3 : EvalEnv := ⟨decls3, fun _ => false, recPre3⟩

noncomputable def prog3 (C : Expr → Expr → Prop) : LcnfProg :=
  ⟨σ3, C, pc3, noneTEx.lcnf_comps, `Front.Lcnf.Ex3.noneTEx, 100⟩

theorem check0 : lcnfCheckD pc3 noneTEx.lcnf_comps `Front.Lcnf.Ex3.noneTEx 100 = true := by
  decide +kernel

theorem check3 (C : Expr → Expr → Prop) : lcnfCheck (prog3 C) = true := check0

/-- The λ□ program of `noneTEx` (the output of `eraseLcnfPure` on `pc3`). -/
def lenv0 : GlobalDeclarations :=
  [({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex3", id := "noneTEx" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.letIn
                      (BinderName.named "_x.1")
                      (LBTerm.construct { mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 } 0 [])
                      (LBTerm.letIn
                        (BinderName.named "_x.2")
                        (LBTerm.app
                          (LBTerm.construct
                            { mutualBlockName := { mp := ModPath.MPfile [], id := "List" }, idx := 0 }
                            0
                            [])
                          (LBTerm.box))
                        (LBTerm.letIn
                          (BinderName.named "_x.3")
                          (LBTerm.app
                            (LBTerm.app
                              (LBTerm.app
                                (LBTerm.construct
                                  { mutualBlockName := { mp := ModPath.MPfile [], id := "List" }, idx := 0 }
                                  1
                                  [])
                                (LBTerm.box))
                              (LBTerm.bvar 1))
                            (LBTerm.bvar 0))
                          (LBTerm.letIn
                            (BinderName.named "_x.4")
                            (LBTerm.app
                              (LBTerm.app
                                (LBTerm.app
                                  (LBTerm.construct
                                    { mutualBlockName := { mp := ModPath.MPfile [], id := "List" }, idx := 0 }
                                    1
                                    [])
                                  (LBTerm.box))
                                (LBTerm.bvar 2))
                              (LBTerm.bvar 0))
                            (LBTerm.letIn
                              (BinderName.named "_x.5")
                              (LBTerm.app
                                (LBTerm.const
                                  { mp := ModPath.MPdot
                                            (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf")
                                            "Ex3",
                                    id := "noneT" })
                                (LBTerm.bvar 0))
                              (LBTerm.bvar 0)))))) }),
   ({ mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex3", id := "noneT" },
    GlobalDecl.constantDecl
      { cst_body := some (LBTerm.fix
                      [{ name := BinderName.named "Front.Lcnf.Ex3.noneT",
                         body := LBTerm.lambda
                                   (BinderName.named "x.1")
                                   (LBTerm.case
                                     ({ mutualBlockName := { mp := ModPath.MPfile [], id := "List" }, idx := 0 }, 1)
                                     (LBTerm.bvar 0)
                                     [([],
                                       LBTerm.letIn
                                         (BinderName.named "_x.2")
                                         (LBTerm.construct
                                           { mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 }
                                           1
                                           [])
                                         (LBTerm.bvar 0)),
                                      ([BinderName.named "head.3", BinderName.named "tail.4"],
                                       LBTerm.case
                                         ({ mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 }, 0)
                                         (LBTerm.bvar 1)
                                         [([],
                                           LBTerm.letIn
                                             (BinderName.named "_x.5")
                                             (LBTerm.app (LBTerm.bvar 3) (LBTerm.bvar 0))
                                             (LBTerm.bvar 0)),
                                          ([],
                                           LBTerm.letIn
                                             (BinderName.named "_x.6")
                                             (LBTerm.construct
                                               { mutualBlockName := { mp := ModPath.MPfile [], id := "Bool" }, idx := 0 }
                                               0
                                               [])
                                             (LBTerm.bvar 0))])]),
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
   ({ mp := ModPath.MPfile [], id := "List" },
    GlobalDecl.inductiveDecl
      { finite := RecursivityKind.finite,
        npars := 1,
        bodies := [{ name := "List",
                     propositional := false,
                     kelim := AllowedEliminations.IntoAny,
                     ctors := [{ name := "List.nil", nargs := 0 }, { name := "List.cons", nargs := 2 }],
                     projs := [] }] })]

def main0 : LBTerm :=
  LBTerm.const
    { mp := ModPath.MPdot (ModPath.MPdot (ModPath.MPdot (ModPath.MPfile []) "Front") "Lcnf") "Ex3", id := "noneTEx" }

/-! ### The code -/

noncomputable def dT : Decl .pure :=
  match noneTEx.lcnf_comps with | [[(_, some d)], _] => d | _ => default
noncomputable def dX : Decl .pure :=
  match noneTEx.lcnf_comps with | [_, [(_, some d)]] => d | _ => default
noncomputable def bodyT : Code .pure := match dT.value with | .code b => b | _ => .return default
noncomputable def bodyX : Code .pure := match dX.value with | .code b => b | _ => .return default
noncomputable def csL : Cases .pure := match bodyT with | .cases c => c | _ => default
noncomputable def codeNil : Code .pure :=
  match csL.alts.toList with | [.alt _ _ c _, _] => c | _ => .return default
noncomputable def codeCons : Code .pure :=
  match csL.alts.toList with | [_, .alt _ _ c _] => c | _ => .return default
noncomputable def csB : Cases .pure := match codeCons with | .cases c => c | _ => default
noncomputable def codeF : Code .pure :=
  match csB.alts.toList with | [.alt _ _ c _, _] => c | _ => .return default
noncomputable def codeT : Code .pure :=
  match csB.alts.toList with | [_, .alt _ _ c _] => c | _ => .return default
noncomputable def lN : LetDecl .pure := match codeNil with | .let d _ => d | _ => default
noncomputable def lR : LetDecl .pure := match codeF with | .let d _ => d | _ => default
noncomputable def lF : LetDecl .pure := match codeT with | .let d _ => d | _ => default
noncomputable def x1 : LetDecl .pure := match bodyX with | .let d _ => d | _ => default
noncomputable def kX1 : Code .pure := match bodyX with | .let _ k => k | _ => .return default
noncomputable def x2 : LetDecl .pure := match kX1 with | .let d _ => d | _ => default
noncomputable def kX2 : Code .pure := match kX1 with | .let _ k => k | _ => .return default
noncomputable def x3 : LetDecl .pure := match kX2 with | .let d _ => d | _ => default
noncomputable def kX3 : Code .pure := match kX2 with | .let _ k => k | _ => .return default
noncomputable def x4 : LetDecl .pure := match kX3 with | .let d _ => d | _ => default
noncomputable def kX4 : Code .pure := match kX3 with | .let _ k => k | _ => .return default
noncomputable def x5 : LetDecl .pure := match kX4 with | .let d _ => d | _ => default

def u (i : Nat) : FVarId := ⟨.num `_uniq i⟩

theorem bodyT_eq : bodyT = .cases csL := rfl
theorem codeCons_eq : codeCons = .cases csB := rfl
theorem codeNil_eq : codeNil = .let lN (.return (u 2)) := rfl
theorem codeF_eq : codeF = .let lR (.return (u 5)) := rfl
theorem codeT_eq : codeT = .let lF (.return (u 6)) := rfl
theorem bodyX_eq : bodyX = .let x1 (.let x2 (.let x3 (.let x4 (.let x5 (.return (u 5)))))) := rfl
theorem csL_discr : csL.discr = u 1 := rfl
theorem csB_discr : csB.discr = u 3 := rfl
theorem params_T : declParams dT = [u 1] := rfl
theorem fv_lN : lN.fvarId = u 2 := rfl
theorem fv_lR : lR.fvarId = u 5 := rfl
theorem fv_lF : lF.fvarId = u 6 := rfl
theorem fv_x1 : x1.fvarId = u 1 := rfl
theorem fv_x2 : x2.fvarId = u 2 := rfl
theorem fv_x3 : x3.fvarId = u 3 := rfl
theorem fv_x4 : x4.fvarId = u 4 := rfl
theorem fv_x5 : x5.fvarId = u 5 := rfl

theorem altFor_L : ∀ k ps code, altFor csL.alts.toList k = some (ps, code) →
    (k = `List.nil ∧ ps = [] ∧ code = codeNil) ∨
      (k = `List.cons ∧ ps = [u 3, u 4] ∧ code = codeCons) := by
  intro k ps code h
  by_cases h1 : k = `List.nil
  · subst h1
    have : altFor csL.alts.toList `List.nil = some ([], codeNil) := rfl
    rw [this] at h; cases h; exact .inl ⟨rfl, rfl, rfl⟩
  · by_cases h2 : k = `List.cons
    · subst h2
      have : altFor csL.alts.toList `List.cons = some ([u 3, u 4], codeCons) := rfl
      rw [this] at h; cases h; exact .inr ⟨rfl, rfl, rfl⟩
    · exfalso
      have e1 : (`List.nil == k) = false := by simpa using Ne.symm h1
      have e2 : (`List.cons == k) = false := by simpa using Ne.symm h2
      revert h
      show (((csL.alts.toList.findSome? fun
        | .alt n ps code _ => if n == k then some (ps.toList.map (·.fvarId), code) else none
        | _ => none).orElse fun _ => csL.alts.toList.findSome? fun
        | .default code => some ([], code)
        | _ => none) = some (ps, code)) → False
      have hl : csL.alts.toList.map (fun a => match a with | .alt n _ _ _ => some n | _ => none) =
        [some `List.nil, some `List.cons] := rfl
      cases hc : csL.alts.toList with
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

noncomputable def kT : ConstantInfo :=
  match findDecl decls3 `Front.Lcnf.Ex3.noneT with | some ci => ci | none => default
noncomputable def kX : ConstantInfo :=
  match findDecl decls3 `Front.Lcnf.Ex3.noneTEx with | some ci => ci | none => default
noncomputable def kM : ConstantInfo :=
  match findDecl decls3 `Front.Lcnf.Ex3.noneT.match_1 with | some ci => ci | none => default
noncomputable def vX : Expr := match kX with | .defnInfo v => v.value | _ => default
noncomputable def vM : Expr := match kM with | .defnInfo v => v.value | _ => default

def l1 : Level := .succ .zero

/-- The pre-definition at the parameter: the matcher application. -/
noncomputable def E0 : Expr := betaN (Pure.instLevels kT.levelParams [] preV) [.fvar (u 1)]
noncomputable def argsM : List Expr :=
  match E0 with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem E0_eq : E0 = mkAppN (.const `Front.Lcnf.Ex3.noneT.match_1 [l1]) argsM.toArray := rfl

/-- The matcher unfolded: `List.casesOn`. -/
noncomputable def E1 : Expr := betaN (Pure.instLevels kM.levelParams [l1] vM) argsM
noncomputable def asL : List Expr :=
  match E1 with | .app (.app (.app (.app (.app _ a) b) c) d) e => [a, b, c, d, e] | _ => []
theorem E1_eq : E1 = mkAppN (.const `List.casesOn [l1, .zero]) asL.toArray := rfl

/-- The `nil` minor: the first alternative applied to `Unit.unit`. -/
noncomputable def nilParts : Name × Expr × BinderInfo :=
  match asL with | [_, _, _, .app (.lam n A _ bi) _, _] => (n, A, bi) | _ => default
theorem asL_nil : asL[2 + 1 + 0]? = some (.app (.lam nilParts.1 nilParts.2.1 (.const `Bool.true [])
    nilParts.2.2) (.const `Unit.unit [])) := rfl

/-- The `cons` minor and the second alternative. -/
noncomputable def consM : Expr := match asL with | [_, _, _, _, m] => m | _ => default
noncomputable def h2 : Expr := match argsM with | [_, _, _, h] => h | _ => default
theorem asL_cons : asL[2 + 1 + 1]? = some consM := rfl
theorem consM_beta : betaN consM [.fvar (u 3), .fvar (u 4)] =
    mkAppN h2 [.fvar (u 3), .fvar (u 4)].toArray := rfl

/-- The second alternative at the fields: `Bool.casesOn` on the head. -/
noncomputable def E2 : Expr := betaN h2 [.fvar (u 3), .fvar (u 4)]
noncomputable def asB : List Expr :=
  match E2 with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
theorem E2_eq : E2 = mkAppN (.const `Bool.casesOn [l1]) asB.toArray := rfl
theorem asB_F : asB[1 + 1 + 0]? =
    some (.app (.const `Front.Lcnf.Ex3.noneT []) (.fvar (u 4))) := rfl
theorem asB_T : asB[1 + 1 + 1]? = some (.const `Bool.false []) := rfl

/-- The list `[false, false]`. -/
def lNil : Expr := .app (.const `List.nil [.zero]) (.const `Bool [])
def lOne : Expr := mkAppN (.const `List.cons [.zero]) #[.const `Bool [], .const `Bool.false [], lNil]
def lTwo : Expr := mkAppN (.const `List.cons [.zero]) #[.const `Bool [], .const `Bool.false [], lOne]
theorem vX_eq : Pure.instLevels kX.levelParams [] vX = .app (.const `Front.Lcnf.Ex3.noneT []) lTwo :=
  rfl

/-! ### The environment, by kernel evaluation -/

theorem findT3 : findDecl σ3.decls `Front.Lcnf.Ex3.noneT = some kT := rfl
theorem preT3 : σ3.recPre? kT = some preV := rfl
theorem unfoldM : σ3.unfold? `Front.Lcnf.Ex3.noneT.match_1 = some (kM, vM) := rfl
theorem unfoldX : σ3.unfold? `Front.Lcnf.Ex3.noneTEx = some (kX, vX) := rfl

theorem env_facts : (kT.isDefinition && (σ3.casesOn? `Front.Lcnf.Ex3.noneT).isNone &&
    !σ3.isAtom `Front.Lcnf.Ex3.noneT && lamArity preV == 1 && kT.levelParams.isEmpty &&
    argsM.length == 4 && asL.length == 5 && asB.length == 4) = true := by
  decide +kernel

/-- Fixed shapes: variables and λs. -/
def fixedShape : Expr → Bool
  | .fvar _ | .lam .. => true
  | _ => false

theorem fixedArg_of_shape {σ : EvalEnv} {C : Expr → Expr → Prop} {a : Expr}
    (h : fixedShape a = true) : FixedArg σ C a := by
  cases a with
  | fvar p => exact fixedArg_fvar p
  | lam n A b bi => exact fixedArg_lam n A b bi
  | _ => simp [fixedShape] at h

theorem argsM_fixed : argsM.all fixedShape = true := by decide +kernel

/-! ### `cases` on `List` and on `Bool` -/

/-- The constructors of `T` in `ds` are among `names`. -/
def ctorsInB (ds : List ConstantInfo) (T : Name) (names : List Name) : Bool :=
  ds.all fun ci => match ci with
    | .ctorInfo cv => cv.induct != T || names.contains cv.name
    | _ => true

theorem ctor_mem {ds : List ConstantInfo} {T k : Name} {names : List Name} {cv : ConstructorVal}
    (h : ctorsInB ds T names = true) (hk : findDecl ds k = some (.ctorInfo cv))
    (hi : cv.induct = T) : k ∈ names := by
  have hm : ConstantInfo.ctorInfo cv ∈ ds := List.mem_of_find?_eq_some hk
  have hn : cv.name = k := by
    have := List.find?_some hk
    have h' : (ConstantInfo.ctorInfo cv).name = k := by simpa using this
    exact h'
  have := List.all_eq_true.mp h _ hm
  simp only [hi, bne_self_eq_false, Bool.false_or, List.contains_iff_mem] at this
  rw [← hn]; exact this

theorem ctorsL : ctorsInB decls3 `List [`List.nil, `List.cons] = true := by decide +kernel
theorem ctorsB : ctorsInB decls3 `Bool [`Bool.false, `Bool.true] = true := by decide +kernel

noncomputable def cvOf (c : Name) : ConstructorVal :=
  match findDecl decls3 c with | some (.ctorInfo cv) => cv | _ => default

theorem findNil : findDecl decls3 `List.nil = some (.ctorInfo (cvOf `List.nil)) := rfl
theorem findCons : findDecl decls3 `List.cons = some (.ctorInfo (cvOf `List.cons)) := rfl
theorem findF3 : findDecl decls3 `Bool.false = some (.ctorInfo (cvOf `Bool.false)) := rfl
theorem findT3' : findDecl decls3 `Bool.true = some (.ctorInfo (cvOf `Bool.true)) := rfl

/-- Index, parameters, fields of a constructor. -/
def cvShape (cv : ConstructorVal) (i np nf : Nat) : Bool :=
  cv.cidx == i && cv.numParams == np && cv.numFields == nf

theorem cvShape_spec {cv : ConstructorVal} {i np nf : Nat} (h : cvShape cv i np nf = true) :
    cv.cidx = i ∧ cv.numParams = np ∧ cv.numFields = nf := by
  simp only [cvShape, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem shNil : cvShape (cvOf `List.nil) 0 1 0 = true := by decide +kernel
theorem shCons : cvShape (cvOf `List.cons) 1 1 2 = true := by decide +kernel
theorem shF : cvShape (cvOf `Bool.false) 0 0 0 = true := by decide +kernel
theorem shT : cvShape (cvOf `Bool.true) 1 0 0 = true := by decide +kernel

theorem findCasesL : findDecl σ3.decls `List.casesOn =
    some (.defnInfo (match findDecl decls3 `List.casesOn with
      | some (.defnInfo d) => d | _ => default)) := rfl
theorem findCasesB : findDecl σ3.decls `Bool.casesOn =
    some (.defnInfo (match findDecl decls3 `Bool.casesOn with
      | some (.defnInfo d) => d | _ => default)) := rfl

theorem someL : (σ3.casesOn? `List.casesOn).isSome = true := by decide +kernel
theorem someB : (σ3.casesOn? `Bool.casesOn).isSome = true := by decide +kernel
noncomputable def ivL : InductiveVal := (σ3.casesOn? `List.casesOn).get someL
noncomputable def ivB3 : InductiveVal := (σ3.casesOn? `Bool.casesOn).get someB
theorem casesL : σ3.casesOn? `List.casesOn = some ivL := (Option.some_get someL).symm
theorem casesB3 : σ3.casesOn? `Bool.casesOn = some ivB3 := (Option.some_get someB).symm

/-- The facts of a `cases` that the rule asks. -/
def casesFactsB (σ : EvalEnv) (iv : InductiveVal) (us : List Level) (as : List Expr) (T : Name)
    (maj : Nat) : Bool :=
  as.length == casesArity iv && iv.name != `Nat && !σ.propInd iv.name &&
    (casesSortLevel iv us).all (fun l => !EvidentZero l) && casesMajor iv == maj && iv.name == T

theorem casesFacts_spec {σ : EvalEnv} {iv : InductiveVal} {us : List Level} {as : List Expr}
    {T : Name} {maj : Nat} (h : casesFactsB σ iv us as T maj = true) :
    as.length = casesArity iv ∧ iv.name ≠ `Nat ∧ σ.propInd iv.name = false ∧
      (∀ l, casesSortLevel iv us = some l → EvidentZero l = false) ∧ casesMajor iv = maj ∧
      iv.name = T := by
  simp only [casesFactsB, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, fun l hl => ?_, h5, h6⟩
  rw [hl] at h4
  simpa using h4

theorem factsL : casesFactsB σ3 ivL [l1, .zero] asL `List 2 = true := by decide +kernel
theorem factsB : casesFactsB σ3 ivB3 [l1] asB `Bool 1 = true := by decide +kernel

/-! ### The code of `noneT` -/

/-- The recursion context of `noneT`'s body: the declaration, its parameter `u 1` (decreasing). -/
noncomputable def sT : RSelf :=
  ⟨`Front.Lcnf.Ex3.noneT, [], Pure.instLevels kT.levelParams [] preV, declParams dT, [], 0, [], []⟩
noncomputable def R0 : RCtx := ⟨some sT, [u 1], [], [], []⟩
noncomputable def R1 : RCtx := ⟨some sT, [u 1], [u 3, u 4], [], []⟩

section
variable (C : Expr → Expr → Prop)

theorem okC (c : Name) (np nf : Nat)
    (h : ctorOK σ3 (progOfComps (findConst decls3) noneTEx.lcnf_comps).withSucc c np nf = true) :
    ctorOK σ3 (prog3 C).progS c np nf = true := h

theorem vBool3 {N : List FVarId} {R : RCtx} :
    VConv σ3 C (prog3 C).progS N R .erased (.const `Bool []) :=
  vconv_erased_atom (by decide +kernel) (by simp only [srcErase, foErase]; rfl)

theorem vC0 {N : List FVarId} {R : RCtx} (c : Name) (hz : c ≠ `Nat.zero) (hs : c ≠ `Nat.succ)
    (h : ctorOK σ3 (progOfComps (findConst decls3) noneTEx.lcnf_comps).withSucc c 0 0 = true) :
    VConv σ3 C (prog3 C).progS N R (.const c []) (.const c []) :=
  vconv_ctorOK (us := []) (es := []) (okC C c 0 0 h) hz hs rfl .nil

theorem evC0 (c : Name)
    (h : ctorOK σ3 (progOfComps (findConst decls3) noneTEx.lcnf_comps).withSucc c 0 0 = true) :
    SrcEval σ3 C (.const c []) (.const c []) :=
  srcEval_ctorOK (us := []) (as := []) (vs := []) (okC C c 0 0 h) rfl rfl (by simp)

/-- An alternative `let x := c; return x` against the constructor `c`, in any context. -/
theorem codeAlt3 {R : RCtx} {la : LetDecl .pure} {x : FVarId} {c : Name} (hx : la.fvarId = x)
    (hv : letDen [] la.value = .const c []) (hnf : ∀ f args, la.value ≠ .fvar f args)
    (hc : ∀ {R' : RCtx}, VConv σ3 C (prog3 C).progS [] R' (.const c []) (.const c []))
    (he : SrcEval σ3 C (.const c []) (.const c [])) :
    VCode σ3 C (prog3 C).progS [] R [] [] (.const c []) (.let la (.return x)) := by
  refine VCode.let_ (e' := .const c []) hnf ?_ ?_ ?_
  · rw [hv]; exact hc
  · intro θ ρ _ _ _; rw [substF_const]; exact ⟨_, he⟩
  · refine VCode.ret ?_
    have : look ((la.fvarId, letDen [] la.value) :: []) x = .const c [] := by
      rw [hx, hv]; simp [look]
    rw [this]; exact hc

/-- The recursive call on the tail (rule `recCall`). -/
theorem vRec : VConv σ3 C (prog3 C).progS [] R1 (.const `Front.Lcnf.Ex3.noneT [.var (u 4)])
    (mkAppN (.const `Front.Lcnf.Ex3.noneT []) [.fvar (u 4)].toArray) := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, hlp⟩, -⟩, -⟩, -⟩ := hf
  exact VConv.recCall (s := sT) (ci := kT) (pre := preV) (y := u 4) rfl rfl rfl (by simp [R1])
    (fun q hq => by simp [sT] at hq) findT3 hdef hcs hat preT3 rfl har (.cons .var .nil)

/-- **The code of `noneT` implements its pre-definition at its parameter** (rules `conv`
(matcher δ, β), `cases` on the list and on the head, `let_`, `recCall`, `ret`). -/
theorem codeT3 : VCode σ3 C (prog3 C).progS [] R0 [] [] E0 bodyT := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hlM⟩, -⟩, -⟩ := hf
  obtain ⟨hlL, hnL, hpL, hsL, hmL, hiL⟩ := casesFacts_spec factsL
  obtain ⟨hlB, hnB, hpB, hsB, hmB, hiB⟩ := casesFacts_spec factsB
  -- the matcher: δ with β on fixed arguments
  refine VCode.conv (e' := E1) ?_ ?_
  · rw [E0_eq]
    exact conv_delta unfoldM (by rw [hlM]; decide +kernel) (fun q => rfl)
      (fun a ha => fixedArg_of_shape (List.all_eq_true.mp argsM_fixed a ha))
  rw [E1_eq, bodyT_eq]
  refine VCode.cases (c := `List.casesOn) (us := [l1, .zero]) (as := asL) (m := .fvar (u 1))
    findCasesL casesL hlL hnL hpL hsL (by rw [hmL]; rfl) ?_ ?_ ?_
  · rw [csL_discr]; exact VConv.var
  · intro k cv hk hi
    rw [hiL] at hi
    have hm := ctor_mem ctorsL hk hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have := hk.symm.trans findNil; cases this
      obtain ⟨hi0, hp0, hf0⟩ := cvShape_spec shNil
      refine ⟨by decide, by decide, ?_, .app (.lam nilParts.1 nilParts.2.1 (.const `Bool.true [])
        nilParts.2.2) (.const `Unit.unit []), [], codeNil, ?_, rfl, by rw [hf0]; rfl, .nil,
        by rw [hf0]; exact Nat.zero_le _, by simp, by simp, fun _ _ _ hj => by simp at hj⟩
      · rw [hp0, hf0]
        show (progOfComps (findConst decls3) noneTEx.lcnf_comps).withSucc.ctor? `List.nil =
          some (1, 0)
        decide +kernel
      · rw [hmL, hi0]; exact asL_nil
    · have := hk.symm.trans findCons; cases this
      obtain ⟨hi0, hp0, hf0⟩ := cvShape_spec shCons
      refine ⟨by decide, by decide, ?_, consM, [u 3, u 4], codeCons, ?_, rfl, by rw [hf0]; rfl,
        by decide, by rw [hf0]; decide +kernel, ?_, ?_, fun _ _ _ hj => by simp at hj⟩
      · rw [hp0, hf0]
        show (progOfComps (findConst decls3) noneTEx.lcnf_comps).withSucc.ctor? `List.cons =
          some (1, 2)
        decide +kernel
      · rw [hmL, hi0]; exact asL_cons
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> rfl
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> rfl
  · intro k cv minor ps code hk hi hmin halt
    rw [hiL] at hi
    rcases altFor_L k ps code halt with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · -- `nil`: β on the unused variable, then `true`
      have := hk.symm.trans findNil; cases this
      obtain ⟨hi0, -, -⟩ := cvShape_spec shNil
      rw [hmL, hi0, asL_nil] at hmin
      cases hmin
      rw [List.map_nil, betaN_nil]
      refine VCode.conv (e' := .const `Bool.true []) (conv_beta_unused rfl) ?_
      rw [codeNil_eq]
      exact codeAlt3 C fv_lN rfl (fun _ _ h => by cases h)
        (vC0 C `Bool.true (by decide) (by decide) (by decide +kernel))
        (evC0 C `Bool.true (by decide +kernel))
    · -- `cons`: β on the fields, then `cases` on the head
      have := hk.symm.trans findCons; cases this
      obtain ⟨hi0, -, -⟩ := cvShape_spec shCons
      rw [hmL, hi0, asL_cons] at hmin
      cases hmin
      have hR : R0.ext (.fvar (u 1)) [u 3, u 4] = R1 := rfl
      simp only [List.map_cons, List.map_nil]
      rw [hR, consM_beta]
      refine VCode.conv (e' := E2) (conv_beta (by decide +kernel) ?_) ?_
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> exact fixedArg_fvar _
      rw [E2_eq, codeCons_eq]
      refine VCode.cases (c := `Bool.casesOn) (us := [l1]) (as := asB) (m := .fvar (u 3))
        findCasesB casesB3 hlB hnB hpB hsB (by rw [hmB]; rfl) ?_ ?_ ?_
      · rw [csB_discr]; exact VConv.var
      · intro k cv hk hi
        rw [hiB] at hi
        have hm := ctor_mem ctorsB hk hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · have := hk.symm.trans findF3; cases this
          obtain ⟨hi0, hp0, hf0⟩ := cvShape_spec shF
          refine ⟨by decide, by decide, ?_, .app (.const `Front.Lcnf.Ex3.noneT []) (.fvar (u 4)),
            [], codeF, ?_, rfl, by rw [hf0]; rfl, .nil,
            by rw [hf0]; exact Nat.zero_le _, by simp, by simp, fun _ _ _ hj => by simp at hj⟩
          · rw [hp0, hf0]
            show (progOfComps (findConst decls3) noneTEx.lcnf_comps).withSucc.ctor? `Bool.false =
              some (0, 0)
            decide +kernel
          · rw [hmB, hi0]; exact asB_F
        · have := hk.symm.trans findT3'; cases this
          obtain ⟨hi0, hp0, hf0⟩ := cvShape_spec shT
          refine ⟨by decide, by decide, ?_, .const `Bool.false [], [], codeT, ?_, rfl,
            by rw [hf0]; rfl, .nil,
            by rw [hf0]; exact Nat.zero_le _, by simp, by simp, fun _ _ _ hj => by simp at hj⟩
          · rw [hp0, hf0]
            show (progOfComps (findConst decls3) noneTEx.lcnf_comps).withSucc.ctor? `Bool.true =
              some (0, 0)
            decide +kernel
          · rw [hmB, hi0]; exact asB_T
      · intro k cv minor ps code hk hi hmin halt
        rw [hiB] at hi
        have hR' : R1.ext (.fvar (u 3)) [] = R1 := rfl
        rcases altFor_B k ps code halt with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · -- `false`: the recursive call on the tail
          have := hk.symm.trans findF3; cases this
          obtain ⟨hi0, -, -⟩ := cvShape_spec shF
          rw [hmB, hi0, asB_F] at hmin
          cases hmin
          rw [List.map_nil, betaN_nil, hR', codeF_eq]
          refine VCode.let_ (e' := .app (.const `Front.Lcnf.Ex3.noneT []) (.fvar (u 4)))
            (fun _ _ h => by cases h) ?_ (letPre_of_strict .refl) ?_
          · exact vRec C
          · refine VCode.ret ?_
            have : look ((lR.fvarId, letDen [] lR.value) :: []) (u 5) =
                .const `Front.Lcnf.Ex3.noneT [.var (u 4)] := by
              rw [fv_lR]; rfl
            rw [this]; exact vRec C
        · -- `true`: `false`
          have := hk.symm.trans findT3'; cases this
          obtain ⟨hi0, -, -⟩ := cvShape_spec shT
          rw [hmB, hi0, asB_T] at hmin
          cases hmin
          rw [List.map_nil, betaN_nil, hR', codeT_eq]
          exact codeAlt3 C fv_lF rfl (fun _ _ h => by cases h)
            (vC0 C `Bool.false (by decide) (by decide) (by decide +kernel))
            (evC0 C `Bool.false (by decide +kernel))

end

/-! ### `noneTEx`: the call through the pre-definition -/

theorem freshT : ∀ ws, LetFresh (bindParams [] (declParams dT) ws) bodyT := by
  intro ws
  rw [params_T, bodyT_eq]
  refine .cases ?_ ?_
  · intro k ps code h y hy
    rcases altFor_L k ps code h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · simp at hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> rcases ws with _ | ⟨w, _⟩ <;> rfl
  · intro k ps code h ws'
    rcases altFor_L k ps code h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [codeNil_eq]
      refine .let_ ?_ fun _ => .ret
      rw [fv_lN]
      rcases ws with _ | ⟨w, _⟩ <;> rfl
    · rw [codeCons_eq]
      refine .cases ?_ ?_
      · intro k ps code h y hy
        rcases altFor_B k ps code h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp at hy
      · intro k ps code h ws''
        rcases altFor_B k ps code h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
        · rw [codeF_eq]
          refine .let_ ?_ fun _ => .ret
          rw [fv_lR]
          rcases ws with _ | ⟨w, _⟩ <;> rcases ws' with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> rfl
        · rw [codeT_eq]
          refine .let_ ?_ fun _ => .ret
          rw [fv_lF]
          rcases ws with _ | ⟨w, _⟩ <;> rcases ws' with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> rfl

/-- The denotations of the lists of `noneTEx`'s code. -/
def dNil : Den := .const `List.nil [.erased]
def dOne : Den := .const `List.cons [.erased, .const `Bool.false [], dNil]
def dTwo : Den := .const `List.cons [.erased, .const `Bool.false [], dOne]

section
variable (C : Expr → Expr → Prop)

theorem vNil3 {N : List FVarId} {R : RCtx} : VConv σ3 C (prog3 C).progS N R dNil lNil :=
  vconv_ctorOK (es := [.const `Bool []]) (okC C `List.nil 1 0 (by decide +kernel)) (by decide)
    (by decide) rfl (.cons (vBool3 C) .nil)

theorem vOne3 {N : List FVarId} {R : RCtx} : VConv σ3 C (prog3 C).progS N R dOne lOne :=
  vconv_ctorOK (es := [.const `Bool [], .const `Bool.false [], lNil])
    (okC C `List.cons 1 2 (by decide +kernel)) (by decide) (by decide) rfl
    (.cons (vBool3 C) (.cons (vC0 C `Bool.false (by decide) (by decide) (by decide +kernel))
      (.cons (vNil3 C) .nil)))

theorem vTwo3 {N : List FVarId} {R : RCtx} : VConv σ3 C (prog3 C).progS N R dTwo lTwo :=
  vconv_ctorOK (es := [.const `Bool [], .const `Bool.false [], lOne])
    (okC C `List.cons 1 2 (by decide +kernel)) (by decide) (by decide) rfl
    (.cons (vBool3 C) (.cons (vC0 C `Bool.false (by decide) (by decide) (by decide +kernel))
      (.cons (vOne3 C) .nil)))

theorem evBool3 : SrcEval σ3 C (.const `Bool []) (.const `Bool []) := .constAtom (by decide +kernel)

theorem evNil3 : SrcEval σ3 C lNil lNil :=
  srcEval_ctorOK (as := [.const `Bool []]) (vs := [.const `Bool []])
    (okC C `List.nil 1 0 (by decide +kernel)) rfl rfl (fun i a v ha hv => by
      match i, ha, hv with
      | 0, ha, hv => cases ha; cases hv; exact evBool3 C)

theorem evOne3 : SrcEval σ3 C lOne lOne :=
  srcEval_ctorOK (as := [.const `Bool [], .const `Bool.false [], lNil])
    (vs := [.const `Bool [], .const `Bool.false [], lNil])
    (okC C `List.cons 1 2 (by decide +kernel)) rfl rfl (fun i a v ha hv => by
      match i, ha, hv with
      | 0, ha, hv => cases ha; cases hv; exact evBool3 C
      | 1, ha, hv => cases ha; cases hv; exact evC0 C `Bool.false (by decide +kernel)
      | 2, ha, hv => cases ha; cases hv; exact evNil3 C)

theorem evTwo3 : SrcEval σ3 C lTwo lTwo :=
  srcEval_ctorOK (as := [.const `Bool [], .const `Bool.false [], lOne])
    (vs := [.const `Bool [], .const `Bool.false [], lOne])
    (okC C `List.cons 1 2 (by decide +kernel)) rfl rfl (fun i a v ha hv => by
      match i, ha, hv with
      | 0, ha, hv => cases ha; cases hv; exact evBool3 C
      | 1, ha, hv => cases ha; cases hv; exact evC0 C `Bool.false (by decide +kernel)
      | 2, ha, hv => cases ha; cases hv; exact evOne3 C)

/-- The call of `noneT` in `noneTEx` (rule `appRec`): the code of `noneT` implements its
pre-definition at its parameter (`codeT3`). -/
theorem vCall3 : VConv σ3 C (prog3 C).progS [] RCtx.none (.const `Front.Lcnf.Ex3.noneT [dTwo])
    (mkAppN (.const `Front.Lcnf.Ex3.noneT []) [lTwo].toArray) := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩ := hf
  refine VConv.appRec (Ng := []) (dg := dT) (body := bodyT) (ci := kT) (pre := preV) (p := u 1)
    (i := 0) ?_ rfl rfl findT3 hdef hcs hat preT3 rfl (by decide) (by rw [har]; rfl) ?_
    (by rw [params_T]; simp) (fun q => rfl) freshT (fun q hq => by simp at hq)
    (by rw [params_T]; rfl) ?_ (.cons (vTwo3 C) .nil)
  · show (progOfComps (findConst decls3) noneTEx.lcnf_comps).withSucc.ctor? `Front.Lcnf.Ex3.noneT =
      none
    decide +kernel
  · show 1 ≤ lamArity (Pure.instLevels kT.levelParams [] preV)
    decide +kernel
  · exact codeT3 C

/-- **The code of `noneTEx` implements `noneT [false, false]`** (rules `let_`, `appRec`,
`ret`). -/
theorem codeX3 : VCode σ3 C (prog3 C).progS [] RCtx.none [] []
    (Pure.instLevels kX.levelParams [] vX) bodyX := by
  rw [vX_eq, bodyX_eq]
  refine VCode.let_ (e' := .const `Bool.false []) (fun _ _ h => by cases h) ?_ ?_ ?_
  · exact vC0 C `Bool.false (by decide) (by decide) (by decide +kernel)
  · intro θ ρ _ _ _; rw [substF_const]; exact ⟨_, evC0 C `Bool.false (by decide +kernel)⟩
  rw [fv_x1]
  refine VCode.let_ (e' := lNil) (fun _ _ h => by cases h) ?_ ?_ ?_
  · exact vNil3 C
  · intro θ ρ _ _ _; exact ⟨_, evNil3 C⟩
  rw [fv_x2]
  refine VCode.let_ (e' := lOne) (fun _ _ h => by cases h) ?_ ?_ ?_
  · exact vOne3 C
  · intro θ ρ _ _ _; exact ⟨_, evOne3 C⟩
  rw [fv_x3]
  refine VCode.let_ (e' := lTwo) (fun _ _ h => by cases h) ?_ ?_ ?_
  · exact vTwo3 C
  · intro θ ρ _ _ _; exact ⟨_, evTwo3 C⟩
  rw [fv_x4]
  refine VCode.let_ (e' := .app (.const `Front.Lcnf.Ex3.noneT []) lTwo) (fun _ _ h => by cases h)
    ?_ (letPre_of_strict .refl) ?_
  · exact vCall3 C
  · refine VCode.ret ?_
    rw [fv_x5]
    exact vCall3 C

end

theorem freshX : LetFresh [] bodyX := by
  rw [bodyX_eq]
  refine .let_ rfl fun _ => .let_ ?_ fun _ => .let_ ?_ fun _ => .let_ ?_ fun _ => .let_ ?_ fun _ => .ret
  · rw [fv_x2, fv_x1]; rfl
  · rw [fv_x3, fv_x2, fv_x1]; rfl
  · rw [fv_x4, fv_x3, fv_x2, fv_x1]; rfl
  · rw [fv_x5, fv_x4, fv_x3, fv_x2, fv_x1]; rfl

theorem ctorsWF3 : ctorsWFB decls3 = true := by decide +kernel
theorem natZero3 : Ex.natCtorB decls3 `Nat.zero 0 0 0 = true := by decide +kernel
theorem natSucc3 : Ex.natCtorB decls3 `Nat.succ 0 1 1 = true := by decide +kernel

theorem natOK3 (C : Expr → Expr → Prop) : NatOK σ3 (prog3 C).progS where
  zero := (Ex.natCtorB_spec natZero3).1
  succ := (Ex.natCtorB_spec natSucc3).1
  zeroCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  succCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  pzero := by
    show (progOfComps (findConst decls3) noneTEx.lcnf_comps).withSucc.ctor? `Nat.zero = some (0, 0)
    decide +kernel
  psucc := withSucc_psucc (P := progOfComps (findConst decls3) noneTEx.lcnf_comps)
    (by simp [progOfComps]) (Option.isNone_iff_eq_none.mp (by decide +kernel))
  zeroIdx := (Ex.natCtorB_spec natZero3).2
  succIdx := (Ex.natCtorB_spec natSucc3).2

/-- **`LcnfHyp` of `noneTEx`**, for every conversion `C`. -/
theorem hyp3 (C : Expr → Expr → Prop) : LcnfHyp (prog3 C) where
  hdecls _ := rfl
  hwf := ctorsWF_of ctorsWF3
  hN := natOK3 C
  hcode := ⟨dX, bodyX, kX, vX, rfl, rfl, rfl, unfoldX, codeX3 C, freshX⟩

/-! ### The front and the composite to λpure -/

noncomputable def src3 (C : Expr → Expr → Prop) : LeanLcnf.Prog := ⟨prog3 C, hyp3 C⟩

/-- **The LCNF front on `noneTEx`.** -/
theorem front3 (C : Expr → Expr → Prop) {q : LBoxPT.Prog}
    (hq : lcnfFront.compile (src3 C) = .ok q) {v : Expr}
    (hev : SrcEval σ3 C (.const `Front.Lcnf.Ex3.noneTEx []) v) (hfo : FirstOrderValue σ3 v) :
    ∃ w, LBoxPT.Eval q w ∧ w = srcErase σ3 v [] :=
  lcnfFront.correct (p := src3 C) (check3 C) hq ⟨hev, hfo⟩

-- The translation of `pc3` returns `lenv0` and `main0` (an execution).
run_meta do
  let f := `Front.Lcnf.Ex3.noneTEx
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

theorem envCheck0 : (noAxioms lenv0 && IRSem.LBox.envCheck lenv0 main0) = true := by
  decide +kernel

theorem inputCheck0 : LcnfProof.PassB.inputCheck lenv0 main0 = true := by decide +kernel

def out0 : LcnfProof.PassB.PassBOut := Ex.outOf (LcnfProof.PassB.passBOut lenv0 main0)

theorem passB0 : LcnfProof.PassB.passBOut lenv0 main0 = .ok out0 :=
  Ex.eq_ok_outOf (by decide +kernel)

theorem passB_eq0 :
    LcnfProof.PassB.passB (lenv0, main0) = .ok (LcnfProof.PassB.progOfDecls out0.decls) := by
  unfold LcnfProof.PassB.passB LcnfProof.PassB.passBDecls
  rw [passB0]
  rfl

/-- **Lean to λpure through the LCNF front, on `noneTEx`**: every hypothesis of
`lcnfPure_correct` discharged except the result of the translation `hq`. -/
theorem pure3 (C : Expr → Expr → Prop)
    (hq : lcnfCompile (prog3 C) = .ok (findConst decls3, lenv0, main0)) {v : Expr}
    (hev : SrcEval σ3 C (.const `Front.Lcnf.Ex3.noneTEx []) v) (hfo : FirstOrderValue σ3 v) :
    ∃ w, IRSem.Pure.Ref (LcnfProof.PassB.progOfDecls out0.decls) LcnfProof.PassB.mainName w ∧
      lcnfPure.Rel (src3 C) v w := by
  have hc : lcnfPure.check (src3 C) = true :=
    Pass.comp_check_of (A := lcnfFront) (p := src3 C) hq (check3 C)
      (Pass.comp_check_of (A := noAxBridge) (B := passBPass) (q := (lenv0, main0)) rfl
        envCheck0 inputCheck0)
  have hP : lcnfPure.compile (src3 C) = .ok (LcnfProof.PassB.progOfDecls out0.decls) :=
    Pass.comp_compile_ok.mpr ⟨_, hq, Pass.comp_compile_ok.mpr ⟨(lenv0, main0), rfl,
      passB_eq0⟩⟩
  exact lcnfPure_correct hc hP ⟨hev, hfo⟩

/-! ### The kernel evaluation of `noneTEx` (for the trivial conversion) -/

/-- The trivial conversion premise. -/
def Ctriv : Expr → Expr → Prop := fun _ _ => True

/-- A λ-term, split. -/
structure LamParts where
  n : Name
  A : Expr
  b : Expr
  bi : BinderInfo

noncomputable def lamOf (e : Expr) : LamParts :=
  match e with | .lam n A b bi => ⟨n, A, b, bi⟩ | _ => ⟨.anonymous, default, default, .default⟩

def LamParts.toExpr (p : LamParts) : Expr := .lam p.n p.A p.b p.bi

noncomputable def pP : LamParts := lamOf preV
theorem preV_lam : preV = pP.toExpr := rfl
theorem preV_ar : lamArity pP.toExpr = 1 := by decide +kernel

theorem atomLam (p : LamParts) : SrcEval σ3 Ctriv p.toExpr p.toExpr := .atom trivial

theorem specialM : specialArity σ3 `Front.Lcnf.Ex3.noneT.match_1 = none := by decide +kernel

/-- `Unit.unit` evaluates to `PUnit.unit`. -/
noncomputable def kU : ConstantInfo :=
  match findDecl decls3 `Unit.unit with | some ci => ci | none => default
noncomputable def vU : Expr := match kU with | .defnInfo v => v.value | _ => default
theorem unfoldU : σ3.unfold? `Unit.unit = some (kU, vU) := rfl
theorem vU_eq : Pure.instLevels kU.levelParams [] vU = .const `PUnit.unit [l1] := rfl

theorem evUnit : SrcEval σ3 Ctriv (.const `Unit.unit []) (.const `PUnit.unit [l1]) := by
  refine .delta unfoldU ?_
  rw [vU_eq]
  have hc : findDecl σ3.decls `PUnit.unit = some (.ctorInfo (cvOf `PUnit.unit)) := rfl
  have h0 : (cvOf `PUnit.unit).numParams + (cvOf `PUnit.unit).numFields = 0 := by decide +kernel
  exact SrcEval.ctor (as := []) (vs := []) hc h0.symm rfl (by simp)

/-- The pieces of the matcher at a list `L`. -/
noncomputable def mArgs (L : Expr) : List Expr :=
  match betaN preV [L] with | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []
noncomputable def cArgs (L : Expr) : List Expr :=
  match betaN (Pure.instLevels kM.levelParams [l1] vM) (mArgs L) with
  | .app (.app (.app (.app (.app _ a) b) c) d) e => [a, b, c, d, e] | _ => []

theorem evArgsM (L : Expr) (hL : SrcEval σ3 Ctriv L L)
    (hm : mArgs L = [(lamOf ((mArgs L)[0]!)).toExpr, L, (lamOf ((mArgs L)[2]!)).toExpr,
      (lamOf ((mArgs L)[3]!)).toExpr]) :
    ∀ f ∈ mArgs L, SrcEval σ3 Ctriv f f := by
  intro f hf
  rw [hm] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact atomLam _
  · exact hL
  · exact atomLam _
  · exact atomLam _

/-- The call of `noneT` on a list value, down to the `List.casesOn` of the matcher. -/
theorem evCallOf (L : Expr) (hL : SrcEval σ3 Ctriv L L) {v : Expr}
    (hb : betaN preV [L] = mkAppN (.const `Front.Lcnf.Ex3.noneT.match_1 [l1]) (mArgs L).toArray)
    (hm : mArgs L = [(lamOf ((mArgs L)[0]!)).toExpr, L, (lamOf ((mArgs L)[2]!)).toExpr,
      (lamOf ((mArgs L)[3]!)).toExpr])
    (hc : betaN (Pure.instLevels kM.levelParams [l1] vM) (mArgs L) =
      mkAppN (.const `List.casesOn [l1, .zero]) (cArgs L).toArray)
    (hlen : (mArgs L).length ≤ lamArity (Pure.instLevels kM.levelParams [l1] vM))
    (h : SrcEval σ3 Ctriv (mkAppN (.const `List.casesOn [l1, .zero]) (cArgs L).toArray) v) :
    SrcEval σ3 Ctriv (.app (.const `Front.Lcnf.Ex3.noneT []) L) v := by
  have hf := env_facts
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, hlM⟩, -⟩, -⟩ := hf
  refine SrcEval.deltaRec (as := [L]) (vs := [L]) findT3 hdef hcs hat rfl preT3 (by rw [har]; decide)
    (by rw [har]; rfl) rfl (fun i a w ha hw => ?_) trivial ?_
  · match i, ha, hw with
    | 0, ha, hw => cases ha; cases hw; exact hL
  · show SrcEval σ3 Ctriv (mkAppN preV [L].toArray) v
    have har1 : lamArity (Expr.lam pP.n pP.A pP.b pP.bi) = 1 := preV_ar
    rw [preV_lam]
    refine srcEval_mkAppN_lam (n := pP.n) (A := pP.A) (b := pP.b) (bi := pP.bi) [L]
      (by rw [har1]; simp) (by simpa using hL) v ?_
    show SrcEval σ3 Ctriv (betaN pP.toExpr [L]) v
    rw [← preV_lam, hb]
    refine srcEval_mkAppN_delta unfoldM specialM (mArgs L) hlen (evArgsM L hL hm) v ?_
    rw [hc]
    exact h

theorem evFalse3 : SrcEval σ3 Ctriv (.const `Bool.false []) (.const `Bool.false []) :=
  evC0 Ctriv `Bool.false (by decide +kernel)

theorem cvNil_facts : ((cvOf `List.nil).induct == `List && (cvOf `List.cons).induct == `List &&
    (cvOf `Bool.false).induct == `Bool) = true := by decide +kernel

theorem ctorValNil : CtorValue σ3 ivL.name lNil 0 [] := by
  obtain ⟨-, -, -, -, -, hiL⟩ := casesFacts_spec factsL
  obtain ⟨hi0, hp0, hf0⟩ := cvShape_spec shNil
  have h := cvNil_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨`List.nil, [.zero], cvOf `List.nil, [.const `Bool []], findNil, by rw [hiL, h.1.1], hi0,
    by rw [hp0]; rfl, by rw [hf0]; rfl, rfl⟩

theorem ctorValCons (T : Expr) :
    CtorValue σ3 ivL.name (mkAppN (.const `List.cons [.zero])
      #[.const `Bool [], .const `Bool.false [], T]) 1 [.const `Bool.false [], T] := by
  obtain ⟨-, -, -, -, -, hiL⟩ := casesFacts_spec factsL
  obtain ⟨hi0, hp0, hf0⟩ := cvShape_spec shCons
  have h := cvNil_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨`List.cons, [.zero], cvOf `List.cons, [.const `Bool []], findCons, by rw [hiL, h.1.2],
    hi0, by rw [hp0]; rfl, by rw [hf0]; rfl, rfl⟩

theorem ctorValF : CtorValue σ3 ivB3.name (.const `Bool.false []) 0 [] := by
  obtain ⟨-, -, -, -, -, hiB⟩ := casesFacts_spec factsB
  obtain ⟨hi0, hp0, hf0⟩ := cvShape_spec shF
  have h := cvNil_facts
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨`Bool.false, [], cvOf `Bool.false, [], findF3, by rw [hiB, h.2], hi0,
    by rw [hp0]; rfl, by rw [hf0]; rfl, rfl⟩

/-- `noneT []` evaluates to `true`: the `nil` alternative applied to `Unit.unit`. -/
theorem evNilCall : SrcEval σ3 Ctriv (.app (.const `Front.Lcnf.Ex3.noneT []) lNil)
    (.const `Bool.true []) := by
  obtain ⟨hlL, -, -, -, hmL, -⟩ := casesFacts_spec factsL
  refine evCallOf lNil (evNil3 Ctriv) rfl rfl rfl (by decide +kernel) ?_
  have hlen : (cArgs lNil).length = casesArity ivL := by
    rw [← hlL]; rfl
  refine SrcEval.casesIota (iv := ivL) (m := lNil) (mv := lNil) (i := 0) (fs := [])
    (alt := (cArgs lNil)[3]!) casesL hlen (by rw [hmL]; rfl) (evNil3 Ctriv) ctorValNil
    (by rw [hmL]; rfl) ?_
  show SrcEval σ3 Ctriv (.app (lamOf (cArgs lNil)[3]!.appFn!).toExpr (.const `Unit.unit []))
    (.const `Bool.true [])
  refine SrcEval.beta (n := (lamOf (cArgs lNil)[3]!.appFn!).n)
    (A := (lamOf (cArgs lNil)[3]!.appFn!).A) (b := (lamOf (cArgs lNil)[3]!.appFn!).b)
    (bi := (lamOf (cArgs lNil)[3]!.appFn!).bi) ?_ (atomLam _) evUnit ?_
  · rintro ⟨c, us, ar, hfn, -, -⟩; cases hfn
  · show SrcEval σ3 Ctriv (.const `Bool.true []) (.const `Bool.true [])
    exact evC0 Ctriv `Bool.true (by decide +kernel)

/-- A `cons` step: `noneT (false :: T)` evaluates as `noneT T`. -/
theorem evConsCall (T : Expr) (hT : SrcEval σ3 Ctriv T T) {v : Expr} {asB' : List Expr}
    (L : Expr) (hLe : L = mkAppN (.const `List.cons [.zero]) #[.const `Bool [], .const `Bool.false [], T])
    (hL : SrcEval σ3 Ctriv L L)
    (hb : betaN preV [L] = mkAppN (.const `Front.Lcnf.Ex3.noneT.match_1 [l1]) (mArgs L).toArray)
    (hm : mArgs L = [(lamOf ((mArgs L)[0]!)).toExpr, L, (lamOf ((mArgs L)[2]!)).toExpr,
      (lamOf ((mArgs L)[3]!)).toExpr])
    (hc : betaN (Pure.instLevels kM.levelParams [l1] vM) (mArgs L) =
      mkAppN (.const `List.casesOn [l1, .zero]) (cArgs L).toArray)
    (hlen : (mArgs L).length ≤ lamArity (Pure.instLevels kM.levelParams [l1] vM))
    (hcl : (cArgs L).length = asL.length) (h2 : (cArgs L)[2]? = some L)
    (hca : (cArgs L)[4]? = some (lamOf (cArgs L)[4]!).toExpr)
    (hca2 : lamArity (lamOf (cArgs L)[4]!).toExpr = 2)
    (hcb : betaN (lamOf (cArgs L)[4]!).toExpr [.const `Bool.false [], T] =
      mkAppN (lamOf ((mArgs L)[3]!)).toExpr [.const `Bool.false [], T].toArray)
    (hhb2 : lamArity (lamOf ((mArgs L)[3]!)).toExpr = 2)
    (hhb : betaN (lamOf ((mArgs L)[3]!)).toExpr [.const `Bool.false [], T] =
      mkAppN (.const `Bool.casesOn [l1]) asB'.toArray)
    (hasB : asB'.length = asB.length) (hasB1 : asB'[1]? = some (.const `Bool.false []))
    (hasB2 : asB'[1 + 1 + 0]? = some (.app (.const `Front.Lcnf.Ex3.noneT []) T))
    (h : SrcEval σ3 Ctriv (.app (.const `Front.Lcnf.Ex3.noneT []) T) v) :
    SrcEval σ3 Ctriv (.app (.const `Front.Lcnf.Ex3.noneT []) L) v := by
  obtain ⟨hlL, -, -, -, hmL, -⟩ := casesFacts_spec factsL
  obtain ⟨hlB, -, -, -, hmB, -⟩ := casesFacts_spec factsB
  refine evCallOf L hL hb hm hc hlen ?_
  subst hLe
  refine SrcEval.casesIota (iv := ivL) (i := 1) (fs := [.const `Bool.false [], T])
    (alt := (lamOf (cArgs _)[4]!).toExpr) casesL (by rw [hcl, hlL]) (by rw [hmL]; exact h2) hL
    (ctorValCons T) (by rw [hmL]; exact hca) ?_
  have hfs : ∀ f ∈ [Expr.const `Bool.false [], T], SrcEval σ3 Ctriv f f := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact evFalse3
    · exact hT
  refine srcEval_mkAppN_lam (n := (lamOf (cArgs _)[4]!).n) (A := (lamOf (cArgs _)[4]!).A)
    (b := (lamOf (cArgs _)[4]!).b) (bi := (lamOf (cArgs _)[4]!).bi) _
    (by show _ ≤ lamArity (lamOf _).toExpr; rw [hca2]; simp) hfs v ?_
  show SrcEval σ3 Ctriv (betaN (lamOf (cArgs _)[4]!).toExpr _) v
  rw [hcb]
  refine srcEval_mkAppN_lam (n := (lamOf ((mArgs _)[3]!)).n) (A := (lamOf ((mArgs _)[3]!)).A)
    (b := (lamOf ((mArgs _)[3]!)).b) (bi := (lamOf ((mArgs _)[3]!)).bi) _
    (by show _ ≤ lamArity (lamOf _).toExpr; rw [hhb2]; simp) hfs v ?_
  show SrcEval σ3 Ctriv (betaN (lamOf ((mArgs _)[3]!)).toExpr _) v
  rw [hhb]
  exact SrcEval.casesIota (iv := ivB3) (i := 0) (fs := []) casesB3 (by rw [hasB, hlB])
    (by rw [hmB]; exact hasB1) evFalse3 ctorValF (by rw [hmB]; exact hasB2) h

noncomputable def bArgs (L T : Expr) : List Expr :=
  match betaN (lamOf ((mArgs L)[3]!)).toExpr [.const `Bool.false [], T] with
  | .app (.app (.app (.app _ a) b) c) d => [a, b, c, d] | _ => []

theorem evOneCall : SrcEval σ3 Ctriv (.app (.const `Front.Lcnf.Ex3.noneT []) lOne)
    (.const `Bool.true []) :=
  evConsCall lNil (evNil3 Ctriv) (asB' := bArgs lOne lNil) lOne rfl (evOne3 Ctriv) rfl rfl rfl
    (by decide +kernel) rfl rfl rfl (by decide +kernel) rfl (by decide +kernel) rfl rfl rfl rfl
    evNilCall

theorem evTwoCall : SrcEval σ3 Ctriv (.app (.const `Front.Lcnf.Ex3.noneT []) lTwo)
    (.const `Bool.true []) :=
  evConsCall lOne (evOne3 Ctriv) (asB' := bArgs lTwo lOne) lTwo rfl (evTwo3 Ctriv) rfl rfl rfl
    (by decide +kernel) rfl rfl rfl (by decide +kernel) rfl (by decide +kernel) rfl rfl rfl rfl
    evOneCall

/-- The kernel semantics evaluates `noneTEx` to `true`. -/
theorem ev3 : SrcEval σ3 Ctriv (.const `Front.Lcnf.Ex3.noneTEx []) (.const `Bool.true []) :=
  .delta unfoldX (by rw [vX_eq]; exact evTwoCall)

theorem foTrue3 : Ex.foCtorB σ3 `Bool.true 0 0 = true := by decide +kernel

theorem fo3 : FirstOrderValue σ3 (.const `Bool.true []) :=
  Ex.firstOrder_ctor (us := []) (as := []) foTrue3 rfl (by simp)

/-- The composite on the kernel value of `noneTEx` (trivial conversion): the only premise left is
the result of the translation. -/
theorem pure3_run (hq : lcnfCompile (prog3 Ctriv) = .ok (findConst decls3, lenv0, main0)) :
    ∃ w, IRSem.Pure.Ref (LcnfProof.PassB.progOfDecls out0.decls) LcnfProof.PassB.mainName w ∧
      lcnfPure.Rel (src3 Ctriv) (.const `Bool.true []) w :=
  pure3 Ctriv hq ev3 fo3

end Front.Lcnf.Ex3
