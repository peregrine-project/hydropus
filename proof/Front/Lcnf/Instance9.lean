import Front.Lcnf.Instance8Ev

/-!
# The LCNF front on a quicksort

`qsEx := quicksortFuel 4 [c, a, b]`: the algorithm of the performance program `Quicksort` (`partition` through
`partitionAux`, `appendTR` through `reverseAux`, recursion on a fuel) on a list type without type
parameters, `DL`, of an ordered three-element type `D`, with `DP` for the pairs. The changes from
that program and the reasons: the element type is `D`, not `Nat`, because
`natCases` needs the discriminant to denote a number and the fields of a list are not tracked as
numbers; the list and pair types have no type parameters, and the pair type a second constructor (below), because LCNF returns the discriminant
for `[]` and `([], [])`, and `casesD` reads the discriminant as the constructor applied to its
fields only when the constructor has no parameters; `quicksortFuel` has no separate `[x]` case
(LCNF would return the outer discriminant with a field refined by the inner `cases`); the
non-recursive functions use `casesOn` directly. No `isSorted` digest: its recursive call is on a
rebuilt list, not on a field.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline

namespace Front.Lcnf.Ex9

/-- Three ordered elements. -/
inductive D | a | b | c

/-- Lists of `D`. -/
inductive DL | nil | cons (h : D) (t : DL)

/-- Pairs of lists, with a second constructor that the program does not build. -/
inductive DP | mk (lo hi : DL) | none

/-- `x < y`. -/
def ltb (x y : D) : Bool :=
  D.casesOn (motive := fun _ => Bool) x
    (D.casesOn (motive := fun _ => Bool) y false true true)
    (D.casesOn (motive := fun _ => Bool) y false false true)
    false

/-- Adds `x` to the first (`isLo`) or the second list of the pair. -/
def partitionAux (isLo : Bool) (x : D) (lohi : DP) : DP :=
  DP.casesOn (motive := fun _ => DP) lohi
    (fun lo hi =>
      Bool.casesOn (motive := fun _ => DP) isLo (.mk lo (.cons x hi)) (.mk (.cons x lo) hi))
    .none

/-- The elements smaller than the pivot and the others. -/
def partition (pivot : D) : DL → DP
  | .nil => .mk .nil .nil
  | .cons x xs => partitionAux (ltb x pivot) x (partition pivot xs)

/-- `reverse l ++ r`. -/
def reverseAux : DL → DL → DL
  | .nil, r => r
  | .cons x l, r => reverseAux l (.cons x r)

def reverse (l : DL) : DL := reverseAux l .nil

def appendTR (l1 l2 : DL) : DL := reverseAux (reverse l1) l2

/-- Quicksort with a fuel. -/
def quicksortFuel : Nat → DL → DL
  | 0, l => l
  | f + 1, l =>
    DL.casesOn (motive := fun _ => DL) l .nil fun pivot rest =>
      DP.casesOn (motive := fun _ => DL) (partition pivot rest)
        (fun lo hi =>
          appendTR (quicksortFuel f lo) (appendTR (.cons pivot .nil) (quicksortFuel f hi)))
        .nil

/-- The program. -/
def qsEx : DL := quicksortFuel (nat_lit 4) (.cons .c (.cons .a (.cons .b .nil)))

end Front.Lcnf.Ex9

#erase_lcnf_certify Front.Lcnf.Ex9.qsEx

namespace Front.Lcnf.Ex9

/-- The kernel declarations that the semantics reads beyond those of the components (printed from
the environment). -/
def kdecls : List ConstantInfo := [
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.ltb,
                       levelParams := [],
                       type := Lean.Expr.forallE
                                 `x
                                 (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                                 (Lean.Expr.forallE
                                   `y
                                   (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                                   (Lean.Expr.const `Bool [])
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               `x
               (Lean.Expr.const `Front.Lcnf.Ex9.D [])
               (Lean.Expr.lam
                 `y
                 (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.const `Front.Lcnf.Ex9.D.casesOn [Lean.Level.succ (Lean.Level.zero)])
                           (Lean.Expr.lam
                             (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4048912079) "_hygCtx") "_hyg") 8)
                             (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                             (Lean.Expr.const `Bool [])
                             (Lean.BinderInfo.default)))
                         (Lean.Expr.bvar 1))
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.app
                               (Lean.Expr.app
                                 (Lean.Expr.const `Front.Lcnf.Ex9.D.casesOn [Lean.Level.succ (Lean.Level.zero)])
                                 (Lean.Expr.lam
                                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4048912079) "_hygCtx") "_hyg") 17)
                                   (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                                   (Lean.Expr.const `Bool [])
                                   (Lean.BinderInfo.default)))
                               (Lean.Expr.bvar 0))
                             (Lean.Expr.const `Bool.false []))
                           (Lean.Expr.const `Bool.true []))
                         (Lean.Expr.const `Bool.true [])))
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.app
                               (Lean.Expr.const `Front.Lcnf.Ex9.D.casesOn [Lean.Level.succ (Lean.Level.zero)])
                               (Lean.Expr.lam
                                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4048912079) "_hygCtx") "_hyg") 29)
                                 (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                                 (Lean.Expr.const `Bool [])
                                 (Lean.BinderInfo.default)))
                             (Lean.Expr.bvar 0))
                           (Lean.Expr.const `Bool.false []))
                         (Lean.Expr.const `Bool.false []))
                       (Lean.Expr.const `Bool.true [])))
                   (Lean.Expr.const `Bool.false []))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.regular 1,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex9.ltb] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.partitionAux,
                       levelParams := [],
                       type := Lean.Expr.forallE
                                 `isLo
                                 (Lean.Expr.const `Bool [])
                                 (Lean.Expr.forallE
                                   `x
                                   (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                                   (Lean.Expr.forallE
                                     `lohi
                                     (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                                     (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               `isLo
               (Lean.Expr.const `Bool [])
               (Lean.Expr.lam
                 `x
                 (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                 (Lean.Expr.lam
                   `lohi
                   (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.const `Front.Lcnf.Ex9.DP.casesOn [Lean.Level.succ (Lean.Level.zero)])
                           (Lean.Expr.lam
                             (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 2081234041) "_hygCtx") "_hyg") 9)
                             (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                             (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                             (Lean.BinderInfo.default)))
                         (Lean.Expr.bvar 0))
                       (Lean.Expr.lam
                         `lo
                         (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                         (Lean.Expr.lam
                           `hi
                           (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                           (Lean.Expr.app
                             (Lean.Expr.app
                               (Lean.Expr.app
                                 (Lean.Expr.app
                                   (Lean.Expr.const `Bool.casesOn [Lean.Level.succ (Lean.Level.zero)])
                                   (Lean.Expr.lam
                                     (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 2081234041) "_hygCtx") "_hyg") 22)
                                     (Lean.Expr.const `Bool [])
                                     (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                                     (Lean.BinderInfo.default)))
                                 (Lean.Expr.bvar 4))
                               (Lean.Expr.app
                                 (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.DP.mk []) (Lean.Expr.bvar 1))
                                 (Lean.Expr.app
                                   (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.DL.cons []) (Lean.Expr.bvar 3))
                                   (Lean.Expr.bvar 0))))
                             (Lean.Expr.app
                               (Lean.Expr.app
                                 (Lean.Expr.const `Front.Lcnf.Ex9.DP.mk [])
                                 (Lean.Expr.app
                                   (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.DL.cons []) (Lean.Expr.bvar 3))
                                   (Lean.Expr.bvar 1)))
                               (Lean.Expr.bvar 0)))
                           (Lean.BinderInfo.default))
                         (Lean.BinderInfo.default)))
                     (Lean.Expr.const `Front.Lcnf.Ex9.DP.none []))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.regular 1,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex9.partitionAux] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.partition,
                       levelParams := [],
                       type := Lean.Expr.forallE
                                 `pivot
                                 (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               `pivot
               (Lean.Expr.const `Front.Lcnf.Ex9.D [])
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 3517932640) "_hygCtx") "_hyg") 6)
                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.const `Front.Lcnf.Ex9.DL.brecOn [Lean.Level.succ (Lean.Level.zero)])
                       (Lean.Expr.lam
                         (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 3517932640) "_hygCtx") "_hyg") 6)
                         (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                         (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                         (Lean.BinderInfo.default)))
                     (Lean.Expr.bvar 0))
                   (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.partition._f []) (Lean.Expr.bvar 1)))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.regular 2,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex9.partition] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.partition.match_1,
                       levelParams := [`u_1],
                       type := Lean.Expr.forallE
                                 `motive
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 3517932640) "_hygCtx") 6) "Front") "Lcnf") "Instance9") 3517932640) "_hygCtx") "_hyg") 18)
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.Expr.sort (Lean.Level.param `u_1))
                                   (Lean.BinderInfo.default))
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 3517932640) "_hygCtx") 6) "Front") "Lcnf") "Instance9") 3517932640) "_hygCtx") "_hyg") 18)
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.Expr.forallE
                                     `h_1
                                     (Lean.Expr.forallE
                                       `_
                                       (Lean.Expr.const `Unit [])
                                       (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Front.Lcnf.Ex9.DL.nil []))
                                       (Lean.BinderInfo.default))
                                     (Lean.Expr.forallE
                                       `h_2
                                       (Lean.Expr.forallE
                                         `x
                                         (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                                         (Lean.Expr.forallE
                                           `xs
                                           (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                           (Lean.Expr.app
                                             (Lean.Expr.bvar 4)
                                             (Lean.Expr.app
                                               (Lean.Expr.app
                                                 (Lean.Expr.const `Front.Lcnf.Ex9.DL.cons [])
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
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 3517932640) "_hygCtx") 6) "Front") "Lcnf") "Instance9") 3517932640) "_hygCtx") "_hyg") 18)
                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                 (Lean.Expr.sort (Lean.Level.param `u_1))
                 (Lean.BinderInfo.default))
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 3517932640) "_hygCtx") 6) "Front") "Lcnf") "Instance9") 3517932640) "_hygCtx") "_hyg") 18)
                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                 (Lean.Expr.lam
                   `h_1
                   (Lean.Expr.forallE
                     `_
                     (Lean.Expr.const `Unit [])
                     (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Front.Lcnf.Ex9.DL.nil []))
                     (Lean.BinderInfo.default))
                   (Lean.Expr.lam
                     `h_2
                     (Lean.Expr.forallE
                       `x
                       (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                       (Lean.Expr.forallE
                         `xs
                         (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                         (Lean.Expr.app
                           (Lean.Expr.bvar 4)
                           (Lean.Expr.app
                             (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.DL.cons []) (Lean.Expr.bvar 1))
                             (Lean.Expr.bvar 0)))
                         (Lean.BinderInfo.default))
                       (Lean.BinderInfo.default))
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.const `Front.Lcnf.Ex9.DL.casesOn [Lean.Level.param `u_1])
                             (Lean.Expr.lam
                               `x
                               (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                               (Lean.Expr.app (Lean.Expr.bvar 4) (Lean.Expr.bvar 0))
                               (Lean.BinderInfo.default)))
                           (Lean.Expr.bvar 2))
                         (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Unit.unit [])))
                       (Lean.Expr.lam
                         (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `h.«_@».Front.Lcnf.Instance9 3517932640) "_hygCtx") "_hyg") 44)
                         (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                         (Lean.Expr.lam
                           (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `t.«_@».Front.Lcnf.Instance9 3517932640) "_hygCtx") "_hyg") 45)
                           (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                           (Lean.Expr.app (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.bvar 1)) (Lean.Expr.bvar 0))
                           (Lean.BinderInfo.default))
                         (Lean.BinderInfo.default)))
                     (Lean.BinderInfo.default))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.abbrev,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex9.partition.match_1] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.partition._unsafe_rec,
                       levelParams := [],
                       type := Lean.Expr.forallE
                                 `pivot
                                 (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               `pivot
               (Lean.Expr.const `Front.Lcnf.Ex9.D [])
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 3517932640) "_hygCtx") "_hyg") 6)
                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.const `Front.Lcnf.Ex9.partition.match_1 [Lean.Level.succ (Lean.Level.zero)])
                         (Lean.Expr.lam
                           (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 3517932640) "_hygCtx") 6) "Front") "Lcnf") "Instance9") 3517932640) "_hygCtx") "_hyg") 18)
                           (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                           (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                           (Lean.BinderInfo.default)))
                       (Lean.Expr.bvar 0))
                     (Lean.Expr.lam
                       `_
                       (Lean.Expr.const `Unit [])
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.const `Front.Lcnf.Ex9.DP.mk [])
                           (Lean.Expr.const `Front.Lcnf.Ex9.DL.nil []))
                         (Lean.Expr.const `Front.Lcnf.Ex9.DL.nil []))
                       (Lean.BinderInfo.default)))
                   (Lean.Expr.lam
                     `x
                     (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                     (Lean.Expr.lam
                       `xs
                       (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.const `Front.Lcnf.Ex9.partitionAux [])
                             (Lean.Expr.app
                               (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.ltb []) (Lean.Expr.bvar 1))
                               (Lean.Expr.bvar 3)))
                           (Lean.Expr.bvar 1))
                         (Lean.Expr.app
                           (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.partition._unsafe_rec []) (Lean.Expr.bvar 3))
                           (Lean.Expr.bvar 0)))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default)))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.opaque,
    safety := Lean.DefinitionSafety.partial,
    all := [`Front.Lcnf.Ex9.partition._unsafe_rec] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.reverseAux,
                       levelParams := [],
                       type := Lean.Expr.forallE
                                 (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") "_hyg") 7)
               (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") "_hyg") 8)
                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.const `Front.Lcnf.Ex9.DL.brecOn [Lean.Level.succ (Lean.Level.zero)])
                         (Lean.Expr.lam
                           (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") "_hyg") 7)
                           (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                           (Lean.Expr.forallE
                             (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") "_hyg") 8)
                             (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                             (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default)))
                       (Lean.Expr.bvar 1))
                     (Lean.Expr.const `Front.Lcnf.Ex9.reverseAux._f []))
                   (Lean.Expr.bvar 0))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.regular 1,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex9.reverseAux] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.reverseAux.match_1,
                       levelParams := [`u_1],
                       type := Lean.Expr.forallE
                                 `motive
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") 7) "Front") "Lcnf") "Instance9") 1090560813) "_hygCtx") "_hyg") 27)
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.Expr.forallE
                                     (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") 8) "Front") "Lcnf") "Instance9") 1090560813) "_hygCtx") "_hyg") 30)
                                     (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                     (Lean.Expr.sort (Lean.Level.param `u_1))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default))
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") 7) "Front") "Lcnf") "Instance9") 1090560813) "_hygCtx") "_hyg") 27)
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.Expr.forallE
                                     (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") 8) "Front") "Lcnf") "Instance9") 1090560813) "_hygCtx") "_hyg") 30)
                                     (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                     (Lean.Expr.forallE
                                       `h_1
                                       (Lean.Expr.forallE
                                         `r
                                         (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                         (Lean.Expr.app
                                           (Lean.Expr.app
                                             (Lean.Expr.bvar 3)
                                             (Lean.Expr.const `Front.Lcnf.Ex9.DL.nil []))
                                           (Lean.Expr.bvar 0))
                                         (Lean.BinderInfo.default))
                                       (Lean.Expr.forallE
                                         `h_2
                                         (Lean.Expr.forallE
                                           `x
                                           (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                                           (Lean.Expr.forallE
                                             `l
                                             (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                             (Lean.Expr.forallE
                                               `r
                                               (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                               (Lean.Expr.app
                                                 (Lean.Expr.app
                                                   (Lean.Expr.bvar 6)
                                                   (Lean.Expr.app
                                                     (Lean.Expr.app
                                                       (Lean.Expr.const `Front.Lcnf.Ex9.DL.cons [])
                                                       (Lean.Expr.bvar 2))
                                                     (Lean.Expr.bvar 1)))
                                                 (Lean.Expr.bvar 0))
                                               (Lean.BinderInfo.default))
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
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") 7) "Front") "Lcnf") "Instance9") 1090560813) "_hygCtx") "_hyg") 27)
                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                 (Lean.Expr.forallE
                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") 8) "Front") "Lcnf") "Instance9") 1090560813) "_hygCtx") "_hyg") 30)
                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                   (Lean.Expr.sort (Lean.Level.param `u_1))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.default))
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") 7) "Front") "Lcnf") "Instance9") 1090560813) "_hygCtx") "_hyg") 27)
                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                 (Lean.Expr.lam
                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") 8) "Front") "Lcnf") "Instance9") 1090560813) "_hygCtx") "_hyg") 30)
                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                   (Lean.Expr.lam
                     `h_1
                     (Lean.Expr.forallE
                       `r
                       (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                       (Lean.Expr.app
                         (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.const `Front.Lcnf.Ex9.DL.nil []))
                         (Lean.Expr.bvar 0))
                       (Lean.BinderInfo.default))
                     (Lean.Expr.lam
                       `h_2
                       (Lean.Expr.forallE
                         `x
                         (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                         (Lean.Expr.forallE
                           `l
                           (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                           (Lean.Expr.forallE
                             `r
                             (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                             (Lean.Expr.app
                               (Lean.Expr.app
                                 (Lean.Expr.bvar 6)
                                 (Lean.Expr.app
                                   (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.DL.cons []) (Lean.Expr.bvar 2))
                                   (Lean.Expr.bvar 1)))
                               (Lean.Expr.bvar 0))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default))
                         (Lean.BinderInfo.default))
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.app
                               (Lean.Expr.const `Front.Lcnf.Ex9.DL.casesOn [Lean.Level.param `u_1])
                               (Lean.Expr.lam
                                 `x
                                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                 (Lean.Expr.app
                                   (Lean.Expr.app (Lean.Expr.bvar 5) (Lean.Expr.bvar 0))
                                   (Lean.Expr.bvar 3))
                                 (Lean.BinderInfo.default)))
                             (Lean.Expr.bvar 3))
                           (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.bvar 2)))
                         (Lean.Expr.lam
                           (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `h.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") "_hyg") 55)
                           (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                           (Lean.Expr.lam
                             (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `t.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") "_hyg") 56)
                             (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                             (Lean.Expr.app
                               (Lean.Expr.app (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.bvar 1)) (Lean.Expr.bvar 0))
                               (Lean.Expr.bvar 4))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default)))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.abbrev,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex9.reverseAux.match_1] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.reverseAux._unsafe_rec,
                       levelParams := [],
                       type := Lean.Expr.forallE
                                 (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") "_hyg") 7)
               (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") "_hyg") 8)
                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.const `Front.Lcnf.Ex9.reverseAux.match_1 [Lean.Level.succ (Lean.Level.zero)])
                           (Lean.Expr.lam
                             (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") 7) "Front") "Lcnf") "Instance9") 1090560813) "_hygCtx") "_hyg") 27)
                             (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                             (Lean.Expr.lam
                               (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 1090560813) "_hygCtx") 8) "Front") "Lcnf") "Instance9") 1090560813) "_hygCtx") "_hyg") 30)
                               (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                               (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default)))
                         (Lean.Expr.bvar 1))
                       (Lean.Expr.bvar 0))
                     (Lean.Expr.lam
                       `r
                       (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                       (Lean.Expr.bvar 0)
                       (Lean.BinderInfo.default)))
                   (Lean.Expr.lam
                     `x
                     (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                     (Lean.Expr.lam
                       `l
                       (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                       (Lean.Expr.lam
                         `r
                         (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.const `Front.Lcnf.Ex9.reverseAux._unsafe_rec [])
                             (Lean.Expr.bvar 1))
                           (Lean.Expr.app
                             (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.DL.cons []) (Lean.Expr.bvar 2))
                             (Lean.Expr.bvar 0)))
                         (Lean.BinderInfo.default))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default)))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.opaque,
    safety := Lean.DefinitionSafety.partial,
    all := [`Front.Lcnf.Ex9.reverseAux._unsafe_rec] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.reverse,
                       levelParams := [],
                       type := Lean.Expr.forallE
                                 `l
                                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               `l
               (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
               (Lean.Expr.app
                 (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.reverseAux []) (Lean.Expr.bvar 0))
                 (Lean.Expr.const `Front.Lcnf.Ex9.DL.nil []))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.regular 2,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex9.reverse] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.appendTR,
                       levelParams := [],
                       type := Lean.Expr.forallE
                                 `l1
                                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                 (Lean.Expr.forallE
                                   `l2
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               `l1
               (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
               (Lean.Expr.lam
                 `l2
                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.const `Front.Lcnf.Ex9.reverseAux [])
                     (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.reverse []) (Lean.Expr.bvar 1)))
                   (Lean.Expr.bvar 0))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.regular 3,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex9.appendTR] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.quicksortFuel,
                       levelParams := [],
                       type := Lean.Expr.forallE
                                 (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                 (Lean.Expr.const `Nat [])
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") "_hyg") 7)
               (Lean.Expr.const `Nat [])
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") "_hyg") 8)
                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.const `Nat.brecOn [Lean.Level.succ (Lean.Level.zero)])
                         (Lean.Expr.lam
                           (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") "_hyg") 7)
                           (Lean.Expr.const `Nat [])
                           (Lean.Expr.forallE
                             (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") "_hyg") 8)
                             (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                             (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default)))
                       (Lean.Expr.bvar 1))
                     (Lean.Expr.const `Front.Lcnf.Ex9.quicksortFuel._f []))
                   (Lean.Expr.bvar 0))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.regular 4,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex9.quicksortFuel] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.quicksortFuel.match_1,
                       levelParams := [`u_1],
                       type := Lean.Expr.forallE
                                 `motive
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") 7) "Front") "Lcnf") "Instance9") 4146721303) "_hygCtx") "_hyg") 27)
                                   (Lean.Expr.const `Nat [])
                                   (Lean.Expr.forallE
                                     (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") 8) "Front") "Lcnf") "Instance9") 4146721303) "_hygCtx") "_hyg") 30)
                                     (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                     (Lean.Expr.sort (Lean.Level.param `u_1))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default))
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") 7) "Front") "Lcnf") "Instance9") 4146721303) "_hygCtx") "_hyg") 27)
                                   (Lean.Expr.const `Nat [])
                                   (Lean.Expr.forallE
                                     (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") 8) "Front") "Lcnf") "Instance9") 4146721303) "_hygCtx") "_hyg") 30)
                                     (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                     (Lean.Expr.forallE
                                       `h_1
                                       (Lean.Expr.forallE
                                         `l
                                         (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                         (Lean.Expr.app
                                           (Lean.Expr.app
                                             (Lean.Expr.bvar 3)
                                             (Lean.Expr.app
                                               (Lean.Expr.app
                                                 (Lean.Expr.app
                                                   (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero])
                                                   (Lean.Expr.const `Nat []))
                                                 (Lean.Expr.lit (Lean.Literal.natVal 0)))
                                               (Lean.Expr.app
                                                 (Lean.Expr.const `instOfNatNat [])
                                                 (Lean.Expr.lit (Lean.Literal.natVal 0)))))
                                           (Lean.Expr.bvar 0))
                                         (Lean.BinderInfo.default))
                                       (Lean.Expr.forallE
                                         `h_2
                                         (Lean.Expr.forallE
                                           `f
                                           (Lean.Expr.const `Nat [])
                                           (Lean.Expr.forallE
                                             `l
                                             (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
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
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") 7) "Front") "Lcnf") "Instance9") 4146721303) "_hygCtx") "_hyg") 27)
                 (Lean.Expr.const `Nat [])
                 (Lean.Expr.forallE
                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") 8) "Front") "Lcnf") "Instance9") 4146721303) "_hygCtx") "_hyg") 30)
                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                   (Lean.Expr.sort (Lean.Level.param `u_1))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.default))
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") 7) "Front") "Lcnf") "Instance9") 4146721303) "_hygCtx") "_hyg") 27)
                 (Lean.Expr.const `Nat [])
                 (Lean.Expr.lam
                   (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") 8) "Front") "Lcnf") "Instance9") 4146721303) "_hygCtx") "_hyg") 30)
                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                   (Lean.Expr.lam
                     `h_1
                     (Lean.Expr.forallE
                       `l
                       (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.bvar 3)
                           (Lean.Expr.app
                             (Lean.Expr.app
                               (Lean.Expr.app
                                 (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero])
                                 (Lean.Expr.const `Nat []))
                               (Lean.Expr.lit (Lean.Literal.natVal 0)))
                             (Lean.Expr.app
                               (Lean.Expr.const `instOfNatNat [])
                               (Lean.Expr.lit (Lean.Literal.natVal 0)))))
                         (Lean.Expr.bvar 0))
                       (Lean.BinderInfo.default))
                     (Lean.Expr.lam
                       `h_2
                       (Lean.Expr.forallE
                         `f
                         (Lean.Expr.const `Nat [])
                         (Lean.Expr.forallE
                           `l
                           (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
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
                           (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `n.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") "_hyg") 98)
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
    all := [`Front.Lcnf.Ex9.quicksortFuel.match_1] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.quicksortFuel._unsafe_rec,
                       levelParams := [],
                       type := Lean.Expr.forallE
                                 (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                 (Lean.Expr.const `Nat [])
                                 (Lean.Expr.forallE
                                   (Lean.Name.mkNum `a.«_@»._internal._hyg 0)
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default) },
    value := Lean.Expr.lam
               (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") "_hyg") 7)
               (Lean.Expr.const `Nat [])
               (Lean.Expr.lam
                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") "_hyg") 8)
                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                 (Lean.Expr.app
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.const `Front.Lcnf.Ex9.quicksortFuel.match_1 [Lean.Level.succ (Lean.Level.zero)])
                           (Lean.Expr.lam
                             (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") 7) "Front") "Lcnf") "Instance9") 4146721303) "_hygCtx") "_hyg") 27)
                             (Lean.Expr.const `Nat [])
                             (Lean.Expr.lam
                               (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") 8) "Front") "Lcnf") "Instance9") 4146721303) "_hygCtx") "_hyg") 30)
                               (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                               (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default)))
                         (Lean.Expr.bvar 1))
                       (Lean.Expr.bvar 0))
                     (Lean.Expr.lam
                       `l
                       (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                       (Lean.Expr.bvar 0)
                       (Lean.BinderInfo.default)))
                   (Lean.Expr.lam
                     `f
                     (Lean.Expr.const `Nat [])
                     (Lean.Expr.lam
                       `l
                       (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.app
                               (Lean.Expr.const `Front.Lcnf.Ex9.DL.casesOn [Lean.Level.succ (Lean.Level.zero)])
                               (Lean.Expr.lam
                                 (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") "_hyg") 52)
                                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                 (Lean.BinderInfo.default)))
                             (Lean.Expr.bvar 0))
                           (Lean.Expr.const `Front.Lcnf.Ex9.DL.nil []))
                         (Lean.Expr.lam
                           `pivot
                           (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                           (Lean.Expr.lam
                             `rest
                             (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                             (Lean.Expr.app
                               (Lean.Expr.app
                                 (Lean.Expr.app
                                   (Lean.Expr.app
                                     (Lean.Expr.const `Front.Lcnf.Ex9.DP.casesOn [Lean.Level.succ (Lean.Level.zero)])
                                     (Lean.Expr.lam
                                       (Lean.Name.mkNum (Lean.Name.mkStr (Lean.Name.mkStr (Lean.Name.mkNum `x.«_@».Front.Lcnf.Instance9 4146721303) "_hygCtx") "_hyg") 64)
                                       (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                                       (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                       (Lean.BinderInfo.default)))
                                   (Lean.Expr.app
                                     (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.partition []) (Lean.Expr.bvar 1))
                                     (Lean.Expr.bvar 0)))
                                 (Lean.Expr.lam
                                   `lo
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.Expr.lam
                                     `hi
                                     (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                     (Lean.Expr.app
                                       (Lean.Expr.app
                                         (Lean.Expr.const `Front.Lcnf.Ex9.appendTR [])
                                         (Lean.Expr.app
                                           (Lean.Expr.app
                                             (Lean.Expr.const `Front.Lcnf.Ex9.quicksortFuel._unsafe_rec [])
                                             (Lean.Expr.bvar 5))
                                           (Lean.Expr.bvar 1)))
                                       (Lean.Expr.app
                                         (Lean.Expr.app
                                           (Lean.Expr.const `Front.Lcnf.Ex9.appendTR [])
                                           (Lean.Expr.app
                                             (Lean.Expr.app
                                               (Lean.Expr.const `Front.Lcnf.Ex9.DL.cons [])
                                               (Lean.Expr.bvar 3))
                                             (Lean.Expr.const `Front.Lcnf.Ex9.DL.nil [])))
                                         (Lean.Expr.app
                                           (Lean.Expr.app
                                             (Lean.Expr.const `Front.Lcnf.Ex9.quicksortFuel._unsafe_rec [])
                                             (Lean.Expr.bvar 5))
                                           (Lean.Expr.bvar 0))))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default)))
                               (Lean.Expr.const `Front.Lcnf.Ex9.DL.nil []))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default)))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default)))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.default),
    hints := Lean.ReducibilityHints.opaque,
    safety := Lean.DefinitionSafety.partial,
    all := [`Front.Lcnf.Ex9.quicksortFuel._unsafe_rec] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.qsEx, levelParams := [], type := Lean.Expr.const `Front.Lcnf.Ex9.DL [] },
    value := Lean.Expr.app
               (Lean.Expr.app
                 (Lean.Expr.const `Front.Lcnf.Ex9.quicksortFuel [])
                 (Lean.Expr.lit (Lean.Literal.natVal 4)))
               (Lean.Expr.app
                 (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.DL.cons []) (Lean.Expr.const `Front.Lcnf.Ex9.D.c []))
                 (Lean.Expr.app
                   (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.DL.cons []) (Lean.Expr.const `Front.Lcnf.Ex9.D.a []))
                   (Lean.Expr.app
                     (Lean.Expr.app
                       (Lean.Expr.const `Front.Lcnf.Ex9.DL.cons [])
                       (Lean.Expr.const `Front.Lcnf.Ex9.D.b []))
                     (Lean.Expr.const `Front.Lcnf.Ex9.DL.nil [])))),
    hints := Lean.ReducibilityHints.regular 5,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex9.qsEx] },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.D.casesOn,
                       levelParams := [`u],
                       type := Lean.Expr.forallE
                                 `motive
                                 (Lean.Expr.forallE
                                   `t
                                   (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                                   (Lean.Expr.sort (Lean.Level.param `u))
                                   (Lean.BinderInfo.default))
                                 (Lean.Expr.forallE
                                   `t
                                   (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                                   (Lean.Expr.forallE
                                     `a
                                     (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Front.Lcnf.Ex9.D.a []))
                                     (Lean.Expr.forallE
                                       `b
                                       (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Front.Lcnf.Ex9.D.b []))
                                       (Lean.Expr.forallE
                                         `c
                                         (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.const `Front.Lcnf.Ex9.D.c []))
                                         (Lean.Expr.app (Lean.Expr.bvar 4) (Lean.Expr.bvar 3))
                                         (Lean.BinderInfo.default))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.implicit) },
    value := Lean.Expr.lam
               `motive
               (Lean.Expr.forallE
                 `t
                 (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                 (Lean.Expr.sort (Lean.Level.param `u))
                 (Lean.BinderInfo.default))
               (Lean.Expr.lam
                 `t
                 (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                 (Lean.Expr.lam
                   `a
                   (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Front.Lcnf.Ex9.D.a []))
                   (Lean.Expr.lam
                     `b
                     (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Front.Lcnf.Ex9.D.b []))
                     (Lean.Expr.lam
                       `c
                       (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.const `Front.Lcnf.Ex9.D.c []))
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.app
                               (Lean.Expr.app
                                 (Lean.Expr.const `Front.Lcnf.Ex9.D.rec [Lean.Level.param `u])
                                 (Lean.Expr.bvar 4))
                               (Lean.Expr.bvar 2))
                             (Lean.Expr.bvar 1))
                           (Lean.Expr.bvar 0))
                         (Lean.Expr.bvar 3))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.implicit),
    hints := Lean.ReducibilityHints.abbrev,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex9.D.casesOn] },
  Lean.ConstantInfo.recInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.D.rec,
                       levelParams := [`u],
                       type := Lean.Expr.forallE
                                 `motive
                                 (Lean.Expr.forallE
                                   `t
                                   (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                                   (Lean.Expr.sort (Lean.Level.param `u))
                                   (Lean.BinderInfo.default))
                                 (Lean.Expr.forallE
                                   `a
                                   (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Front.Lcnf.Ex9.D.a []))
                                   (Lean.Expr.forallE
                                     `b
                                     (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Front.Lcnf.Ex9.D.b []))
                                     (Lean.Expr.forallE
                                       `c
                                       (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Front.Lcnf.Ex9.D.c []))
                                       (Lean.Expr.forallE
                                         `t
                                         (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                                         (Lean.Expr.app (Lean.Expr.bvar 4) (Lean.Expr.bvar 0))
                                         (Lean.BinderInfo.default))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.implicit) },
    all := [`Front.Lcnf.Ex9.D],
    numParams := 0,
    numIndices := 0,
    numMotives := 1,
    numMinors := 3,
    rules := [{ ctor := `Front.Lcnf.Ex9.D.a,
                nfields := 0,
                rhs := Lean.Expr.lam
                         `motive
                         (Lean.Expr.forallE
                           `t
                           (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                           (Lean.Expr.sort (Lean.Level.param `u))
                           (Lean.BinderInfo.default))
                         (Lean.Expr.lam
                           `a
                           (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Front.Lcnf.Ex9.D.a []))
                           (Lean.Expr.lam
                             `b
                             (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Front.Lcnf.Ex9.D.b []))
                             (Lean.Expr.lam
                               `c
                               (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Front.Lcnf.Ex9.D.c []))
                               (Lean.Expr.bvar 2)
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default))
                         (Lean.BinderInfo.default) },
              { ctor := `Front.Lcnf.Ex9.D.b,
                nfields := 0,
                rhs := Lean.Expr.lam
                         `motive
                         (Lean.Expr.forallE
                           `t
                           (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                           (Lean.Expr.sort (Lean.Level.param `u))
                           (Lean.BinderInfo.default))
                         (Lean.Expr.lam
                           `a
                           (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Front.Lcnf.Ex9.D.a []))
                           (Lean.Expr.lam
                             `b
                             (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Front.Lcnf.Ex9.D.b []))
                             (Lean.Expr.lam
                               `c
                               (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Front.Lcnf.Ex9.D.c []))
                               (Lean.Expr.bvar 1)
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default))
                         (Lean.BinderInfo.default) },
              { ctor := `Front.Lcnf.Ex9.D.c,
                nfields := 0,
                rhs := Lean.Expr.lam
                         `motive
                         (Lean.Expr.forallE
                           `t
                           (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                           (Lean.Expr.sort (Lean.Level.param `u))
                           (Lean.BinderInfo.default))
                         (Lean.Expr.lam
                           `a
                           (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Front.Lcnf.Ex9.D.a []))
                           (Lean.Expr.lam
                             `b
                             (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Front.Lcnf.Ex9.D.b []))
                             (Lean.Expr.lam
                               `c
                               (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Front.Lcnf.Ex9.D.c []))
                               (Lean.Expr.bvar 0)
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default))
                         (Lean.BinderInfo.default) }],
    k := false,
    isUnsafe := false },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.DL.casesOn,
                       levelParams := [`u],
                       type := Lean.Expr.forallE
                                 `motive
                                 (Lean.Expr.forallE
                                   `t
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.Expr.sort (Lean.Level.param `u))
                                   (Lean.BinderInfo.default))
                                 (Lean.Expr.forallE
                                   `t
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.Expr.forallE
                                     `nil
                                     (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Front.Lcnf.Ex9.DL.nil []))
                                     (Lean.Expr.forallE
                                       `cons
                                       (Lean.Expr.forallE
                                         `h
                                         (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                                         (Lean.Expr.forallE
                                           `t
                                           (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                           (Lean.Expr.app
                                             (Lean.Expr.bvar 4)
                                             (Lean.Expr.app
                                               (Lean.Expr.app
                                                 (Lean.Expr.const `Front.Lcnf.Ex9.DL.cons [])
                                                 (Lean.Expr.bvar 1))
                                               (Lean.Expr.bvar 0)))
                                           (Lean.BinderInfo.default))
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
                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                 (Lean.Expr.sort (Lean.Level.param `u))
                 (Lean.BinderInfo.default))
               (Lean.Expr.lam
                 `t
                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                 (Lean.Expr.lam
                   `nil
                   (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Front.Lcnf.Ex9.DL.nil []))
                   (Lean.Expr.lam
                     `cons
                     (Lean.Expr.forallE
                       `h
                       (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                       (Lean.Expr.forallE
                         `t
                         (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                         (Lean.Expr.app
                           (Lean.Expr.bvar 4)
                           (Lean.Expr.app
                             (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.DL.cons []) (Lean.Expr.bvar 1))
                             (Lean.Expr.bvar 0)))
                         (Lean.BinderInfo.default))
                       (Lean.BinderInfo.default))
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.const `Front.Lcnf.Ex9.DL.rec [Lean.Level.param `u])
                             (Lean.Expr.bvar 3))
                           (Lean.Expr.bvar 1))
                         (Lean.Expr.lam
                           `h
                           (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                           (Lean.Expr.lam
                             `t
                             (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                             (Lean.Expr.lam
                               `t_ih
                               (Lean.Expr.app (Lean.Expr.bvar 5) (Lean.Expr.bvar 0))
                               (Lean.Expr.app (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 2)) (Lean.Expr.bvar 1))
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default)))
                       (Lean.Expr.bvar 2))
                     (Lean.BinderInfo.default))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.implicit),
    hints := Lean.ReducibilityHints.abbrev,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex9.DL.casesOn] },
  Lean.ConstantInfo.recInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.DL.rec,
                       levelParams := [`u],
                       type := Lean.Expr.forallE
                                 `motive
                                 (Lean.Expr.forallE
                                   `t
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                   (Lean.Expr.sort (Lean.Level.param `u))
                                   (Lean.BinderInfo.default))
                                 (Lean.Expr.forallE
                                   `nil
                                   (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Front.Lcnf.Ex9.DL.nil []))
                                   (Lean.Expr.forallE
                                     `cons
                                     (Lean.Expr.forallE
                                       `h
                                       (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                                       (Lean.Expr.forallE
                                         `t
                                         (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                         (Lean.Expr.forallE
                                           `t_ih
                                           (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0))
                                           (Lean.Expr.app
                                             (Lean.Expr.bvar 4)
                                             (Lean.Expr.app
                                               (Lean.Expr.app
                                                 (Lean.Expr.const `Front.Lcnf.Ex9.DL.cons [])
                                                 (Lean.Expr.bvar 2))
                                               (Lean.Expr.bvar 1)))
                                           (Lean.BinderInfo.default))
                                         (Lean.BinderInfo.default))
                                       (Lean.BinderInfo.default))
                                     (Lean.Expr.forallE
                                       `t
                                       (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                       (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.implicit) },
    all := [`Front.Lcnf.Ex9.DL],
    numParams := 0,
    numIndices := 0,
    numMotives := 1,
    numMinors := 2,
    rules := [{ ctor := `Front.Lcnf.Ex9.DL.nil,
                nfields := 0,
                rhs := Lean.Expr.lam
                         `motive
                         (Lean.Expr.forallE
                           `t
                           (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                           (Lean.Expr.sort (Lean.Level.param `u))
                           (Lean.BinderInfo.default))
                         (Lean.Expr.lam
                           `nil
                           (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Front.Lcnf.Ex9.DL.nil []))
                           (Lean.Expr.lam
                             `cons
                             (Lean.Expr.forallE
                               `h
                               (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                               (Lean.Expr.forallE
                                 `t
                                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                 (Lean.Expr.forallE
                                   `t_ih
                                   (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0))
                                   (Lean.Expr.app
                                     (Lean.Expr.bvar 4)
                                     (Lean.Expr.app
                                       (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.DL.cons []) (Lean.Expr.bvar 2))
                                       (Lean.Expr.bvar 1)))
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default))
                               (Lean.BinderInfo.default))
                             (Lean.Expr.bvar 1)
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default))
                         (Lean.BinderInfo.default) },
              { ctor := `Front.Lcnf.Ex9.DL.cons,
                nfields := 2,
                rhs := Lean.Expr.lam
                         `motive
                         (Lean.Expr.forallE
                           `t
                           (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                           (Lean.Expr.sort (Lean.Level.param `u))
                           (Lean.BinderInfo.default))
                         (Lean.Expr.lam
                           `nil
                           (Lean.Expr.app (Lean.Expr.bvar 0) (Lean.Expr.const `Front.Lcnf.Ex9.DL.nil []))
                           (Lean.Expr.lam
                             `cons
                             (Lean.Expr.forallE
                               `h
                               (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                               (Lean.Expr.forallE
                                 `t
                                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                 (Lean.Expr.forallE
                                   `t_ih
                                   (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0))
                                   (Lean.Expr.app
                                     (Lean.Expr.bvar 4)
                                     (Lean.Expr.app
                                       (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.DL.cons []) (Lean.Expr.bvar 2))
                                       (Lean.Expr.bvar 1)))
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.default))
                               (Lean.BinderInfo.default))
                             (Lean.Expr.lam
                               `h
                               (Lean.Expr.const `Front.Lcnf.Ex9.D [])
                               (Lean.Expr.lam
                                 `t
                                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                 (Lean.Expr.app
                                   (Lean.Expr.app
                                     (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.bvar 1))
                                     (Lean.Expr.bvar 0))
                                   (Lean.Expr.app
                                     (Lean.Expr.app
                                       (Lean.Expr.app
                                         (Lean.Expr.app
                                           (Lean.Expr.const `Front.Lcnf.Ex9.DL.rec [Lean.Level.param `u])
                                           (Lean.Expr.bvar 4))
                                         (Lean.Expr.bvar 3))
                                       (Lean.Expr.bvar 2))
                                     (Lean.Expr.bvar 0)))
                                 (Lean.BinderInfo.default))
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default))
                         (Lean.BinderInfo.default) }],
    k := false,
    isUnsafe := false },
  Lean.ConstantInfo.defnInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.DP.casesOn,
                       levelParams := [`u],
                       type := Lean.Expr.forallE
                                 `motive
                                 (Lean.Expr.forallE
                                   `t
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                                   (Lean.Expr.sort (Lean.Level.param `u))
                                   (Lean.BinderInfo.default))
                                 (Lean.Expr.forallE
                                   `t
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                                   (Lean.Expr.forallE
                                     `mk
                                     (Lean.Expr.forallE
                                       `lo
                                       (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                       (Lean.Expr.forallE
                                         `hi
                                         (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                         (Lean.Expr.app
                                           (Lean.Expr.bvar 3)
                                           (Lean.Expr.app
                                             (Lean.Expr.app
                                               (Lean.Expr.const `Front.Lcnf.Ex9.DP.mk [])
                                               (Lean.Expr.bvar 1))
                                             (Lean.Expr.bvar 0)))
                                         (Lean.BinderInfo.default))
                                       (Lean.BinderInfo.default))
                                     (Lean.Expr.forallE
                                       `none
                                       (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Front.Lcnf.Ex9.DP.none []))
                                       (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 2))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.implicit) },
    value := Lean.Expr.lam
               `motive
               (Lean.Expr.forallE
                 `t
                 (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                 (Lean.Expr.sort (Lean.Level.param `u))
                 (Lean.BinderInfo.default))
               (Lean.Expr.lam
                 `t
                 (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                 (Lean.Expr.lam
                   `mk
                   (Lean.Expr.forallE
                     `lo
                     (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                     (Lean.Expr.forallE
                       `hi
                       (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                       (Lean.Expr.app
                         (Lean.Expr.bvar 3)
                         (Lean.Expr.app
                           (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.DP.mk []) (Lean.Expr.bvar 1))
                           (Lean.Expr.bvar 0)))
                       (Lean.BinderInfo.default))
                     (Lean.BinderInfo.default))
                   (Lean.Expr.lam
                     `none
                     (Lean.Expr.app (Lean.Expr.bvar 2) (Lean.Expr.const `Front.Lcnf.Ex9.DP.none []))
                     (Lean.Expr.app
                       (Lean.Expr.app
                         (Lean.Expr.app
                           (Lean.Expr.app
                             (Lean.Expr.const `Front.Lcnf.Ex9.DP.rec [Lean.Level.param `u])
                             (Lean.Expr.bvar 3))
                           (Lean.Expr.lam
                             `lo
                             (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                             (Lean.Expr.lam
                               `hi
                               (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                               (Lean.Expr.app (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 1)) (Lean.Expr.bvar 0))
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default)))
                         (Lean.Expr.bvar 0))
                       (Lean.Expr.bvar 2))
                     (Lean.BinderInfo.default))
                   (Lean.BinderInfo.default))
                 (Lean.BinderInfo.default))
               (Lean.BinderInfo.implicit),
    hints := Lean.ReducibilityHints.abbrev,
    safety := Lean.DefinitionSafety.safe,
    all := [`Front.Lcnf.Ex9.DP.casesOn] },
  Lean.ConstantInfo.recInfo
  { toConstantVal := { name := `Front.Lcnf.Ex9.DP.rec,
                       levelParams := [`u],
                       type := Lean.Expr.forallE
                                 `motive
                                 (Lean.Expr.forallE
                                   `t
                                   (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                                   (Lean.Expr.sort (Lean.Level.param `u))
                                   (Lean.BinderInfo.default))
                                 (Lean.Expr.forallE
                                   `mk
                                   (Lean.Expr.forallE
                                     `lo
                                     (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                     (Lean.Expr.forallE
                                       `hi
                                       (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                       (Lean.Expr.app
                                         (Lean.Expr.bvar 2)
                                         (Lean.Expr.app
                                           (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.DP.mk []) (Lean.Expr.bvar 1))
                                           (Lean.Expr.bvar 0)))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.Expr.forallE
                                     `none
                                     (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Front.Lcnf.Ex9.DP.none []))
                                     (Lean.Expr.forallE
                                       `t
                                       (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                                       (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 0))
                                       (Lean.BinderInfo.default))
                                     (Lean.BinderInfo.default))
                                   (Lean.BinderInfo.default))
                                 (Lean.BinderInfo.implicit) },
    all := [`Front.Lcnf.Ex9.DP],
    numParams := 0,
    numIndices := 0,
    numMotives := 1,
    numMinors := 2,
    rules := [{ ctor := `Front.Lcnf.Ex9.DP.mk,
                nfields := 2,
                rhs := Lean.Expr.lam
                         `motive
                         (Lean.Expr.forallE
                           `t
                           (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                           (Lean.Expr.sort (Lean.Level.param `u))
                           (Lean.BinderInfo.default))
                         (Lean.Expr.lam
                           `mk
                           (Lean.Expr.forallE
                             `lo
                             (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                             (Lean.Expr.forallE
                               `hi
                               (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                               (Lean.Expr.app
                                 (Lean.Expr.bvar 2)
                                 (Lean.Expr.app
                                   (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.DP.mk []) (Lean.Expr.bvar 1))
                                   (Lean.Expr.bvar 0)))
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default))
                           (Lean.Expr.lam
                             `none
                             (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Front.Lcnf.Ex9.DP.none []))
                             (Lean.Expr.lam
                               `lo
                               (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                               (Lean.Expr.lam
                                 `hi
                                 (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                                 (Lean.Expr.app
                                   (Lean.Expr.app (Lean.Expr.bvar 3) (Lean.Expr.bvar 1))
                                   (Lean.Expr.bvar 0))
                                 (Lean.BinderInfo.default))
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default))
                           (Lean.BinderInfo.default))
                         (Lean.BinderInfo.default) },
              { ctor := `Front.Lcnf.Ex9.DP.none,
                nfields := 0,
                rhs := Lean.Expr.lam
                         `motive
                         (Lean.Expr.forallE
                           `t
                           (Lean.Expr.const `Front.Lcnf.Ex9.DP [])
                           (Lean.Expr.sort (Lean.Level.param `u))
                           (Lean.BinderInfo.default))
                         (Lean.Expr.lam
                           `mk
                           (Lean.Expr.forallE
                             `lo
                             (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                             (Lean.Expr.forallE
                               `hi
                               (Lean.Expr.const `Front.Lcnf.Ex9.DL [])
                               (Lean.Expr.app
                                 (Lean.Expr.bvar 2)
                                 (Lean.Expr.app
                                   (Lean.Expr.app (Lean.Expr.const `Front.Lcnf.Ex9.DP.mk []) (Lean.Expr.bvar 1))
                                   (Lean.Expr.bvar 0)))
                               (Lean.BinderInfo.default))
                             (Lean.BinderInfo.default))
                           (Lean.Expr.lam
                             `none
                             (Lean.Expr.app (Lean.Expr.bvar 1) (Lean.Expr.const `Front.Lcnf.Ex9.DP.none []))
                             (Lean.Expr.bvar 0)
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


noncomputable def decls9 : List ConstantInfo := qsEx.lcnf_decls ++ kdecls

/-- The compiled pre-definition of `f` (the value of `f._unsafe_rec`, `Erasure.preDef?`). -/
noncomputable def preOf (f : Name) : Expr :=
  match findDecl decls9 (f.str "_unsafe_rec") with
  | some (.defnInfo d) => renameUnsafeRec d.value
  | _ => default

noncomputable def preP : Expr := preOf `Front.Lcnf.Ex9.partition
noncomputable def preR : Expr := preOf `Front.Lcnf.Ex9.reverseAux
noncomputable def preQ : Expr := preOf `Front.Lcnf.Ex9.quicksortFuel

noncomputable def recPre9 (ci : ConstantInfo) : Option Expr :=
  if ci.name == `Front.Lcnf.Ex9.partition then some preP
  else if ci.name == `Front.Lcnf.Ex9.reverseAux then some preR
  else if ci.name == `Front.Lcnf.Ex9.quicksortFuel then some preQ else none

noncomputable def pc9 : PureCtx := { decls := decls9, view := viewOf decls9 qsEx.lcnf_externs }

noncomputable def σ9 : EvalEnv := ⟨decls9, fun _ => false, recPre9⟩

noncomputable def prog9 (C : Expr → Expr → Prop) : LcnfProg :=
  ⟨σ9, C, pc9, qsEx.lcnf_comps, `Front.Lcnf.Ex9.qsEx, 100⟩

theorem check0 : lcnfCheckD pc9 qsEx.lcnf_comps `Front.Lcnf.Ex9.qsEx 100 = true := by
  decide +kernel

theorem check9 (C : Expr → Expr → Prop) : lcnfCheck (prog9 C) = true := check0

/-! ### The kernel evaluation -/

/-- The sorted list `[a, b, c]`. -/
def vSorted : Expr :=
  mkAppN (.const `Front.Lcnf.Ex9.DL.cons []) #[.const `Front.Lcnf.Ex9.D.a [],
    mkAppN (.const `Front.Lcnf.Ex9.DL.cons []) #[.const `Front.Lcnf.Ex9.D.b [],
      mkAppN (.const `Front.Lcnf.Ex9.DL.cons []) #[.const `Front.Lcnf.Ex9.D.c [],
        .const `Front.Lcnf.Ex9.DL.nil []]]]

theorem evR9 : evalR σ9 400 (.const `Front.Lcnf.Ex9.qsEx []) = some vSorted := rfl

/-- **The kernel semantics evaluates `qsEx` to `[a, b, c]`.** -/
theorem ev9 : SrcEval σ9 Ex3.Ctriv (.const `Front.Lcnf.Ex9.qsEx []) vSorted :=
  evalR_sound σ9 _ (cRec_true σ9) 400 _ _ evR9

theorem fo9 : FirstOrderValue σ9 vSorted := EraseProof.Nest.foB_sound σ9 10 _ rfl

end Front.Lcnf.Ex9
