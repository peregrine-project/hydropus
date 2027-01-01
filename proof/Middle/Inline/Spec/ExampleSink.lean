import Middle.Inline.Spec.ExampleMoves

/-!
# A value is computed only on the paths that use it: tests on the real definitions

Each function `sel b x` is called as `sel (0 == n) 10`. For each: the number that the program returns before and after the pass (`same`), and where the
calls stand in the code (`shape`). Nothing imports this file.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Spec.ExampleSink

open LcnfProof.Impure
open Middle.M4 (progP)
open Middle.Inline.Hyd (Sink.sinkDs Sink.sink1 Sink.C)
open LcnfProof.PassB (mkDecl letV tobjTy mainName)
open Example (PB v cF addD isNum)
open ExampleMoves (jpV jmpV sucD mainD val pairI)

abbrev Cd' := Code .impure

/-- `case b | false => c | _ => d` -/
def ifV (x : Nat) (c d : Cd') : Cd' := .cases ⟨`Bool, tobjTy, v x, #[.ctorAlt cF c, .default d]⟩
def suc (x y : Nat) (k : Cd') : Cd' := letV (v x) (.fap `suc1 #[.fvar (v y)]) k
def ret (x : Nat) : Cd' := .return (v x)
def prog (b : Cd') (n : Nat) : Array (Decl .impure) := #[mainD n, mkDecl `sel ([v 0, v 1]) b, addD, sucD]

/-- The names of the called functions, in the order of the code, and the marks `case`, `|`, `jp`. -/
partial def shape : Cd' → List String
  | .let d k => (match d.value with
      | .fap f _ _ => [toString f]
      | .ctor .. => ["ctor"]
      | _ => []) ++ shape k
  | .jp d k => ["jp("] ++ shape d.value ++ [")"] ++ shape k
  | .cases cs => ["case"] ++ cs.alts.toList.flatMap fun a => "|" :: shape (Middle.Inline.Hyd.Opt.altCode a)
  | _ => []

def shapeOf (ds : Array (Decl .impure)) : List String := match ds[1]!.value with
  | .code b => shape b
  | _ => []
def sunk (b : Cd') : List String := shapeOf (Sink.sinkDs {} 8 (prog b 0))

/-- The two numbers before and after the pass, for both values of `b`. -/
def same (b : Cd') (t f : Nat) : Bool :=
  isNum t (val (prog b 0)) && isNum t (val (Sink.sinkDs {} 8 (prog b 0))) && isNum f (val (prog b 1)) && isNum f (val (Sink.sinkDs {} 8 (prog b 1)))

/-! ## The rule fires -/

/-- One branch uses the call. -/
def one : Cd' := suc 2 1 (ifV 0 (ret 1) (ret 2))
#guard same one 11 10
#guard sunk one == ["case", "|", "|", "suc1"]

/-- No path uses the call. -/
def none' : Cd' := suc 2 1 (ret 1)
#guard same none' 10 10
#guard sunk none' == []

/-- Two calls, where the second one reads the first: the second pass moves the first call. -/
def chain : Cd' := suc 2 1 (suc 3 2 (ifV 0 (ret 1) (ret 3)))
#guard same chain 12 10
-- a function of the set stays
#guard Sink.sinkDs (.ofList (List.cons `sel List.nil)) 8 (prog one 0) == prog one 0
#guard shapeOf (Sink.sink1 {} (prog chain 0)) == ["suc1", "case", "|", "|", "suc1"]
#guard sunk chain == ["case", "|", "|", "suc1", "suc1"]

/-- Two of three paths use the call: it is made twice in the code, and at most once on a path. -/
def two : Cd' := suc 2 1 (ifV 0 (ret 2) (ifV 0 (ret 1) (ret 2)))
#guard same two 11 11
#guard sunk two == ["case", "|", "suc1", "|", "case", "|", "|", "suc1"]

/-- Only the body of a join point uses the call, and one branch does not jump. -/
def join : Cd' := suc 2 1 (jpV 5 #[6] (letV (v 7) (.fap `Nat.add #[.fvar (v 2), .fvar (v 6)]) (ret 7)) (ifV 0 (ret 1) (jmpV 5 #[1])))
#guard same join 21 10
#guard sunk join == ["jp(", "suc1", "Nat.add", ")", "case", "|", "|"]

/-- An object that one branch uses. -/
def obj : Cd' := letV (v 2) (.ctor pairI #[.fvar (v 1), .fvar (v 1)]) (ifV 0 (ret 1) (letV (v 3) (.oproj 0 (v 2)) (ret 3)))
#guard same obj 10 10
#guard sunk obj == ["case", "|", "|", "ctor"]

/-! ## Nothing moves -/

/-- Every path uses the call. -/
def all : Cd' := suc 2 1 (ifV 0 (ret 2) (suc 3 2 (ret 3)))
#guard same all 12 11
#guard sunk all == shapeOf (prog all 0)

/-- The body of the join point and the code before a jump both use the call: a path could make it twice. -/
def both : Cd' := suc 2 1 (jpV 5 #[6] (letV (v 7) (.fap `Nat.add #[.fvar (v 2), .fvar (v 6)]) (ret 7))
  (ifV 0 (ret 1) (suc 8 2 (jmpV 5 #[8]))))
#guard same both 23 10
#guard sunk both == shapeOf (prog both 0)

/-! ## Memory: a call does not wait past code that can update its argument in place

These programs only run through the pass; their allocations are not counted here. -/

/-- A second function gets the same object, and one branch after it uses the first call. -/
def hold : Cd' := suc 2 1 (suc 3 1 (ifV 3 (ret 1) (ret 2)))
#guard same hold 11 11
#guard sunk hold == shapeOf (prog hold 0)
/-- The second call is not made before the branches either: both move. -/
def holdBoth : Cd' := suc 2 1 (suc 3 1 (ifV 0 (ret 3) (ret 2)))
#guard same holdBoth 11 11
#guard sunk holdBoth == ["case", "|", "suc1", "|", "suc1"]
/-- The same with a builtin, which reads numbers: the call moves. -/
def holdNum : Cd' := suc 2 1 (letV (v 3) (.fap `Nat.add #[.fvar (v 1), .fvar (v 1)]) (ifV 3 (ret 1) (ret 2)))
#guard same holdNum 11 11
#guard sunk holdNum == ["Nat.add", "case", "|", "|", "suc1"]
/-- The second function gets a part of the object. -/
def holdPart : Cd' := suc 2 1 (letV (v 4) (.oproj 0 (v 1)) (suc 3 4 (ifV 3 (ret 1) (ret 2))))
#guard sunk holdPart == shapeOf (prog holdPart 0)
/-- The second function gets another object: the call moves. -/
def holdOther : Cd' := suc 2 1 (suc 3 0 (ifV 3 (ret 1) (ret 2)))
#guard sunk holdOther == ["suc1", "case", "|", "|", "suc1"]
/-- The second function comes on a path that does not use the call: the call moves. -/
def holdFree : Cd' := suc 2 1 (ifV 0 (suc 3 1 (ret 3)) (ret 2))
#guard same holdFree 11 11
#guard sunk holdFree == ["case", "|", "suc1", "|", "suc1"]
/-- The object is taken apart, and a new object could have its memory. -/
def reuse : Cd' := suc 2 1 (.cases ⟨`P, tobjTy, v 1, #[.default (letV (v 3) (.ctor pairI #[.fvar (v 0), .fvar (v 0)]) (ifV 3 (ret 1) (ret 2)))]⟩)
#guard sunk reuse == shapeOf (prog reuse 0)

/-! ## Names that are bound twice:the pass stops at a binding that would capture -/

/-- The argument of the call is bound again before the use. -/
def shadowArg : Cd' := suc 2 1 (letV (v 1) (.lit (.nat 50)) (ifV 0 (ret 1) (ret 2)))
#guard same shadowArg 11 50
/-- The variable of the call is bound again. -/
def shadowVar : Cd' := suc 2 1 (letV (v 2) (.lit (.nat 50)) (ifV 0 (ret 1) (ret 2)))
#guard same shadowVar 50 10
/-- A parameter of the join point has the name of the argument. -/
def shadowJp : Cd' := suc 2 1 (letV (v 3) (.lit (.nat 50)) (jpV 5 #[1] (letV (v 7) (.fap `Nat.add #[.fvar (v 2), .fvar (v 1)]) (ret 7))
  (ifV 0 (ret 1) (jmpV 5 #[3]))))
#guard same shadowJp 61 10
/-- The call reads an older variable of its own name. -/
def self : Cd' := suc 2 1 (suc 2 2 (ifV 0 (ret 1) (ret 2)))
#guard same self 12 10

end Middle.Inline.Spec.ExampleSink
