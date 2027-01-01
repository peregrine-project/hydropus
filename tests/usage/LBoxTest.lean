import Hydropus.Correct
import Hydropus.Backend

/-!
# Tests of the way from λ□ files, on the definitions of the theorems

Run from `proof/Middle`: `lake env lean ../../tests/usage/LBoxTest.lean`. Small λ□ programs with each kind of result: that they compute a
number is proved with MetaRocq's evaluation (`LBoxEntry.LBComputes`), and the entry of the λpure program of `numLB` is run. The first program
meets every computed premise of `Hydropus.lbox_file_correct`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open LBoxEntry LcnfProof.Impure

namespace LBoxTest

def kn (s : String) : Kername := ⟨.MPfile (.cons "Datatypes" .nil), s⟩
def ind (s : String) (cs : List (String × Nat)) : Kername × GlobalDecl :=
  (kn s, .inductiveDecl { npars := 0, bodies := .cons { name := s, propositional := false, ctors := cs.map fun (c, n) => ⟨c, n⟩, projs := .nil } .nil })
def natI : InductiveId := ⟨kn "nat", 0⟩
def boolI : InductiveId := ⟨kn "bool", 0⟩
def O : LBTerm := .construct natI 0 .nil
def S (t : LBTerm) : LBTerm := .app (.construct natI 1 .nil) t

/-- The types of Rocq, and `main := t`. -/
def prog (t : LBTerm) : GlobalDeclarations × LBTerm :=
  (.cons (kn "main", .constantDecl ⟨some t⟩) (.cons (ind "nat" (.cons ("O", 0) (.cons ("S", 1) .nil)))
    (.cons (ind "bool" (.cons ("true", 0) (.cons ("false", 0) .nil))) .nil)), .const (kn "main"))

/-- The number that the entry of the λpure program returns; what else it returns, or the refusal. -/
def out (r : LRes) (p : GlobalDeclarations × LBTerm) : String :=
  match numLB 3 r p with
  | .error m => s!"refused: {m}"
  | .ok ds =>
    if !E2E.NatW.wcheck ds then "wcheck" else
    if !(({} : Middle.Inline.Hyd.Route).text ds).toBool then "no text" else
    match evalDecl (LcnfProof.PassB.N.progOfDecls ds) 100000 LcnfProof.PassB.mainName with
    | .ok (.num n) => toString n
    | .ok _ => "no number"
    | .stuck => "stuck"
    | .timeout => "timeout"

/-! ## A unary number -/

def two : GlobalDeclarations × LBTerm := prog (S (S O))

theorem two_computes : LBComputes two .unary 2 :=
  ⟨natI, by decide, .delta (decl := ⟨some (S (S O))⟩) rfl rfl
    (.construct (args := .nil) rfl rfl (.atom rfl) (by decide)
      (.construct (args := .nil) rfl rfl (.atom rfl) (by decide) (.atom rfl)))⟩

#guard out .unary two == "2"

/-! ## A Boolean, with `true` as the first or the second constructor -/

def yes : GlobalDeclarations × LBTerm := prog (.construct boolI 0 .nil)
def no : GlobalDeclarations × LBTerm := prog (.construct boolI 1 .nil)

theorem yes_computes : LBComputes yes .bool 1 :=
  ⟨boolI, true, true, by decide +kernel,.delta (decl := ⟨some (.construct boolI 0 .nil)⟩) rfl rfl (.atom rfl), rfl⟩
theorem no_computes : LBComputes no .bool 0 :=
  ⟨boolI, true, false, by decide +kernel,.delta (decl := ⟨some (.construct boolI 1 .nil)⟩) rfl rfl (.atom rfl), rfl⟩

#guard out .bool yes == "1"
#guard out .bool no == "0"

/-- The types of Lean: `false` is the first constructor. -/
def leanBool (c : Nat) : GlobalDeclarations × LBTerm :=
  (.cons (ind "Bool" (.cons ("false", 0) (.cons ("true", 0) .nil))) .nil, .construct ⟨kn "Bool", 0⟩ c .nil)
#guard out .bool (leanBool 0) == "0"
#guard out .bool (leanBool 1) == "1"

/-! ## A function, and a machine integer -/

/-- `fun n => S (S n)`. -/
def add2 : GlobalDeclarations × LBTerm := prog (.lambda (.named "n") (S (S (.bvar 0))))
#guard out (.apply 0) add2 == "2"
#guard out (.apply 5) add2 == "7"

/-- `fix double n := match n with O => O | S k => S (S (double k)) end`. -/
def double : GlobalDeclarations × LBTerm := prog (.fix (.cons ⟨.named "double", .lambda (.named "n")
  (.case (natI, 0) (.bvar 0) (.cons (.nil, O) (.cons (.cons (.named "k") .nil, S (S (.app (.bvar 2) (.bvar 0)))) .nil))), 0⟩ .nil) 0)
#guard out (.apply 21) double == "42"

def seven : GlobalDeclarations × LBTerm := prog (primN 7)
theorem seven_computes : LBComputes seven .value 7 :=
  ⟨by decide, .delta (decl := ⟨some (primN 7)⟩) rfl rfl .prim⟩
#guard out .value seven == "7"

/-! ## The type parameters of constructors are removed (`keepPar`), also when the parameter is a computed term -/

def listI : InductiveId := ⟨kn "list", 0⟩
def nl : LBTerm := .app (.construct listI 0 .nil) .box
def cs (a l : LBTerm) : LBTerm := mkApps (.construct listI 1 .nil) (.cons .box (.cons a (.cons l .nil)))
/-- `prog t` with Rocq's type `list`, which has one parameter. -/
def progL (t : LBTerm) : GlobalDeclarations × LBTerm :=
  ((kn "list", .inductiveDecl { npars := 1, bodies := .cons { name := "list", propositional := false, ctors := [⟨"nil", 0⟩, ⟨"cons", 2⟩], projs := .nil } .nil })
    :: (prog t).1, (prog t).2)
/-- `fix len l := match l with nil => O | cons _ t => S (len t) end`. -/
def len : LBTerm := .fix (.cons ⟨.named "len", .lambda (.named "l")
  (.case (listI, 1) (.bvar 0) (.cons (.nil, O) (.cons ([.named "t", .named "a"], S (.app (.bvar 3) (.bvar 0))) .nil))), 0⟩ .nil) 0
/-- `fix rep n := match n with O => nil | S k => cons k (rep k) end`. -/
def rep : LBTerm := .fix (.cons ⟨.named "rep", .lambda (.named "n")
  (.case (natI, 0) (.bvar 0) (.cons (.nil, nl) (.cons ([.named "k"], cs (.bvar 0) (.app (.bvar 2) (.bvar 0))) .nil))), 0⟩ .nil) 0
/-- `fun n => len (rep n)`. -/
def lenRep : GlobalDeclarations × LBTerm := progL (.lambda (.named "n") (.app len (.app rep (.bvar 0))))

#guard out (.apply 0) lenRep == "0"
#guard out (.apply 6) lenRep == "6"
#guard !keepPar lenRep.1 (kn "list")
#guard keepPar lenRep.1 (kn "nat")

/-- The largest number of fields of a constructor of the type `list` in the λpure program. -/
def listFields (r : Except String ((GlobalDeclarations × LBTerm) × Array (Decl .impure))) : Option Nat :=
  match r with
  | .error _ => none
  | .ok (q, _) => (lookupCtor q.1 listI 1).map fun (m, _, c) => m.npars + c.nargs
def lenRep6 : GlobalDeclarations × LBTerm := (lenRep.1, .app lenRep.2 (unaryT natI 6))
#guard listFields (pureLB 3 lenRep6) == some 2
#guard listFields (pureLBK keepAll 3 lenRep6 .off) == some 3

/-! ## Results that are something else: the theorem is silent, or the program is refused -/

#guard out .value two == "no number"
#guard out (.apply 1) (leanBool 0) == "refused: the program has no type `nat`"
#guard out .bool (.nil, primN 1) == "refused: the program has no type `bool`"

/-- **`isNatB` is needed in `LBComputes`**: if `S` is declared with two arguments, then `S O` is a value, a partial application; it has the
form of the number 1, and the reader of numbers is stuck at it. -/
def odd : GlobalDeclarations × LBTerm :=
  (.cons (ind "nat" (.cons ("O", 0) (.cons ("S", 2) .nil))) .nil, S O)
theorem odd_value : LBEval defaultFlags odd.1 odd.2 (unaryT natI 1) :=
  .construct (args := .nil) rfl rfl (.atom rfl) (by decide) (.atom rfl)
#guard !isNatB odd.1 natI
#guard out .unary odd != "1"

/-! ## The type of the result, which the command checks (`Hydropus.lboxKind`) -/

/-- The option with which the command compiles, and the type of the result; or why it refuses the option. -/
def kind (r : Hydropus.PureResult) (p : GlobalDeclarations × LBTerm) : String :=
  match Hydropus.lboxKind r p with
  | .ok (r, k, i?) =>
    let k := match k with
      | .number => "number"
      | .unary => "unary"
      | .object w => s!"object: {w}"
      | .unknown h => s!"unknown{h}"
    s!"{r.show}, {k}{match i? with | some i => s!", {Hydropus.typeName i}" | none => ""}"
  | .error e => e.construct

#guard kind .value two == "unary, number, Datatypes.nat"
#guard kind .unary two == "unary, number, Datatypes.nat"
#guard kind .bool yes == "bool, number, Datatypes.bool"
#guard kind .bool no == "bool, number, Datatypes.bool"
#guard kind .bool (leanBool 1) == "bool, number, Datatypes.Bool"
#guard kind (.apply 5) add2 == "5, number, Datatypes.nat"
#guard kind (.apply 5) double == "5, number, Datatypes.nat"
#guard kind .value seven == "value, number"

/-- An inductive type of another file. -/
def indM (m s : String) (cs : List (String × Nat)) : Kername × GlobalDecl :=
  (⟨.MPfile (.cons m .nil), s⟩, (ind s cs).2)
/-- `prog t` with the type `d`, which is declared last and so is the first in the file. -/
def withDecl (d : Kername × GlobalDecl) (t : LBTerm) : GlobalDeclarations × LBTerm := (d :: (prog t).1, (prog t).2)
def T : LBTerm := .construct boolI 0 .nil
def F : LBTerm := .construct boolI 1 .nil

/-! Two types `bool` or `nat`: the option does not say which is meant. With the first one of the file, `true` was printed as 0. -/

def bool2 (t : LBTerm) := withDecl (indM "My" "bool" (.cons ("false", 0) (.cons ("true", 0) .nil))) t
def nat2 (t : LBTerm) := withDecl (indM "My" "nat" (.cons ("O", 0) (.cons ("S", 1) .nil))) t
#guard out .bool (bool2 T) == "refused: the program has 2 types `bool`, and the option `result` does not say which"
#guard kind .bool (bool2 T) == "the program has 2 types `bool`, and the option `result` does not say which"
#guard out (.apply 5) (nat2 double.2) == "refused: the program has 2 types `nat`, and the option `result` does not say which"
-- without an argument the value tells the type
#guard kind .value (nat2 (S O)) == "unary, number, Datatypes.nat"

/-! A value of another type: the λpure program returns a number, and the command refuses. -/

#guard out .bool (prog O) == "1"
#guard kind .bool (prog O) == "the result is not a Boolean of the type `Datatypes.bool`: an object of the constructor `Datatypes.nat.c0`"
#guard kind .bool (prog (S O)) == "the result is not a Boolean of the type `Datatypes.bool`: an object of the constructor `Datatypes.nat.c1`"
#guard kind .bool seven == "the result is a machine number, not a Boolean of the type `Datatypes.bool`"
#guard out .unary (prog T) == "0"
#guard kind .unary (prog T) == "the result is not a number in unary: an object of the constructor `Datatypes.bool.c0`"
#guard kind .value (prog T) == "value, object: an object of the constructor `Datatypes.bool.c0`"
#guard kind .unary seven == "the result is a machine number, not a number in unary"

/-- `true` and `O` have the same tag and size, and one function builds both: the value is still known to be a number. -/
def bothO := prog (.case (boolI, 0) T (.cons (.nil, O) (.cons (.nil, S O) .nil)))
#guard out .unary bothO == "0"
#guard kind .unary bothO == "unary, number, Datatypes.nat"

/-- `Some true`, for a type with the constructors `None` and `Some`: it has the shape of the number 1. -/
def someTrue := withDecl (indM "D" "option" (.cons ("None", 0) (.cons ("Some", 1) .nil))) (.app (.construct ⟨⟨.MPfile (.cons "D" .nil), "option"⟩, 0⟩ 1 .nil) T)
#guard out .unary someTrue == "1"
#guard kind .unary someTrue == "the compiler cannot tell that the result is a number in unary"

/-! A function of another type. -/

/-- `fun b => if b then 0 else 1`, for a Boolean `b`; in λ□ it is stuck at a number. -/
def onBool := prog (.lambda (.named "b") (.case (boolI, 0) (.bvar 0) (.cons (.nil, O) (.cons (.nil, S O) .nil))))
#guard out (.apply 1) onBool == "1"
#guard kind (.apply 1) onBool == "the compiler cannot tell that the result is a number in unary, from a function on the type `Datatypes.nat`"
/-- `fun n => match n with O => true | S _ => false end`. -/
def toBool := prog (.lambda (.named "n") (.case (natI, 0) (.bvar 0) (.cons (.nil, T) (.cons (.cons (.named "k") .nil, F) .nil))))
#guard kind (.apply 1) toBool ==
  "the result is not a number in unary, from a function on the type `Datatypes.nat`: an object of the constructor `Datatypes.bool.c1`"

/-! A result at which the reader of numbers in unary is stuck: the executable ended with a core dump. -/

/-- `fun n m => n`, at one argument. -/
def twoArgs := prog (.lambda (.named "n") (.lambda (.named "m") (.bvar 1)))
#guard out (.apply 1) twoArgs == "stuck"
#guard kind (.apply 1) twoArgs == "the result is not a number in unary, from a function on the type `Datatypes.nat`: a function"
#guard out (.apply 4) two == "stuck"
#guard kind (.apply 4) two == "the compiler cannot tell that the result is a number in unary, from a function on the type `Datatypes.nat`"
#guard out .unary (prog .box) == "stuck"
#guard kind .unary (prog .box) == "the result is not a number in unary: a function"

/-- `S inf`, for a type `nat` with a third constructor `inf`. -/
def third : GlobalDeclarations × LBTerm :=
  (.cons (ind "nat" (.cons ("O", 0) (.cons ("S", 1) (.cons ("inf", 0) .nil)))) .nil, S (.construct natI 2 .nil))
#guard out .unary third == "stuck"
#guard kind .unary third == "the compiler cannot tell that the result is a number in unary"
#guard kind .value third == "value, unknown (option `result`)"
#guard kind .unary odd == "the result is not a number in unary: a function"

/-! ## The code without reference counts, for a program that the route refuses -/

#guard match Hydropus.lboxOld .unary two with
  | .ok ds => (Hydropus.lboxCode ds fun _ => .unary).toBool
  | .error _ => false

/-! ## The theorem of the command at a text -/

/-- `two` as a file. -/
def text : String := match LBBoundary.Parse.printProgram? (.untyped two.1 (some two.2)) with
  | .ok s => s
  | .error e => e

-- every computed premise of `lbox_file_correct` holds: the file is accepted, and there is a text
#guard match Hydropus.lboxFile .unary text with
  | .ok (_, ds) => (Hydropus.emit {} ds).toBool
  | .error _ => false

-- `validate` names the type that the theorem speaks about, and does not say that it applies where the command refuses
#eval show CoreM Unit from do
  let a ← Hydropus.answerBox {} text .validate
  unless a.error?.isNone && (a.out.splitOn "computes a number of the type `Datatypes.nat`").length == 2 do throwError a.out
  let a ← Hydropus.answerBox { result := .bool } text .validate
  match a.error? with
  | some (m, 1) => unless (m.splitOn "the result is not a Boolean").length == 2 do throwError m
  | _ => throwError "accepted"

example {p : GlobalDeclarations × LBTerm} {ds : Array (Decl .impure)} {o : Hydropus.Output}
    (hp : Hydropus.lboxFile .unary text = .ok (p, ds)) (ho : Hydropus.emit {} ds = .ok o) (e : p = two) :
    o.Correct {} 2 :=
  (Hydropus.lbox_file_correct hp ho).2 2 (e ▸ two_computes)

end LBoxTest

/-- info: 'Hydropus.lbox_file_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Hydropus.lbox_file_correct
