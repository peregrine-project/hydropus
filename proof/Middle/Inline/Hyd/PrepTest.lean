import Middle.Inline.Hyd.DriverFront

/-!
# Tests of the check of the preparation

Programs with a panic, with default proofs in a function, in a structure and in a value, with `@[macro_inline]` functions, and with recursive
functions. For each: the check `sourceEnv` holds, the checks of the front hold for the prepared source, and the expected definitions change.
The types keep `autoParam`.

A wrong step is refused: another value of a definition, another compiled body of a recursive function, another main term, and a value of
another type.
-/

-- `etaOn` reads the option `hydropus.eta`: the same name and the same default
#guard hydropus.eta.name == `hydropus.eta && RCBDriver.etaOn {} == hydropus.eta.defValue && !RCBDriver.etaOn (hydropus.eta.set {} false)

namespace Middle.Inline.Hyd.Prep.Test

def firstOr (xs : List Nat) : Nat := match xs with
  | List.nil => panic! "no element"
  | .cons x _ => x
def panics : Nat := firstOr (List.cons 3 List.nil)

/-- This one reaches the panic. The user's program stops at the axiom for the message; `prep_value` speaks about it, since it is `0` by
definition. -/
def reachesPanic : Nat := firstOr List.nil

/-- A message that is computed: it needs `ToString`, an inductive type, and its instances. -/
def predOr (n : Nat) : Nat := match n with
  | 0 => panic! s!"no predecessor of {n}"
  | k + 1 => k
def computedMessage : Nat := predOr 4

structure Err where
  text : String
  code : Nat
def Err.show (e : Err) : String := e.text
def withErr (n : Nat) : Nat := match n with
  | 0 => panic! (Err.mk "boom" 3).show
  | k + 1 => k
/-- A message from a structure of the user. -/
def structMessage : Nat := withErr 4

def pick (_ : Prop) : String := "x"
def withPick (n : Nat) : Nat := match n with
  | 0 => panicCore (pick ("a" = "b"))
  | k + 1 => k
/-- Two texts in a message. -/
def twoTexts : Nat := withPick 4

def half (n : Nat) (_h : 0 < n := by decide) : Nat := n - 1
def defaultProof : Nat := half 5

def halfMsg (n : Nat) : Nat := match n with
  | 0 => panic! s!"no half of {n}"
  | k + 1 => half 5 + k
/-- A script and a computed message. -/
def proofAndMessage : Nat := halfMsg 3

structure Pos where
  n : Nat
  pos : 0 < n := by decide
def defaultField : Nat := ({ n := 7 } : Pos).n

/-- A value that mentions the type with the script. -/
def withScript : (n : Nat) → autoParam (0 < n) half._auto_1 → Nat := fun n (_ : autoParam (0 < n) half._auto_1) => n
def scriptInValue : Nat := withScript 5 (by decide)

def orElse (a b : Bool) : Nat := if a || b then 1 else 2
def macros : Nat := orElse false true

def total (n : Nat) : Nat := match n with
  | 0 => 0
  | k + 1 => total k + 2
/-- A recursive function without a change. -/
def recursive : Nat := total 3

def nth (xs : List Nat) (i : Nat) : Nat := match xs, i with
  | List.nil, _ => panic! "nth"
  | .cons x _, 0 => x
  | .cons _ ys, k + 1 => nth ys k
/-- A recursive function with a panic: its compiled body changes, and `nth._f`, the function that Lean gives to the recursor. -/
def recursivePanic : Nat := nth (List.cons 3 (List.cons 4 List.nil)) 1

open Lean Meta EraseProof.MachineEnv.Lazy

def check (u : UserSource) : Except String Unit := (sourceEnv none u).map fun _ => ()

def userAt (n : Name) : MetaM UserSource :=
  return (← RCBDriver.sourceOf (.const n List.nil) RCBDriver.natExternView true).toUserSource

/-- The slot of the compiled body of `f`. -/
def slot (f : Name) : Name := Compiler.mkUnsafeRecName f

/-- The program is accepted, and exactly the definitions `changed` (of this file) have a new value. -/
def accept (n : Name) (changed axioms : List Name) : MetaM Unit := do
  let u ← userAt n
  if let .error m := check u then throwError "{n}: {m}"
  unless Middle.ComposeK.Iface9.frontEndB u.src && Middle.ComposeK.Iface15.frontChecksCB u.src do
    throwError "{n}: the checks of the front, with the axioms {u.axioms}"
  if let .error m := ({} : Route).frontText u.src then throwError "{n}: no text: {m}"
  let mine := u.changed.filter ((`Middle.Inline.Hyd.Prep.Test).isPrefixOf ·)
  unless mine.all changed.contains && changed.all mine.contains do throwError "{n}: changed {u.changed}"
  unless axioms.all u.axioms.contains do throwError "{n}: axioms {u.axioms}"

/-- The step with another value of `c` is refused, for the reason `why`. -/
def refuseFor (n c : Name) (v : Lean.Expr) (why : String) : MetaM Unit := do
  let u ← userAt n
  match check { u with new := fun m => if m == c then some v else u.new m } with
  | .ok _ => throwError "{n}: accepted with a wrong {c}"
  | .error m => unless m == why do throwError "{n}: refused for another reason: {m}"

/-- The step with another value of the definition `c` is refused. -/
def refuse (n c : Name) (v : Lean.Expr) : MetaM Unit :=
  refuseFor n c v s!"definition {c}: the new value is not equal by definition to the old one, or not typed"

/-- The step with another compiled body of `f` is refused. -/
def refuseBody (n f : Name) (v : Lean.Expr) : MetaM Unit :=
  refuseFor n (slot f) v s!"compiled body of {f}: the new body is not equal by definition to the old one, or not typed"

run_meta accept ``panics (List.cons ``firstOr List.nil) (List.cons ``String List.nil)
run_meta accept ``reachesPanic (List.cons ``firstOr List.nil) (List.cons ``String List.nil)
example : reachesPanic = 0 := rfl
run_meta accept ``computedMessage (List.cons ``predOr List.nil) (List.cons ``ToString (List.cons ``String List.nil))
run_meta accept ``structMessage (List.cons ``withErr List.nil) (List.cons ``Err (List.cons ``String List.nil))
run_meta accept ``twoTexts (List.cons ``withPick List.nil) (List.cons (messageName "a") (List.cons (messageName "b") List.nil))
run_meta accept ``proofAndMessage (List.cons ``halfMsg List.nil) (List.cons ``Lean.Syntax (List.cons ``ToString List.nil))
run_meta accept ``defaultProof List.nil (List.cons ``Lean.Syntax List.nil)
run_meta accept ``defaultField List.nil (List.cons ``Lean.Syntax List.nil)
run_meta accept ``scriptInValue (List.cons ``withScript List.nil) (List.cons ``Lean.Syntax List.nil)
run_meta accept ``macros (List.cons ``orElse List.nil) List.nil
run_meta accept ``recursive List.nil List.nil
run_meta accept ``recursivePanic (List.cons (slot ``nth) (List.cons (``nth ++ `_f) List.nil)) (List.cons ``String List.nil)

-- `fun _ => 0` for `firstOr`; the result is another number
run_meta refuse ``panics ``firstOr (.lam `xs (.app (.const ``List (List.cons .zero List.nil)) (.const ``Nat List.nil)) (.lit (.natVal 0)) .default)
-- a value of another type
run_meta refuse ``panics ``firstOr (.lit (.natVal 0))
-- a definition that the step does not change
run_meta refuse ``defaultProof ``defaultProof (.lit (.natVal 5))

/-- A compiled body with `f 0 = z` and `f (k + 1) = f k + 2`, for `f` at the slot of `total`. -/
def bodyOf (z : Nat) : Lean.Expr :=
  let nat : Lean.Expr := .const ``Nat List.nil
  let call : Lean.Expr := .app (.const (slot ``total) List.nil) (.bvar 0)
  .lam `n nat (mkAppN (.const ``Nat.casesOn (List.cons (.succ .zero) List.nil)) #[.lam `x nat nat .default, .bvar 0, .lit (.natVal z),
    .lam `k nat (mkApp2 (.const ``Nat.add List.nil) call (.lit (.natVal 2))) .default]) .default
-- the body with `total 0 = 7` compiles to a program with the value 13; the one with `total 0 = 0` is right
run_meta refuseBody ``recursive ``total (bodyOf 7)
run_meta do
  let u ← userAt ``recursive
  if let .error m := check { u with new := fun m => if m == slot ``total then some (bodyOf 0) else u.new m } then throwError "refused: {m}"
-- the slot of a function with a panic
run_meta refuseBody ``recursivePanic ``nth (.lam `xs (.app (.const ``List (List.cons .zero List.nil)) (.const ``Nat List.nil))
  (.lam `i (.const ``Nat List.nil) (.app (.app (.const (slot ``nth) List.nil) (.bvar 1)) (.bvar 0)) .default) .default)

run_meta do
  let u ← userAt ``macros
  match check { u with main := .lit (.natVal 2) } with
  | .ok _ => throwError "accepted with a wrong main term"
  | .error m => unless m == "main term: not typed, or the new one is not equal by definition" do throwError "another reason: {m}"
-- the value of the program itself is equal to its main term, so this step is right
run_meta do
  let u ← userAt ``macros
  if let .error m := check { u with main := .lit (.natVal 1) } then throwError "refused: {m}"

/-! Two texts are two axioms, and an equation between them does not hold by definition. -/

example (s t : String) (h : s ≠ t) : messageName s ≠ messageName t := fun he => h (Name.str.inj he).2
run_meta do
  let u ← userAt ``twoTexts
  let lit (s : String) : Lean.Expr := .const (messageName s) List.nil
  match prepD driverFuels driverParams { u.user with e := lit "a" } u.new (lit "b") with
  | .ok _ => throwError "two texts are equal"
  | .error m => unless m == "main term: not typed, or the new one is not equal by definition" do throwError "another reason: {m}"

end Middle.Inline.Hyd.Prep.Test
