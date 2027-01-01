import Hydropus.ArrayKernel

/-!
# The choice of the route

* A program without a primitive type gets no text from `primRoute`, and with `stay := isPrimEq env` its source has no replacement by the equations of
  `Middle/Inline/Arr`, although their module is imported.
* A program with an array gets a text, and `validatePrims` says that a theorem applies.
-/

open Lean Meta Hydropus

namespace PrimRoute

@[noinline] def lg (n : Nat) (c : Char) : Nat := Nat.log2 n + c.toNat + (Char.ofNat n).toNat + (UInt8.ofNat n).toNat
def plain : Nat := lg 90 'a'
@[noinline] def fst (a : Array Nat) : Nat := a[0]! + a.size
def array : Nat := fst #[4, 5]

/-- Lean's proof that the recursion ends uses arrays; the program does not. -/
def halves (n : Nat) : Nat := if h : n < 2 then 0 else halves (n / 2) + 1
termination_by n
def ack (m n : Nat) : Nat := if _ : m = 0 then n + 1 else if _ : n = 0 then ack (m - 1) 1 else ack (m - 1) (ack m (n - 1))
termination_by (m, n)
def ended : Nat := halves 9 + ack 1 1

elab "#no_route" : command => Elab.Command.liftTermElabM do
  let o ← withCurrHeartbeats <| RCBDriver.sourceOf (.const ``ended .nil) RCBDriver.natExternView (repls := true) (stay := isPrimEq (← getEnv))
  -- the test is not empty: the source has the names of the proofs
  unless Middle.Inline.Arr.primTypes.any (RCBDriver.srcNames o.src.view o.main).contains do throwError "the proofs use no array"
  if hasPrims o then throwError "a program whose proofs use arrays has no array"

#no_route

/-- The message of the panic of `getD` is a string literal, which the front refuses. -/
def literal : Nat := [30, 10, 40].getD 2 0

elab "#literal" : command => Elab.Command.liftTermElabM do
  let env ← getEnv
  let e : Lean.Expr := .const ``literal .nil
  let o ← withCurrHeartbeats <| RCBDriver.sourceOf e RCBDriver.natExternView (panics := false) (repls := true) (stay := isPrimEq env)
  match ← primRoute { panicAsDefault := false } e o with
  | some (.ok _) => pure ()
  | some (.error m) => throwError m
  | none => throwError "no route for a program with a string literal"

#literal

elab "#route" : command => Elab.Command.liftTermElabM do
  let env ← getEnv
  let src (stay : Name → Bool) := withCurrHeartbeats <| RCBDriver.sourceOf (.const ``plain .nil) RCBDriver.natExternView (repls := true) (stay := stay)
  let o ← src (isPrimEq env)
  unless o.replaced.isEmpty do throwError "replaced: {o.replaced}"
  -- without the setting the equations are used: the test above is not empty
  if (← src fun _ => false).replaced.isEmpty then throwError "no equation was used"
  unless (← primRoute {} (.const ``plain .nil) o).isNone do throwError "a route for a program without arrays"
  let e : Lean.Expr := .const ``array .nil
  let o ← withCurrHeartbeats <| RCBDriver.sourceOf e RCBDriver.natExternView (repls := true) (stay := isPrimEq env)
  match ← primRoute {} e o with
  | some (.ok ⟨_, t⟩) => if t.text.isEmpty then throwError "no text"
  | some (.error m) => throwError m
  | none => throwError "no route for a program with an array"
  let (good, lines) ← validatePrims {} e
  unless good do throwError "{lines}"

#route

end PrimRoute
