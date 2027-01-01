/-!
# Counters for the checker

`count k f` is `f ()`. Compiled code also adds one to the calls of the slot `k`, and the time of `f` without that of the counted calls inside it (its own time). `add k n` is for sizes, such as
the constructors of a numeral that is read. `report` gives the slots and sets them to zero. By the definitions the functions change nothing, so a counted checker is the same checker.

This is a tool for measurements.
-/

namespace EraseProof.Counters

/-- The calls, the own time in ns and the size of each slot, the time of the last change, and the slots that are open. -/
structure State where
  slots : Array (Nat × Nat × Nat) := Array.replicate 40 (0, 0, 0)
  last : Nat := 0
  open' : List Nat := []

@[noinline] unsafe def state : IO.Ref State := unsafeBaseIO (IO.mkRef {})

def State.pass (s : State) (now : Nat) : State := match s.open' with
  | [] => { s with last := now }
  | k :: _ => { s with last := now, slots := s.slots.modify k fun (a, b, c) => (a, b + (now - s.last), c) }

@[noinline] unsafe def countImpl {α : Type} (k : Nat) (f : Unit → α) : α :=
  match unsafeIO (do
    let t ← IO.monoNanosNow
    state.modify fun s => let s := s.pass t; { s with open' := k :: s.open', slots := s.slots.modify k fun (a, b, c) => (a + 1, b, c) }
    let a ← IO.lazyPure f
    let t ← IO.monoNanosNow
    state.modify fun s => let s := s.pass t; { s with open' := s.open'.tail }
    return a) with
  | .ok a => a
  | .error _ => f ()

/-- `f ()`, counted in the slot `k`. -/
@[implemented_by countImpl] def count {α : Type} (_k : Nat) (f : Unit → α) : α := f ()

@[noinline] unsafe def addImpl {α : Type} (k n : Nat) (a : α) : α :=
  match unsafeIO (do
    state.modify fun s => { s with slots := s.slots.modify k fun (x, y, z) => (x, y, z + n) }
    return a) with
  | .ok a => a
  | .error _ => a

/-- `a`, with `n` added to the size of the slot `k`. -/
@[implemented_by addImpl] def add {α : Type} (_k _n : Nat) (a : α) : α := a

unsafe def reportImpl (names : List String) : IO String := do
  let s ← state.get
  state.set {}
  let l := (names.zipIdx.map fun (n, i) => (n, s.slots[i]!)).filter fun (_, a, _, c) => a + c > 0
  return "; ".intercalate (l.map fun (n, a, b, c) => s!"{n}: {a} calls {b / 1000000} ms" ++ if c > 0 then s!" size {c}" else "")

/-- The slots with their names. Without compiled code there is nothing to report. -/
@[implemented_by reportImpl] def report (_ : List String) : IO String := pure ""

end EraseProof.Counters
