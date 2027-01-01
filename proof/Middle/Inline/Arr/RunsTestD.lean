import Middle.Inline.Arr.Runs
import Middle.Inline.Arr.RunsK
import Middle.Inline.Arr.Driver

/-!
# Types without a record, and values from their contents

* Programs that get their argument from its contents and give the contents of the result, as a driver does (`Driver.lean`).
* `BitVec`, `Fin`, subtypes, pairs with words (`Float` is in `RunsTestF.lean`): structures over a number or over an array. No record and no line of the fronts
  names them.

`prim_ok` checks the front `.compiler` with its premises. `primk_run` checks the value and the freed objects in the front `.kernel`, without the typed
environment, which takes minutes for each.
-/

open Lean Meta Middle.Inline.Arr Middle.Inline.Arr.Runs

elab "primk_run " ns:ident+ : command => Elab.Command.liftTermElabM do
  for n in ns do withCurrHeartbeats do
    let f ← realizeGlobalConstNoOverload n
    let k ← unsafe evalConst Nat f
    match kernelProg (← sourceP (.const f .nil)) with
    | .error e => throwErrorAt n "{f}: {e}"
    | .ok p => okRun f k p

namespace PrimDriver

/-- A driver: the bytes of the argument, the function, the bytes of the result as one number. -/
def runS (f : String → String) (l : List UInt8) : Nat := match (Contents.make l : Option String) with
  | some s => (Contents.contents (f s)).foldl (fun n b => (n * 31 + b.toNat) % 10007) 0
  | none => 5
@[noinline] def push (s : String) : String := s.push 'ß'
@[noinline] def bytes (n : Nat) : List UInt8 := if n = 0 then [97, 98] else [195, 188, 33]
def strIn : Nat := runS push (bytes 0)
/-- These bytes are no string. -/
def strBad : Nat := runS push (195 :: bytes 0)

@[noinline] def double (a : Array Nat) : Array Nat := a.map (· * 2)
def arrIn : Nat := match (Contents.make [1, 2, 3] : Option (Array Nat)) with
  | some a => (Contents.contents (double a)).foldl (· + ·) 0
  | none => 0
@[noinline] def twice (b : ByteArray) : ByteArray := b ++ b
def bytIn : Nat := match (Contents.make (bytes 0) : Option ByteArray) with
  | some b => (Contents.contents (twice b)).foldl (fun n b => n + b.toNat) 0
  | none => 0

end PrimDriver

namespace PrimFree

@[noinline] def bv (a : Array (BitVec 12)) (x : BitVec 12) : BitVec 12 := a[0]! + x * 5#12
def bits : Nat := (bv #[4000#12] 77#12).toNat
@[noinline] def fin (a : Array (Fin 7)) (x : Fin 7) : Fin 7 := a[0]! + x
def fins : Nat := (fin #[5] 4).val
@[noinline] def sub (a : Array { n : Nat // n < 10 }) : Nat := a.foldl (fun s x => s + x.val) 0
def subs : Nat := sub #[⟨3, by decide⟩, ⟨4, by decide⟩]
@[noinline] def pr (a : Array (Nat × UInt64)) : Nat := (a.map fun p => p.1 + p.2.toNat).foldl (· + ·) 0
def prs : Nat := pr #[(1, 2), (3, 922337203685477580)]

end PrimFree

open PrimDriver PrimFree

prim_ok arrIn bytIn bits fins subs prs strIn strBad
primk_run arrIn bytIn bits fins subs prs
-- `strIn` in the front `.kernel` has the right value too (343 objects, 0 live), but its source takes 8 minutes.
