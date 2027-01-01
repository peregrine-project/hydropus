import Hydropus.IO.ReturnsTyCalls
import Hydropus.IO.TestWord

/-!
# Tests: functions of data on the module

* The premises of `mapC_ty` that the kernel does not evaluate: `ho` and `hb` (the module is emitted), `hc` (the class), and `hs` (the λpure program after
  the passes is the one of the proof). For `sumL` and `down` the first three; `TestReturnsTySrc.lean` has all premises for their stored sources.
* Runs in VeIR's interpreter: the argument is built in the start memory (`mkA`), the module runs at the heap limit that `Output.ComputesTy` gives, the
  result is read back (`chkA`), and one `pg_dec` of it leaves no object (`Owned`). `mkA` and `chkA` are algebras for `Ty.rep`, as the relation `Ty.Holds`
  is; `chkA` is also tested on wrong elements.
* `again`: the result is the argument of a second call (`CallAt.seq`): a list with a shared cell, and a list with a number object.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcRlink
open LcnfProof.PassB (ctorInfo mainName)

namespace Hydropus.IO.Test.ReturnsTy
open Data (ids)

/-- Build an element: numbers below `2^63` only. -/
def mkA : Alg PureVeir.WeakForm.Bld where
  num n m := if n < 2 ^ 63 then .ok (m, 2 * n + 1) else .fail none
  con T c xs := if xs.isEmpty then fun m => .ok (m, 2 * c + 1) else KleeneReal.ctorT (ctorInfo (ids T) c xs.length) (xs.foldr KleeneReal.consL KleeneReal.nilL)

/-- The number in `n` bytes at `p`. -/
def bytes (m : MemoryState) (p : ℕ) (n : UInt64) : Option ℕ :=
  match m.load ⟨UInt64.ofNat p⟩ n with | .ok b => some (b.toList.foldr (fun x r => x.toNat + 256 * r) 0) | _ => none

/-- `memA` as a test. A number of `2^63` or more is only an even word here. -/
def chkA (m : MemoryState) : Alg (ℕ → Bool) where
  num n p := if n < 2 ^ 63 then p == 2 * n + 1 else p % 2 == 0
  con _ c xs p := if xs.isEmpty then p == 2 * c + 1 else p % 2 == 0 && bytes m (p + 7) 1 == some c && bytes m (p + 6) 1 == some xs.length &&
    xs.zipIdx.all fun (X, k) => (bytes m (p + 8 + 8 * k) 8).any X

/-- `ho`, `hb` and `hc` for `f`, and the runs of the module at the inputs, each at the bound. With `again` the result is the argument of a second call.
`lit`: the program of `hs`. `look`: what else holds of the memory and the word of the first result. With `share` the client keeps a reference to the argument
and runs the module two times at it (`CallAt.both`); `share` gets the words of the argument and of the two results. -/
def check (n : Name) (a b : Ty) (f : a.El → b.El) (inputs : List a.El) (lit : Option (List (Decl .impure)) := none) (again : Option (b.El → a.El) := none)
    (look : MemoryState → ℕ → Bool := fun _ _ => true) (share : Option (ℕ → ℕ → ℕ → Bool) := none) : CoreM Unit := do
  let s ← (sourceOf {} (mkConst n)).run'
  let c : Config := { io := .function }
  let .ok ds := kernelPure c.route.box s.src | throwError "{n}: refused"
  let .ok o := emit c ds | throwError "{n}: emit"
  unless checksB none s.toUserSource && o.whole && oneRunB c.route.kind (c.route.dsBig ds) do throwError "{n}: the checks or the class"
  let Ds := srcOf (c.route.dsBig ds)
  unless lit.all (Ds == ·) do throwError "{n}: another λpure program"
  let some (_, q) := c.route.emitBig ds | throwError "{n}: no module"
  let M₀ := q.m₀ Word.rtN (2 ^ 32)
  let call (x : a.El) (m : MemoryState) (p : ℕ) : CoreM (MemoryState × ℕ) := do
    let u := a.rep (valA ids) x
    let .ok (vc, b₁) := callDeclS (progC Ds) 5000 mainName .nil | throwError "{n}: main"
    let .ok (_, b₂) := applyValS (progC Ds) 5000 vc (.cons u .nil) | throwError "{n}: apply"
    let (R, A) := (b₁ + b₂ + 4, bytesCall noX (progC Ds) 5000 mainName .nil + bytesApply noX (progC Ds) 5000 vc (.cons u .nil))
    match runAt (Word.oracleN q) (wd p) { m with heapLimit := m.nextBase + A } with
    | .ok (m', .addr (.val w)) =>
      unless b.rep (chkA m') (f x) w.address.toNat do throwError "{n}: wrong result"
      let live := fun (m : MemoryState) => ((m.objects.toList.drop M₀.objects.size).filter fun o => o.frame.isNone && o.live).length
      match release (Word.oracleN q) (.addr (.val w)) m' with
      | .ok m₃ => unless live m₃ = 0 do throwError "{n}: {live m₃} objects that are not of the result"
      | _ => throwError "{n}: pg_dec does not return"
      IO.println s!"{n}: R = {R}, A = {A}, used {m'.nextBase - m.nextBase}, objects left {live m'}, after pg_dec 0"
      return (m', w.address.toNat)
    | _ => throwError "{n}: no word, undefined behaviour or a failure at the bound {A}"
  for x in inputs do
    let .ok (m, p) := a.rep mkA x M₀ | throwError "{n}: argument"
    let (m', z) ← call x m p
    unless look m' z do throwError "{n}: the first result"
    if let some g := again then discard <| call (g (f x)) m' z
    if let some s := share then
      let E := Word.oracleN q
      let word : RuntimeValue → ℕ := fun | .addr (.val w) => w.address.toNat | _ => 0
      let right := fun (m, v₁, v₂) => b.rep (chkA m) (f x) (word v₁) && b.rep (chkA m) (f x) (word v₂)
      let .ok (m₁, v₁, v₂) := do bothD runAt runAt E (wd p) (← retain E (wd p) m) | throwError "{n}: two runs at one argument"
      unless right (m₁, v₁, v₂) && a.rep (chkA m₁) x p && s p (word v₁) (word v₂) do throwError "{n}: the results or the argument after two runs"
      let .ok m₂ := do release E (wd p) (← release E v₂ (← release E v₁ m₁)) | throwError "{n}: pg_dec does not return"
      unless (m₂.objects.toList.drop M₀.objects.size).all fun o => o.frame.isSome || !o.live do throwError "{n}: objects are left"
      let bad : Interp _ := do let r ← runAt E (wd p) m; let t ← runAt E (wd p) r.1; .ok (t.1, r.2, t.2)
      let wrong := match bad with | .ok r => !right r | _ => true
      unless wrong || p % 2 = 1 || word v₁ = p do throwError "{n}: right without pg_inc"
      IO.println s!"{n}: two runs at one argument, which the client keeps; without pg_inc {if wrong then "wrong" else "right"}"

def lists : List (List ℕ) := #[.nil, #[7].toList, #[1, 2, 3, 2].toList, List.range 40].toList
#eval check ``Data.sumL (.list .nat) .nat Data.sumL (#[2 ^ 63 - 1, 1].toList :: #[2 ^ 62, 5, 2 ^ 60].toList :: lists)
#eval check ``Data.down .nat (.list .nat) Data.down #[0, 1, 5, 40].toList
-- no list with large numbers: the addition of a number object needs a number kernel, and those of `rtN` fail
#eval check ``Data.mapC (.list .nat) (.list .nat) Data.mapC lists Data.mapCDs (again := some id) (share := some fun p z₁ z₂ => p % 2 = 1 || p ≠ z₁ && z₁ ≠ z₂)

/-- The smallest case: the results are the cells of the argument. So a statement that the result is apart from the other references is false. -/
def same (l : List Nat) : List Nat := l
#eval check ``same (.list .nat) (.list .nat) same lists (again := some id) (share := some fun p z₁ z₂ => p = z₁ && z₁ = z₂)

/-- `[l]` gives `[l, l]`: one cell with two references. The second call takes one of them. -/
def twice : List (List Nat) → List (List Nat)
  | .nil => .nil
  | .cons l .nil => .cons l (.cons l .nil)
  | .cons _ (.cons l r) => .cons l r
#eval check ``twice (.list (.list .nat)) (.list (.list .nat)) twice (.cons (.cons #[1, 2].toList .nil) .nil) (again := some id) (look := fun m z =>
  -- the two elements are the same even word
  (bytes m (z + 8) 8).any fun p => p % 2 == 0 && (bytes m (z + 16) 8).any fun t => bytes m (t + 8) 8 == some p)

/-- `[a]` gives `[a + a, a]`: from `2^62` on with a number object. The second call swaps the two. -/
def large : List Nat → List Nat
  | .nil => .nil
  | .cons a .nil => .cons (a + a) (.cons a .nil)
  | .cons a (.cons b r) => .cons b (.cons a r)
#eval check ``large (.list .nat) (.list .nat) large (.cons (.cons (2 ^ 63 - 1) .nil) .nil) (again := some id)
  (look := fun m z => (bytes m (z + 8) 8).any (· % 2 == 0))

/-- The word of `x` represents `x`, and none of the other elements. -/
def repOK (a : Ty) (x : a.El) (others : List a.El) : Bool :=
  match a.rep mkA x MemoryState.empty with | .ok (m, p) => a.rep (chkA m) x p && others.all fun y => !a.rep (chkA m) y p | _ => false

#guard repOK (.prod .nat (.list .nat)) (3, #[1, 2].toList) #[(3, #[1].toList), (4, #[1, 2].toList), (3, #[2, 1].toList), (3 + 2 ^ 63, #[1, 2].toList)].toList
#guard repOK (.sum .nat .nat) (.inl 1) #[.inr 1, .inl 2].toList
#guard repOK (.option (.option .bool)) (some none) #[none, some (some false), some (some true)].toList
#guard repOK (.list (.prod .bool .nat)) #[(true, 2 ^ 63 - 1)].toList #[.nil, #[(false, 2 ^ 63 - 1)].toList, #[(true, 2 ^ 63 - 1 + 2 ^ 63)].toList].toList

end Hydropus.IO.Test.ReturnsTy
