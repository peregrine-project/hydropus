import Hydropus.IO.Test

/-!
# Tests: a closure that only the driver applies, and a kit without a case

* `r1`: a closure with an alternative for an object, applied to the number 1. Only the driver applies it. It was undefined in VeIR, since the alternative
  used the memory of the object again without a test. The emitted reset now reads the header, so the run gives the number of λpure at 0 and at 1.
* `r2`: a kit without a case for 2, at no response. The driver must not ask for `next`: `drive` asks for it only when there is a response.
-/

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler Middle.LPure.Link

namespace Hydropus.IO.Test

def info (c s : Nat) : CtorInfo := { name := `A, cidx := c, size := s, usize := 0, ssize := 0 }

def r1 : Array (Decl .impure) :=
  let x := vId 0; let y := vId 1; let z := vId 2; let o := vId 3; let w := vId 4
  let f := mkDecl `ff (List.cons (mkParam x tobj) .nil) tobj
    (.cases ⟨`T, tobj, x, #[
      .ctorAlt (info 1 1) (letO z (.lit (.nat 7)) (letO o (.ctor (info 1 1) #[.fvar z]) (letO w (.oproj 0 o) (.return w)))),
      .default (letO y (.lit (.nat 0)) (.return y))]⟩)
  #[f, mkDecl LcnfProof.PassB.mainName .nil tobj (letO z (.pap `ff #[]) (.return z))]

def r2 : Array (Decl .impure) :=
  let t := vId 0; let i := vId 1; let z := vId 2; let c := vId 3
  let g := mkDecl `gg (List.cons (mkParam t tobj) (List.cons (mkParam i tobj) .nil)) tobj (letO z (.lit (.nat 0)) (.return z))
  let k := mkDecl `kk (List.cons (mkParam i tobj) .nil) tobj
    (.cases ⟨`T, tobj, i, #[tagAlt `B0 0 0 (letO z (.lit (.nat 5)) (.return z)), tagAlt `B1 1 0 (letO c (.pap `gg #[]) (.return c))]⟩)
  #[g, k, mkDecl LcnfProof.PassB.mainName .nil tobj (letO z (.pap `kk #[]) (.return z))]

/-- The module without the inliner, if the gate of today accepts the program. -/
def moduleOff (ds : Array (Decl .impure)) : Except String Middle.RouteRR.RcM.VBuilt := do
  let r : Middle.Inline.Hyd.Route := { inl := none }
  let _ ← r.textWhole ds
  match r.emitBig ds with
  | some (_, q) => return q
  | none => throw "no module"

def isUB {α : Type} : Interp α → Bool
  | .ub _ => true
  | _ => false

def reviewOne : Except String Unit := do
  let q ← moduleOff r1
  for (x, n) in List.cons (0, 0) (List.cons (1, 7) List.nil) do
    let a : Obs := .app .main (.num x)
    unless pureNum? r1 50 a = some n && cntNum? ({} : Middle.Inline.Hyd.Route).kind r1 50 a = some n do throw s!"r1 at {x}: wrong in λpure"
    match runObs (oracle q) a (start q) with
    | .ok (m, v) =>
      unless unbox v = some n do throw s!"r1 at {x}: {repr (unbox v)}"
      unless (fresh (start q) m).all (!·.live) do throw s!"r1 at {x}: live objects"
    | .ub _ => throw s!"r1 at {x}: undefined behaviour"
    | .fail _ => throw s!"r1 at {x}: failure"

def reviewTwo : Except String Unit := do
  let q ← moduleOff r2
  match drive (oracle q) .nil (start q) with
  | .ok (_, out) => unless out = (List.nil, some 0) do throw s!"r2: {repr out}"
  | _ => throw "r2: an error"
  -- a response of 2^63 is refused
  unless isUB (runObs (oracle q) (.num (2 ^ 63)) (start q)) do throw "2^63 passes"

#eval show CoreM Unit from do
  let .ok _ := reviewOne | throwError "{repr reviewOne}"
  let .ok _ := reviewTwo | throwError "{repr reviewTwo}"
  IO.println "r1 and r2 run"

end Hydropus.IO.Test
