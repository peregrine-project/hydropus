import Middle.LPure.Link.Correct
import Middle.RouteRR.Rc0.Eval

/-!
# The sample λpure files in VeIR's interpreter

Run from `proof/Middle`: `lake env lean ../../tests/usage/LPureVeir.lean`. For each file: `compileText`, the module `q` of its text
(`Route.emit`, as in `Route.text_ok`), and `Veir.interpretSym` on `q` with the model `rtH` of the run-time system. The run must return
the box of the expected number and leave no live object.
-/

open Middle.LPure.Link

namespace LPureVeir

/-- The value, the objects allocated and the objects live at the end, or the reason why there is none. -/
def veir (r : Res) (s : String) : String :=
  let R : Middle.Inline.Hyd.Route := {}
  match compileText R r s with
  | .error e => s!"no text: {e}"
  | .ok (ds, t) => match R.emit ds with
    | none => "no module"
    | some q =>
      if q.C.module.print != t then "the text is not that of the module" else
      let rt := Middle.RouteRR.Rc0.rtH
      let m := q.m₀ rt (2 ^ 32)
      match Veir.interpretSym (q.M rt) E2E.rootSym #[] m with
      | .ok (m', #[.addr (.val p)]) =>
        let new := (m'.objects.toList.drop m.objects.size).filter fun o => o.frame.isNone
        let v := if p.address.toNat % 2 == 1 then toString (p.address.toNat / 2) else "not a box"
        s!"value {v}, allocated {new.length}, live {(new.filter (·.live)).length}"
      | .ok _ => "unexpected result"
      | .ub _ => "undefined behaviour"
      | .fail _ => "failure"

def file (r : Res) (f : String) (n : Nat) : IO Unit := do
  let got := veir r (← IO.FS.readFile s!"../../tests/usage/lpure/{f}.sexp")
  IO.println s!"{f}: {got}"
  unless got.startsWith s!"value {n}," && got.endsWith "live 0" do throw <| IO.userError s!"{f}: expected {n}"

#eval file .unary "Nat" 3
#eval file .unary "Closure" 5
#eval file .unary "CaseId" 1
#eval file .value "IntPrim2" 2286
#eval file .value "BoolNat" 7
#eval file (.apply 12) "Fun" 145

end LPureVeir
