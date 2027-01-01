import Hydropus.Guaranteed

/-!
# Programs with strings in the class

`strAccepts x`: the search of the option `guarantee` (`guaranteed`) finds the premises of `Guaranteed.correct` for the constant `x`, as `guaranteedOf` runs it. The main term of
the theorem is the user's term (`Guaranteed.correct_written`), and Lean's kernel accepts that each declaration which the theorem reads in another form (`Reading.changed`) is
equal to that of Lean by definition, apart from those of `AccModel.lean`.
-/

set_option autoImplicit false

namespace Hydropus.StrRun

open Lean Erasure EraseProof

/-- The operation on machine words of which `n` is the copy (`Middle.Word.copyName`), or `n`. -/
def origName (n : Name) : Name := if Middle.Word.isCopy n then n.replacePrefix (Middle.Word.copyName .anonymous) .anonymous else n

/-- Lean's kernel accepts that the declaration `n` of the view `w` has the type and value of Lean's declaration in `v`. The program has the operations on machine words under
other names, and these are read as the operations. -/
def sameDecl (env : Environment) (v w : EnvView) (n : Name) : Bool := match v.find? (origName n), w.find? n with
  | some a, some b =>
    let orig (e : Lean.Expr) : Lean.Expr := e.replace fun
      | .const c us => if Middle.Word.isCopy c then some (.const (origName c) us) else none
      | _ => none
    let l := termsOf a
    let l' := (termsOf b).map orig
    l.length == l'.length && a.levelParams == b.levelParams && (l.zip l').all fun (x, y) => x == y || (Kernel.isDefEq env {} x y matches .ok true)
  | _, _ => false

/-- The search for the constant `x`, with at most `seconds`. An error is a refusal. -/
def strFound (x : Name) (seconds : Nat := 300) : MetaM (Except String (Found {} × EnvView)) := do
  let c : Config := { replace := false, unfold := 0 }
  let e : Lean.Expr := .const x .nil
  discard <| modelDecls (← withCurrHeartbeats <| sourceOf {} e).src
  let s := (← withCurrHeartbeats <| sourceOf c e).src
  let base ← modelDecls s
  return match ← guaranteed {} seconds base e s with
    | .ok g => .ok (g, base)
    | .error r => .error (toString r)

/-- The class accepts the programs `xs`. -/
def strAccepts (xs : List Name) : Elab.Command.CommandElabM Unit := do
  for x in xs do
    let start ← IO.monoMsNow
    let r ← Elab.Command.liftTermElabM <| withoutModifyingEnv do
      match ← strFound x with
      | .error m => throwError "{x}: {m}"
      | .ok (g, base) =>
        unless g.written do throwError "{x}: the main term is not the user's term"
        let env ← getEnv
        let v := Middle.Inline.Hyd.Prep.hideScripts base
        let w := g.how.view base g.p.s
        let bad := g.changed.filter fun n => !accDecls.any (·.name == n) && !sameDecl env v w n
        unless bad.isEmpty do throwError "{x}: not equal to Lean's declarations by definition: {bad}"
        return s!"{x}: accepted, {g.p.P.length} declarations, {g.changed.length} in another form"
    IO.eprintln s!"{r}, {(← IO.monoMsNow) - start} ms"

end Hydropus.StrRun
