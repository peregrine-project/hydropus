import Hydropus.IO.ClassBuilt

/-!
# The modules that prove the class of a program

`#class_modules d := c from e := b` prints two modules that prove that the constant `c` is in the class (`d_class_built`), with `pair` at the end for a selector and `nat` for a closed number.
It needs the stored data `d.model` and the source `dU` of `c`, and the theorems of `#env_built eE` for the constant `b`. It looks for the oldest declarations that
the two programs have in common; the environment of these is taken from `b`, so the kernel checks only the other declarations of `c`.
-/

set_option autoImplicit false

open Lean Elab Command EraseProof Middle.E2E.EnvSteps

namespace Hydropus.IO.Instance

/-- The programs without their first `m` heads, for each `m`, as names. -/
def headNames (c : TSyntax `ident) : CommandElabM (List (List Name)) := do
  match litsQ 300 1000 (← modelOf c) with
  | .ok (ls, _) => return ls.map fun (Q, _) => Q.map (·.name)
  | .error e => throwErrorAt c "the environment is refused: {e}"

elab "#class_modules " d:ident " := " c:ident " from " e:ident " := " b:ident p:(&" pair")? q:(&" nat")? : command => do
  let (ps, qs) := (← headNames c, ← headNames b)
  let some (m, n) := ps.zipIdx.findSome? fun (P, m) => (qs.findIdx? (· == P)).map fun n => (m, n) | throwErrorAt c "no common declarations"
  let env ← getEnv
  let ns ← getCurrNamespace
  let file := fun (x : Name) => ((env.getModuleIdxFor? (ns ++ x)).map fun i => env.header.moduleNames[i.toNat]!).getD (.mkSimple s!"the module of {x}")
  let (d, e, M) := (d.getId, e.getId, d.getId.toString.capitalize)
  let text := fun (imports : List Name) (doc : String) (cs : List String) => "\n".intercalate <|
    imports.map (s!"import {·}") ++ ["", s!"/-! # The class of `{c.getId}`{doc} -/", "", s!"namespace {ns}", ""] ++ cs ++ ["", s!"end {ns}"]
  let imports := [file (d ++ `model), file (e.appendAfter "E" ++ .mkSimple s!"b{n}")]
  let cs := [s!"#class_lits {d}E := {c.getId}", s!"#env_shared {d}E {m} := {e}E {n}", s!"#env_built {d}E {m} 0", s!"#class_ops {d}"]
  let last := s!"#class_built {d}" ++ (if p.isSome then " pair" else if q.isSome then " nat" else "")
  logInfo (s!"{M}Ops.lean:\n" ++ text imports ": the environment, from that of an older program" cs)
  logInfo (s!"{M}Class.lean:\n" ++ text (.cons (.str `Hydropus.IO s!"{M}Ops") .nil) ", from checks at the literal of its environment" (.cons last .nil))

end Hydropus.IO.Instance
