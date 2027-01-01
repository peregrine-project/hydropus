import Hydropus.NativeCopy

/-!
# A copy of compiled code under new names

`native_checks x : T := f from M` is as `native_code` (`Hydropus/NativeCopy.lean`), but the copied functions get new names, so that a file may import both `x` and
the module `M`; and the name of the machine code has a hash of the copied code (`tag`). This module is not in the library `DecNative`: the interpreter takes the
functions of that library from its shared library, which has nothing of `Hydropus/NativeCopy.lean`.
-/

set_option autoImplicit false

open Lean Hydropus.NativeCopy

namespace NativeCopy

/-- The code with the names `f n` for the functions `n` that it calls. -/
partial def rename (f : Name → Name) : IR.FnBody → IR.FnBody
  | .vdecl x t (.fap c ys) b => .vdecl x t (.fap (f c) ys) (rename f b)
  | .vdecl x t (.pap c ys) b => .vdecl x t (.pap (f c) ys) (rename f b)
  | .jdecl j xs v b => .jdecl j xs (rename f v) (rename f b)
  | .case t x ty alts => .case t x ty <| alts.map fun
    | .ctor i b => .ctor i (rename f b)
    | .default b => .default (rename f b)
  | b => if b.isTerminal then b else b.setBody (rename f b.body)

/-- The code of the function `root` of `src` and of all that it reaches outside of Lean, with new names. -/
def codeOf (src : Environment) (root : Name) : CoreM (Array IR.Decl) := do
  let (_, s) := (visit (← importModules #[{ module := `Lean }] {} (leakEnv := true)) src {} root).run {}
  unless s.failures.isEmpty do throwError "{"\n".intercalate s.failures.toList}"
  let own := s.functions.foldl (fun (m : NameSet) d => m.insert d.name) {}
  let f := fun n => if own.contains n then `NativeCopy.copy ++ n else n
  return s.functions.map fun
    | .fdecl n ps t b i => IR.Decl.fdecl (f n) ps t (rename f b) i
    | .extern n ps t e => .extern (f n) ps t e

/-- The last part of the name of the machine code: a hash of the copied code. -/
def tag (ds : Array IR.Decl) : String := s!"code{ds.foldl (fun h d => mixHash h (hash (toString d))) 7}"

/-- `native_checks x : T := f from M` makes `x` the machine code of the function `f` of the module `M`. The type is elaborated outside of all namespaces. -/
elab "native_checks " x:ident " : " t:term " := " f:ident " from " m:ident : command => Elab.Command.liftTermElabM do
  let ds ← codeOf (← importModules #[{ module := m.getId }] {} (leakEnv := true)) f.getId
  let some root := ds.back? | throwError "no code"
  let x := (← getCurrNamespace) ++ x.getId
  let n := x ++ .mkSimple (tag ds)
  let sym := Syntax.mkStrLit (getSymbolStem (← getEnv) n)
  liftCommandElabM <| Elab.Command.elabCommand (← `(command| @[extern $sym:str] opaque $(mkIdent (`_root_ ++ x)) : $t))
  for d in ds do add {} d
  let some sig ← Compiler.LCNF.getImpureSignature? x | throwError "no code for `{x}`"
  add {} (← adapt root n sig)

end NativeCopy
