import Hydropus.Univ.ProgCmd

/-!
# The modules that certify a program

`#prog_modules x := c, i keep (f, …) to M` writes the modules `M…` that prove that the constant `c : Nat` is the number `i` and that its compiled module returns `i`
(`x_end`, see `ProgCmd.lean`). It runs in the directory of the package. The modules are a chain, so that one of them is built at a time:

* `MLits`: the data; `MEnv…`: the environment, and in parts the typing of each long proof; `MOps`, `MClass`: the class.
* `MCert`: the certificates; `MCertM…`: their pieces; `MIs`: the pieces together; `MEnd`: the end theorem.

The command is not in a module of the library, since it writes files. For `down .zero` it was, in a file that imports `Down.lean` and this module:
`#prog_modules dn := downZero, 0 keep (down) to Hydropus.Univ.Down`, in the namespace `Hydropus.Univ.Down`.
-/

set_option autoImplicit false

open Lean Elab Command EraseProof EraseProof.ProgModel EraseProof.ProgModel.Gen NaturalModel.E4.Gen Middle.E2E.EnvSteps

namespace Hydropus.Univ.Prog

/-- The heads that one module takes, and the rule instances. -/
def headsMax : ℕ := 18
def stepsMax : ℕ := 480
/-- A proof with more subterms is typed in parts with at most `partMax` subterms each; the parts are cut again at `cutMin`. -/
def partMax : ℕ := 1000
def cutMin : ℕ := 600

/-- The nodes at which the parts of a proof begin, as `cutInf` names them. -/
partial def cutNodes {ζ : Metalean.Sigs} {l n : ℕ} (x : String) (e : Metalean.Expr ζ l n) : List (String × ℕ) :=
  let k := Steps.nodes e
  if k ≤ partMax then .cons (x, k) .nil else match e with
  | .app f a => cutNodes (x ++ "_f") f ++ cutNodes (x ++ "_a") a
  | .lam _ b => cutNodes (x ++ "_b") b
  | .letE _ v b => cutNodes (x ++ "_L") (b.inst v)
  | _ => .cons (x, k) .nil

/-- The modules for the environment of `P`: for each the commands. `b` counts the heads. -/
def envCmds (x c : String) (P : List ConstantInfo) : Except String (List String) := do
  let (ls, _) ← litsQ 300 1000 P
  let progs := (ls.map (·.1)).toArray
  let t := progs.size - 1
  let mut out := #[]
  let mut a := t
  for m in (List.range t).reverse do
    let parts ← match progs[m]! with
      | .thmInfo v :: P => do
        let g ← buildEnvQ 300 1000 P
        let some ⟨e, _⟩ := trAny g.E g.B g.hwf 300 300 v.levelParams v.value | throw s!"{v.name}: proof not translated"
        pure (if Steps.nodes e ≤ partMax then .nil else (cutNodes "" e).filter (cutMin < ·.2))
      | _ => pure .nil
    if parts.isEmpty then
      if a - m = headsMax || m = 0 then
        out := out.push s!"#env_built {x}E {a} {m}"
        a := m
    else
      if m + 1 < a then out := out.push s!"#env_built {x}E {a} {m + 1}"
      for (p, _) in parts do out := out.push s!"#prog_cut {x} := {c}, {m}, {cutMin} at \"{p}\""
      let rfls := " ".intercalate (List.replicate 5 "(by kernel_rfl)")
      out := out.push <| s!"#prog_cut {x} := {c}, {m}, {cutMin} at \"\"\n\ntheorem {x}E.b{m} : Middle.E2E.EnvSteps.BuiltAt 300 {t - m} {x}E.tl{m} {x}E.at{m} :=\n" ++
        s!"  Middle.E2E.EnvSteps.built_thmOf {x}E.b{m + 1} {rfls}\n    (Middle.E2E.EnvSteps.typed_of_inf {x}E.prf{m}_inf (by kernel_rfl) fun _ => by kernel_rfl)"
      a := m
  return out.toList

/-- The commands for the pieces, with at most `stepsMax` rule instances in a module. -/
def checkCmds (cs : Array (Name × Array ℕ)) : List String := Id.run do
  let mut (out, now, w) := (#[], #[], 0)
  for (x, ps) in cs do
    let mut a := 0
    for (n, i) in ps.toList.zipIdx do
      if stepsMax < w + n then
        if a < i then now := now.push s!"#pieces_check {x} {a} {i}"
        out := out.push ("\n".intercalate now.toList)
        (a, now, w) := (i, #[], 0)
      w := w + n
    now := now.push s!"#pieces_check {x} {a} {ps.size}"
  return (out.push ("\n".intercalate now.toList)).toList

elab "#prog_modules " x:ident " := " c:ident ", " i:num k:progKeep &" to " M:ident : command => do
  let (keep, add) ← keepOf k
  let ns ← getCurrNamespace
  let some mod := (← getEnv).getModuleIdxFor? (← liftCoreM <| realizeGlobalConstNoOverload c) | throwErrorAt c "the program is not in a module"
  let old ← getEnv
  let mod := old.header.moduleNames[mod.toNat]!
  let (x', c') := (x.getId.toString, c.getId.toString)
  let env ← match envCmds x' c' (progP (← liftTermElabM <| progData c).2) with
    | .ok l => pure l
    | .error m => throwErrorAt c "the environment is refused: {m}"
  -- the certificates, for the sizes of their pieces
  elabCommand (← `(#prog_data $x := $c))
  if (← get).messages.hasErrors then return
  let sizes ← liftTermElabM <| addCert (ns ++ x.getId) c i.getNat keep add
  setEnv old
  let part := fun (s doc : String) (l : List String) => l.zipIdx.map fun (t, n) => (s!"{s}{n + 1}", s!"{doc}, part {n + 1}", t)
  let keeps := "(" ++ ", ".intercalate (keep.map toString) ++ ")" ++ (if add then " add" else "")
  let mods : List (String × String × String) := .cons ("Lits", "the source, the declarations and the literals of the environment", s!"#prog_data {x'} := {c'}") <|
    part "Env" "the environment" env ++ .cons ("Ops", "the operations on `Nat`", s!"#class_ops {x'}") (
    .cons ("Class", "the program is in the class", s!"#class_built {x'} nat") <|
    .cons ("Cert", "the certificates", s!"#prog_cert {x'} := {c'}, {i.getNat} keep {keeps}") <|
    part "CertM" "the pieces of the certificates" (checkCmds sizes) ++ .cons ("Is", s!"it is {i.getNat}, and its erasure has derivations", s!"#prog_is {x'}, {i.getNat}")
    (.cons ("End", s!"its compiled module returns {i.getNat}", s!"#prog_end {x'}, {i.getNat}") .nil))
  let file := fun (s : String) => System.FilePath.mk <| "../" ++ "/".intercalate (M.getId.components.map toString) ++ s ++ ".lean"
  let mut last : List Name := .cons mod (.cons `Hydropus.Univ.ProgCmd .nil)
  for (s, doc, t) in mods do
    let imports := "\n".intercalate (last.map (s!"import {·}"))
    IO.FS.writeFile (file s) s!"{imports}\n\n/-! # `{c'}`: {doc}. Written by `#prog_modules`. -/\n\nset_option Elab.async false\n\nnamespace {ns}\n\n{t}\n\nend {ns}\n"
    last := .cons (M.getId.appendAfter s) .nil
  logInfo m!"{mods.map (·.1)}"

end Hydropus.Univ.Prog
