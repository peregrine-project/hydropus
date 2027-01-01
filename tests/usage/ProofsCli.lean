import Lean

/-!
# Test of the shell tool: the proofs of `module` files, and axioms with the names of Lean's

Run from `proof/Middle` after `lake build hydropus`: `lake env lean ../../tests/usage/ProofsCli.lean`. The programs are in
`tests/usage/proofs`. `ImpA` is compiled into a temporary directory, and also into one without its private part.
-/

def tool : String := ".lake/build/bin/hydropus"
def dir : String := "../../tests/usage/proofs/"
def ll : List String := ["--llvm-printer", "builtin"]

/-- One call: the arguments, the exit code, texts in the output or the messages, and texts that must not be there. -/
structure Case where
  args : List String
  code : UInt32
  has : List String
  hasNot : List String := []
  /-- Without the private part of `ImpA`. -/
  bare : Bool := false

def cases : List Case := [
  -- a `sorry` and an axiom behind a theorem of an imported `module`
  ⟨["run", dir ++ "ImpB.lean", "--entry", "pImp"] ++ ll, 1, ["`sorry` is used by `impBad`"], [], false⟩,
  ⟨["exe", dir ++ "ImpB.lean", "--entry", "pImp", "-o", "/dev/null"] ++ ll, 1, ["`sorry` is used by `impBad`"], [], false⟩,
  ⟨["validate", dir ++ "ImpB.lean", "--entry", "pImp"], 1, ["`sorry` is used by `impBad`"], ["accepts their proofs"], false⟩,
  ⟨["run", dir ++ "ImpB.lean", "--entry", "pImp", "--allow-sorry"] ++ ll, 0, ["5", "axiom `sorryAx`, used by `impBad`"], ["axiom `impBad`"], false⟩,
  ⟨["run", dir ++ "ImpB.lean", "--entry", "pOwnSorry"] ++ ll, 1, ["`sorry` is used by"], [], false⟩,
  ⟨["run", dir ++ "ImpB.lean", "--entry", "pVia"] ++ ll, 0, ["7", "axiom `impOwn`, used by `impVia`"], ["axiom `impVia`"], false⟩,
  -- no theorem of the library is an axiom on which the program rests; but Lean gives it as one, and as such the proof of `2 < 3` has no value
  ⟨["run", dir ++ "ImpB.lean", "--entry", "pGood"] ++ ll, 0, ["2", "the proof `impGood` is an axiom in the program"], ["rests on"], false⟩,
  ⟨["run", dir ++ "ImpB.lean", "--entry", "pGood", "--front", "compiler"] ++ ll, 0, ["2"], ["axiom"], false⟩,
  ⟨["run", dir ++ "ImpC.lean", "--entry", "pImp"] ++ ll, 1, ["`sorry` is used by `impBad`"], [], false⟩,
  ⟨["run", dir ++ "ImpC.lean", "--entry", "pVia"] ++ ll, 0, ["axiom `impOwn`, used by `impVia`"], [], false⟩,
  -- without the file that has the proofs Lean itself refuses the import (for the message of the search see `ProofsTest.lean`)
  ⟨["run", dir ++ "ImpB.lean", "--entry", "pImp"] ++ ll, 1, ["ImpA.olean.private"], [], true⟩,
  -- a `@[csimp]` theorem that was active in a section of the imported module, public and private, from both kinds of file
  ⟨["run", dir ++ "CsB.lean", "--entry", "pUses", "--front", "compiler"] ++ ll, 1, ["`sorry` is used by `csEq`"], [], false⟩,
  ⟨["run", dir ++ "CsC.lean", "--entry", "pUses", "--front", "compiler"] ++ ll, 1, ["`sorry` is used by `csEq`"], [], false⟩,
  ⟨["run", dir ++ "CsB.lean", "--entry", "pPriv", "--front", "compiler"] ++ ll, 1, ["`sorry` is used by", "privEq"], [], false⟩,
  ⟨["run", dir ++ "CsC.lean", "--entry", "pPriv", "--front", "compiler"] ++ ll, 1, ["`sorry` is used by", "privEq"], [], false⟩,
  ⟨["run", dir ++ "CsE.lean", "--entry", "pHides", "--front", "compiler"] ++ ll, 1, ["`sorry` is used by `csEq`"], [], false⟩,
  ⟨["run", dir ++ "CsB.lean", "--entry", "pUses"] ++ ll, 0, ["2"], ["sorry"], false⟩,
  ⟨["run", dir ++ "CsC.lean", "--entry", "pPlain", "--front", "compiler"] ++ ll, 0, ["2"], ["sorry"], false⟩,
  -- a file that declares a name of the module that the tool imports
  ⟨["run", dir ++ "Clash.lean", "--entry", "pClash"] ++ ll, 0, ["7"], ["already"], false⟩,
  -- axioms with the name `propext`
  ⟨["run", dir ++ "Pre.lean", "--entry", "pOwn"] ++ ll, 0, ["axiom `propext`, which has not the statement", "used by `viaP`"], [], false⟩,
  ⟨["run", dir ++ "PreIff.lean", "--entry", "pOwn"] ++ ll, 0, ["axiom `propext`, which has not the statement", "used by `viaIff`"], [], false⟩]

def has (all w : String) : Bool := (all.splitOn w).length > 1

def check (full bare : String) (c : Case) : IO (Bool × String) := do
  let t ← IO.monoMsNow
  let o ← IO.Process.output { cmd := tool, args := c.args.toArray, env := #[("LEAN_PATH", some (if c.bare then bare else full))] }
  let all := o.stdout ++ o.stderr
  let good := o.exitCode == c.code && c.has.all (has all) && !c.hasNot.any (has all)
  let line := s!"{if good then "ok  " else "FAIL"} {(← IO.monoMsNow) - t} ms  {" ".intercalate c.args}{if c.bare then " (without the private part)" else ""}"
  return (good, if good then line else s!"{line}\n  exit code {o.exitCode}: {all.take 900}")

/-- The cases run four at a time. -/
def main : IO Unit := IO.FS.withTempDir fun tmp => do
  let (full, bare) := (tmp / "full", tmp / "bare")
  IO.FS.createDirAll full
  IO.FS.createDirAll bare
  for m in ["ImpA", "CsA", "CsD"] do
    let o ← IO.Process.output { cmd := "lean", args := #["-R", dir, "-o", (full / (m ++ ".olean")).toString, dir ++ m ++ ".lean"],
                                env := #[("LEAN_PATH", some full.toString)] }
    unless o.exitCode == 0 do throw <| IO.userError s!"{m}: {o.stdout}{o.stderr}"
  IO.println s!"files of the modules: {(← full.readDir).map (·.fileName)}"
  for f in ← full.readDir do
    unless f.fileName.endsWith ".private" do IO.FS.writeBinFile (bare / f.fileName) (← IO.FS.readBinFile f.path)
  let mut bad := 0
  let mut rest := cases
  while !rest.isEmpty do
    let jobs ← (rest.take 4).mapM fun c => IO.asTask (prio := .dedicated) (check full.toString bare.toString c)
    rest := rest.drop 4
    for j in jobs do
      let (good, l) ← IO.ofExcept j.get
      IO.println l
      unless good do bad := bad + 1
  unless bad == 0 do throw <| IO.userError s!"{bad} cases fail"

#eval main
