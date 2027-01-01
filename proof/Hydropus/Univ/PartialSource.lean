import Hydropus.Univ.PartialTransport

/-!
# Theorems about set models, elaborated again for models with universes at some levels

`partial_transport` copies the terms of proofs. A theorem whose statement gets another premise needs another proof term, but mostly the same
text. The two commands here do this for a module:

* `partial_module X`: `partial_transport` for all declarations of the module `X`. The declarations that need a new text are skipped; the
  command prints how many.
* `partial_source X with "a" => "b" …`: reads the source text of `X`, replaces the texts `a` by `b`, and elaborates the
  declarations that have no copy yet, in the namespace `Pm`. `"a" => "b" delete "c"` also deletes the first text `c` after each place. A text
  that does not occur is an error, so is an error in a declaration. `skip c …` leaves out the declarations with these names. A declaration
  that mentions no model is left out, except with `all`.

The declarations go through the elaborator and the kernel as if the edited text stood in the file. The module imports `X`, so a change of `X`
builds it again.
-/

open Lean Elab Command Meta

namespace SetUniverses.PartialTransport

elab "partial_module" ids:(ppSpace ident)* : command => do
  for i in ids do
    let env ← getEnv
    let some idx := env.getModuleIdx? i.getId | throwErrorAt i "partial_module: no module {i.getId}"
    let ns := env.header.moduleData[idx.toNat]!.constNames.filter fun n => !n.isInternalDetail && !env.contains (pmName n)
      && !((env.find? n).any fun c => c matches .ctorInfo _ | .recInfo _)
    let (_, s) ← liftTermElabM <| (ns.forM transport).run { above := aboveOf env }
    logInfo m!"{i.getId}: {s.added} added, {s.bad.size} rejected {s.bad.map (·.1)}, {s.blocked.size - s.bad.size} depend on a rejected one"

/-- The source file of a module, above the directory of the current file. -/
def sourceOf (m : Name) : CommandElabM System.FilePath := do
  let mut d := (← IO.FS.realPath (← getFileName)).parent
  while true do
    let some p := d | break
    let f := modToFilePath p m "lean"
    if ← f.pathExists then return f
    d := p.parent
  throwError "partial_source: no source of {m}"

syntax edit := ppLine str " => " str (&" delete " str)?

def applyEdit (text a b : String) (c : Option String) : CommandElabM String := do
  let ps := text.splitOn a
  if ps.length < 2 then throwError "partial_source: the text does not occur: {a}"
  let some c := c | return b.intercalate ps
  let ps ← (ps.drop 1).mapM fun p => match p.splitOn c with
    | q :: r :: rs => return q ++ c.intercalate (r :: rs)
    | _ => throwError "partial_source: the text {c} does not occur after {a}"
  return b.intercalate ((text.splitOn a).head! :: ps)

/-- The edits for the theorems on a block, applied where they occur. In the original the environment `E₀` before a block is sound at all levels
(`HS`). Here the parts of the block `I₀` are sound at the instance `ls` of the block (`BlockSnd`), so `ls` is bound before `HS`. -/
def blockEdits : List (String × String × Option String) :=
  let ls := " {ls : Fin ι.nlevels → Level ℓ}"
  let old := "(HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)"
  let new := "(HS : BlockSnd E₀ M H₀ I₀ fun i => (ls i).eval ν)"
  [(" " ++ old ++ "\n    {n : Nat}", ls ++ " " ++ new ++ "\n    {n : Nat}", some ls),
   (old, new, none),
   ("(HS : HeadSound E M H us)", "(HS : BlockSnd E M H I us)", none),
   ("(HS _) hctx₀\n      ((hI₀.ctors s c).recursive f).tele", "(HS.recs s c f) hctx₀\n      ((hI₀.ctors s c).recursive f).tele", none),
   ("(HS _) hpar₀\n      ((hI₀.ctors s c).ordinaryTeleAux _ le_rfl)",
    "(HS.fields s c _ le_rfl) hpar₀\n      ((hI₀.ctors s c).ordinaryTeleAux _ le_rfl)", none),
   ("(HS _) hpar₀ (hI₀.indices s)", "(HS.indices s) hpar₀ (hI₀.indices s)", none),
   ("(HS _)", "HS", none),
   (" (hok : BlockOK S R E H η) {n : Nat}", ls ++ " (hok : BlockOK S R E H η fun i => (ls i).eval ν) {n : Nat}", some ls),
   ("(hok : BlockOK S (recrVal S) E H η) {n : Nat}",
    "{ls : Fin ι.nlevels → Level ℓ} (hok : BlockOK S (recrVal S) E H η fun i => (ls i).eval ν) {n : Nat}", some ls)]

/-- The name of the declaration of a command. -/
partial def declOf? (s : Syntax) : Option Name :=
  if s.getKind == ``Parser.Command.declId then some s[0].getId
  else s.getArgs.findSome? declOf?

/-- Elaborates a command, without information for the editor. -/
def elabQuiet (cmd : Syntax) : CommandElabM Unit := do
  let trees ← getInfoState
  elabCommandTopLevel cmd
  modify ({ · with infoState := trees })

syntax skipNames := &" skip" ident+

elab "partial_source" m:ident all?:(&" all")? skips:(skipNames)? " with" es:edit* : command => do
  let mut text ← IO.FS.readFile (← sourceOf m.getId)
  for e in es do
    let `(edit| $a:str => $b:str $[delete $c:str]?) := e | throwUnsupportedSyntax
    text ← applyEdit text a.getString b.getString (c.map (·.getString))
  for (a, b, c) in blockEdits do if (text.splitOn a).length > 1 then text ← applyEdit text a b c
  -- the section for the whole file
  text := text.replace "@[expose] public section" ""
  let mut skip : Array Name := #[]
  if let some s := skips then
    for x in s.raw.topDown do if x.isIdent then skip := skip.push x.getId
  let ictx := Parser.mkInputContext text m.getId.toString
  let (_, st₀, _) ← Parser.parseHeader ictx
  let old := (← get).messages
  let added ← withReader ({ · with fileName := ictx.fileName, fileMap := ictx.fileMap }) do
    let mut st := st₀
    let mut added := 0
    elabCommand (← `(namespace $(mkIdent `Pm)))
    while true do
      let scope := (← getScope)
      let (cmd, st', msgs) := Parser.parseCommand ictx { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } st {}
      st := st'
      if msgs.hasErrors then throwError "partial_source: {← msgs.toList.mapM (·.toString)}"
      if Parser.isTerminalCommand cmd then break
      -- the current file can have declared the universe
      if cmd.getKind == ``Parser.Command.universe && cmd[1].getArgs.all fun u => scope.levelNames.contains u.getId then continue
      if let some n := declOf? cmd then
        let env ← getEnv
        let new := scope.currNamespace ++ n
        if skip.contains n || env.contains new then continue
        -- a declaration that mentions no model needs no copy
        let old := new.replacePrefix `Pm .anonymous
        if all?.isNone && env.contains old then
          if !(← liftTermElabM <| (depends old).run' { above := aboveOf env }) then continue
        added := added + 1
      modify ({ · with messages := {} })
      elabQuiet cmd
      -- the declarations without a copy are found in the original namespace
      if cmd.getKind == ``Parser.Command.namespace then
        elabCommand (← `(open $(mkIdent (`_root_ ++ (← getCurrNamespace).replacePrefix `Pm .anonymous)):ident))
      let bad := (← get).messages.toList.filter (·.severity == .error)
      if !bad.isEmpty then
        let ms ← bad.mapM (·.toString)
        modify ({ · with messages := old })
        throwError "partial_source: {declOf? cmd}\n{"\n".intercalate ms}"
    elabCommand (← `(end $(mkIdent `Pm)))
    return added
  modify ({ · with messages := old })
  logInfo m!"{m.getId}: {added} declarations elaborated"

/-- `partial_both X …`: for each module, `partial_module`, and then `partial_source` for the rest, with the edits for blocks only. -/
elab "partial_both" ids:(ppSpace ident)* : command => do
  for i in ids do
    elabCommand (← `(partial_module $i))
    elabCommand (← `(partial_source $i with))

end SetUniverses.PartialTransport
