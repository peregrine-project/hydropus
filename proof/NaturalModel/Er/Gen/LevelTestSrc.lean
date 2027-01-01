import NaturalModel.Er.Gen.LevelSurvey
import NaturalModel.Er.Gen.InClassV
import NaturalModel.Er.Gen.MachTest

/-!
# Programs that use a definition at two patterns of zero levels

The programs of `tests/usage/Features.lean`, the 100 small programs and the benchmark programs have no such definition. The programs here
are the controls of the survey, and the tests of the present eraser: its output has one body for each definition.
-/

set_option autoImplicit false

universe u v

namespace LevelTest

/-! ## Definitions -/

def idS {α : Sort u} (a : α) : α := a
/-- Recursion at `Sort u`. -/
def iterS {α : Sort u} (f : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => f (iterS f n a)
/-- The body calls the recursion at the level of its argument: a proof at the pattern `0`, and no variable, λ, constructor or `let`. -/
def pairIter {α : Sort u} (f : α → α) (a : α) : PProd α Nat := ⟨iterS f 3 a, 3⟩
/-- Two parameters; the body is a constructor at variables. -/
def mk2 {α : Sort u} {β : Sort v} (a : α) (b : β) : PProd α β := ⟨a, b⟩
/-- The same with calls in the fields. -/
def mk2C {α : Sort u} {β : Sort v} (a : α) (b : β) : PProd α β := ⟨idS a, idS b⟩
/-- A recursion that calls itself below the definition with two patterns. -/
def recP {α : Sort u} (a : α) : Nat → PProd α Nat
  | 0 => ⟨a, 0⟩
  | n + 1 => ⟨(recP a n).1, (recP a n).2 + 2⟩
/-- A match on data with a result in `Sort u`. -/
def sel {α : Sort u} (b : Bool) (x y : α) : α := match b with | true => x | false => y
def pairSel {α : Sort u} (b : Bool) (x y : α) : PProd α Nat := ⟨sel b x y, 4⟩
/-- A recursion on data in `Sort u` whose function argument is applied to `□` at the pattern `0`. -/
def pairApp {α : Sort u} {β : Sort v} (f : α → β) (a : α) : PProd β Nat := ⟨f a, 5⟩
/-- `PUnit.{u}` is a proposition at `0` and data above. -/
def unitP : PProd PUnit.{u} Nat := ⟨PUnit.unit, 6⟩

/-! ## Programs, each with its value -/

/-- 1. A recursion through a definition at both patterns. -/
def pRec : Nat := (pairIter (· + 1) 4).1 + (pairIter id trivial).2
def pRecP : Nat := (recP 7 2).1 + (recP trivial 3).2
/-- 2. Two patterns that erase different fields of a constructor. -/
def pMk2 : Nat := (mk2 trivial 3).2 + (mk2 4 trivial).1
def pMk2C : Nat := (mk2C trivial 3).2 + (mk2C 4 trivial).1
/-- 3. A match whose branches differ only in the pattern. -/
def brM (b : Bool) : Nat := match b with
  | true => (pairIter id trivial).2
  | false => (pairIter id 1).2
def pBr : Nat := brM true + brM false
/-- More: a match in `Sort u`, a call of an unknown function, an inductive type at both patterns. -/
def pSel : Nat := (pairSel true 1 2).1 + (pairSel false trivial trivial).2
def pApp : Nat := (pairApp (· + 1) 1).1 + (pairApp (fun h : True => h) trivial).2
def pUnitP : Nat := unitP.{0}.2 + unitP.{1}.2
/-- One pattern only: the controls that count nothing. -/
def pOne : Nat := (pairIter (· + 1) 4).1 + (mk2 3 4).2

#guard pRec == 10
#guard pRecP == 13
#guard pMk2 == 7
#guard pMk2C == 7
#guard pBr == 6
#guard pSel == 5
#guard pApp == 7
#guard pUnitP == 12
#guard pOne == 11

end LevelTest

namespace NaturalModel.E4.Gen.Lvl.Test

open Lean Erasure EraseProof NaturalModel.E4.Gen GenMachTest GenWalkBuildTest

def ctx (cfg : ErasureConfig) : CoreM Ctx := do Ctx.new (← getEnv) cfg

/-- The names after the last dot, as one string. -/
def short (l : List Name) : String := " ".intercalate (l.map fun n => n.getString!)

/-- The counts of the program `n`: constants at two patterns, those where rule 2.3 fails, inductive types at both patterns. -/
def expectCounts (n : Name) (multi fail mixedKept : String) : CoreM Unit := do
  let c ← survey (← ctx cfgU) (toString n) n
  unless c.bad.isEmpty do throwError "{n}: {c.bad}"
  let r := (short c.multi, short (c.fail.map (·.1)), short c.mixedKept)
  unless r == (multi, fail, mixedKept) do throwError "{n}: {r}"

/-- **The kept instances against the class.** For a program of the class the patterns of the kept instances are the entries that the
theorems use (`srcSV`), and the constants are those that the eraser declares. -/
def agree (cfg : ErasureConfig) (n : Name) : CoreM (Option String) := do
  let cx ← ctx cfg
  let e : Expr := .const n .nil
  let W ← cx.keptOf n
  let mine := (W.list.map fun a => (a.1, patOf a.2)).eraseDups
  let .ok decls := collectDeps cx.view cfg e | return some "outside the fragment"
  -- the block of an inductive type has its constructors, which are no constants of the output
  let mineDef := mine.filter fun a => match findConst decls a.1 with
    | some (.inductInfo _) | some (.ctorInfo _) => false
    | _ => true
  let mineInd := (mine.filter fun a => isInd decls a.1).map (·.1) |>.eraseDups
  let same {α : Type} [BEq α] (l l' : List α) : Bool := l.all l'.contains && l'.all l.contains
  match erasePure cx.view cfg decls e with
  | .ok (.untyped lenv _, _) =>
    let cs := lenv.filterMap fun p => match p.2 with | .constantDecl _ => some p.1 | _ => none
    let ks := mineDef.map fun a => toKername a.1
    unless same cs ks do
      let str (l : List Kername) := (l.take 6).map fun k => k.2
      throwError "{n}: only the eraser: {str (cs.filter fun k => !ks.contains k)}; only the walk: {str (ks.filter fun k => !cs.contains k)}"
  | .error err => return some s!"no run: {err.describe}"
  match srcSV cx.view cfg decls e with
  | .error m => return some s!"not in the class: {m}"
  | .ok S =>
    unless same (keptS decls S) mineDef do throwError "{n}: other patterns: {keptS decls S} and {mineDef}"
    unless same ((S.filter fun a => isInd decls a.1).map (·.1)) mineInd do throwError "{n}: other inductive types: {mineInd}"
    return none

/-- What the present eraser does with the program `n` of value `v`. -/
def verdict (n : Name) (v : Nat) : Elab.TermElabM String := do
  let r ← try runBoth n v catch ex => pure s!"{n}: ERROR {← ex.toMessageData.toString}"
  let cls ← (fun cfg => agree cfg n) cfgU
  return s!"{r}; class: {cls.getD "in inClassV's closure"}"

end NaturalModel.E4.Gen.Lvl.Test
