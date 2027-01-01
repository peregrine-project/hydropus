import Middle.Inline.Hyd.Route

/-!
# What each pass does to a program: counts and times

`Route.passStats r ds` runs the list of the route `r` once more, and gives a line for each run of a pass: the size of the program, the calls of known functions, the calls of closures, the
partial applications and the allocations in the text before and after it, and the time. The counts are those of the functions that `main` needs. The run is the one of the
theorems: `watchItems` is one function for both (`watchItems_run`). Nothing is proved about the counts, and no pass reads them.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.PassB (mainName)

namespace Middle.Inline.Passes

/-- What `--verbose` counts in the text of a program. -/
structure Counts where
  size : Nat := 0
  /-- calls of a known function or operation -/
  calls : Nat := 0
  /-- calls of a variable -/
  closureCalls : Nat := 0
  /-- partial applications -/
  paps : Nat := 0
  /-- constructors with fields and partial applications: each is an object -/
  allocs : Nat := 0
  deriving BEq

partial def Counts.code (n : Counts) : Code .impure → Counts
  | .let d k => Counts.code (match d.value with
      | .fap .. => { n with calls := n.calls + 1 }
      | .fvar _ as => if as.isEmpty then n else { n with closureCalls := n.closureCalls + 1 }
      | .pap .. => { n with paps := n.paps + 1, allocs := n.allocs + 1 }
      | .ctor _ as => if as.isEmpty then n else { n with allocs := n.allocs + 1 }
      | _ => n) k
  | .jp d k => (n.code d.value).code k
  | .cases cs => cs.alts.foldl (fun n a => n.code (Hyd.Opt.altCode a)) n
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => n.code k
  | _ => n

/-- The counts of the functions that `main` needs. -/
def countsOf (ds : Ds) : Counts :=
  let ds := Hyd.Opt.prune mainName ds
  ds.foldl (fun n d => match d.value with
    | .code b => n.code b
    | _ => n) { size := Hyd.Opt.progSize ds }

/-- `a -> b`, or `a` where nothing changes. -/
def change (a b : Nat) : String := if a == b then s!"{a}" else s!"{a} -> {b}"

def Counts.line (name : String) (a b : Counts) (ms : Nat) : String :=
  s!"pass {name}: size {change a.size b.size}, calls {change a.calls b.calls}, closure calls {change a.closureCalls b.closureCalls}, " ++
    s!"partial applications {change a.paps b.paps}, allocations {change a.allocs b.allocs}, {ms} ms"

/-- A single run of a pass, with its line. -/
def watchStats (K : Keep) (p : Pass) (s : Mem) (ds : Ds) : StateT (Array String) IO (Ds × Mem) := do
  let t ← IO.monoMsNow
  let r ← IO.lazyPure fun _ => p.run K s ds
  let ms := (← IO.monoMsNow) - t
  modify (·.push (Counts.line p.name (countsOf ds) (countsOf r.1) ms))
  return r

/-- **A line for each run of a pass**, in the order of the run. `K` are the functions that stay. -/
def _root_.Middle.Inline.Hyd.Route.passStats (r : Hyd.Route) (ds : Ds) (K : Keep := {}) : IO (Array String) :=
  return (← (watchItems K (watchStats K) r.items {} ds).run #[]).2

/-- The passes of a list, with their sentences; those of a group of rounds are indented. -/
def describe (is : List Item) : String :=
  String.join (is.map fun
    | .one p => s!"{p.name}: {p.doc}\n"
    | .rounds r => s!"{r.name}: {r.doc}\n" ++ String.join (r.body.map fun p => s!"  {p.name}: {p.doc}\n"))

end Middle.Inline.Passes
