import Middle.Inline.Arity.Defs
import Middle.Inline.Hyd.Opt
import Middle.Inline.Pass.Keep

/-!
# Functions that match first and then return a function: the table

Nothing is proved about the choice of the table and nothing has to be: `arWith` is right for any table.

* `missOf`: the number of arguments that the first result misses, as a guess for all results.
* `freeC`, `onceTab`: **why a version does not do more work.** A partial application of the version does the work of the body at each application, and the
  call of `f` did it once. So a function gets a version if its body only reads fields, compares or adds numbers, branches and builds partial applications;
  or if the program does nothing with a result of `f` but apply it, once: then the body runs once for each call, as before.
* `tableOf`: the largest table whose entries satisfy `okEntry`: it starts from the first `n` candidates and takes out those that fail, until none fails. A
  function whose body has no `cases` is no candidate: `Inline/Spec` knows its result without a version (`symCall`).
* `arDs`: one step of the pass, with at most `n` versions. `Inline/Spec/Rounds.lean` makes it after each inlining.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Arity

open LcnfProof.Impure
open Middle.Inline (argVars lvVars)
open Middle.Inline.Hyd.Opt (altCode)

/-- The arguments that a returned partial application misses, for the first return that shows it. -/
partial def missOf (P : IProg) (M : Std.HashMap FVarId Nat) : Cd → Option Nat
  | .let d k => match d.value with
    | .pap f as _ => match P.arity? f with
      | some n => missOf P (M.insert d.fvarId (n - as.size)) k
      | none => missOf P M k
    | _ => missOf P M k
  | .cases cs => cs.alts.findSome? fun a => missOf P M (altCode a)
  | .return x => M[x]?
  | _ => none

partial def hasCases : Cd → Bool
  | .let _ k => hasCases k
  | .cases _ => true
  | _ => false

/-- The body builds no object with fields and does no arithmetic but `cheapOp`. -/
partial def freeC (P : IProg) : Cd → Bool
  | .let d k => (match d.value with
      | .ctor _ as _ => as.isEmpty
      | .fap f _ _ => (P.decl? f).isSome || cheapOp f
      | _ => true) && freeC P k
  | .cases cs => cs.alts.all fun a => freeC P (altCode a)
  | _ => true

/-- For a variable: the number of its uses, and the arguments of the last application of it. -/
abbrev UseTab := Std.HashMap FVarId (Nat × Nat)

/-- The uses of the variables in the code. -/
partial def uses (s : UseTab) : Cd → UseTab
  | .let d k =>
    let s := (lvVars d.value).foldl one s
    uses (match d.value with
      | .fvar f as => s.alter f fun o => some ((o.getD (0, 0)).1, as.size)
      | _ => s) k
  | .jp d k => uses (uses s d.value) k
  | .cases cs => cs.alts.foldl (fun s a => uses s (altCode a)) (one s cs.discr)
  | .jmp _ as => (argVars as).foldl one s
  | .return x => one s x
  | .uset x _ y k _ | .sset x _ _ y _ k _ => uses (one (one s x) y) k
  | _ => s
where
  one (s : UseTab) (x : FVarId) : UseTab := s.alter x fun o => let p := o.getD (0, 0); some (p.1 + 1, p.2)

/-- The functions of which a result has another use than one application to `m f` arguments or more. -/
partial def badC (s : UseTab) (m : Name → Nat) (bad : Std.HashSet Name) : Cd → Std.HashSet Name
  | .let d k => badC s m (match d.value with
      | .pap f _ _ => bad.insert f
      | .fap f _ _ => match s[d.fvarId]? with
        | none => bad
        | some (n, a) => if n == 1 && a > 0 && m f ≤ a then bad else bad.insert f
      | _ => bad) k
  | .jp d k => badC s m (badC s m bad d.value) k
  | .cases cs => cs.alts.foldl (fun b a => badC s m b (altCode a)) bad
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => badC s m bad k
  | _ => bad

partial def shrink (P : IProg) (T : Table) : Table :=
  let T' := T.filter (okEntry T P)
  if T'.length == T.length then T else shrink P T'

def tableOf (n : Nat) (root : Name) (P : IProg) (ds : Array (Decl .impure)) : Table :=
  let cand : List (Decl .impure × Bool × Entry) := ds.toList.filterMap fun d => match d.value with
    | .code b => if d.name == root || !hasCases b then none else
        (missOf P {} b).map fun m => (d, freeC P b, { fn := d.name, name := .str d.name "_ar", miss := m })
    | _ => none
  if cand.isEmpty then [] else
  let miss : Std.HashMap Name Nat := cand.foldl (fun m (_, _, e) => m.insert e.fn e.miss) {}
  let bad : Std.HashSet Name := if cand.all (·.2.1) then {} else ds.foldl (fun bad d => match d.value with
    | .code b => badC (uses {} b) (fun f => miss.getD f 0) bad b
    | _ => bad) {}
  shrink P <| List.take n <| cand.filterMap fun (_, free, e) => if free || !bad.contains e.fn then some e else none

/-- **One step of the pass** on the functions that `root` reaches, with at most `n` versions. The functions of `K` get no version. Such a function calls only
functions of `K`, so it stays as it is. -/
def arDs (K : Passes.Keep) (n : Nat) (root : Name) (pr : Middle.M4.Prims) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let P : IProg := Middle.M4.progP pr ds
  let T := (tableOf n root P (Middle.Inline.Hyd.Opt.prune root (Passes.others K ds))).take n
  if T.isEmpty then ds else arWith T P ds

end Middle.Inline.Arity
