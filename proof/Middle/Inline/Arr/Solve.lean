import Middle.Inline.Arr.Table

/-!
# A faster search for the flow table

`solveF` computes the table of pure-veir's `Fl.solveA`. It starts from the same instances and has the same demands (`Fl.genC`), with two changes: the
declarations are in a hash map, and the demands of an instance see what the instances before it have added in the same round. The rounds go through the
instances forwards and backwards, since values flow to callees and results to callers. Between two rounds the instances that added something are visited with the
new values only (`stepsF`).

No theorem speaks of this file: `Fl.flowA` checks the table.
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.ArrFront PureVeir.Proof.ArrFront.Fl
open PureVeir.Proof.RcRlink (callsM reach instN)

namespace Middle.Inline.Arr

abbrev TabM := Std.HashMap Tg (List It)

/-- The program with its declarations in a hash map. The first one of a name counts. -/
def progM (ds : List (Decl .impure)) : IProg :=
  let m : Std.HashMap Name (Decl .impure) := ds.foldl (fun m d => m.insertIfNew d.name d) {}
  { progS ds with decl? := fun f => m.get? f }

deriving instance Hashable for It

/-- The state of the search: the table, its pairs as a set, and the values that are new since the last step. -/
structure SolS where
  tab : TabM
  seen : Std.HashSet (Tg × It)
  new : TabM := {}

/-- The demand `q`. The flag says that something is new. -/
def SolS.add (r : SolS × Bool) (q : Tg × It) : SolS × Bool :=
  if q.1 = .bad || r.1.seen.contains q then r else
    let ⟨tab, seen, new⟩ := r.1
    (⟨tab.insert q.1 (q.2 :: tab.getD q.1 []), seen.insert q, new.insert q.1 (q.2 :: new.getD q.1 [])⟩, true)

/-- The table for one step: of a target with new values only these; of a target of `old`, whose values went through earlier steps, nothing if it has more
than 16; of each other target all. -/
def SolS.view (δ : TabM) (old : Std.HashSet Tg) (tab : TabM) : Tg → List It := fun t => match δ[t]? with
  | some l => l
  | none => let l := tabM tab t; if old.contains t && !(l.drop 16).isEmpty then [] else l

/-- The demands of one instance, for the new values `δ`. -/
def visit (P : IProg) (fuel : Nat) (δ : TabM) (old : Std.HashSet Tg) (q : Name × Code .impure) (s : SolS) : SolS × Bool :=
  let G := genC P (SolS.view δ old s.tab) q.1 fuel [] q.2
  G.foldl SolS.add (s, false)

/-- Steps over the instances of the list, for the new values only, until none is left. A list of `n` cells goes one cell at each step through the function that
reads it; a round over the whole program for each cell takes quadratic time, and cubic with the sets as lists. An instance that adds nothing in four steps
leaves the list. -/
def stepsF (P : IProg) (fuel : Nat) : Nat → List ((Name × Code .impure) × Nat) → Std.HashSet Tg → SolS → SolS
  | 0, _, _, s => s
  | n + 1, is, old, s =>
    if is.isEmpty || s.new.isEmpty then s else
    let ⟨tab, seen, δ⟩ := s
    let r := is.foldl (fun (r : SolS × List ((Name × Code .impure) × Nat)) q =>
      let (s, b) := visit P fuel δ old q.1 r.1
      (s, if b then (q.1, 0) :: r.2 else if q.2 < 3 then (q.1, q.2 + 1) :: r.2 else r.2)) (⟨tab, seen, {}⟩, [])
    stepsF P fuel n r.2 (δ.fold (fun o t _ => o.insert t) old) r.1

/-- Rounds over all instances with the whole table, with `stepsF` between them. A step can miss a demand that depends on two new values; the next round finds
it. The end is a round that adds nothing. -/
def roundsF (P : IProg) (fuel : Nat) : Nat → List (Name × Code .impure) → SolS → TabM
  | 0, _, s => s.tab
  | n + 1, is, s =>
    let r := is.foldl (fun (r : SolS × List ((Name × Code .impure) × Nat)) q =>
      let (s, b) := visit P fuel {} {} q r.1
      (s, if b then (q, 0) :: r.2 else r.2)) ({ s with new := {} }, [])
    if r.2.isEmpty then r.1.tab else roundsF P fuel n is.reverse (stepsF P fuel 1000000 r.2 {} r.1)

/-- The contexts: the numbers of the lists of calls. The empty list has the number 0. -/
structure CtxS where
  nums : Std.HashMap (List Name) Nat := {}
  seen : Std.HashSet Name := {}
  tab : TabM := {}

/-- The instances from the work list `w` of functions with their contexts. The context of a call is the list of the last `k` calls that lead to it; a call
within a group of functions that call each other has the context of the caller. After `lim` contexts a call has the instance with the name of the
function. -/
def instsK (k lim : Nat) (m : Std.HashMap Name (List (FVarId × Name))) (rs : Std.HashMap Name (Std.HashSet Name)) :
    Nat → List (Name × List Name) → CtxS → CtxS
  | 0, _, s => s
  | _, [], s => s
  | n + 1, (g, c) :: w, s =>
    let i := instN g (s.nums.getD c 0)
    if s.seen.contains i then instsK k lim m rs n w s else
    let s := { s with
      seen := s.seen.insert i
      tab := (s.tab.insert (.base i) [.clo g 0]).insert .insts (.clo i 0 :: s.tab.getD .insts []) }
    let (w', s) := (m.getD g []).foldl (fun (r : List (Name × List Name) × CtxS) q =>
      let c' : List Name := if !(m.contains q.2) then [] else if (rs.getD q.2 {}).contains g then c else (q.1.name :: c).take k
      let s := r.2
      let s := if c'.isEmpty || s.nums.contains c' || s.nums.size ≥ lim then s else { s with nums := s.nums.insert c' (s.nums.size + 1) }
      ((q.2, c') :: r.1, { s with tab := s.tab.insert (.site i q.1) [.clo (instN q.2 (s.nums.getD c' 0)) 0] })) ([], s)
    instsK k lim m rs n (w' ++ w) s

/-- **The table** for the main function `root`, with an instance of a function for each list of the last `k` calls that lead to it. With `k = 0` every
function has one instance. -/
def solveF (k fuel : Nat) (root : Name) (ds : List (Decl .impure)) (n : Nat) : TabM :=
  let m := callsM fuel ds
  let rs := ds.foldl (fun (r : Std.HashMap Name (Std.HashSet Name)) d => r.insert d.name (reach m 1000000 [d.name] {})) {}
  let t := (instsK k 4000 m rs 1000000 [(root, [])] {}).tab
  let P := progM ds
  let is := (t.getD .insts []).filterMap fun
    | .clo i _ => match P.decl? (fnOf (tabM t) i) with
      | some d => match d.value with
        | .code b => some (i, b)
        | .extern _ => none
      | none => none
    | _ => none
  roundsF P fuel n is ⟨t, t.fold (fun s x l => l.foldl (fun s i => s.insert (x, i)) s) {}, {}⟩

/-- The variables that a code binds. -/
partial def binders (acc : List FVarId) : Code .impure → List FVarId
  | .let d k => binders (d.fvarId :: acc) k
  | .jp (.mk x _ ps _ v) k => binders (binders (x :: ps.toList.map (·.fvarId) ++ acc) v) k
  | .cases cs => cs.alts.foldl (fun acc a => binders acc a.getCode) acc
  | _ => acc

/-- Does a declaration bind a variable twice on one path or in two branches? -/
def dupVars (ds : Array (Decl .impure)) : Bool := ds.any fun d => match d.value with
  | .code b =>
    let l := binders (d.params.toList.map (·.fvarId)) b
    let s : Std.HashSet Name := l.foldl (fun s x => s.insert x.name) {}
    s.size != l.length
  | .extern _ => false

end Middle.Inline.Arr
