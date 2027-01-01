import Middle.Inline.Hyd.Fast.SpecEnv
import Middle.Inline.Hyd.Opt
import Middle.Inline.Pass.Keep

/-!
# Specialisation on function arguments: the table of copies

`tableOf o root P ds` finds the calls and the partial applications with known arguments and asks for a copy for each form, also for those in the copies.
**Nothing is proved about the choice and nothing has to be**: `specWith` is right for any table. What is proved is the number: the pass
takes the first `o.maxCopies` entries (`specDs`).

**The rule.** Let the code apply a function `f` to some or all of its arguments. This place gets a copy of `f` if `f` uses a known function there:

1. a part of an argument is known to be a partial application, and `f` applies this part, or passes it on to a function that applies it (`usesFix`). The part is found by
   projections from the argument: of an instance, only the operations that `f` uses count, and only they are written in the form.
2. The form is not a grown form. It is grown if this place is in a copy (or in a copy of a copy, …) that was made of the same `f` for a form that is **embedded** in the
   new one: the old form is the new one with some nodes left out; an open place is embedded only in an open place, so a copy may still ask for a copy that knows one
   argument more. It is also grown if `f` itself is a copy that was made for a partial application with an open place, and the new form of the same argument contains that
   one again: a call from outside would unroll the loop once in each round. Then the pass tries the form in which no function occurs below itself or again (`cut`), so that
   the copy calls itself.
3. There is room: the bodies of all copies have together at most `o.grow + o.growBy * s` operations, where `s` is the size of the program before the first round.

The known values are in the persistent map of `Hyd/Fast/SpecEnv.lean`, so a round takes almost linear time in the length of the bodies.

There is no bound on the size of `f` alone, nor on the number of copies of one function. A form has at most `maxForm` nodes; above that, the form with `cut` is tried.

**Why rule 2 is there also for closed instances.** The closed instances that a program asks for need not be finitely many: a function `grow [Key α] : Nat → α → Nat` that
calls `grow n (x, x)` asks for the instances of `Key` at `Nat`, `Nat × Nat`, `(Nat × Nat) × (Nat × Nat)`, …. In every infinite sequence of forms over finitely many names one form is embedded in a later one (Kruskal; a node counts with the
positions of its open places), so rule 2 ends every
chain of copies of copies. Rule 3 bounds what is made before that.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Spec

open LcnfProof.Impure
open Middle.Inline.Hyd.Fast (PM)
open Middle.Inline.Hyd.Fast.SpecH (KtF Look resL callOfL papOfL bindF)
open Middle.Inline.Hyd.Opt (altCode size progSize)

structure Opts where
  /-- the number of copies in a round, and the number of versions with all parameters (`Middle/Inline/Arity`) -/
  maxCopies : Nat := 256
  /-- the size that the copies of all rounds may have, for any program -/
  grow : Nat := 1000
  /-- the same, for each operation of the program -/
  growBy : Nat := 4
  deriving Inhabited

mutual
partial def Pat.key : Pat → String
  | .any => "*"
  | .pap f ps => s!"({f}{keys ps})"
  | .ctor i ps => s!"[{i.name}{keys ps}]"
partial def keys (ps : List Pat) : String := String.join (ps.map fun p => " " ++ p.key)
end

partial def Pat.size : Pat → Nat
  | .any => 0
  | .pap _ ps | .ctor _ ps => ps.foldl (fun n p => n + p.size) 1

/-- A partial application occurs in the form. -/
partial def Pat.hasPap : Pat → Bool
  | .any => false
  | .pap _ _ => true
  | .ctor _ ps => ps.any Pat.hasPap

/-- The number of open places. -/
partial def Pat.holes : Pat → Nat
  | .any => 1
  | .pap _ ps | .ctor _ ps => (ps.map Pat.holes).sum

/-- The functions of the partial applications in the form. -/
partial def Pat.fns : Pat → List Name
  | .any => []
  | .pap f ps => f :: ps.flatMap Pat.fns
  | .ctor _ ps => ps.flatMap Pat.fns

/-! ## The parts of the parameters that are applied -/

/-- A part of a value: the projections that lead to it, the first one first; with `all`, also all parts of that part. -/
structure Path where
  steps : List Nat := []
  all : Bool := false
  deriving BEq, Inhabited

/-- The number of projections that are followed. An operation of `Functor` in an instance of `Monad` has three. -/
def maxPath : Nat := 6
/-- The number of paths that are kept for a variable. In a value of a recursive type there are exponentially many parts. -/
def maxPaths : Nat := 32

/-- `q` contains the part `p`. -/
def Path.covers (q p : Path) : Bool := if q.all then q.steps.isPrefixOf p.steps else q == p

/-- The first `n` projections, with all that is below. -/
def Path.cut (n : Nat) (p : Path) : Path := if p.steps.length ≤ n then p else { steps := p.steps.take n, all := true }

def insertPath (l : List Path) (p : Path) : List Path := if l.any (·.covers p) then l else p :: l.filter (!p.covers ·)

/-- One path more. If there are too many, all are cut, shorter and shorter: the parts that are kept only grow, so `usesFix` ends. -/
def addPath (l : List Path) (p : Path) : List Path :=
  let l := insertPath l (p.cut maxPath)
  if l.length ≤ maxPaths then l else (List.range maxPath).foldl (fun l i =>
    if l.length ≤ maxPaths then l else (l.map (Path.cut (maxPath - 1 - i))).foldl insertPath []) l

/-- For the parameters of the functions, the parts that are applied. -/
abbrev Uses := Std.HashMap (Name × Nat) (List Path)
abbrev VUse := Std.HashMap FVarId (List Path)

def addPaths (s : VUse) (x : FVarId) (ps : List Path) : VUse := if ps.isEmpty then s else s.insert x (ps.foldl addPath (s.getD x []))

/-- The parts `q i` of the argument `i`. -/
def addArgs (q : Nat → List Path) (as : Array Ar) (s : VUse) : VUse :=
  as.toList.zipIdx.foldl (fun s (a, i) => match a with
    | .fvar x => addPaths s x (q i)
    | _ => s) s

/-- The parts of the field `i`. -/
def under (i : Nat) (ps : List Path) : List Path := ps.filterMap fun p => match p.steps with
  | j :: l => if i == j then some { p with steps := l } else none
  | [] => if p.all then some p else none

/-- The parts of both; the smaller table goes into the larger one, so that a chain of join points does not copy the table of the rest at each of them. -/
def joinUse (s t : VUse) : VUse := if s.size < t.size then s.fold addPaths t else t.fold addPaths s

/-- The parts of the variables that the code applies, or passes to a function that applies them. `J`: those of the parameters of the join points. -/
partial def used (U : Uses) (J : PM FVarId (Array (List Path))) : Cd → VUse
  | .let d k =>
    let s := used U J k
    let ps := s.getD d.fvarId []
    match d.value with
    | .fvar f as => if as.isEmpty then addPaths s f ps else addPaths s f [{}]
    | .oproj i x _ => addPaths s x (ps.map fun p => { p with steps := i :: p.steps })
    | .fap f as _ | .pap f as _ => addArgs (fun i => U.getD (f, i) []) as s
    | .ctor _ as _ => addArgs (fun i => under i ps) as s
    | _ => s
  | .jp d k =>
    let s := used U J d.value
    joinUse s (used U (J.insert d.fvarId (d.params.map fun p => s.getD p.fvarId [])) k)
  | .jmp j as => match J.get j with
    | some m => addArgs (fun i => m.getD i []) as {}
    | none => {}
  | .cases cs => cs.alts.foldl (fun s a => joinUse s (used U J (altCode a))) {}
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => used U J k
  | _ => {}

partial def usesFix (ds : Array (Decl .impure)) (U : Uses) : Uses :=
  let r : Uses × Bool := ds.foldl (fun ((V, ch) : Uses × Bool) d => match d.value with
    | .code b =>
      let s := used V {} b
      d.params.toList.zipIdx.foldl (fun (V, ch) (p, i) =>
        let old := V.getD (d.name, i) []
        let new := (s.getD p.fvarId []).filter fun p => !old.any (·.covers p)
        if new.isEmpty then (V, ch) else (V.insert (d.name, i) (new.foldl addPath old), true)) (V, ch)
    | _ => (V, ch)) (U, false)
  if r.2 then usesFix ds r.1 else r.1

/-! ## Forms and the places that ask for them -/

/-- The number of nodes of the forms of one place. -/
def maxForm : Nat := 200

/-- The form of `t`, of which the function applies the parts `ps`. The other parts are open. If `t` is no argument, an open place cannot stand for it, so its form is
written out in any case. The state is the number of nodes that are left; `none`: there are more. `cut`: no function is written below itself, nor one of `seen`. -/
partial def patM (U : Uses) (base : Name → Name) (K : Look) (cut : Bool) (seen : List Name) (ps : List Path) (t : KT) : StateT Nat Option Pat := do
  let open' := match t with
    | .var _ => true
    | _ => false
  if open' && ps.isEmpty then return .any
  if (← get) == 0 then failure
  modify (· - 1)
  match resL K t with
  | .pap h ts =>
    if open' && (!ps.any (·.steps.isEmpty) || cut && seen.contains (base h)) then return .any
    return .pap h (← ts.zipIdx.mapM fun (t, i) => patM U base K cut (base h :: seen) (U.getD (h, i) []) t)
  | .ctor i ts =>
    let p := Pat.ctor i (← ts.zipIdx.mapM fun (t, j) => patM U base K cut seen (under j ps) t)
    return if open' && !p.hasPap then .any else p
  | .var _ => return .any

def formsOf (U : Uses) (base : Name → Name) (K : Look) (cut : Bool) (seen : List Name) (f : Name) (ts : List KT) : Option (List Pat) :=
  ((ts.zipIdx.mapM fun (t, i) => patM U base K cut seen (U.getD (f, i) []) t : StateT Nat Option (List Pat)).run maxForm).map (·.1)

/-- The places with known arguments, in the order of the code, with the forms by `form`. The arguments that a partial application misses are open. -/
partial def demands (form : Look → Name → List KT → Option (List Pat)) (P : IProg) (K : KtF) : Cd → List (Name × List Pat)
  | .let d k =>
    let l := demands form P (bindF P K d.fvarId d.value) k
    let ask (f : Name) (ts : List KT) (miss : Nat) := match form K.T.get f ts with
      | some ps => if ps.any Pat.hasPap then (f, ps ++ List.replicate miss .any) :: l else l
      | none => l
    match callOfL P K.T.get d.value with
    -- the result of a function that only builds closures is known without a copy
    | some (f, ts) => if (symCall P f ts).isSome then l else ask f ts 0
    | none => match papOfL P K.T.get d.value with
      | some (f, ts) => ask f ts ((P.arity? f).getD 0 - ts.length)
      | none => l
  | .jp d k => demands form P (K.killAll (d.params.toList.map (·.fvarId))) d.value ++ demands form P (K.kill d.fvarId) k
  | .cases cs => cs.alts.toList.flatMap fun a => demands form P K (altCode a)
  | .uset x _ _ k _ | .sset x _ _ _ _ k _ => demands form P (K.kill x) k
  | _ => []

/-! ## Grown forms -/

mutual
/-- `p` is embedded in `q`: `q` with some nodes left out is `p`. With `opn`, an open place of `p` may be any part of `q`; without, it is an open place of `q`.
The state is a number of steps; when they are used up the answer is yes, which only means that the form with `cut` is tried. -/
partial def emb (opn : Bool) (p q : Pat) : StateM Nat Bool := do
  if (← get) == 0 then return true
  modify (· - 1)
  let here ← match p, q with
    | .any, .any => return true
    | .any, _ => return opn
    | .pap f ps, .pap g qs => if f == g then embs opn ps qs else pure false
    | .ctor i ps, .ctor j qs => if i.name == j.name then embs opn ps qs else pure false
    | _, _ => pure false
  if here then return true
  match q with
  | .any => return false
  | .pap _ qs | .ctor _ qs => qs.anyM (emb opn p)
partial def embs (opn : Bool) (ps qs : List Pat) : StateM Nat Bool :=
  if ps.length == qs.length then (ps.zip qs).allM fun (p, q) => emb opn p q else return false
end

/-- The forms `ps` with the forms `qs` in the open places. The second list: what is left of `qs`. -/
partial def fill : List Pat → List Pat → List Pat × List Pat
  | [], qs => ([], qs)
  | p :: ps, qs =>
    let (p', qs) := match p with
      | .any => (qs.headD .any, qs.tail)
      | .pap f l => let r := fill l qs; (.pap f r.1, r.2)
      | .ctor i l => let r := fill l qs; (.ctor i r.1, r.2)
    let r := fill ps qs
    (p' :: r.1, r.2)

/-! ## The table -/

/-- What the pass remembers. The first two fields are of one round, the others of all rounds. -/
structure St where
  T : Array Entry := #[]
  seen : Std.HashSet String := {}
  count : Std.HashMap Name Nat := {}
  /-- for a copy: the function that it is a copy of, not a copy itself, with the forms -/
  org : Std.HashMap Name (Name × List Pat) := {}
  /-- for a copy: those of itself and of the copies that its place was in -/
  anc : Std.HashMap Name (List (Name × List Pat)) := {}
  /-- for a copy: the functions whose partial applications it was made for -/
  fns : Std.HashMap Name (List Name) := {}
  /-- the size that copies may still have; `none` before the first round -/
  left : Option Nat := none

/-- The function that `f` is a copy of. -/
def St.base (s : St) (f : Name) : Name := match s.org[f]? with
  | some (g, _) => g
  | none => f

/-- The form in which no copy occurs: a partial application of a copy is written as that of the function. -/
partial def St.norm (s : St) : Pat → Pat
  | .any => .any
  | .ctor i ps => .ctor i (ps.map s.norm)
  | .pap f ps => match s.org[f]? with
    | some (g, qs) =>
      let l := (fill qs (ps.map s.norm)).1
      .pap g (l.take (l.length - ((qs.map Pat.holes).sum - ps.length)))
    | none => .pap f (ps.map s.norm)

/-- The function and the forms of a copy of `f` for the forms `ps`, if `f` itself is a copy. -/
def St.orgOf (s : St) (f : Name) (ps : List Pat) : Name × List Pat := match s.org[f]? with
  | some (g, qs) => (g, (fill qs (ps.map s.norm)).1)
  | none => (f, ps.map s.norm)

/-- The forms for a place in the function with the ancestors `anc` (rule 2). -/
def St.formsAt (s : St) (U : Uses) (anc : List (Name × List Pat)) (K : Look) (f : Name) (ts : List KT) : Option (List Pat) :=
  let cut := fun () => formsOf U s.base K true (s.fns.getD f []) f ts
  match formsOf U s.base K false [] f ts with
  | none => cut ()
  | some ps =>
    let (g, qs) := s.orgOf f ps
    let own := match s.org[f]? with
      | some (_, rs) => (rs.zip qs).any fun (r, q) => r.hasPap && r.holes > 0 && r.key != q.key && ((emb true r q).run 10000).1
      | none => false
    if own ||
        anc.any fun (h, rs) => h == g && ((embs false rs qs).run 10000).1
    then cut () else some ps

/-- The copies that the declarations in the list ask for, and those that these copies ask for. -/
partial def build (o : Opts) (root : Name) (P : IProg) (U : Uses) : List (Decl .impure) → St → St
  | [], s => s
  | d :: rest, s => Id.run do
    let .code b := d.value | return build o root P U rest s
    let anc := s.anc.getD d.name []
    let mut s := s
    let mut new := []
    for (f, ps) in demands (s.formsAt U anc) P {} b do
      let key := s!"{f}{keys ps}"
      if f == root || s.seen.contains key || s.T.size ≥ o.maxCopies then continue
      let some df := P.decl? f | continue
      let .code bf := df.value | continue
      let left := s.left.getD 0
      let sz := size bf
      if sz > left then continue
      let n := s.count.getD f 0
      let e : Entry := { fn := f, pats := ps, name := .str f s!"_sp{n}" }
      unless okEntry P e do continue
      let g := s.orgOf f ps
      s := { T := s.T.push e, seen := s.seen.insert key, count := s.count.insert f (n + 1), org := s.org.insert e.name g,
             anc := s.anc.insert e.name (g :: anc),
             fns := s.fns.insert e.name (s.fns.getD f [] ++ (ps.flatMap Pat.fns).map s.base), left := some (left - sz) }
      new := copyDecl df e :: new
    return build o root P U (rest ++ new.reverse) s

def tableOf (o : Opts) (root : Name) (P : IProg) (s : St) (ds : Array (Decl .impure)) : Table × St :=
  let left := s.left.getD (o.grow + o.growBy * progSize ds)
  let s := build o root P (usesFix ds {}) ds.toList { s with T := #[], seen := {}, left := some left }
  (s.T.toList, s)

/-- **One round of the pass**: the copies that the calls and the partial applications of the program ask for. Its table has at most `o.maxCopies` entries.
The functions of `K` stay, and they ask for nothing. -/
def specDs (K : Passes.Keep) (o : Opts) (root : Name) (pr : Name → Option (Nat × (List IVal → Option IVal))) (s : St) (ds : Array (Decl .impure)) :
    Array (Decl .impure) × St :=
  let P : IProg := Middle.M4.progP pr ds
  let r := tableOf o root P s (Middle.Inline.Hyd.Opt.prune root (Passes.others K ds))
  (specWith K (r.1.take o.maxCopies) P ds, r.2)

end Middle.Inline.Spec
