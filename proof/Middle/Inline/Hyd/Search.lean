import Middle.Inline.Hyd.FlowCSound

/-!
# A faster search for the table of the sizes

`solveC` (`FlowC.lean`) visits a function again, with all its demands, after each new value that it reads: 55000 visits and 297 million
demands for a table of 82000 values (`Deriv`). Here the demands are edges between the sets of values, and each value goes over each edge
once. The time is proportional to the number of values times edges that the table needs.

Soundness does not depend on the search, as before: `flowCB` checks the table (`sizes_of_flowC`, `FlowCSound.lean`). `Hydropus/Result.lean` reads the kind
of the result of a program from it. The gate does not use it: it has no check of the sizes.
-/

namespace Middle.Inline.Hyd.FlowC

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink (altSz isTag Tags tagIn tagsA argV prms callDeclS)

variable {C : Type} [DecidableEq C] [Hashable C]

/-- What happens to each value of a set. -/
inductive Edge (C : Type)
  /-- it flows to `t` -/
  | to (t : Tc C)
  /-- `let y := x.i` in `f`, where the tags `K` are known -/
  | proj (f : Name × C) (K : Tags) (i : Nat) (x y : FVarId)
  /-- it is applied to the arguments in the `let` of `y` in `f`, with the result in `t`; `n` is the bound of `genA` -/
  | app (f : Name × C) (y : FVarId) (n : Nat) (args : List (Option (Tc C))) (t : Tc C)
  /-- a jump in `f` with the arguments -/
  | jmp (f : Name × C) (args : List (Option (Tc C)))
  /-- a `cases` with the alternatives -/
  | alts (l : List (Alt .impure))

/-- The values of a target, and the edges from it. `outs`: the targets of the edges `to`. -/
structure Node (C : Type) [DecidableEq C] [Hashable C] where
  vals : Std.HashSet (Ic C) := ∅
  edges : List (Edge C) := []
  outs : Std.HashSet (Tc C) := ∅

/-- The state of the search: the values that have to go over an edge, and the functions whose code is not read yet. -/
structure StW (C : Type) [DecidableEq C] [Hashable C] where
  nodes : Std.HashMap (Tc C) (Node C) := ∅
  todo : List (Edge C × Ic C) := []
  calls : List (Name × C) := []
  called : Nat := 0
  go : Bool := true

/-- A demand that cannot be met. -/
def StW.fail (s : StW C) : StW C := { s with go := false }

/-- A function that is called. -/
def StW.call (s : StW C) : Tc C → Ic C → StW C
  | .fn q, .num => { s with calls := q :: s.calls, called := s.called + 1 }
  | _, _ => s

/-- The value `i` for the edges `es`. -/
def pushV (i : Ic C) (es : List (Edge C)) (r : List (Edge C × Ic C)) : List (Edge C × Ic C) := es.foldl (fun r e => (e, i) :: r) r

/-- The values `l` for the edge `e`. -/
def pushE (e : Edge C) (l : List (Ic C)) (r : List (Edge C × Ic C)) : List (Edge C × Ic C) := l.foldl (fun r i => (e, i) :: r) r

/-- The value `i` is in the set of `t`. -/
def StW.put (s : StW C) (t : Tc C) (i : Ic C) : StW C :=
  if t = .bad then s.fail else
  match s.nodes[t]?.map fun n => (n.vals.contains i, n.edges) with
  | some (true, _) => s
  | some (false, es) =>
    StW.call { s with
      nodes := s.nodes.alter t fun n => let n := n.getD {}; some { n with vals := n.vals.insert i }
      todo := pushV i es s.todo } t i
  | none => StW.call { s with nodes := s.nodes.insert t { vals := (∅ : Std.HashSet (Ic C)).insert i } } t i

/-- The target of an edge `to`. -/
def Edge.out : Edge C → Option (Tc C)
  | .to t => some t
  | _ => none

/-- An edge from `t`. -/
def StW.edge (s : StW C) (t : Tc C) (e : Edge C) : StW C :=
  match s.nodes[t]?.map fun n => ((e.out.map n.outs.contains).getD false, n.vals.toList) with
  | some (true, _) => s
  | some (false, l) =>
    { s with
      nodes := s.nodes.alter t fun n =>
        let n := n.getD {}
        some { n with edges := e :: n.edges, outs := match e.out with | some t' => n.outs.insert t' | none => n.outs }
      todo := pushE e l s.todo }
  | none =>
    let n : Node C := { edges := [e], outs := match e.out with | some t' => (∅ : Std.HashSet (Tc C)).insert t' | none => ∅ }
    { s with nodes := s.nodes.insert t n }

/-- `argS` as a target. -/
def argT (f : Name × C) (a : Arg .impure) : Option (Tc C) := (argV a).map (.var f)

/-- `flow`. -/
def StW.flow (g : Name × C) : List FVarId → List (Option (Tc C)) → StW C → StW C
  | p :: ps, a :: as, s => StW.flow g ps as (match a with
    | some t => s.edge t (.to (.var g p))
    | none => s)
  | _, _, s => s

/-- `primG`. -/
def StW.prim (P : IProg) (g : Name × C) (s : StW C) : StW C :=
  match P.decl? g.1 with
  | some _ => s
  | none => s.put (.res g) .num

/-- `copyG`. -/
def StW.copy (g q : Name × C) (ps : List FVarId) (s : StW C) : StW C :=
  if g = q then s else ps.foldl (fun s p => s.edge (.var g p) (.to (.var q p))) s

/-- `genA` for the set of `h`. -/
def StW.app (s : StW C) (f : Name × C) (y : FVarId) (h : Tc C) (n : Nat) (args : List (Option (Tc C))) (t : Tc C) : StW C :=
  if args.isEmpty then s.edge h (.to t) else if n = 0 then s.fail else s.edge h (.app f y n args t)

/-- The value `i` goes over the edge. -/
def StW.step (P : IProg) (pk : Pick C) (s : StW C) (e : Edge C) (i : Ic C) : StW C :=
  match e, i with
  | .to t, i => s.put t i
  | .proj f K j x y, .obj g t _ as => if tagIn K x t then match as[j]? with
      | some (some z) => s.edge (.var g z) (.to (.var f y))
      | _ => s
    else s
  | .app f y n args t, .clo g k => match P.arity? g.1 with
    | some ar =>
      let q := pk.at f y g
      let s := StW.flow q ((prms P g.1).drop k) args (s.copy g q ((prms P g.1).take k))
      if k + args.length < ar then s.put t (.clo q (k + args.length))
      else ((s.put (.fn q) .num).prim P q).app f y (.res q) (n - 1) (args.drop (ar - k)) t
    | none => s
  | .jmp f args, .jps g ps => if g = f then StW.flow f ps args s else s.fail
  | .alts _, .num => s.fail
  | .alts l, .obj _ t z _ => if l.any fun a => isTag t a && z != altSz a then s.fail else s
  | _, _ => s

/-- `genL`. -/
def StW.letV (P : IProg) (pk : Pick C) (f : Name × C) (K : Tags) (y : FVarId) (s : StW C) : LetValue .impure → StW C
  | .lit _ => s.put (.var f y) .num
  | .erased => s
  | .ctor ci as _ => s.put (.var f y) (.obj f ci.cidx ci.size (as.toList.map argV))
  | .oproj i x _ => s.edge (.var f x) (.proj f K i x y)
  | .fap g as _ =>
    let q := (g, pk.call f.2 f.1 y g)
    (((StW.flow q (prms P g) (as.toList.map (argT f)) s).put (.fn q) .num).prim P q).edge (.res q) (.to (.var f y))
  | .pap g as _ =>
    let q := (g, pk.call f.2 f.1 y g)
    (StW.flow q (prms P g) (as.toList.map (argT f)) s).put (.var f y) (.clo q as.size)
  | .fvar h as => s.app f y (.var f h) 16 (as.toList.map (argT f)) (.var f y)
  | _ => s.fail

/-- `genC`. -/
def StW.code (P : IProg) (pk : Pick C) (f : Name × C) : Nat → Tags → Code .impure → StW C → StW C
  | n + 1, K, .let d k, s => StW.code P pk f n (K.filter fun q => q.1 != d.fvarId) k (s.letV P pk f K d.fvarId d.value)
  | n + 1, K, .jp d k, s =>
    StW.code P pk f n (K.filter fun q => q.1 != d.fvarId) k <|
      StW.code P pk f n (K.filter fun q => !(jpParams d).contains q.1) d.value <|
        s.put (.var f d.fvarId) (.jps f (jpParams d))
  | _ + 1, _, .jmp j as, s => s.edge (.var f j) (.jmp f (as.toList.map (argT f)))
  | n + 1, K, .cases cs, s =>
    let l := cs.alts.toList.filter (altSz · != 0)
    let s := if l.isEmpty then s else s.edge (.var f cs.discr) (.alts l)
    cs.alts.toList.foldl (fun s a => StW.code P pk f n (tagsA K cs.discr a) a.getCode s) s
  | _ + 1, _, .return x, s => s.edge (.var f x) (.to (.res f))
  | _, _, _, s => s.fail

/-- The search, at most `n` steps, until nothing is left or more than `lim` functions with contexts are called. -/
def solveW (P : IProg) (pk : Pick C) (fuel lim : Nat) : Nat → StW C → StW C
  | 0, s => s
  | n + 1, s =>
    if !s.go || lim < s.called then s else
    match s.todo with
    | (e, i) :: l => solveW P pk fuel lim n (StW.step P pk { s with todo := l } e i)
    | [] => match s.calls with
      | q :: l =>
        let s := { s with calls := l }
        solveW P pk fuel lim n <| match P.decl? q.1 with
          | some d => match d.value with
            | .code b => s.code P pk q fuel [] b
            | .extern _ => s
          | none => s
      | [] => s

/-- The state in which the search from the function `root` in the context `c₀` ends. -/
def endW (pk : Pick C) (c₀ : C) (fuel lim steps : Nat) (P : IProg) (root : Name) : StW C :=
  solveW P pk fuel lim steps (({} : StW C).put (.fn (root, c₀)) .num)

/-- The values of all targets. -/
def StW.table (s : StW C) : Map C := s.nodes.fold (fun m t n => m.insert t n.vals) ∅

/-- The table that the search finds from the function `root` in the context `c₀`; empty if a demand cannot be met. -/
def tableW (pk : Pick C) (c₀ : C) (fuel lim steps : Nat) (P : IProg) (root : Name) : Map C :=
  let s := endW pk c₀ fuel lim steps P root
  if s.go then s.table else ∅

end Middle.Inline.Hyd.FlowC
