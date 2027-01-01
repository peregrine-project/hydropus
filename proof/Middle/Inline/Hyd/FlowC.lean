import PureVeir.Proof.RcRlink.FrontS
import PureVeir.Proof.RcRlink.Flow

/-!
# The flow of the values of a program, with contexts: definitions

`Hydropus/Result.lean` reads from this table what the main function returns. The gate of the emitter does not use it: the counted code reads the header of
an object where its size matters, so there is no check of the sizes.

`flowB` of pure-veir (`PureVeir/Proof/RcRlink/Flow.lean`) has one set of abstract values for each variable of a function,
for all calls together. A polymorphic function at two types then mixes the values of both.

Here a function is analysed once for each **context** `c : C` in which it is called. `pk c f y g` chooses the context of
`g` where the body of `f` in the context `c` mentions `g` in the `let` of `y`. The theorem (`sizes_of_flowC`,
`FlowCSound.lean`) holds for every `pk`: a bad choice makes the check fail, and never makes it wrong.

The definitions are those of `Flow.lean` with `Name × C` for the name of a function, and one more demand: a target
`Tc.fn q` has the value `num` if the function `q.1` is called in the context `q.2`.
-/

namespace Middle.Inline.Hyd.FlowC

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink (altSz isTag Tags tagIn tagsA argV prms)

/-- An abstract value: `It` of `Flow.lean`, with a context for each function. -/
inductive Ic (C : Type)
  /-- a number -/
  | num
  /-- an object built in the function `g`, with its tag, its size and the variables of its fields -/
  | obj (g : Name × C) (tag size : Nat) (as : List (Option FVarId))
  /-- the function `g` applied to `k` arguments -/
  | clo (g : Name × C) (k : Nat)
  /-- a join point of the function `g` with its parameters -/
  | jps (g : Name × C) (ps : List FVarId)
  deriving DecidableEq, Hashable

/-- What has a set of abstract values. `fn g`: it holds `num` if the function is called in the context. -/
inductive Tc (C : Type)
  | var (g : Name × C) (x : FVarId)
  | res (g : Name × C)
  | fn (g : Name × C)
  | bad
  deriving DecidableEq, Hashable

variable {C : Type} [DecidableEq C]

/-- The abstract values of each target. -/
abbrev Tab (C : Type) := Tc C → List (Ic C)

/-- Demands: the abstract value is in the set of the target. -/
abbrev Gen (C : Type) := List (Tc C × Ic C)

/-- The choice of the contexts. `call`: the context and the name of the caller, the bound variable, the callee. `app`: the same for the application
of a closure, with the function of the closure in the context in which the closure was made. -/
structure Pick (C : Type) where
  call : C → Name → FVarId → Name → C
  app : C → Name → FVarId → Name × C → C

/-- The table meets the demands. -/
def Holds (A : Tab C) (G : Gen C) : Prop := ∀ q ∈ G, q.2 ∈ A q.1

/-- The set `S` flows to `t`. -/
def toG (t : Tc C) (S : List (Ic C)) : Gen C := S.map fun i => (t, i)

/-- A demand that is not met. -/
def badG : Gen C := [(.bad, .num)]

/-- The function is called. -/
def fnG (g : Name × C) : Gen C := [(.fn g, .num)]

/-- The result of a builtin is a number. -/
def primG (P : IProg) (g : Name × C) : Gen C :=
  match P.decl? g.1 with
  | some _ => []
  | none => [(.res g, .num)]

/-- The sets of the arguments flow to the parameters. -/
def flow (g : Name × C) : List FVarId → List (List (Ic C)) → Gen C
  | p :: ps, S :: Ss => toG (.var g p) S ++ flow g ps Ss
  | [], _ => []
  | _ :: _, [] => []

/-- The set of an argument. -/
def argS (A : Tab C) (f : Name × C) : Arg .impure → List (Ic C)
  | .fvar x => A (.var f x)
  | .erased => []
  | .type _ _ => []

/-- The function of a closure in the context of its application by `f` in the `let` of `y`. -/
def Pick.at (pk : Pick C) (f : Name × C) (y : FVarId) (g : Name × C) : Name × C := (g.1, pk.app f.2 f.1 y g)

/-- The values that the variables `ps` have in the context of `g` flow to those in the context of `q`. -/
def copyG (A : Tab C) (g q : Name × C) (ps : List FVarId) : Gen C := ps.flatMap fun p => toG (.var q p) (A (.var g p))

/-- The demands of the application of the values `S` to arguments in the `let` of `y` in `f`, with the result in `t`. A closure moves to the
context of the application, with the values that it holds. -/
def genA (P : IProg) (pk : Pick C) (A : Tab C) (f : Name × C) (y : FVarId) : Nat → List (Ic C) → List (List (Ic C)) → Tc C → Gen C
  | _, S, [], t => toG t S
  | 0, _, _ :: _, _ => badG
  | n + 1, S, Sa :: Ss, t => S.flatMap fun
    | .clo g k => match P.arity? g.1 with
      | some ar => copyG A g (pk.at f y g) ((prms P g.1).take k) ++ (flow (pk.at f y g) ((prms P g.1).drop k) (Sa :: Ss) ++
          if k + (Ss.length + 1) < ar then [(t, .clo (pk.at f y g) (k + (Ss.length + 1)))]
          else fnG (pk.at f y g) ++ (primG P (pk.at f y g) ++
            genA P pk A f y n (A (.res (pk.at f y g))) ((Sa :: Ss).drop (ar - k)) t))
      | none => []
    | .num => []
    | .obj .. => []
    | .jps .. => []

/-- The demands of the value of a `let` that binds `y`. -/
def genL (P : IProg) (pk : Pick C) (A : Tab C) (f : Name × C) (K : Tags) (y : FVarId) : LetValue .impure → Gen C
  | .lit _ => [(.var f y, .num)]
  | .erased => []
  | .ctor ci as _ => [(.var f y, .obj f ci.cidx ci.size (as.toList.map argV))]
  | .oproj i x _ => (A (.var f x)).flatMap fun
    | .obj g t _ as => if tagIn K x t then match as[i]? with
        | some (some z) => toG (.var f y) (A (.var g z))
        | _ => []
      else []
    | .num => []
    | .clo .. => []
    | .jps .. => []
  | .fap g as _ =>
    let q := (g, pk.call f.2 f.1 y g)
    flow q (prms P g) (as.toList.map (argS A f)) ++ (fnG q ++ (primG P q ++ toG (.var f y) (A (.res q))))
  | .pap g as _ =>
    let q := (g, pk.call f.2 f.1 y g)
    flow q (prms P g) (as.toList.map (argS A f)) ++ [(.var f y, .clo q as.size)]
  | .fvar h as => genA P pk A f y 16 (A (.var f h)) (as.toList.map (argS A f)) (.var f y)
  | _ => badG

/-- The demand of an alternative: no value of the set takes it with another size. -/
def szG (S : List (Ic C)) (a : Alt .impure) : Gen C :=
  if altSz a = 0 then [] else S.flatMap fun
    | .num => badG
    | .obj _ t s _ => if isTag t a && s != altSz a then badG else []
    | .clo .. => []
    | .jps .. => []

/-- The demands of a code of the function `f`. -/
def genC (P : IProg) (pk : Pick C) (A : Tab C) (f : Name × C) : Nat → Tags → Code .impure → Gen C
  | n + 1, K, .let d k => genL P pk A f K d.fvarId d.value ++
      genC P pk A f n (K.filter fun q => q.1 != d.fvarId) k
  | n + 1, K, .jp d k => (.var f d.fvarId, .jps f (jpParams d)) ::
      (genC P pk A f n (K.filter fun q => !(jpParams d).contains q.1) d.value ++
        genC P pk A f n (K.filter fun q => q.1 != d.fvarId) k)
  | _ + 1, _, .jmp j as => (A (.var f j)).flatMap fun
    | .jps g ps => if g = f then flow f ps (as.toList.map (argS A f)) else badG
    | .num => []
    | .obj .. => []
    | .clo .. => []
  | n + 1, K, .cases cs => cs.alts.toList.flatMap fun a =>
      szG (A (.var f cs.discr)) a ++ genC P pk A f n (tagsA K cs.discr a) a.getCode
  | _ + 1, _, .return x => toG (.res f) (A (.var f x))
  | _, _, _ => badG

/-- The demands of one function in one context. -/
def declG (P : IProg) (pk : Pick C) (A : Tab C) (fuel : Nat) (q : Name × C) : Gen C :=
  match P.decl? q.1 with
  | some d => match d.value with
    | .code b => genC P pk A q fuel [] b
    | .extern _ => []
  | none => []

/-! ## The table

Nothing is proved about the search: `flowCB` checks what it returns. -/

/-- A table as a map. -/
abbrev Map (C : Type) [DecidableEq C] [Hashable C] := Std.HashMap (Tc C) (Std.HashSet (Ic C))

variable [Hashable C]

/-- The value is in the set of the target. -/
def hasC (m : Map C) (t : Tc C) (i : Ic C) : Bool := (m.getD t ∅).contains i

/-- The table of a map. -/
def tabC (m : Map C) : Tab C := fun t => (m.getD t ∅).toList

/-- The functions that a map says are called. -/
def calledC (m : Map C) : List (Name × C) := m.toList.filterMap fun q => match q.1 with
  | .fn g => some g
  | .var .. => none
  | .res _ => none
  | .bad => none

/-- **The check of the table** `m`: it meets the demands of each function that it calls, in each of its contexts. -/
def flowCB (pk : Pick C) (m : Map C) (fuel : Nat) (P : IProg) (root : Name × C) : Bool :=
  (m.getD .bad ∅).isEmpty && hasC m (.fn root) .num &&
    (calledC m).all fun q => (declG P pk (tabC m) fuel q).all fun i => hasC m i.1 i.2

/-- The function, in its context, that a target belongs to. -/
def ownerC : Tc C → Option (Name × C)
  | .var g _ => some g
  | .res g => some g
  | .fn g => some g
  | .bad => none

/-- The functions whose targets an application of the values `S` in the `let` of `y` in `f` reads. -/
def readsA (pk : Pick C) (A : Tab C) (f : Name × C) (y : FVarId) : Nat → List (Ic C) → List (Name × C)
  | 0, _ => []
  | n + 1, S => S.flatMap fun
    | .clo g _ => g :: pk.at f y g :: readsA pk A f y n (A (.res (pk.at f y g)))
    | .num => []
    | .obj .. => []
    | .jps .. => []

/-- The functions whose targets the demands of a code of `f` read, apart from `f` itself: at least these. -/
def readsC (pk : Pick C) (A : Tab C) (f : Name × C) : Nat → Code .impure → List (Name × C)
  | n + 1, .let d k => (match d.value with
      | .fap g _ _ => [(g, pk.call f.2 f.1 d.fvarId g)]
      | .oproj _ x _ => (A (.var f x)).filterMap fun
        | .obj g .. => some g
        | .num => none
        | .clo .. => none
        | .jps .. => none
      | .fvar h as => readsA pk A f d.fvarId (min 16 as.size) (A (.var f h)) -- each closure takes an argument; 16 is the bound of `genL`
      | _ => []) ++ readsC pk A f n k
  | n + 1, .jp d k => readsC pk A f n d.value ++ readsC pk A f n k
  | n + 1, .cases cs => cs.alts.toList.flatMap fun a => readsC pk A f n a.getCode
  | _, _ => []

/-- The state of the search: the table, for each function the functions that read its targets, the functions to visit,
and whether to go on. -/
structure StC (C : Type) [DecidableEq C] [Hashable C] where
  m : Map C
  rd : Std.HashMap (Name × C) (Std.HashSet (Name × C)) := ∅
  todo : List (Name × C) := []
  isTodo : Std.HashSet (Name × C) := ∅
  called : Nat := 0
  go : Bool := true

/-- `q` is to be visited, if it is called. -/
def StC.wake (s : StC C) (q : Name × C) : StC C :=
  if s.isTodo.contains q || !hasC s.m (.fn q) .num then s
  else { s with todo := q :: s.todo, isTodo := s.isTodo.insert q }

/-- One demand. It stops at a demand that cannot be met, since the sets only grow. -/
def StC.add (s : StC C) (i : Tc C × Ic C) : StC C :=
  match ownerC i.1 with
  | none => { s with go := false }
  | some g =>
    if hasC s.m i.1 i.2 then s else
      let n := match i.1 with | .fn _ => 1 | .var .. => 0 | .res _ => 0 | .bad => 0
      let s := { s with m := s.m.alter i.1 fun S => some ((S.getD ∅).insert i.2), called := s.called + n }
      (s.rd.getD g ∅).fold StC.wake (s.wake g)

/-- The search, at most `n` visits, until no demand is open or more than `lim` functions with contexts are called. -/
def solveC (P : IProg) (pk : Pick C) (fuel lim : Nat) : Nat → StC C → Map C
  | 0, s => s.m
  | n + 1, s => match s.todo with
    | [] => s.m
    | q :: l =>
      let s := { s with todo := l, isTodo := s.isTodo.erase q }
      let rs := match P.decl? q.1 with
        | some d => match d.value with
          | .code b => readsC pk (tabC s.m) q fuel b
          | .extern _ => []
        | none => []
      let s := { s with rd := rs.foldl (fun r g => r.alter g fun S => some ((S.getD ∅).insert q)) s.rd }
      let s := (declG P pk (tabC s.m) fuel q).foldl StC.add s
      if s.go && s.called ≤ lim then solveC P pk fuel lim n s else s.m

/-- The table that the search finds from the function `root` in the context `c₀`. -/
def tableC (pk : Pick C) (c₀ : C) (fuel lim visits : Nat) (P : IProg) (root : Name) : Map C :=
  solveC P pk fuel lim visits (StC.add { m := ∅ } (.fn (root, c₀), .num))

/-- The check with the table that the search finds. -/
def sizeC (pk : Pick C) (c₀ : C) (fuel lim visits : Nat) (P : IProg) (root : Name) : Bool :=
  flowCB pk (tableC pk c₀ fuel lim visits P root) fuel P (root, c₀)

/-! ## The contexts

A context is the chain of the last calls, at most `k`, that led from one group of mutually recursive functions into
another. A call inside a group keeps the context: so a recursive polymorphic function has one type in each context, as a
`let`-bound function has in ML. A closure has the context of the place where it is made, or that of the place where it is
applied (`clo` in `pickC`): with the second, one closure can be used at two types. The captured values move to that context. An application
in a recursion makes the chain longer at each round, so a program in which the call that tells the types apart is more than `k` calls back stays
rejected. The chain is a number with the calls as its digits. -/

/-- The names that a code mentions. -/
def namesC : Nat → Code .impure → List Name
  | n + 1, .let d k => (match d.value with
      | .fap g _ _ => [g]
      | .pap g _ _ => [g]
      | _ => []) ++ namesC n k
  | n + 1, .jp d k => namesC n d.value ++ namesC n k
  | n + 1, .cases cs => cs.alts.toList.flatMap fun a => namesC n a.getCode
  | _, _ => []

/-- What a name reaches in a graph. -/
def closureC (E : Std.HashMap Name (List Name)) : Nat → List Name → Std.HashSet Name → Std.HashSet Name
  | 0, _, s => s
  | _, [], s => s
  | n + 1, x :: l, s => if s.contains x then closureC E n l s else closureC E n (E.getD x [] ++ l) (s.insert x)

/-- What each function of the program reaches. -/
def reachC (fuel : Nat) (ds : List (Decl .impure)) : Std.HashMap Name (Std.HashSet Name) :=
  let E := Std.HashMap.ofList <| ds.map fun d => (d.name, match d.value with
    | .code b => (namesC fuel b).eraseDups
    | .extern _ => [])
  Std.HashMap.ofList <| ds.map fun d => (d.name, closureC E fuel [d.name] ∅)

/-- The calls of a function `f`: each variable that is bound to a call, a partial application or the application of a closure. -/
def sitesC (f : Name) : Nat → Code .impure → List (Name × FVarId)
  | n + 1, .let d k => (match d.value with
      | .fap .. => [(f, d.fvarId)]
      | .pap .. => [(f, d.fvarId)]
      | .fvar .. => [(f, d.fvarId)]
      | _ => []) ++ sitesC f n k
  | n + 1, .jp d k => sitesC f n d.value ++ sitesC f n k
  | n + 1, .cases cs => cs.alts.toList.flatMap fun a => sitesC f n a.getCode
  | _, _ => []

/-- The numbers of the calls of a program, from 1. Two calls of a function that bind the same variable, in two branches, are one here. -/
def numberC (fuel : Nat) (ds : List (Decl .impure)) : Std.HashMap (Name × FVarId) Nat :=
  ds.foldl (fun m d => match d.value with
    | .code b => (sitesC d.name fuel b).foldl (fun m s => m.insertIfNew s (m.size + 1)) m
    | .extern _ => m) ∅

/-- **The contexts of the route**: the last `k` calls into another group of functions. `T`: what each function
reaches, `N`: the numbers of the calls. A closure that is applied keeps its context; with `clo` its context is that of the function that
applies it, with the application as the last call. -/
def pickC (T : Std.HashMap Name (Std.HashSet Name)) (N : Std.HashMap (Name × FVarId) Nat) (k : Nat) (clo : Bool := false) : Pick Nat :=
  let b := N.size + 1
  let top := b ^ k
  { call := fun c f y g => if (T.getD f ∅).contains g && (T.getD g ∅).contains f then c else (c * b + N.getD (f, y) 0) % top
    app := fun c f y g => if clo then (c * b + N.getD (f, y) 0) % top else g.2 }

/-- **The computed check with contexts**, for chains of at most `k` calls, for the first `k` of `ks` at which it holds. -/
def sizeK (fuel lim visits : Nat) (ks : List Nat) (ds : List (Decl .impure)) (root : Name) : Bool :=
  let T := reachC fuel ds
  let N := numberC fuel ds
  ks.any fun k => sizeC (pickC T N k) 0 fuel lim visits (progC ds) root

end Middle.Inline.Hyd.FlowC
