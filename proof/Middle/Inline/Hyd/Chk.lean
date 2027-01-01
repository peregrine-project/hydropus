import Middle.Inline.InlRel

/-!
# A checker for the output of an optimiser on λpure: definitions

`chkDecl P d d'` compares a declaration `d` of the program `P` with an optimised form `d'` of it. It accepts these changes:

* renaming of every variable and join point;
* a projection or a `cases` of a known constructor or literal is evaluated;
* a builtin on literals is replaced by its result;
* a call is replaced by the body of the called function, for every function, also for one with join points and also for a
  recursive one;
* a join point is replaced by its body at its jumps, or kept without some of its parameters;
* the first application in the body of a join point, with the values built before it, moves to the jumps (`push`), and its result is a
  parameter. A path has at most one jump to the join point in either form, so it has the same application once, at the same place in the
  order of calls: what comes between the jump and the application only builds values, and cannot run forever;
* a `let` whose value cannot run forever is left out, and so is a join point without jumps;
* a projection or a call that the target has computed before, with the same arguments, is replaced by that variable. No condition on the
  called function is needed: the first call has returned, and a call with the same arguments returns the same value.

The checker walks through the source `c` and the target `c'` together:

* `σ`: what is known of a source variable: a target argument with the same value, or the form of the value (`Sa`), if the target
  has left the variable out;
* `J`: the source join points in scope, the newest first: kept as a join point of the target (`out`), or replaced by copies
  (`copy`, with `σ` at the definition);
* `κ`: what a `return` of the source leads to: the end of the function (`ret`), the rest of the caller of an inlined function
  (`bind`), or a join point of the target that holds the rest of the caller (`jmp`);
* `K`: facts about target variables, with the `let` value that each was bound to; `B`: the target variables bound so far.

**Hints.** Where the target has left out steps of the source, the checker has to know which step of the source a step of the
target belongs to. The optimiser writes the name of the source variable in the `binderName` (`hint`). A wrong hint can only
lead to a rejection.

`Middle/Inline/Hyd/Sim.lean` proves that an accepted program returns the same value.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd

open LcnfProof.Impure

abbrev Cd := Code .impure
abbrev Ar := Arg .impure

/-- What is known of a value. -/
inductive Sa where
  /-- nothing -/
  | none
  /-- it is the value of a target argument -/
  | ar (a : Ar)
  | ctor (i : CtorInfo) (ss : List Sa)
  /-- it is `w` -/
  | cst (w : IVal)

/-- Facts about target variables, the newest binding first: what is known of the value, and a `let` value that has this value in the **source**
program. -/
abbrev Facts := List (FVarId × Sa × LetValue .impure)

/-- What is known of the source variables, the newest binding first. -/
abbrev Sub := List (FVarId × Sa)

def Sub.get (σ : Sub) (x : FVarId) : Sa :=
  match σ with
  | [] => .none
  | (y, s) :: σ => if y == x then s else Sub.get σ x

/-- A source join point in scope. -/
inductive JE where
  | out (j' : FVarId) (mask : List Bool)
  | copy (σ : Sub) (ps : List FVarId) (b : Cd)
  /-- The target keeps it without the beginning of its body `b`, up to the first application (`splitApp`): the jumps do that part. The
  mask is for the parameters, the variables of the beginning, and the result of the application. -/
  | push (j' : FVarId) (mask : List Bool) (σ : Sub) (ps : List FVarId) (b : Cd)

abbrev JS := List (FVarId × JE)

/-- What a `return` of the source leads to. -/
inductive Kt where
  | ret
  | bind (x : FVarId) (k : Cd) (σ : Sub) (J : JS) (κ : Kt)
  | jmp (j' : FVarId) (keep : Bool)

/-! ## Comparisons -/

/-- The target construct with variable `y` and name `bn` belongs to the source variable `x`. -/
def hint (x y : FVarId) (bn : Name) : Bool := bn == x.name || y == x

def notKey (J : JS) (x : FVarId) : Bool := J.all fun p => !(p.1 == x)

def arMap (σ : Sub) : Ar → Sa
  | .fvar x => σ.get x
  | _ => .ar .erased

def arEq : Ar → Ar → Bool
  | .fvar x, .fvar y => x == y
  | .fvar _, _ => false
  | _, .fvar _ => false
  | _, _ => true

def asEq : List Ar → List Ar → Bool
  | [], [] => true
  | a :: l, b :: l' => arEq a b && asEq l l'
  | _, _ => false

/-- The target arguments, if every element is one. -/
def allAr : List Sa → Option (List Ar)
  | [] => some []
  | .ar a :: l => (allAr l).map (a :: ·)
  | _ :: _ => none

def ciEq (i i' : CtorInfo) : Bool :=
  i.name == i'.name && i.cidx == i'.cidx && i.size == i'.size && i.usize == i'.usize && i.ssize == i'.ssize

def ivEq : IVal → IVal → Bool
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | _, _ => false

/-- The first fact about `x`. -/
def factOf (K : Facts) (x : FVarId) : Option Sa :=
  match K with
  | [] => none
  | (y, f, _) :: K => if y == x then some f else factOf K x

/-- A target variable that has the value of a `let` value with the property `p`. -/
def eqVar (K : Facts) (p : LetValue .impure → Bool) : Option FVarId :=
  match K with
  | [] => none
  | (y, _, e) :: K => if p e then some y else eqVar K p

/-- `s` with the fact about it, if it is a target variable with one. -/
def res (K : Facts) : Sa → Sa
  | .ar (.fvar x) => (factOf K x).getD (.ar (.fvar x))
  | s => s

/-- The tag, if it is known. -/
def Sa.tag? : Sa → Option Nat
  | .ctor i _ => some i.cidx
  | .cst w => tagOf w
  | _ => Option.none

/-- The target variable. -/
def Sa.var? : Sa → Option FVarId
  | .ar (.fvar x) => some x
  | _ => Option.none

/-! ## The symbolic value of a `let` -/

/-- What the checker knows of a source `let` value. -/
inductive Sv where
  /-- `s` is known of the value; the target has no `let` for it -/
  | sa (s : Sa)
  /-- the value of the target `let` value `e`, which runs in one step; `s` is known of it -/
  | val (e : LetValue .impure) (s : Sa)
  /-- a call -/
  | call (f : Name) (ss : List Sa)
  /-- an application -/
  | app (x : FVarId) (as : List Ar)
  | bad

def symPap (f : Name) (ss : List Sa) : Sv :=
  match allAr ss with
  | some as => .val (.pap f as.toArray) .none
  | none => .sa .none

def symCtor (i : CtorInfo) (ss : List Sa) : Sv :=
  match allAr ss with
  | some as => .val (.ctor i as.toArray) (.ctor i ss)
  | none => .sa (.ctor i ss)

/-- An application of the target variable `x`. -/
def symApp (x : Option FVarId) (ss : List Sa) : Sv :=
  match x, allAr ss with
  | some x, some as => .app x as
  | _, _ => .bad

def symProj (i : Nat) (s : Sa) (K : Facts) : Sv :=
  match res K s with
  | .ctor _ ss => .sa (ss[i]?.getD .none)
  | _ => match s.var? with
    | some x' => .val (.oproj i x') .none
    | none => .sa .none

/-- The symbolic value of a `let` value. -/
def symV (σ : Sub) (K : Facts) : LetValue .impure → Sv
  | .lit l => .val (.lit l) (.cst (litVal l))
  | .erased => .sa (.ar .erased)
  | .ctor i as _ => symCtor i (as.toList.map (arMap σ))
  | .oproj i x _ => symProj i (σ.get x) K
  | .uproj i x _ => match (σ.get x).var? with
    | some x' => .val (.uproj i x') .none
    | none => .sa .none
  | .sproj n o x _ => match (σ.get x).var? with
    | some x' => .val (.sproj n o x') .none
    | none => .sa .none
  | .fap f as _ => .call f (as.toList.map (arMap σ))
  | .pap f as _ => symPap f (as.toList.map (arMap σ))
  | .fvar x as => match as.toList with
    | [] => .sa (σ.get x)
    | b :: bs => symApp (σ.get x).var? ((b :: bs).map (arMap σ))
  | _ => .bad

/-- The target value `e'` has the result of `e`, where `e` runs in one step. -/
def valEq : LetValue .impure → LetValue .impure → Bool
  | .lit l, .lit l' => ivEq (litVal l) (litVal l')
  | .ctor i as _, .ctor i' as' _ => ciEq i i' && asEq as.toList as'.toList
  | .oproj i x _, .oproj i' x' _ => i == i' && x == x'
  | .uproj i x _, .uproj i' x' _ => i == i' && x == x'
  | .sproj n o x _, .sproj n' o' x' _ => n == n' && o == o' && x == x'
  | .pap f as _, .pap f' as' _ => f == f' && asEq as.toList as'.toList
  | _, _ => false

/-- The values besides calls that the optimiser shares: literals and projections. -/
def isShared : LetValue .impure → Bool
  | .lit _ => true
  | .oproj .. => true
  | .uproj .. => true
  | .sproj .. => true
  | _ => false

/-- What is known of the value of `e`, of which `s` is known, if the target has no `let` for it: the target can have computed it before. -/
def seen (K : Facts) (e : LetValue .impure) (s : Sa) : Sa :=
  if isShared e then match eqVar K (valEq e) with
    | some y => .ar (.fvar y)
    | none => s
  else s

/-- The constants that the arguments are known to be. -/
def cstArgs (K : Facts) : List Sa → Option (List IVal)
  | [] => some []
  | s :: l => match res K s with
    | .cst w => (cstArgs K l).map (w :: ·)
    | _ => none

/-- The result of the builtin `f` on known constants. -/
def foldV (P : IProg) (K : Facts) (f : Name) (ss : List Sa) : Option IVal :=
  match P.decl? f with
  | some _ => none
  | none => match P.prim? f, cstArgs K ss with
    | some (n, h), some vs => if n = vs.length then h vs else none
    | _, _ => none

/-- The target `let` value is the call `f ss`. -/
def callEq (f : Name) (ss : List Sa) : LetValue .impure → Bool
  | .fap f' as' _ => f == f' && match allAr ss with
    | some as => asEq as as'.toList
    | none => false
  | _ => false

def appEq (x : FVarId) (as : List Ar) : LetValue .impure → Bool
  | .fvar x' as' => x == x' && asEq as as'.toList
  | _ => false

/-- The target `let` value is the literal `w`. -/
def cstEq (w : Option IVal) (e : LetValue .impure) : Bool :=
  match w, e with
  | some w, .lit l => ivEq w (litVal l)
  | _, _ => false

def isErased : LetValue .impure → Bool
  | .erased => true
  | _ => false

def isErasedSa : Sa → Bool
  | .ar (.fvar _) => false
  | .ar _ => true
  | _ => false

/-! ## Parameters -/

/-- The parameters `ps` bound to `ss`. An erased argument may have a variable of its own in the target. -/
def bindA : List FVarId → List Sa → Sub → List FVarId → Cd → Option (Sub × List FVarId × Cd)
  | [], [], σ, B, c' => some (σ, B, c')
  | p :: ps, s :: ss, σ, B, c' =>
    match c' with
    | .let d' k' =>
      if isErasedSa s && hint p d'.fvarId d'.binderName && isErased d'.value && !B.contains d'.fvarId then
        bindA ps ss ((p, .ar (.fvar d'.fvarId)) :: σ) (d'.fvarId :: B) k'
      else bindA ps ss ((p, s) :: σ) B c'
    | _ => bindA ps ss ((p, s) :: σ) B c'
  | _, _, _, _, _ => none

/-- The target parameters of the source parameters; `false` for one that the target has left out. With `all`, none is. -/
def pairP (all : Bool) : List FVarId → List (Param .impure) → Sub → List FVarId →
    Option (List Bool × Sub × List FVarId)
  | [], [], σ, B => some ([], σ, B)
  | [], _ :: _, _, _ => none
  | p :: ps, [], σ, B =>
    if all then none else (pairP all ps [] ((p, .none) :: σ) B).map fun r => (false :: r.1, r.2)
  | p :: ps, q :: qs, σ, B =>
    if all || hint p q.fvarId q.binderName then
      if B.contains q.fvarId then none
      else (pairP all ps qs ((p, .ar (.fvar q.fvarId)) :: σ) (q.fvarId :: B)).map fun r => (true :: r.1, r.2)
    else (pairP all ps (q :: qs) ((p, .none) :: σ) B).map fun r => (false :: r.1, r.2)

/-- The elements that the mask keeps. -/
def sel {α : Type} : List Bool → List α → List α
  | true :: m, a :: l => a :: sel m l
  | false :: m, _ :: l => sel m l
  | _, _ => []

/-- The join point `j` and the join points that were in scope at its definition. -/
def findJ (J : JS) (j : FVarId) : Option (JE × JS) :=
  match J with
  | [] => none
  | (i, e) :: J => if i == j then some (e, J) else findJ J j

/-! ## The checker -/

/-- The type of the recursive call. -/
abbrev Rc := Sub → JS → Kt → Facts → List FVarId → Cd → Cd → Bool

/-- The target jumps to `j'` with the arguments `ss`. -/
def jmpEq (j' : FVarId) (ss : List Sa) (c' : Cd) : Bool :=
  match c' with
  | .jmp i as => i == j' && match allAr ss with
    | some bs => asEq bs as.toList
    | none => false
  | _ => false

/-- A `return` of a value of which `s` is known. -/
def chkRet (rec : Rc) (κ : Kt) (s : Sa) (K : Facts) (B : List FVarId) (c' : Cd) : Bool :=
  match κ with
  | .ret => match c' with
    | .return y => s.var? == some y
    | _ => false
  | .bind x k σ J κ => notKey J x && rec ((x, s) :: σ) J κ K B k c'
  | .jmp j' keep => jmpEq j' (if keep then [s] else []) c'

/-- The source continues with `k` after `x` was bound to the value of the target variable of `d'`, of which `s` is known. -/
def chkKeep (rec : Rc) (σ : Sub) (J : JS) (κ : Kt) (K : Facts) (B : List FVarId) (x : FVarId) (k : Cd)
    (d' : LetDecl .impure) (s : Sa) (k' : Cd) : Bool :=
  !B.contains d'.fvarId &&
    rec ((x, .ar (.fvar d'.fvarId)) :: σ) J κ ((d'.fvarId, s, d'.value) :: K) (d'.fvarId :: B) k k'

/-- What is known of the result of a builtin on known constants: the target variable that has it, or the constant. -/
def seenC (K : Facts) : Option IVal → Sa
  | none => .none
  | some w => match eqVar K (cstEq (some w)) with
    | some y => .ar (.fvar y)
    | none => .cst w

/-- An inlined call `x := f ss` before `k`; for a builtin, the target has left the call out. -/
def chkInl (P : IProg) (rec : Rc) (σ : Sub) (J : JS) (κ : Kt) (K : Facts) (B : List FVarId) (x : FVarId) (k : Cd)
    (f : Name) (ss : List Sa) (c' : Cd) : Bool :=
  match P.decl? f with
  | none => rec ((x, seenC K (foldV P K f ss)) :: σ) J κ K B k c'
  | some d => match d.value with
    | .extern _ => false
    | .code b => match bindA (declParams d) ss [] B c' with
      | none => false
      | some (σb, B1, c1) => match c1 with
        | .jp (.mk j' bn ps' _ v') k' =>
          if bn == x.name then
            !B1.contains j' && match ps'.toList with
              | [] => rec ((x, .none) :: σ) J κ K B1 k v' && rec σb [] (.jmp j' false) K (j' :: B1) b k'
              | [q] => !B1.contains q.fvarId &&
                  rec ((x, .ar (.fvar q.fvarId)) :: σ) J κ K (q.fvarId :: B1) k v' &&
                  rec σb [] (.jmp j' true) K (j' :: B1) b k'
              | _ => false
          else rec σb [] (.bind x k σ J κ) K B1 b c1
        | _ => rec σb [] (.bind x k σ J κ) K B1 b c1

/-- The target has no `let` for the call `x := f ss`: it has computed the call before, or it has inlined it. -/
def chkCall (P : IProg) (rec : Rc) (σ : Sub) (J : JS) (κ : Kt) (K : Facts) (B : List FVarId) (x : FVarId) (k : Cd)
    (f : Name) (ss : List Sa) (c' : Cd) : Bool :=
  match eqVar K (callEq f ss) with
  | some y => rec ((x, .ar (.fvar y)) :: σ) J κ K B k c'
  | none => chkInl P rec σ J κ K B x k f ss c'

/-- `let x := e; k`. -/
def chkLet (P : IProg) (rec : Rc) (σ : Sub) (J : JS) (κ : Kt) (K : Facts) (B : List FVarId) (x : FVarId)
    (e : LetValue .impure) (k c' : Cd) : Bool :=
  notKey J x && match symV σ K e with
  | .bad => false
  | .sa s => match c' with
    | .let d' k' =>
      if isErasedSa s && hint x d'.fvarId d'.binderName && isErased d'.value then
        chkKeep rec σ J κ K B x k d' .none k'
      else rec ((x, s) :: σ) J κ K B k c'
    | _ => rec ((x, s) :: σ) J κ K B k c'
  | .val v s => match c' with
    | .let d' k' =>
      if hint x d'.fvarId d'.binderName && valEq v d'.value then chkKeep rec σ J κ K B x k d' s k'
      else rec ((x, seen K v s) :: σ) J κ K B k c'
    | _ => rec ((x, seen K v s) :: σ) J κ K B k c'
  | .app y as => match c' with
    | .let d' k' => appEq y as d'.value && chkKeep rec σ J κ K B x k d' .none k'
    | _ => false
  | .call f ss => match c' with
    | .let d' k' =>
      if hint x d'.fvarId d'.binderName && callEq f ss d'.value then
        chkKeep rec σ J κ K B x k d' .none k'
      else if hint x d'.fvarId d'.binderName && cstEq (foldV P K f ss) d'.value then
        chkKeep rec σ J κ K B x k d' (((foldV P K f ss).map .cst).getD .none) k'
      else chkCall P rec σ J κ K B x k f ss c'
    | _ => chkCall P rec σ J κ K B x k f ss c'

/-- The beginning of a body up to its first application, if only values are built before it: the variables that it binds, the last one for the
result of the application, and the rest. -/
def splitApp : Cd → Option (List FVarId × Cd)
  | .let d k => match d.value with
    | .fvar _ as => match as.toList with
      | [] => none
      | _ :: _ => some ([d.fvarId], k)
    | .pap .. | .ctor .. | .lit _ | .erased | .oproj .. => (splitApp k).map fun r => (d.fvarId :: r.1, r.2)
    | _ => none
  | _ => none

/-- `jp j ps := v; k`, where the target does the beginning of `v` at the jumps (`splitApp`): in the body `v'`, a parameter is the result of the
application. -/
def chkPushJp (rec : Rc) (σ : Sub) (J : JS) (κ : Kt) (K : Facts) (B : List FVarId) (j : FVarId) (ps : List FVarId)
    (v k : Cd) (j' : FVarId) (ps' : List (Param .impure)) (v' k' : Cd) : Bool :=
  match splitApp v with
  | none => false
  | some (xs, r) => match pairP false (ps ++ xs) ps' σ B with
    | some (mask, σv, Bv) => (ps ++ xs).all (notKey J) && rec σv J κ K Bv r v' &&
        rec ((j, .none) :: σ) ((j, .push j' mask σ ps v) :: J) κ K (j' :: B) k k'
    | none => false

/-- `jp j ps := v; k`. -/
def chkJp (rec : Rc) (σ : Sub) (J : JS) (κ : Kt) (K : Facts) (B : List FVarId) (j : FVarId) (ps : List FVarId)
    (v k c' : Cd) : Bool :=
  notKey J j && ps.all (notKey J) && match c' with
  | .jp (.mk j' bn ps' _ v') k' =>
    if hint j j' bn then
      !B.contains j' && match pairP false ps ps'.toList σ B with
        | some (mask, σv, Bv) => rec σv J κ K Bv v v' &&
            rec ((j, .none) :: σ) ((j, .out j' mask) :: J) κ K (j' :: B) k k'
        | none => chkPushJp rec σ J κ K B j ps v k j' ps'.toList v' k'
    else rec ((j, .none) :: σ) ((j, .copy σ ps v) :: J) κ K B k c'
  | _ => rec ((j, .none) :: σ) ((j, .copy σ ps v) :: J) κ K B k c'

/-- The parameters `ps` bound to `ss`. -/
def bindS : List FVarId → List Sa → Sub → Sub
  | p :: ps, s :: ss, σ => bindS ps ss ((p, s) :: σ)
  | _, _, σ => σ

/-- The target does the source code `v` up to its first application, and that application, and then jumps to `j'`. `ss`: what is known of the
arguments of the jump and of the variables that `v` has bound so far, in this order. -/
def chkBegin (j' : FVarId) (mask : List Bool) (K : Facts) : Cd → Sub → List Sa → List FVarId → Cd → Bool
  | .let d k, σ, ss, B, c' => match symV σ K d.value with
    | .sa s => chkBegin j' mask K k ((d.fvarId, s) :: σ) (ss ++ [s]) B c'
    | .val e s => match c' with
      | .let d' k' =>
        if hint d.fvarId d'.fvarId d'.binderName && valEq e d'.value then
          !B.contains d'.fvarId && chkBegin j' mask K k ((d.fvarId, .ar (.fvar d'.fvarId)) :: σ) (ss ++ [.ar (.fvar d'.fvarId)])
            (d'.fvarId :: B) k'
        else chkBegin j' mask K k ((d.fvarId, s) :: σ) (ss ++ [s]) B c'
      | _ => chkBegin j' mask K k ((d.fvarId, s) :: σ) (ss ++ [s]) B c'
    | .app y as => match c' with
      | .let d' k' => appEq y as d'.value && !B.contains d'.fvarId && jmpEq j' (sel mask (ss ++ [.ar (.fvar d'.fvarId)])) k'
      | _ => false
    | _ => false
  | _, _, _, _, _ => false

/-- `jmp j ss`. -/
def chkJmp (rec : Rc) (J : JS) (κ : Kt) (K : Facts) (B : List FVarId) (j : FVarId) (ss : List Sa) (c' : Cd) : Bool :=
  match findJ J j with
  | none => false
  -- without facts: a projection stays one, also where the jump passes a known constructor
  | some (.push j' mask σj ps v, _) => chkBegin j' mask [] v (bindS ps ss σj) ss B c'
  | some (.out j' mask, _) => jmpEq j' (sel mask ss) c'
  | some (.copy σj ps v, Jt) => match bindA ps ss σj B c' with
    | some (σv, B1, c1) => ps.all (notKey Jt) && rec σv Jt κ K B1 v c1
    | none => false

/-- The alternatives, one by one. -/
def chkAlts (f : Cd → Cd → Bool) : List (Alt .impure) → List (Alt .impure) → Bool
  | [], [] => true
  | .ctorAlt i b _ :: l, .ctorAlt i' b' _ :: l' => i.cidx == i'.cidx && f b b' && chkAlts f l l'
  | .default b :: l, .default b' :: l' => f b b' && chkAlts f l l'
  | _, _ => false

/-- The alternatives of the target, if it is a `cases` on `x`. -/
def casesOn (x : Option FVarId) (c' : Cd) : Option (List (Alt .impure)) :=
  match x, c' with
  | some x, .cases (.mk _ _ y alts') => if y == x then some alts'.toList else none
  | _, _ => none

/-- `cases x alts`, where `s` is known of `x`. -/
def chkCases (rec : Rc) (σ : Sub) (J : JS) (κ : Kt) (K : Facts) (B : List FVarId) (s : Sa)
    (alts : List (Alt .impure)) (c' : Cd) : Bool :=
  match casesOn s.var? c' with
  | some alts' => chkAlts (rec σ J κ K B) alts alts'
  | none => match (res K s).tag? with
    | some t => match altForTag alts t with
      | some b => rec σ J κ K B b c'
      | none => false
    | none => false

/-- **The checker of code**, with the fuel `g`. -/
def chk (P : IProg) : Nat → Rc
  | 0, _, _, _, _, _, _, _ => false
  | g + 1, σ, J, κ, K, B, c, c' =>
    match c with
    | .let d k => chkLet P (chk P g) σ J κ K B d.fvarId d.value k c'
    | .jp (.mk j _ ps _ v) k => chkJp (chk P g) σ J κ K B j (ps.toList.map (·.fvarId)) v k c'
    | .jmp j as => chkJmp (chk P g) J κ K B j (as.toList.map (arMap σ)) c'
    | .cases (.mk _ _ x alts) => chkCases (chk P g) σ J κ K B (σ.get x) alts.toList c'
    | .return y => chkRet (chk P g) κ (σ.get y) K B c'
    | _ => false

/-- The body `b` of a function with the parameters `σ`. The target may lead every `return` through one new join point that
returns its parameter. -/
def chkTop (P : IProg) (g : Nat) (σ : Sub) (B : List FVarId) (b b' : Cd) : Bool :=
  chk P g σ [] .ret [] B b b' || match b' with
    | .jp (.mk j' _ ps' _ (.return y)) k' => match ps'.toList with
      | [q] => q.fvarId == y && !B.contains j' && chk P g σ [] (.jmp j' true) [] (j' :: B) b k'
      | _ => false
    | _ => false

/-- **The checker of a declaration.** -/
def chkDecl (P : IProg) (g : Nat) (d d' : Decl .impure) : Bool :=
  match d.value, d'.value with
  | .code b, .code b' => match pairP true (declParams d) d'.params.toList [] [] with
    | some (_, σ, B) => chkTop P g σ B b b'
    | none => false
  | _, _ => false

end Middle.Inline.Hyd
