import NaturalModel.Er.Gen.Run
import NaturalModel.Er.Gen.Sim
import NaturalModel.Er.Gen.WfInd
import NaturalModel.Er.Gen.WfGen

/-!
# The comparison of a declared body with its source

One emitted body serves all level arguments of a constant, while the relation `ErG` speaks of one zero pattern
of them. `walk` walks through a Lean term and a λ□ term together and decides whether the second is an erasure of
the first at a zero pattern `p` of the level parameters.

* It runs on the declaration *with* its level parameters. The oracle of the eraser gives the level of a type as an
  expression in the parameters, and `zAt` reads from the pattern whether it is `0`. So one walk speaks of all
  level arguments with the pattern `p`, also of those greater than `1`.
* It reads the body that the shipped eraser declared, not that of a second run.
* At a kept constant it asks that the constant with its pattern is in the list `S` (`checkProg`).
* It opens binders as the traversal does: the source gets a fresh free variable, and `xs` lists the variables of the
  scope, the innermost first. An entry `none` is a variable of λ□ that no variable of the source stands for (the
  `let`s around a recursor).

A form that `walk` does not know is refused.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open NaturalModel.Struct3.EmitTLP (lbEqB)
open NaturalModel.Struct3.Anon (an)

/-- Whether a level is `0` where the parameters `lps` are `0` as the pattern `p` says. -/
def zAt (lps : List Name) (p : List Bool) : Level → Bool
  | .zero => true
  | .succ _ => false
  | .max a b => zAt lps p a && zAt lps p b
  | .imax _ b => zAt lps p b
  | .param n => match lps.finIdxOf? n with
    | some i => p.getD i.val false
    | none => false
  | .mvar _ => false

/-- What is known of a variable below a recursive definition: nothing, that it is the argument on which the recursion
runs, or that it is structurally smaller than that argument. -/
inductive Tag where
  | no | top | lt
  deriving DecidableEq, Repr

/-- **What a match says**: the variable at the position `y` of the scope is equal to the constructor `c` at the variables
of the positions `q, …, q + n - 1`. Positions count from the outermost variable, so they do not change under a binder. -/
structure Fact where
  y : Nat
  q : Nat
  n : Nat
  c : Name
  deriving DecidableEq, Repr

/-- What is known of a variable: its tag. `fact`: what a match says; the last field of the matched constructor keeps it, or for a
constructor without fields any variable (`addFact`). -/
structure SlotTag where
  tag : Tag
  fact : Option Fact := none
  deriving DecidableEq, Repr

/-- A variable of the scope: the variable of the source that it stands for, with its tag, or `none`. -/
abbrev Slot : Type := Option (FVarId × SlotTag)

/-- **A measure by a relation**: the names of the type `α`, the relation `r` and the measure `arg`, definitions that are
functions of the arguments of the recursive definition; `ind`: a theorem with induction along `r`; `decs`: theorems that a call
is smaller. -/
structure WfM where
  α : Name
  r : Name
  arg : Name
  ind : Name
  decs : List Name := .nil
  deriving Repr

/-- A member of a block of recursive definitions: its name `f`, the theorem `thm` with its unfolding equation, its number
`k` of arguments, and the position `j` of the argument on which the recursion runs. The equation has `n` arguments more; they
become abstractions of its right side. So a recursive call may have fewer arguments than the equation. `wf`: a relation by which
the calls are smaller; without it they are structurally smaller at the argument `j`. These data are a proposal of a search;
`checkRecAt` checks them. -/
structure SelfM where
  f : Name
  thm : Name
  k : Nat
  j : Nat
  n : Nat := 0
  wf : Option WfM := none
  deriving Repr

/-- **The recursive definitions whose bodies a walk goes through**: the members of one fixpoint, in its order. -/
abbrev SelfW : Type := List SelfM

/-- The member with the name `c`, and its position. -/
def SelfW.mem? : SelfW → Name → Option (Nat × SelfM)
  | .nil, _ => none
  | m :: ms, c => if m.f = c then some (0, m) else (SelfW.mem? ms c).map fun p => (p.1 + 1, p.2)

/-- What a walk reads: the declarations of the program, the declarations of λ□, the kept constants with their
patterns, the level parameters with their pattern, and the recursive definition below which the walk is. -/
structure WCtx where
  decls : List ConstantInfo
  lenv : GlobalDeclarations
  S : List At
  lps : List Name
  p : List Bool
  self : Option SelfW := none

/-- The free variable for the counter `k`, as the pure backend makes it. -/
def fv (k : Nat) : FVarId := ⟨.num `_pure k⟩

namespace WCtx

variable (w : WCtx)

/-- The node is no proof: the level of its type is found and is not `0`. -/
def isData (ls : List Local) (e : Expr) : Bool :=
  match Pure.typeLevel ⟨w.decls⟩ oracleFuel ls e with
  | .ok u => !zAt w.lps w.p u
  | .error _ => false

/-- The node may be erased: it is a type, a type former or a proof. -/
def isBox (ls : List Local) (e : Expr) : Bool :=
  (match Pure.isErasable ⟨w.decls⟩ oracleFuel ls e with
    | .ok b => b
    | .error _ => false) ||
  match Pure.typeLevel ⟨w.decls⟩ oracleFuel ls e with
  | .ok u => zAt w.lps w.p u
  | .error _ => false

/-- The emitted name of an inductive type. -/
def iid (iv : InductiveVal) : InductiveId := ⟨mutualBlockKername iv.all, iv.all.idxOf iv.name⟩

/-- λ□ declares all constructors of the block of `iv`; without `prop` as no proposition. -/
def declB (iv : InductiveVal) (prop : Bool) : Bool :=
  iv.all.all fun T => match findConst w.decls T with
    | some (.inductInfo iv') => iv'.ctors.all fun c => match findConst w.decls c with
      | some (.ctorInfo cv) => match ctorIsPropParsDecl w.lenv (iid iv') cv.cidx with
        | some (b, np, cd) => np == cv.numParams && cd.nargs == cv.numFields && (!b || prop)
        | none => false
      | _ => false
    | _ => false

/-- The inductive type of a constructor. -/
def indOf (cv : ConstructorVal) : Option InductiveVal :=
  match findConst w.decls cv.induct with
  | some (.inductInfo iv) => some iv
  | _ => none

end WCtx

/-- The head and the arguments of a λ□ application. -/
def lbSpine : LBTerm → List LBTerm → LBTerm × List LBTerm
  | .app f a, as => lbSpine f (a :: as)
  | t, as => (t, as)

def iidB (a b : InductiveId) : Bool := a.mutualBlockName == b.mutualBlockName && a.idx == b.idx

/-- The unary numeral `n` of λ□. -/
def isNum (nat : InductiveId) : Nat → LBTerm → Bool
  | 0, .construct i 0 .nil => iidB i nat
  | n + 1, .app (.construct i 1 .nil) t => iidB i nat && isNum nat n t
  | _, _ => false

/-- The data of the recursor `r`: the inductive types of its block, its minor premises, and its position. -/
def recData (decls : List ConstantInfo) (r : RecursorVal) : Option (List InductiveVal × List RecMinor × Nat) :=
  match EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ r with
  | some (ivs, cvs) => match recShape r.numParams r.numMotives r.type (cvs.map (·.numFields)) with
    | some (_, minors) => match r.all.idxOf? r.getMajorInduct with
      | some j => some (ivs, minors, j)
      | none => none
    | none => none
  | none => none

/-- The branch of the minor premise `mi`, at the position `gi` of `N`, in a fixpoint with `n` members: the minor
premise at the fields and at the calls for the recursive fields. -/
def recAltG (N n gi : Nat) (mi : RecMinor) : List BinderName × LBTerm :=
  (List.replicate mi.fields.length .anon,
    mkApps (.bvar (mi.fields.length + 1 + n + (N - 1 - gi)))
      ((List.range mi.fields.length).map (fun f => .bvar (mi.fields.length - 1 - f)) ++
        mi.ihs.map fun h => .app (.bvar (mi.fields.length + 1 + (n - 1 - h.member)))
          (.bvar (mi.fields.length - 1 - h.field))))

/-- The position of the first minor premise of the member `i`. -/
def recOff (ivs : List InductiveVal) (i : Nat) : Nat := ((ivs.take i).map (·.ctors.length)).sum

/-- **The fixpoint of a recursor** (`Erasure.recFix`, without names of binders) of a block without indices, below the
`N` variables of its minor premises. No recursive field is a function. -/
def recFixG (N np : Nat) (ivs : List InductiveVal) (minors : List RecMinor) (j : Nat) : LBTerm :=
  .fix (List.ofFn fun i : Fin ivs.length => ⟨.anon, .lambda .anon (.case (WCtx.iid ivs[i], np) (.bvar 0)
    ((List.range ivs[i].ctors.length).map fun c =>
      recAltG N ivs.length (recOff ivs i + c) (minors.getD (recOff ivs i + c) default))), 0⟩) j

/-- The tag of a variable of the source, `no` for another term. -/
def tagOf (xs : List Slot) : Expr → Tag
  | .fvar x => match xs.find? (fun s => match s with | some (y, _) => y == x | none => false) with
    | some (some (_, g)) => g.tag
    | _ => .no
  | _ => .no

/-- The position of a variable in the scope, from the outermost variable. -/
def posOf (xs : List Slot) (x : FVarId) : Option Nat :=
  (xs.findIdx? fun s => match s with | some (y, _) => y == x | none => false).map fun i => xs.length - 1 - i

/-- What the branch of the constructor `c` with `n` fields says, if the major premise `m` computes to a variable. The
fields are the next variables of the scope. -/
def factOf (decls : List ConstantInfo) (self : Option SelfW) (ls : List Local) (xs : List Slot) (m : Expr)
    (iv : InductiveVal) (c n : Nat) : Option Fact :=
  match self, Pure.whnf ⟨decls⟩ oracleFuel ls m with
  | some _, .ok (.fvar x) => match posOf xs x, iv.ctors[c]? with
    | some y, some cn => some ⟨y, xs.length, n, cn⟩
    | _, _ => none
  | _, _ => none

/-- The last field gets the fact. -/
def withFact (f : Option Fact) (gs : List Tag) : List SlotTag :=
  gs.mapIdx fun i g => ⟨g, if i + 1 = gs.length then f else none⟩

/-- The scope with one fact more, at the first variable that has none. A fact names its variables by their positions, so it
may stand at any variable. -/
def addFact (f : Fact) : List Slot → List Slot
  | [] => []
  | some (x, ⟨g, none⟩) :: xs => some (x, ⟨g, some f⟩) :: xs
  | s :: xs => s :: addFact f xs

/-- The scope of the branch of a constructor with `n` fields. If there is no field, then the scope gets the fact. -/
def nulScope : Option Fact → Nat → List Slot → List Slot
  | some f, 0, xs => addFact f xs
  | _, _, xs => xs

/-- A term with its literals below `65` written with the constructors of `Nat`; larger literals stay. `hd`: the term is a
function that is applied. -/
def unLit (hd : Bool) : Expr → Expr
  | .lit (.natVal n) => if !hd && decide (n < 65) then go n else .lit (.natVal n)
  | .app f a => .app (unLit true f) (unLit false a)
  | e => e
where
  go : Nat → Expr
    | 0 => .const ``Nat.zero .nil
    | n + 1 => .app (.const ``Nat.succ .nil) (go n)

/-- The terms are equal, in order. -/
def exprsEq : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => exprEqE a b && exprsEq as bs
  | _, _ => false

/-- The positions of all terms of a list. -/
def eqVars (rec : Expr → Option Nat) : List Expr → Option (List Nat)
  | [] => some .nil
  | a :: as => match rec a, eqVars rec as with
    | some i, some is => some (i :: is)
    | _, _ => none

/-- **The position of a variable to which a term is equal**, by computation and by what the matches say: `n + 1` below
the match `m = n + 1` is `m`. For a constructor the type of the variable has the same parameters, and no indices. -/
def eqVar (decls : List ConstantInfo) (ls : List Local) (xs : List Slot) : Nat → Expr → Option Nat
  | 0, _ => none
  | f + 1, e => match Pure.whnf ⟨decls⟩ oracleFuel ls (unLit false e) with
    | .ok t => match spine t with
      | (.fvar x, []) => posOf xs x
      | (.const c us, as) => match findConst decls c with
        | some (.ctorInfo cv) =>
          if as.length = cv.numParams + cv.numFields then
            match eqVars (eqVar decls ls xs f) (as.drop cv.numParams) with
            | some is => (xs.findSome? fun s => match s with
                | some (_, ⟨_, some fa⟩) =>
                  if fa.c = c ∧ is = List.range' fa.q fa.n then
                    match xs[xs.length - 1 - fa.y]? with
                    | some (some (y, _)) => if tyArgs y us (as.take cv.numParams) then some fa.y else none
                    | _ => none
                  else none
                | _ => none)
            | none => none
          else none
        | _ => none
      | _ => none
    | .error _ => none
where
  /-- The type of the variable `y` is an inductive type at the levels `us` and the arguments `ps`. -/
  tyArgs (y : FVarId) (us : List Level) (ps : List Expr) : Bool :=
    match Pure.inferType ⟨decls⟩ oracleFuel ls .nil (.fvar y) with
    | .ok T => match Pure.whnf ⟨decls⟩ oracleFuel ls T with
      | .ok T => match spine T with
        | (.const I us', ps') => match findConst decls I with
          | some (.inductInfo iv) => iv.numIndices == 0 && ps'.length == iv.numParams && levelsEqE us' us && exprsEq ps' ps
          | _ => false
        | _ => false
      | _ => false
    | _ => false

/-- **The term is structurally smaller**: it is a smaller variable, or equal to one. -/
def isLt (decls : List ConstantInfo) (ls : List Local) (xs : List Slot) (e : Expr) : Bool :=
  tagOf xs e == .lt || match eqVar decls ls xs 8 e with
    | some i => match xs[xs.length - 1 - i]? with
      | some (some (_, g)) => g.tag == .lt
      | _ => false
    | none => false

/-- The tags of the `n` fields of the constructor `c` of `T`, if the major premise has the tag `g`: a recursive field
(of a type of the block of `T`) that is no function is smaller. -/
def fieldTags (decls : List ConstantInfo) (self : Option SelfW) (g : Tag) (T : Name) (c n : Nat) : List Tag :=
  match self, g with
  | none, _ | _, .no => List.replicate n .no
  | some _, _ =>
      match findConst decls (mkRecName T) with
      | some (.recInfo r) => match recData decls r with
        | some (ivs, minors, j) =>
          if r.name = mkRecName T ∧ r.getMajorInduct = T then
            match minors[recOff ivs j + c]? with
            | some mi => (List.range n).map fun f =>
              if mi.ihs.any (fun h => h.field == f && h.binders.isEmpty) then .lt else .no
            | none => List.replicate n .no
          else List.replicate n .no
        | none => List.replicate n .no
      | _ => List.replicate n .no

/-- The levels are the parameters `lps`. -/
def isParams : List Level → List Name → Bool
  | [], [] => true
  | .param a :: us, b :: lps => a = b && isParams us lps
  | _, _ => false

/-- The variables of the arguments of a recursive definition. -/
def selfVars (k : Nat) : List Expr := (List.range k).map fun i => .fvar (fv i)

/-! ## A call that is smaller by a relation -/

/-- Two terms are the same term. `exprEqE` is for closed terms: it refuses every variable of the scope. -/
def openEq : Expr → Expr → Bool
  | .fvar x, .fvar y => decide (x.name = y.name)
  | .bvar i, .bvar j => decide (i = j)
  | .sort u, .sort v => levelEqE u v
  | .const c us, .const d vs => decide (c = d) && levelsEqE us vs
  | .app f a, .app g b => openEq f g && openEq a b
  | .lam x A b i, .lam y A' b' j => decide (x = y) && binderInfoEqE i j && openEq A A' && openEq b b'
  | .forallE x A b i, .forallE y A' b' j => decide (x = y) && binderInfoEqE i j && openEq A A' && openEq b b'
  | .letE x T v b n, .letE y T' v' b' m => decide (x = y) && decide (n = m) && openEq T T' && openEq v v' && openEq b b'
  | .lit l, .lit m => literalEqE l m
  | .proj S i e, .proj S' i' e' => decide (S = S') && decide (i = i') && openEq e e'
  | _, _ => false

/-- The terms are related by `r`, in order. -/
def allBy (r : Expr → Expr → Bool) : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => r a b && allBy r as bs
  | _, _ => false

/-- Two terms are equal: as terms, or both to one variable by what the matches say, or they are one definition at equal
arguments. A variable of a `let` is equal to its value. -/
def argEqF (decls : List ConstantInfo) (ls : List Local) (xs : List Slot) : Nat → Expr → Expr → Bool
  | 0, a, b => openEq a b
  | n + 1, a, b => openEq a b ||
      (match spine a, spine b with
        | (.const c us, as), (.const d vs, bs) => c = d && levelsEqE us vs && (findConst decls c matches some (.defnInfo _)) &&
            allBy (argEqF decls ls xs n) as bs
        | _, _ => false) ||
      match eqVar decls ls xs 8 a, eqVar decls ls xs 8 b with
        | some i, some j => i == j
        | _, _ => false

def argEq (decls : List ConstantInfo) (ls : List Local) (xs : List Slot) : Expr → Expr → Bool := argEqF decls ls xs 16

def argsEq (decls : List ConstantInfo) (ls : List Local) (xs : List Slot) : List Expr → List Expr → Bool :=
  allBy (argEq decls ls xs)

/-- Two terms compute to one term. -/
def whnfEq (decls : List ConstantInfo) (ls : List Local) (a b : Expr) : Bool :=
  openEq a b || match Pure.whnf ⟨decls⟩ oracleFuel ls a, Pure.whnf ⟨decls⟩ oracleFuel ls b with
    | .ok a', .ok b' => openEq a' b'
    | _, _ => false

/-- The type of a term of the type `T` at variables, if the variables have the types of the binders. -/
def appTy (decls : List ConstantInfo) (ls : List Local) : Expr → List Expr → Option Expr
  | T, [] => some T
  | .forallE _ D b _, .fvar z :: zs => match ls.find? (·.fvarId == z) with
    | some l => if whnfEq decls ls D l.type then appTy decls ls (b.instantiate1' (.fvar z)) zs else none
    | none => none
  | _, _ => none

/-- The variables of a theorem that are read off by comparing the pattern `p`, below `N` binders, with the term `e`: a
proposal, `decOK` checks the result. A constructor in the pattern is compared with the fields of the match on the variable. -/
def readVars (xs : List Slot) (N : Nat) : Nat → Expr → Expr → List (Nat × Expr) → List (Nat × Expr)
  | 0, _, _, acc => acc
  | _ + 1, .bvar i, .fvar x, acc =>
    if i < N ∧ (acc.any (·.1 == N - 1 - i)) = false then (N - 1 - i, .fvar x) :: acc else acc
  | f + 1, p, .fvar x, acc =>
    match (posOf xs x).bind fun y => xs.findSome? fun s => match s with
        | some (_, ⟨_, some fa⟩) => if fa.y = y ∧ (spine p).1.isConstOf fa.c then some fa else none
        | _ => none with
    | some fa =>
      let ps := (spine p).2
      ((ps.drop (ps.length - fa.n)).zipIdx).foldl (fun acc q => match xs[xs.length - 1 - (fa.q + q.2)]? with
        | some (some (y, _)) => readVars xs N f q.1 (.fvar y) acc
        | _ => acc) acc
    | none => acc
  | f + 1, .app p q, .app a b, acc => readVars xs N f q b (readVars xs N f p a acc)
  | f + 1, .proj _ _ p, .proj _ _ a, acc => readVars xs N f p a acc
  | _, _, _, acc => acc

/-- The variables for the binders of a theorem: those that are read off, and for each other binder a local of its type. A
proposal. -/
def fillVars (decls : List ConstantInfo) (ls : List Local) (asg : List (Nat × Expr)) : Nat → Nat → Expr → List (List Expr)
  | 0, _, _ => [] :: []
  | f + 1, i, .forallE _ D b _ =>
    match asg.find? (·.1 == i) with
    | some (_, z) => (fillVars decls ls asg f (i + 1) (b.instantiate1' z)).map (z :: ·)
    | none => (ls.filter fun l => whnfEq decls ls D l.type).flatMap fun l =>
        (fillVars decls ls asg f (i + 1) (b.instantiate1' (.fvar l.fvarId))).map (.fvar l.fvarId :: ·)
  | _, _, _ => [] :: []

/-- The number of binders, and what stands below them. -/
def stripPis : Expr → Nat × Expr
  | .forallE _ _ b _ => ((stripPis b).1 + 1, (stripPis b).2)
  | e => (0, e)

/-- A constant with the level parameters. -/
def cstP (lps : List Name) (c : Name) (as : List Expr) : Expr := mkAppN (.const c (lps.map .param)) as.toArray

/-- The proposals for the variables of the theorem with the type `T`. -/
def propVars (w : WCtx) (ls : List Local) (xs : List Slot) (K : Nat) (wm : WfM) (as : List Expr) (T : Expr) : List (List Expr) :=
  let (N, p) := stripPis T
  let cur := selfVars K
  fillVars w.decls ls (readVars xs N 64 p (cstP w.lps wm.r (cur ++ [cstP w.lps wm.arg as, cstP w.lps wm.arg cur])) .nil) N 0 T

/-- The term is the constant `c`, with the level parameters, at arguments that are equal to `bs`. -/
def isAt (w : WCtx) (ls : List Local) (xs : List Slot) (c : Name) (bs : List Expr) (e : Expr) : Bool :=
  match spine e with
  | (.const d vs, as) => d = c && isParams vs w.lps && argsEq w.decls ls xs as bs
  | _ => false

/-- The type `T` says that the call at `as` is smaller than the current call. -/
def isDecTy (w : WCtx) (ls : List Local) (xs : List Slot) (K : Nat) (wm : WfM) (as : List Expr) (T : Expr) : Bool :=
  match T with
  | .app (.app r a) b => isAt w ls xs wm.r (selfVars K) r && isAt w ls xs wm.arg as a && isAt w ls xs wm.arg (selfVars K) b
  | _ => false

/-- **The check of a recursive call at `as`, by a relation**: a theorem of the environment, at variables of the scope, says
that the call is smaller. -/
def decOK (w : WCtx) (ls : List Local) (xs : List Slot) (f : Name) (K : Nat) (wm : WfM) (as : List Expr) : Bool :=
  (List.range K).all (fun a => posOf xs (fv a) == some (a + 1)) &&
  (match findConst w.decls f with
    | some (.defnInfo d) => d.levelParams = w.lps && (appTy w.decls ls d.type (selfVars K)).isSome
    | _ => false) &&
  whnfEq w.decls ls (cstP w.lps wm.α as) (cstP w.lps wm.α (selfVars K)) &&
  whnfEq w.decls ls (cstP w.lps wm.r as) (cstP w.lps wm.r (selfVars K)) &&
  wm.decs.any fun d => match findConst w.decls d with
    | some (.thmInfo h) => h.levelParams = w.lps && (propVars w ls xs K wm as h.type).any fun zs =>
        match appTy w.decls ls h.type zs with
        | some T => isDecTy w ls xs K wm as T
        | none => false
    | _ => false

/-- **A recursive call at `as` is smaller**: by the relation of the member `m`, or structurally at its argument `a`. -/
def callOK (w : WCtx) (ls : List Local) (xs : List Slot) (m : SelfM) (as : List Expr) (a : Expr) : Bool :=
  match m.wf with
  | none => isLt w.decls ls xs a
  | some wm => decOK w ls xs m.f m.k wm as

/-- A constant occurs in a term. -/
def hasConst (c : Name) : Expr → Bool
  | .const d _ => d = c
  | .app f a => hasConst c f || hasConst c a
  | .lam _ A b _ | .forallE _ A b _ => hasConst c A || hasConst c b
  | .letE _ T v b _ => hasConst c T || hasConst c v || hasConst c b
  | .mdata _ e | .proj _ _ e => hasConst c e
  | _ => false

/-- What stands at the head of a spine. -/
inductive HeadW where
  /-- the member `i` of the recursive definitions -/
  | slf (i : Nat) (sw : SelfM) (us : List Level)
  /-- `T.casesOn` -/
  | cases (ci : CasesInfo) (iv : InductiveVal)
  | ctor (cv : ConstructorVal) (iv : InductiveVal)
  | quotMk
  | quotLift
  | recr (r : RecursorVal)
  | cst (c : Name) (us : List Level)
  /-- a constant that the walk does not know -/
  | bad
  | other

/-- The form of the head. -/
def headW (w : WCtx) (e : Expr) : HeadW :=
  match e with
  | .const c us =>
    match w.self.bind (·.mem? c) with
    | some (i, sw) => .slf i sw us
    | none =>
    match casesInfo? w.decls c with
    | some ci => match findConst w.decls ci.indName with
      | some (.inductInfo iv) => .cases ci iv
      | _ => .bad
    | none => match findConst w.decls c with
      | some (.ctorInfo cv) => match w.indOf cv with
        | some iv => .ctor cv iv
        | none => .bad
      | some (.quotInfo q) => match q.kind with
        | .ctor => .quotMk
        | .lift => .quotLift
        | _ => .bad
      | some (.recInfo r) => .recr r
      | some (.defnInfo _) | some (.opaqueInfo _) | some (.axiomInfo _) => .cst c us
      | _ => .bad
  | _ => .other

/-- The number of arguments that a head needs. -/
def HeadW.arity : HeadW → Nat
  | .slf _ sw _ => sw.k
  | .cases ci _ => ci.arity
  | .ctor cv _ => cv.numParams + cv.numFields
  | .quotMk => 3
  | .quotLift => 6
  | .recr r => r.numParams + r.numMotives + r.numMinors + r.numIndices + 1
  | _ => 0

/-- A walk through a term and an emitted term, under locals, a scope and a counter. -/
abbrev WalkT : Type := List Local → List Slot → Nat → Expr → LBTerm → Bool

section step

variable (w : WCtx) (rec : WalkT)

/-- The arguments in order. -/
def walkArgs (ls : List Local) (xs : List Slot) (k : Nat) : List Expr → List LBTerm → Bool
  | [], [] => true
  | a :: as, t :: ts => rec ls xs k a t && walkArgs ls xs k as ts
  | _, _ => false

/-- An alternative under fields with the tags `gs`. A field without a `λ` is added by `η`. -/
def walkAlt : List SlotTag → List Local → List Slot → Nat → Expr → LBTerm → Bool
  | [], ls, xs, k, e, tb => rec ls xs k e tb
  | g :: gs, ls, xs, k, .lam x A b _, tb =>
    walkAlt gs (⟨fv k, x, A, none⟩ :: ls) (some (fv k, g) :: xs) (k + 1) (b.instantiate1' (.fvar (fv k))) tb
  | g :: gs, ls, xs, k, e, tb =>
    match Pure.inferType ⟨w.decls⟩ oracleFuel ls .nil e with
    | .ok T => match Pure.whnf ⟨w.decls⟩ oracleFuel ls T with
      | .ok (.forallE x A _ _) =>
        walkAlt gs (⟨fv k, x, A, none⟩ :: ls) (some (fv k, g) :: xs) (k + 1) (.app e (.fvar (fv k))) tb
      | _ => false
    | .error _ => false

/-- The alternatives with the tags of their fields and their scopes. -/
def walkAlts (ls : List Local) (k : Nat) :
    List Expr → List (List SlotTag × List Slot) → List (List BinderName × LBTerm) → Bool
  | [], [], [] => true
  | a :: as, (gs, xs) :: ns, (nms, t) :: bs =>
    nms.length == gs.length && walkAlt w rec gs ls xs k a t && walkAlts ls k as ns bs
  | _, _, _ => false

/-- The `let`s of the minor premises of a recursor, and then the rest `body`. -/
def walkLets (ls : List Local) (k : Nat) (body : List Slot → LBTerm → Bool) :
    List Slot → List Expr → LBTerm → Bool
  | xs, [], tb => body xs tb
  | xs, m :: ms, .letIn _ tm tb => rec ls xs k m tm && walkLets ls k body (none :: xs) ms tb
  | _, _, _ => false

/-- The number of fields of the alternatives. -/
def altNs (ci : CasesInfo) : List Nat :=
  ci.altNumParams.toList.map fun
    | .ctor _ n => n
    | .default n => n

/-- The tags of the fields of the alternatives, and their scopes, if the major premise is `m`. -/
def altTags (ci : CasesInfo) (iv : InductiveVal) (ls : List Local) (xs : List Slot) (m : Expr) : List (List SlotTag × List Slot) :=
  (altNs ci).mapIdx fun c n =>
    (withFact (factOf w.decls w.self ls xs m iv c n) (fieldTags w.decls w.self (tagOf xs m) ci.indName c n),
      nulScope (factOf w.decls w.self ls xs m iv c n) n xs)

/-- **A `casesOn` with all its arguments.** -/
def walkCases (ci : CasesInfo) (iv : InductiveVal) (ls : List Local) (xs : List Slot) (k : Nat)
    (e : Expr) (as : List Expr) (tb : LBTerm) : Bool :=
  match tb, as[ci.discrPos]? with
  | .case (i, np) tm brs, some m =>
    iidB i (WCtx.iid iv) && np == iv.numParams && w.declB iv false && w.isData ls e && w.isData ls m &&
      rec ls xs k m tm && walkAlts w rec ls k (as.drop ci.altsRange.lower) (altTags w ci iv ls xs m) brs
  | _, _ => false

/-- **A `casesOn` on an equation**, as in `match h : a = b with | rfl => m`: the eraser emits the alternative `m`, since `Eq.refl` has no
fields. The types agree by the equation, as for the recursor of `Eq` (`walkCast`). -/
def walkEqCases (ci : CasesInfo) (iv : InductiveVal) (ls : List Local) (xs : List Slot) (k : Nat) (as : List Expr) (tb : LBTerm) : Bool :=
  match as[ci.altsRange.lower]? with
  | some m => iv.name == ``Eq && rec ls xs k m tb
  | none => false

/-- The recursive fields of a constructor are its last fields, and none of them is a function. If a recursive field
stands before another field, then the kernel term wraps the minor premise, and the type of the wrapper does not give a
type of the minor premise (`MinorCheck.MinorsTyped`). -/
def fieldsLast (mi : RecMinor) : Bool :=
  mi.ihs.map (fun h => (h.field, h.binders)) ==
    (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, .nil)

/-- **The recursor of an inductive type without constructors**, as in `False.elim` and `absurd`: there is no element of the
type, so the eraser may emit any closed term. -/
def walkEmpty (r : RecursorVal) (xs : List Slot) (tb : LBTerm) : Bool :=
  match recData w.decls r with
  | some (_, minors, _) => r.name == mkRecName r.getMajorInduct && r.numMinors == 0 && minors.all fieldsLast &&
      closedn xs.length (an tb)
  | none => false

/-- The emitted recursor of `Eq`, below the `let` of its minor premise: it returns the minor premise. -/
def castFix : LBTerm := .fix (⟨.anon, .lambda .anon (.lambda .anon (.bvar 3)), 1⟩ :: .nil) 0

/-- **A cast**: the recursor of `Eq`. The minor premise is bound by a `let`; the index is walked, and the proof is `□`. -/
def walkCast (r : RecursorVal) (ls : List Local) (xs : List Slot) (k : Nat) (as : List Expr) (tb : LBTerm) : Bool :=
  match recData w.decls r, as, tb with
  | some (iv :: .nil, minors, _), [_, _, _, m, b, _], .letIn _ tm (.app (.app f ti) .box) =>
    r.name == mkRecName r.getMajorInduct && iv.name == ``Eq && minors.all fieldsLast && lbEqB (an f) castFix &&
      rec ls xs k m tm && rec ls (none :: xs) k b ti
  | _, _, _ => false

/-- **A recursor with all its arguments**, on data without indices. -/
def walkRecD (r : RecursorVal) (ls : List Local) (xs : List Slot) (k : Nat) (e : Expr) (as : List Expr)
    (tb : LBTerm) : Bool :=
  match recData w.decls r, as.getLast? with
  | some (ivs, minors, j), some m =>
    r.name == mkRecName r.getMajorInduct && ivs.all (·.numIndices == 0) &&
      minors.all fieldsLast && w.isData ls e && w.isData ls m &&
      ivs.all (w.declB · false) &&
      walkLets rec ls k (fun xs' tb' => match tb' with
          | .app f t => lbEqB (an f) (recFixG r.numMinors r.numParams ivs minors j) && rec ls xs' k m t
          | _ => false) xs ((as.drop (r.numParams + r.numMotives)).take r.numMinors) tb
  | _, _ => false

/-- **A recursor with all its arguments.** -/
def walkRec (r : RecursorVal) (ls : List Local) (xs : List Slot) (k : Nat) (e : Expr) (as : List Expr)
    (tb : LBTerm) : Bool :=
  walkEmpty w r xs tb || walkCast w rec r ls xs k as tb || walkRecD w rec r ls xs k e as tb

/-- A spine whose head has exactly the arguments it needs. -/
def walkHead (h : HeadW) (ls : List Local) (xs : List Slot) (k : Nat) (e : Expr) (as : List Expr)
    (tb : LBTerm) : Bool :=
  match h with
  -- a recursive call that is smaller
  | .slf q sw us => match lbSpine tb List.nil, as[sw.j]? with
    | (.bvar i, ts), some a =>
      i + 1 + q == xs.length && isParams us w.lps && w.isData ls e && callOK w ls xs sw as a && walkArgs rec ls xs k as ts
    | _, _ => false
  | .cst c us => match tb with
    | .const kn => kn == toKername c && w.S.contains (c, us.map (zAt w.lps w.p)) && w.isData ls e
    | _ => false
  | .ctor cv iv => match lbSpine tb List.nil with
    | (.construct i t .nil, ts) =>
      iidB i (WCtx.iid iv) && t == cv.cidx && w.declB iv true && walkArgs rec ls xs k as ts
    | _ => false
  | .quotMk => match as with
    | [_, _, a] => rec ls xs k a tb
    | _ => false
  | .quotLift => match as, tb with
    | [_, _, _, f, _, a], .app tf ta => w.isData ls e && rec ls xs k f tf && rec ls xs k a ta
    | _, _ => false
  | .cases ci iv => walkCases w rec ci iv ls xs k e as tb || walkEqCases rec ci iv ls xs k as tb
  | .recr r => walkRec w rec r ls xs k e as tb
  | .bad | .other => false

/-- A term with too few arguments, against a `λ`: one argument is added by `η`. -/
def walkEta (ls : List Local) (xs : List Slot) (k : Nat) (e : Expr) (tb : LBTerm) : Bool :=
  match tb with
  | .lambda _ tb => match Pure.inferType ⟨w.decls⟩ oracleFuel ls .nil e with
    | .ok T => match Pure.whnf ⟨w.decls⟩ oracleFuel ls T with
      | .ok (.forallE x A _ _) =>
        rec (⟨fv k, x, A, none⟩ :: ls) (some (fv k, ⟨.no, none⟩) :: xs) (k + 1) (.app e (.fvar (fv k))) tb
      | _ => false
    | .error _ => false
  | _ => false

/-- An application with more arguments than its head needs. -/
def walkApp (ls : List Local) (xs : List Slot) (k : Nat) (e : Expr) (tb : LBTerm) : Bool :=
  match e, tb with
  | .app f a, .app tf ta => w.isData ls e && rec ls xs k f tf && rec ls xs k a ta
  | _, _ => false

/-- An application or a constant, by its head and its number of arguments. -/
def walkSpine (ls : List Local) (xs : List Slot) (k : Nat) (e : Expr) (tb : LBTerm) : Bool :=
  match headW w (spine e).1 with
  | .bad => false
  | .other => walkApp w rec ls xs k e tb
  | hw =>
    if (spine e).2.length < hw.arity then walkEta w rec ls xs k e tb
    else if (spine e).2.length = hw.arity then walkHead w rec hw ls xs k e (spine e).2 tb
    else walkApp w rec ls xs k e tb

/-- **A step of computation in the source**, and the same step in the emitted term, if it has the redex too.

* A definition of the source is replaced by its value; if the emitted term has the declared body of this constant at the
  head, then this body is put there too. If it has another head, then the eraser inlined the definition.
  `both`: the first case is allowed.
* `(fun x => b) a`: an abstraction `a` is substituted; another argument is bound by a `let`, and the new variable has the
  tag of `a`. -/
def walkRed (both : Bool) (ls : List Local) (xs : List Slot) (k : Nat) (e : Expr) (tb : LBTerm) : Bool :=
  match spine e, lbSpine tb List.nil with
  | (.lam x A b _, a :: as), (tf, ts) => match tf, ts with
    | .lambda _ tb', ta :: ts' => match a, ta with
      | .lam .., .lambda .. =>
        closedn xs.length (an tb) &&
          rec ls xs k (mkAppN (b.instantiate1' a) as.toArray) (mkApps (instAt ta 0 tb') ts')
      | _, _ => closedn xs.length (an tb) && rec ls xs k a ta &&
          rec (⟨fv k, x, A, some a⟩ :: ls) (some (fv k, ⟨tagOf xs a, none⟩) :: xs) (k + 1)
            (mkAppN (b.instantiate1' (.fvar (fv k))) as.toArray) (mkApps tb' (ts'.map (lbLift 1 0)))
    | _, _ => rec ls xs k (mkAppN (b.instantiate1' a) as.toArray) tb
  | (.const c us, as), (tf, ts) => match headW w (.const c us), findConst w.decls c with
    | .cst _ _, some (.defnInfo d) =>
      let e' := mkAppN (Pure.instLevels d.levelParams us d.value) as.toArray
      match tf with
      | .const kn => if kn = toKername c then match bodyOf? w.lenv kn with
          | some b => both && closedn 0 (an b) && closedn xs.length (an tb) && rec ls xs k e' (mkApps b ts)
          | none => false
        else rec ls xs k e' tb
      | _ => rec ls xs k e' tb
    | _, _ => false
  | _, _ => false

/-- The value of the definition `c` begins with a `casesOn` or a recursor (as a `casesOn` for some of the constructors), perhaps after other
definitions: a matcher, or a function like `Option.map`. -/
def startsWithCases (decls : List ConstantInfo) : Nat → Name → Bool
  | 0, _ => false
  | f + 1, c => (casesInfo? decls c).isSome || match findConst decls c with
    | some (.recInfo _) => true
    | some (.defnInfo d) => match head d.value with
      | .const c' _ => startsWithCases decls f c'
      | _ => false
    | _ => false
where
  /-- The head below abstractions, also those that are applied (as in `match h : n with`). -/
  head : Expr → Expr
    | .lam _ _ b _ | .mdata _ b | .letE _ _ _ b _ => head b
    | .app g _ => head g
    | e => e

/-- What a walk below a recursive definition does with an application: it compares the spines (`none`), or it takes a step
of computation (`some both`, see `walkRed`). The heads decide, so a refusal needs no search.

* The head is an abstraction: a step.
* The head is a constant that is no constructor, `casesOn` or recursor. If the emitted term has another head, the eraser
  inlined the constant: a step in the source. If it has the same head, the spines are compared, except for a matcher
  whose alternatives have recursive calls: only its body says which variables of the alternatives are smaller. A function that does not
  begin with a case distinction, as `List.map`, is no matcher: what is known at its arguments is in the arguments. -/
def redPlan (sw : SelfW) (e : Expr) (tb : LBTerm) : Option Bool :=
  match spine e with
  | (.lam .., _) => some false
  | (.const c us, as) => match headW w (.const c us) with
    | .cst _ _ => match (lbSpine tb List.nil).1 with
      | .const kn => if kn = toKername c then
          if as.any (fun a => match a with | .lam .. => sw.any (fun m => hasConst m.f a) | _ => false) && startsWithCases w.decls 16 c then
            some true
          else none
        else some false
      | _ => some false
    | _ => none
  | _ => none

/-- An application or a constant. -/
def walkApps (ls : List Local) (xs : List Slot) (k : Nat) (e : Expr) (tb : LBTerm) : Bool :=
  match w.self.bind fun sw => redPlan w sw e tb with
  | none => walkSpine w rec ls xs k e tb
  | some both => walkRed w rec both ls xs k e tb

/-- One node. -/
def walkStep : WalkT := fun ls xs k e tb =>
  match e, tb with
  | e, .box => w.isBox ls e
  | .mdata _ e, tb => rec ls xs k e tb
  | .fvar x, tb => match tb with
    | .bvar i => match xs[i]? with
      | some (some (y, _)) => y == x
      | _ => false
    | _ => false
  | .lam x A b _, tb => match tb with
    | .lambda _ tb =>
      rec (⟨fv k, x, A, none⟩ :: ls) (some (fv k, ⟨.no, none⟩) :: xs) (k + 1) (b.instantiate1' (.fvar (fv k))) tb
    | _ => false
  | .letE x T v b _, tb => match tb with
    | .letIn _ va tb => rec ls xs k v va &&
        rec (⟨fv k, x, T, some v⟩ :: ls) (some (fv k, ⟨tagOf xs v, none⟩) :: xs) (k + 1) (b.instantiate1' (.fvar (fv k))) tb
    | _ => false
  | .lit (.natVal n), tb => match findConst w.decls ``Nat with
    | some (.inductInfo iv) => w.declB iv true && isNum (WCtx.iid iv) n tb
    | _ => false
  | .proj S i e, tb => match tb, findConst w.decls S with
    | .proj pi te, some (.inductInfo iv) =>
      iidB pi.indType (WCtx.iid iv) && pi.paramCount == iv.numParams && pi.fieldIdx == i && w.declB iv false &&
        w.isData ls (.proj S i e) && w.isData ls e && rec ls xs k e te
    | _, _ => false
  | e, tb => walkApps w rec ls xs k e tb

end step

/-- **The walk.** -/
def walk (w : WCtx) : Nat → WalkT
  | 0 => fun _ _ _ _ _ => false
  | fuel + 1 => walkStep w (walk w fuel)

/-- The check of a constant at a pattern: a definition whose value has the declared body as an erasure at the
pattern. -/
def checkValAt (decls : List ConstantInfo) (lenv : GlobalDeclarations) (S : List At) (a : At) : Bool :=
  match findConst decls a.1, bodyOf? lenv (toKername a.1) with
  | some (.defnInfo d), some b =>
    a.2.length == d.levelParams.length && walk ⟨decls, lenv, S, d.levelParams, a.2, none⟩ travFuel .nil .nil 0 d.value b
  | _, _ => false

/-! ## Recursive definitions -/

/-- A term without metadata, as `@&` of a parameter. `hd`: the term is a function that is applied; there the metadata stay,
since the translation reads a constant below metadata as a head without its arguments. -/
def noMd (hd : Bool) : Expr → Expr
  | .mdata d e => if hd then .mdata d e else noMd false e
  | .app f a => .app (noMd true f) (noMd false a)
  | .lam x A b i => if hd then .lam x A b i else .lam x (noMd false A) (noMd false b) i
  | .forallE x A b i => if hd then .forallE x A b i else .forallE x (noMd false A) (noMd false b) i
  | .letE x T v b n => if hd then .letE x T v b n else .letE x (noMd false T) (noMd false v) (noMd false b) n
  | .proj S i e => if hd then .proj S i e else .proj S i (noMd false e)
  | e => e

/-- Two types begin with `n` binders of the same types, up to metadata. -/
def samePis : Nat → Expr → Expr → Bool
  | 0, _, _ => true
  | n + 1, .forallE _ A b _, .forallE _ A' b' _ => exprEqE (noMd false A) (noMd false A') && samePis n b b'
  | _, _, _ => false

/-- Open `n` binders of a type: the locals, and the rest of the type. -/
def openPis : Nat → Nat → List Local → Expr → Option (List Local × Expr)
  | 0, _, ls, t => some (ls, t)
  | n + 1, k, ls, .forallE x A b _ => openPis n (k + 1) (⟨fv k, x, A, none⟩ :: ls) (b.instantiate1' (.fvar (fv k)))
  | _, _, _, _ => none

/-- The body below `n` abstractions. -/
def stripLams : Nat → LBTerm → Option LBTerm
  | 0, t => some t
  | n + 1, .lambda _ b => stripLams n b
  | _, _ => none

/-- The constants of a term satisfy `p`. -/
def constsB (p : Name → Bool) : Expr → Bool
  | .const d _ => p d
  | .app f a => constsB p f && constsB p a
  | .lam _ A b _ | .forallE _ A b _ => constsB p A && constsB p b
  | .letE _ T v b _ => constsB p T && constsB p v && constsB p b
  | .mdata _ e => constsB p e
  | .proj S _ e => p S && constsB p e
  | _ => true

/-- The name of an inductive type or a constructor. -/
def notConst (decls : List ConstantInfo) (c : Name) : Bool :=
  match findConst decls c with
  | some (.inductInfo _) => true
  | some (.ctorInfo _) => true
  | _ => false

/-- A constant that the walk neither keeps nor unfolds, for example a lemma in a proof. It occurs only below `□`. -/
def WCtx.skipB (w : WCtx) (c : Name) : Bool :=
  !(w.S.any fun a => a.1 = c) && match findConst w.decls c with
    | some (.defnInfo _) => false
    | _ => true

/-- The constants of a term, added to a list. -/
def constsOf : Expr → List Name → List Name
  | .const d _, acc => if acc.contains d then acc else d :: acc
  | .app f a, acc => constsOf f (constsOf a acc)
  | .lam _ A b _, acc | .forallE _ A b _, acc => constsOf A (constsOf b acc)
  | .letE _ T v b _, acc => constsOf T (constsOf v (constsOf b acc))
  | .mdata _ e, acc | .proj _ _ e, acc => constsOf e acc
  | _, acc => acc

/-- Constants that are older than a definition: those of its value, and those of the values of these. The search stops
if it has all of `goal`. -/
def olderThan (decls : List ConstantInfo) (goal : List Name) : Nat → List Name → List Name → List Name
  | 0, _, done | _, [], done => done
  | f + 1, c :: todo, done =>
    if goal.all fun g => done.contains g || (c :: todo).contains g then done ++ (c :: todo) else
    if done.contains c then olderThan decls goal f todo done else
    match findConst decls c with
    | some (.defnInfo d) => olderThan decls goal f (todo ++ constsOf d.value .nil) (c :: done)
    | _ => olderThan decls goal f todo (c :: done)

/-- The terms are the variables `i, i + 1, …`. -/
def isVars : Nat → List Expr → Bool
  | _, [] => true
  | i, .fvar x :: as => x == fv i && isVars (i + 1) as
  | _, _ => false

/-- The terms are the bound variables `n - 1, …, 0`. -/
def isBVars : Nat → List Expr → Bool
  | 0, [] => true
  | n + 1, .bvar i :: as => i == n && isBVars n as
  | _, _ => false

/-- **The right side of an unfolding equation** `∀ ys, f xs ys = r`, as the function `fun ys => r`: `n` binders are left of
the `N` binders `ys`. The left side is checked: it is `f` at the `K` variables of the scope and at `ys`. -/
def eqnAt (lps : List Name) (f : Name) (K N : Nat) : Nat → Expr → Option Expr
  | 0, t => match spine t with
    | (.const c _, [_, lhs, rhs]) => match spine lhs with
      | (.const g us, as) =>
        if c = ``Eq && g = f && isParams us lps && as.length == K + N && isVars 0 (as.take K) && isBVars N (as.drop K) then
          some rhs else none
      | _ => none
    | _ => none
  | n + 1, .forallE x A b i => (eqnAt lps f K N n b).map fun r => .lam x A r i
  | _, _ => none

/-- The definition `f` at the variables of its arguments. -/
def selfApp (f : Name) (lps : List Name) (k : Nat) : Expr := mkAppN (.const f (lps.map .param)) (selfVars k).toArray

/-- The scope of the body of the member `m` of a fixpoint with `Ns` members: the variables of the fixpoint, and then the
arguments. -/
def selfScope (Ns : Nat) (m : SelfM) : List Slot :=
  ((List.range m.k).map fun i => some (fv i, ⟨if i = m.j then .top else .no, none⟩)).reverse ++ List.replicate Ns none

/-- The type of the argument `j` is an inductive type of the block `all` at the levels `vs`, at its parameters and
indices. -/
def recArgOK (decls : List ConstantInfo) (ls : List Local) (all : List Name) (vs : List Level) (j : Nat) : Bool :=
  match Pure.inferType ⟨decls⟩ oracleFuel ls .nil (.fvar (fv j)) with
  | .ok T => match Pure.whnf ⟨decls⟩ oracleFuel ls T with
    | .ok T => match spine T with
      | (.const I us, as) => match findConst decls I with
        | some (.inductInfo iv) => iv.all = all && levelsEqE us vs && as.length == iv.numParams + iv.numIndices
        | _ => false
      | _ => false
    | _ => false
  | _ => false

/-- **The check of the member `m` of a block of recursive definitions** of `Ns` members, with the emitted body `tb₀`.
The theorem `m.thm` says that the definition at variables is equal to a term, and `tb₀` is an erasure of this term, where
each recursive call is at a structurally smaller argument. The form of the statement is checked; that the theorem has a
proof is a fact of the environment. `w`: the walk below the block; `f₀`: a constant than which all constants of the term
are older, up to the members, with the value `v₀`. -/
def checkMem (w : WCtx) (v₀ : Expr) (all : List Name) (vs : List Level) (sw : SelfW) (m : SelfM) (ra : Nat)
    (tb₀ : LBTerm) : Bool :=
  match findConst w.decls m.f, findConst w.decls m.thm with
  | some (.defnInfo d), some (.thmInfo h) =>
    d.levelParams = w.lps && h.levelParams = w.lps && ra < m.k && m.j < m.k && samePis (m.k + m.n) d.type h.type &&
      match openPis m.k 0 .nil h.type, stripLams m.k tb₀ with
      | some (ls, t), some tb => match eqnAt w.lps m.f m.k m.n m.n t with
        | some rhs =>
          w.isData ls (selfApp m.f w.lps m.k) && recArgOK w.decls ls all vs m.j &&
          (let goal := (constsOf rhs .nil).filter (fun c => (sw.mem? c).isNone && !notConst w.decls c && !w.skipB c)
           let old := olderThan w.decls goal (2 ^ 10) (constsOf v₀ .nil) .nil
           constsB (fun c => (sw.mem? c).isSome || notConst w.decls c || w.skipB c || old.contains c) rhs) &&
          walk w travFuel ls (selfScope sw.length m) m.k rhs tb
        | none => false
      | _, _ => false
  | _, _ => false

/-- All members of the block. -/
def checkMems (chk : SelfM → Nat → LBTerm → Bool) : SelfW → List (@FixDef LBTerm) → Bool
  | .nil, .nil => true
  | m :: ms, ⟨_, tb, ra⟩ :: ds => chk m ra tb && checkMems chk ms ds
  | _, _ => false

/-- The inductive type of the argument on which the first member recurses: its block and its levels. -/
def recBlk (decls : List ConstantInfo) (sw : SelfW) : Option (List Name × List Level) :=
  match sw with
  | .nil => none
  | m :: _ => match findConst decls m.f with
    | some (.defnInfo d) => match openPis m.k 0 .nil d.type with
      | some (ls, _) => match Pure.inferType ⟨decls⟩ oracleFuel ls .nil (.fvar (fv m.j)) with
        | .ok T => match Pure.whnf ⟨decls⟩ oracleFuel ls T with
          | .ok T => match spine T with
            | (.const I us, _) => match findConst decls I with
              | some (.inductInfo iv) => some (iv.all, us)
              | _ => none
            | _ => none
          | _ => none
        | _ => none
      | _ => none
    | _ => none

/-- The definition `c` with the level parameters `lps`. -/
def isDefP (decls : List ConstantInfo) (lps : List Name) (c : Name) : Bool :=
  match findConst decls c with
  | some (.defnInfo d) => d.levelParams = lps
  | _ => false

/-- **The check of a measure by a relation**: the theorem `wm.ind` says at the arguments of the member `m` that there is
induction along the relation `wm.r` on `wm.α`. -/
def wfInd (decls : List ConstantInfo) (lps : List Name) (m : SelfM) (wm : WfM) : Bool :=
  isDefP decls lps wm.α && isDefP decls lps wm.r && isDefP decls lps wm.arg &&
  match findConst decls m.f, findConst decls wm.ind with
  | some (.defnInfo d), some (.thmInfo h) => d.levelParams = lps && h.levelParams = lps && samePis m.k d.type h.type &&
      match openPis m.k 0 .nil h.type with
      | some (_, .app (.app (.app g a) r) x) => (match g with
          | .lam _ (.sort u) _ _ => exprEqE g (wfW u)
          | _ => false) && openEq a (cstP lps wm.α (selfVars m.k)) && openEq r (cstP lps wm.r (selfVars m.k)) &&
          openEq x (cstP lps wm.arg (selfVars m.k))
      | _ => false
  | _, _ => false

/-- The measures of a block: a relation is only for a block with one member. -/
def wfOK (decls : List ConstantInfo) (lps : List Name) (sw : SelfW) : Bool :=
  sw.all fun m => match m.wf with
    | none => true
    | some wm => sw.length == 1 && wfInd decls lps m wm

/-- **The check of a recursive definition at a pattern.** The declared body is the fixpoint of a block, and all bodies of
the block are erasures of the right sides of the unfolding equations. -/
def checkRecAt (decls : List ConstantInfo) (lenv : GlobalDeclarations) (S : List At) (sw : SelfW) (a : At) : Bool :=
  match findConst decls a.1, bodyOf? lenv (toKername a.1), recBlk decls sw with
  | some (.defnInfo d), some (.fix ds i), some (all, vs) =>
    a.2.length == d.levelParams.length && (match sw[i]? with | some m => m.f = a.1 | none => false) &&
      wfOK decls d.levelParams sw && checkMems (checkMem ⟨decls, lenv, S, d.levelParams, a.2, some sw⟩ d.value all vs sw) sw ds
  | _, _, _ => false

/-- The check of a constant at a pattern, by its value or by its unfolding equation. -/
def checkAt (decls : List ConstantInfo) (lenv : GlobalDeclarations) (S : List At) (sws : List SelfW) (a : At) : Bool :=
  match bodyOf? lenv (toKername a.1) with
  | some (.fix _ _) => (sws.any fun sw => (sw.mem? a.1).isSome && checkRecAt decls lenv S sw a) || checkValAt decls lenv S a
  | _ => checkValAt decls lenv S a

/-- **The check of a program**: every constant of `S` at its pattern, and the main term. It reads the
declarations of the shipped eraser. `sws`: proposals for the recursive definitions. -/
def checkProg (decls : List ConstantInfo) (lenv : GlobalDeclarations) (S : List At) (sws : List SelfW) (e : Expr)
    (tb : LBTerm) : Bool :=
  S.all (checkAt decls lenv S sws) && walk ⟨decls, lenv, S, .nil, .nil, none⟩ travFuel .nil .nil 0 e tb

/-- **The proposals for the member `f` of a block**, with the theorem that Lean generates (`f.eq_def`): each argument whose
type is an inductive type, first with all arguments of the equation, then with the last `n` of them as abstractions. Only the
type of the theorem is read: the view of the command has it as an axiom, and `checkMem` asks for the theorem in the program.
If the view has a measure by a relation for `f` (`findWf`), then the calls are checked by it. An equation of `WfGen.addWf` is taken in
place of Lean's. -/
def findMem (view : EnvView) (decls : List ConstantInfo) (f : Name) : Option (List ConstantInfo × List SelfM) :=
  match ((view.find? (WfGen.nEq f)).orElse fun _ => view.find? (.str f "eq_def")).filter fun ci => ci matches .thmInfo _ | .axiomInfo _ with
  | some h =>
    let k := pis h.type
    match openPis k 0 .nil h.type with
    | some (ls, _) =>
      let (cis, wf, ns) := match findWf with
        | some (cis, wm, K) => (cis, some wm, if K ≤ k then (k - K) :: .nil else .nil)
        | none => (.nil, none, List.range k)
      some (h :: cis, ns.flatMap fun n => (List.range (k - n)).filterMap fun j =>
        match Pure.inferType ⟨decls⟩ oracleFuel ls .nil (.fvar (fv j)) with
        | .ok T => match Pure.whnf ⟨decls⟩ oracleFuel ls T with
          | .ok T => match spine T with
            | (.const I _, _) => match findConst decls I with
              | some (.inductInfo _) => some ⟨f, h.name, k - n, j, n, wf⟩
              | _ => none
            | _ => none
          | _ => none
        | _ => none)
    | none => none
  | _ => none
where
  pis : Expr → Nat
    | .forallE _ _ b _ => pis b + 1
    | _ => 0
  /-- The measure that `WfGen.addWf` made for `f`, its declarations, and the number of arguments. For the copy `g._repl` of `g`, in which
  functions are replaced, this is the measure of `g`: its statements mention `g` only in the arguments of nested calls. -/
  findWf : Option (List ConstantInfo × WfM × Nat) := (ofName f).orElse fun _ => match f with
    | .str g "_repl" => ofName g
    | _ => none
  ofName (f : Name) : Option (List ConstantInfo × WfM × Nat) :=
    match view.find? (WfGen.nType f), view.find? (WfGen.nRel f), view.find? (WfGen.nArg f), view.find? (WfGen.nInd f) with
    | some a, some r, some x, some i =>
      let ds := decs f 256 0
      some (a :: r :: x :: i :: ds, ⟨a.name, r.name, x.name, i.name, ds.map (·.name)⟩, pis a.type)
    | _, _, _, _ => none
  decs (f : Name) : Nat → Nat → List ConstantInfo
    | 0, _ => .nil
    | m + 1, i => match view.find? (WfGen.nDec f i) with
      | some d => d :: decs f m (i + 1)
      | none => .nil

/-- One proposal for each member. -/
def selfTuples : List (List SelfM) → List SelfW
  | .nil => .nil :: .nil
  | ms :: mss => ms.flatMap fun m => (selfTuples mss).map (m :: ·)

/-- **The proposals for the recursive definitions of a program**, and the theorems with their equations, for each
declared fixpoint. The members of a block are those of the definition in Lean. The result needs no proof, since
`checkProg` checks it. -/
def findSelf (view : EnvView) (decls : List ConstantInfo) (lenv : GlobalDeclarations) :
    List ConstantInfo × List SelfW :=
  decls.foldr (fun ci acc => match ci, bodyOf? lenv (toKername ci.name) with
    | .defnInfo d, some (.fix ds _) =>
      if acc.2.any fun sw => (sw.mem? d.name).isSome then acc else
      match (if ds.length = 1 then d.name :: .nil else d.all).mapM (findMem view decls) with
      | some ps => (ps.flatMap (·.1) ++ acc.1, selfTuples (ps.map (·.2)) ++ acc.2)
      | none => acc
    | _, _ => acc) (.nil, .nil)

/-- The patterns that a walk needs: the constants of the source with the patterns of their level arguments. -/
def neededIn (lps : List Name) (p : List Bool) : Expr → List At → List At
  | .const c us, acc => let a := (c, us.map (zAt lps p)); if acc.contains a then acc else a :: acc
  | .app f a, acc => neededIn lps p f (neededIn lps p a acc)
  | .lam _ _ b _, acc | .mdata _ b, acc | .proj _ _ b, acc => neededIn lps p b acc
  | .letE _ _ v b _, acc => neededIn lps p v (neededIn lps p b acc)
  | _, acc => acc

/-- The constants of λ□ that occur in a term. -/
def constsLB : Nat → LBTerm → List Kername → List Kername
  | 0, _, acc => acc
  | _ + 1, .const kn, acc => if acc.contains kn then acc else kn :: acc
  | f + 1, .lambda _ b, acc | f + 1, .proj _ b, acc => constsLB f b acc
  | f + 1, .letIn _ a b, acc | f + 1, .app a b, acc => constsLB f a (constsLB f b acc)
  | f + 1, .construct _ _ as, acc => as.foldr (constsLB f) acc
  | f + 1, .case _ d bs, acc => constsLB f d (bs.foldr (fun b => constsLB f b.2) acc)
  | f + 1, .fix ds _, acc => ds.foldr (fun d => constsLB f d.body) acc
  | _, _, acc => acc

/-- The kept constants of a source `e` with the emitted constants `ks`. A definition of the source that is not emitted
was inlined; then the constants of its value count, to the depth of the fuel. -/
def neededKs (decls : List ConstantInfo) (ks : List Kername) (lps : List Name) (p : List Bool) :
    Nat → Expr → List At → List At
  | 0, _, acc => acc
  | f + 1, e, acc => (neededIn lps p e .nil).foldr (fun c acc =>
      if ks.contains (toKername c.1) then if acc.contains c then acc else c :: acc
      else match findConst decls c.1 with
        | some (.defnInfo d) => neededKs decls ks d.levelParams c.2 f d.value acc
        | _ => acc) acc

/-- The right sides of the unfolding equations of the block of the constant `c`. -/
def eqnRhs (decls : List ConstantInfo) (sws : List SelfW) (c : Name) : List Expr :=
  match sws.find? fun sw => (sw.mem? c).isSome with
  | some sw => sw.filterMap fun m => match findConst decls m.thm with
    | some (.thmInfo h) => body h.type
    | _ => none
  | none => .nil
where
  body : Expr → Option Expr
    | .forallE _ _ b _ => body b
    | .app _ r => some r
    | _ => none

/-- **The list `S` for a program**: a search. Its result needs no proof, since `checkProg` checks it. A constant of
the source that does not occur in the emitted body is left out. -/
def closeS (decls : List ConstantInfo) (lenv : GlobalDeclarations) (sws : List SelfW) :
    Nat → List At → List At → List At
  | 0, _, done | _, [], done => done
  | f + 1, a :: todo, done =>
    if done.contains a then closeS decls lenv sws f todo done else
    match findConst decls a.1, bodyOf? lenv (toKername a.1) with
    | some (.defnInfo d), some b =>
      let new := match eqnRhs decls sws a.1 with
        | r :: rs => (r :: rs).foldr (neededKs decls (constsLB travFuel b .nil) d.levelParams a.2 3) .nil
        | .nil => (neededIn d.levelParams a.2 d.value .nil).filter fun c =>
            (constsLB travFuel b .nil).contains (toKername c.1)
      closeS decls lenv sws f (new ++ todo) (a :: done)
    | _, _ => closeS decls lenv sws f todo (if isKept decls a.1 then a :: done else done)

def findS (decls : List ConstantInfo) (lenv : GlobalDeclarations) (sws : List SelfW) (e : Expr) (tb : LBTerm) :
    List At :=
  let ks := constsLB travFuel tb .nil
  closeS decls lenv sws (2 ^ 20) ((neededIn .nil .nil e .nil).filter fun c => ks.contains (toKername c.1)) .nil

end NaturalModel.E4.Gen
