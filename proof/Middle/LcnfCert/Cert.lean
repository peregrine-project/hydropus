import Middle.LcnfCert.Rel
import Middle.LcnfCert.EvalN

/-!
# Certificates for the relation, and their checker

One type of certificates for each judgement of `Rel.lean`, with a constructor for each rule:

| judgement | certificate | checker |
|---|---|---|
| `KStep` | `KC` | `kstep`: the term after the steps |
| `NoEval` | a path | `noEvalB` |
| `Evals` | `EC` | `evalsOut`: the term that has a value |
| `ArgR` | `AC` | `argOut`: the λ□ term of the argument |
| `LetR` | `LC` | `letOut`: the type and the λ□ term of the `let` value |
| `CRel` | `CC` | `chk` |
| `Ents` | `EntC` | `chkEnts` |

The checker recurses on the certificate and does not search. Its soundness is in the files `Check*.lean`.
A strict context `E` with its hole is given by the path to the hole, so `StrictAt` holds by construction.

`Fresh` is tested on names only (`freshB`): every term in the context is scoped (tested where it is added), so a name that is
not in scope does not occur in one.
-/

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof LcnfProof.KlSim

set_option autoImplicit false

namespace LcnfGen

-- a notation of the imported files takes `x []`
local notation "[]" => List.nil

/-! ## Equality of types -/

mutual
def rtEq : RT → RT → Bool
  | .top, .top => true
  | .erased, .erased => true
  | .nat, .nat => true
  | .var i, .var j => i == j
  | .self i, .self j => i == j
  | .arr a b, .arr c d => rtEq a c && rtEq b d
  | .mu bl i, .mu bl' j => i == j && rtEqB bl bl'
  | _, _ => false
def rtEqL : List RT → List RT → Bool
  | [], [] => true
  | a :: as, b :: bs => rtEq a b && rtEqL as bs
  | _, _ => false
def rtEqC : List (Name × List RT) → List (Name × List RT) → Bool
  | [], [] => true
  | (n, a) :: as, (m, b) :: bs => n == m && rtEqL a b && rtEqC as bs
  | _, _ => false
def rtEqB : Block → Block → Bool
  | [], [] => true
  | a :: as, b :: bs => rtEqC a b && rtEqB as bs
  | _, _ => false
end

instance : BEq RT := ⟨rtEq⟩

/-! ## Terms -/

mutual
/-- Every free variable satisfies `p`. -/
def allFV (p : FVarId → Bool) : LBTerm → Bool
  | .box | .bvar _ | .const _ | .prim _ => true
  | .fvar y => p y
  | .lambda _ b => allFV p b
  | .letIn _ b b' => allFV p b && allFV p b'
  | .app u v => allFV p u && allFV p v
  | .construct _ _ args => allFVL p args
  | .case _ c brs => allFV p c && allFVB p brs
  | .proj _ c => allFV p c
  | .fix defs _ => allFVD p defs
def allFVL (p : FVarId → Bool) : List LBTerm → Bool
  | [] => true
  | a :: as => allFV p a && allFVL p as
def allFVB (p : FVarId → Bool) : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => allFV p b && allFVB p bs
def allFVD (p : FVarId → Bool) : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => allFV p b && allFVD p ds
end

mutual
/-- Every occurrence of the closed term `s` becomes the variable `x`. -/
def replT (s : LBTerm) (x : FVarId) (t : LBTerm) : LBTerm :=
  if teq t s then .fvar x else
  match t with
  | .box => .box
  | .bvar n => .bvar n
  | .fvar y => .fvar y
  | .const k => .const k
  | .prim p => .prim p
  | .lambda na b => .lambda na (replT s x b)
  | .letIn na b b' => .letIn na (replT s x b) (replT s x b')
  | .app u v => .app (replT s x u) (replT s x v)
  | .construct i n args => .construct i n (replTL s x args)
  | .case ip c brs => .case ip (replT s x c) (replTB s x brs)
  | .proj p c => .proj p (replT s x c)
  | .fix defs i => .fix (replTD s x defs) i
def replTL (s : LBTerm) (x : FVarId) : List LBTerm → List LBTerm
  | [] => []
  | a :: as => replT s x a :: replTL s x as
def replTB (s : LBTerm) (x : FVarId) : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, replT s x b) :: replTB s x bs
def replTD (s : LBTerm) (x : FVarId) : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨n, b, r⟩ :: ds => ⟨n, replT s x b, r⟩ :: replTD s x ds
end

mutual
/-- The variable `y` becomes the index `d` (below `d` binders). -/
def absV (y : FVarId) (d : Nat) : LBTerm → LBTerm
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => if x == y then .bvar d else .fvar x
  | .const k => .const k
  | .prim p => .prim p
  | .lambda na b => .lambda na (absV y (d + 1) b)
  | .letIn na b b' => .letIn na (absV y d b) (absV y (d + 1) b')
  | .app u v => .app (absV y d u) (absV y d v)
  | .construct i n args => .construct i n (absVL y d args)
  | .case ip c brs => .case ip (absV y d c) (absVB y d brs)
  | .proj p c => .proj p (absV y d c)
  | .fix defs i => .fix (absVD y (d + defs.length) defs) i
def absVL (y : FVarId) (d : Nat) : List LBTerm → List LBTerm
  | [] => []
  | a :: as => absV y d a :: absVL y d as
def absVB (y : FVarId) (d : Nat) : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, absV y (d + ns.length) b) :: absVB y d bs
def absVD (y : FVarId) (d : Nat) : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨n, b, r⟩ :: ds => ⟨n, absV y d b, r⟩ :: absVD y d ds
end

/-- Head and arguments. -/
def spine: LBTerm → List LBTerm → LBTerm × List LBTerm
  | .app f a, as => spine f (a :: as)
  | t, as => (t, as)

/-! ## Paths to strict positions -/

inductive Dir where
  | appL | appR | letB | scrut | proj
  deriving Inhabited, BEq, Repr

/-- `f` applied at the end of the path. -/
def atPath : List Dir → (LBTerm → Option LBTerm) → LBTerm → Option LBTerm
  | [], f, t => f t
  | .appL :: p, f, .app u v => (atPath p f u).map (.app · v)
  | .appR :: p, f, .app u v => (atPath p f v).map (.app u ·)
  | .letB :: p, f, .letIn na b c => (atPath p f b).map (.letIn na · c)
  | .scrut :: p, f, .case ip d brs => (atPath p f d).map (.case ip · brs)
  | .proj :: p, f, .proj q d => (atPath p f d).map (.proj q ·)
  | _, _, _ => none

/-- The subterm at the end of the path. -/
def subAt : List Dir → LBTerm → Option LBTerm
  | [], t => some t
  | .appL :: p, .app u _ => subAt p u
  | .appR :: p, .app _ v => subAt p v
  | .letB :: p, .letIn _ b _ => subAt p b
  | .scrut :: p, .case _ d _ => subAt p d
  | .proj :: p, .proj _ d => subAt p d
  | _, _ => none

/-! ## The fixed data of a check -/

/-- The table `T`, the lemmas, and the constructors of the environment by name (computed once from `T.lenv`). -/
structure CEnv where
  T : Tab
  L : Array Lem
  ctors : Std.HashMap Name (List (InductiveId × Nat))
  /-- the entries of the builtins -/
  C0 : Array Ent := #[]
  /-- the builtin `getObjTagNat` of `T.P` returns `i` on a value of the constructor `n` if this is `some i` (`TagOf`) -/
  tag : Name → Option Nat := fun _ => none

def ctorTable (lenv : GlobalDeclarations) : Std.HashMap Name (List (InductiveId × Nat)) :=
  lenv.foldl (init := {}) fun m (kn, d) => match d with
    | .inductiveDecl mib => mib.bodies.zipIdx.foldl (init := m) fun m (oib, i) =>
        oib.ctors.zipIdx.foldl (init := m) fun m (cb, c) =>
          let n := cb.name.toName
          m.insert n ((⟨kn, i⟩, c) :: m.getD n [])
    | _ => m

/-- The λ□ constructor of the name `n`, if there is exactly one. -/
def CEnv.ctorOf (E : CEnv) (n : Name) : Option (InductiveId × Nat) :=
  match E.ctors.getD n [] with
  | [p] => if E.T.cn p.1 p.2 == some n then some p else none
  | _ => none

def inScope (Γ : Ctx) (x : FVarId) : Bool :=
  Γ.D.any (·.1 == x) || Γ.V.any (·.1 == x) || Γ.K.any (·.1 == x)

def scopedB (Γ : Ctx) (t : LBTerm) : Bool := closedn 0 t && allFV (inScope Γ) t

/-- `VForm`; `n` counts the arguments passed so far. -/
def vformN (E : CEnv) (Γ : Ctx) : Nat → LBTerm → Bool
  | 0, .fvar x => inScope Γ x
  | 0, .box => true
  | 0, .lambda na b => scopedB Γ (.lambda na b)
  | 0, .fix defs i => scopedB Γ (.fix defs i)
  | n, .construct ind c [] => match lookupCtor E.T.lenv ind c with
    | some (m, _, cd) => n ≤ m.npars + cd.nargs
    | none => false
  | n, .app u v => vformN E Γ 0 v && vformN E Γ (n + 1) u
  | _, _ => false

abbrev vformB (E : CEnv) (Γ : Ctx) (t : LBTerm) : Bool := vformN E Γ 0 t

def typeIn (Δ : List (FVarId × RT)) (x : FVarId) : Option RT := (Δ.find? (·.1 == x)).map (·.2)

def Ctx.typeOf (Γ : Ctx) (x : FVarId) : Option RT := (typeIn Γ.D x).orElse fun _ => typeIn Γ.V x

def numArgB (E : CEnv) (Γ : Ctx) : LBTerm → Bool
  | .fvar x => Γ.typeOf x == some .nat
  | t => (go t)
where
  go : LBTerm → Bool
    | .construct i 0 [] => iidEq i E.T.iid
    | .app (.construct i 1 []) a => iidEq i E.T.iid && go a
    | _ => false

/-- The number of a closed numeral. -/
def numVal (iid : InductiveId) : LBTerm → Option Nat
  | .construct i 0 [] => if iidEq i iid then some 0 else none
  | .app (.construct i 1 []) a => if iidEq i iid then (numVal iid a).map (· + 1) else none
  | _ => none

/-- The λ□ value of an LCNF value of a builtin. A number is at most `m`: its term has the size of the number. -/
def valTerm (E : CEnv) (m : Nat) : Nat → Val → Option LBTerm
  | 0, _ => none
  | _ + 1, .nat n => if n ≤ m then some (LM.Init.numL E.T.iid n) else none
  | _ + 1, .erased => some .box
  | f + 1, .ctor c ws => match E.ctorOf c, ws.mapM (valTerm E m f) with
    | some (ind, i), some vs => some (mkApps (.construct ind i []) vs)
    | _, _ => none
  | _, _ => none

/-- The number of a term `binT i n` (`Lit/Bin.lean`). -/
def binVal (i : InductiveId) : LBTerm → Option Nat
  | .construct _ 0 [] => some 0
  | .app (.construct _ 1 []) a => (binVal i a).map (· + 1)
  | .app (.fix ds 0) a => if teq (.fix ds 0) (.fix (Lit.dblD i) 0) then (binVal i a).map (2 * ·) else none
  | _ => none

/-- The operations whose result is much longer than their arguments: Lean's kernel limits the second argument too. -/
def litGuard (g : Name) (ns : List Nat) : Bool :=
  if g == ``Nat.pow || g == ``Nat.shiftLeft then (ns.getLast?.getD 0) ≤ 4096 else true

/-- **The number that a closed term computes**, without the numeral: the term is a numeral, a constant whose body is `binT n`, or a builtin on such
terms. The builtin is computed by its LCNF function on numbers of any size (see `evalC`). -/
def litVal (E : CEnv) : Nat → LBTerm → Option Nat
  | 0, _ => none
  | k + 1, t => match numVal E.T.iid t with
    | some n => some n
    | none => match t with
      | .const kn => match lookupConst E.T.lenv kn with
        | some ⟨some b⟩ => match binVal E.T.iid b with
          | some n => if teq b (Lit.binT E.T.iid n) then some n else none
          | none => none
        | _ => none
      | t =>
        let (h, as) := spine t []
        E.C0.findSome? fun e => do
          let (h', bs) := spine e.t []
          guard (bs.length == as.length && e.ps.length ≤ as.length && teq h h')
          let ns := as.drop (as.length - e.ps.length)
          guard (teq t (fsub (e.ps.zip ns) e.t))
          let vs ← ns.mapM (litVal E k)
          guard (litGuard e.g vs)
          let (_, f) ← E.T.P.prim? e.g
          match f (vs.map .nat) with
          | some (.nat n) => some n
          | _ => none

/-- The depth of operations in `litVal`. -/
def litDepth : Nat := 64

/-- The value of a closed term. For a builtin on terms that compute numbers (`litVal`) it is the value of the LCNF builtin: its entry in `C0` says
that the λ□ call has this value, so the call is not evaluated (`evalN` substitutes, and takes exponential time on `brecOn`). The arguments can be
literals of any size (`5 < 1000000000`). -/
def evalC (E : CEnv) (fuel : Nat) (t : LBTerm) : Option LBTerm :=
  let (h, as) := spine t []
  let viaTable : Option LBTerm := E.C0.findSome? fun e => do
    -- the numbers are the last arguments (`Nat.lor` is `Nat.bitwise Bool.or`)
    let (h', bs) := spine e.t []
    guard (bs.length == as.length && e.ps.length ≤ as.length && teq h h')
    let ns := as.drop (as.length - e.ps.length)
    guard (teq t (fsub (e.ps.zip ns) e.t))
    let vs ← ns.mapM (litVal E litDepth)
    guard (vs.all (· ≤ 100000) || litGuard e.g vs)
    let (_, f) ← E.T.P.prim? e.g
    let v ← f (vs.map .nat)
    valTerm E 100000 5 v
  viaTable.orElse fun _ => evalN fuel E.T.lenv t

/-! ## `KStep` -/

inductive KC where
  | refl
  | trans (a b : KC)
  | strict (p : List Dir) (k : KC)
  | beta | betaLet | zeta | delta | fix | iota | iotaBox | proj | projBox | appBox
  | float (p : List Dir)
  /-- the number of an equation: its position in `Γ.K` from the end (the oldest is 0) -/
  | eqL (i : Nat)
  | eqR (i : Nat)
  | eqAny (i : Nat) (k : KC)
  | eqValL (i : Nat)
  | eqValR (i : Nat)
  | run (fuel : Nat)
  /-- from the value of the closed term `s` to `s` -/
  | back (fuel : Nat) (s : LBTerm)
  | lem (i : Nat) (as : List LBTerm)
  /-- a name for the term at a strict position; steps in the body of a `let`, with the name `y` for its variable -/
  | name (p : List Dir)
  | letBody (y : FVarId) (k : KC)
  | letDrop | letId
  deriving Inhabited

def Ctx.eq? (Γ : Ctx) (i : Nat) : Option (FVarId × LBTerm) :=
  if i < Γ.K.length then Γ.K[Γ.K.length - 1 - i]? else none

def kstep (E : CEnv) (Γ : Ctx) : KC → LBTerm → Option LBTerm
  | .refl, t => some t
  | .trans a b, t => (kstep E Γ a t).bind (kstep E Γ b)
  | .strict p k, t => atPath p (kstep E Γ k) t
  | .beta, .app (.lambda _ b) a => if vformB E Γ a then some (csubst a 0 b) else none
  | .betaLet, .app (.lambda na b) a => some (.letIn na a b)
  | .zeta, .letIn _ a b => if vformB E Γ a then some (csubst a 0 b) else none
  | .delta, .const kn => (lookupConst E.T.lenv kn).bind (·.cst_body)
  | .fix, t => match spine t [] with
    | (.fix defs i, as) => match cunfoldFix defs i with
      | some (narg, fn) => if as.length == narg + 1 && as.all (vformB E Γ) then some (mkApps fn as) else none
      | none => none
    | _ => none
  | .iota, .case (ind, pars) d brs => match spine d [] with
    | (.construct ind' c [], args) =>
      if iidEq ind ind' && vformB E Γ d then (brs[c]?).map (iotaRed pars args) else none
    | _ => none
  | .iotaBox, .case _ .box (List.cons (ns, b) []) => some (substl (List.replicate ns.length .box) b)
  | .proj, .proj p d => match spine d [] with
    | (.construct ind 0 [], args) =>
      if iidEq ind p.indType && vformB E Γ d then args[p.paramCount + p.fieldIdx]? else none
    | _ => none
  | .projBox, .proj _ .box => some .box
  | .appBox, .app .box _ => some .box
  | .float p, t => match subAt p t with
    | some (.case ip s brs) =>
      if closedn 0 t then
        (brs.mapM fun br => (atPath p (fun _ => some br.2) t).map (br.1, ·)).map (.case ip s)
      else none
    | _ => none
  | .eqL i, .fvar x => match Γ.eq? i with
    | some (y, s) => if x == y then some s else none
    | none => none
  | .eqR i, t => match Γ.eq? i with
    | some (y, s) => if teq t s then some (.fvar y) else none
    | none => none
  | .eqAny i k, t => match Γ.eq? i with
    | some (x, s) => match kstep E Γ k s with
      | some (.fvar y) => some (fsub [(x, .fvar y)] t)
      | _ => none
    | none => none
  | .eqValL i, t => match Γ.eq? i with
    | some (x, s) => if vformB E Γ s then some (fsub [(x, s)] t) else none
    | none => none
  | .eqValR i, t => match Γ.eq? i with
    | some (x, s) => if vformB E Γ s then some (replT s x t) else none
    | none => none
  | .run fuel, t => if closedn 0 t && noFV t then evalC E fuel t else none
  | .back fuel s, t => match evalC E fuel s with
    | some v => if closedn 0 s && noFV s && teq v t then some s else none
    | none => none
  | .lem i as, t => match E.L[i]? with
    | some l => if as.length == l.ps.length && as.all (numArgB E Γ) && teq t (fsub (l.ps.zip as) l.s) then
        some (fsub (l.ps.zip as) l.s') else none
    | none => none
  | .name p, t => match subAt p t with
    | some s => if closedn 0 t then (atPath p (fun _ => some (.bvar 0)) t).map (.letIn .anon s) else none
    | none => none
  | .letBody y k, .letIn na a b =>
    if inScope Γ y || !scopedB Γ a || !allFV (· != y) b then none else
    match kstep E { Γ with V := (y, .top) :: Γ.V } k (csubst (.fvar y) 0 b) with
    | some b1 => if closedn 0 b1 then some (.letIn na a (absV y 0 b1)) else none
    | none => none
  | .letDrop, .letIn _ _ b => if closedn 0 b then some b else none
  | .letId, .letIn _ a (.bvar 0) => some a
  | _, _ => none

/-- `NoEval`: a `case □` with other than one branch at a strict position. -/
def noEvalB (p : List Dir) (t : LBTerm) : Bool :=
  match subAt p t with
  | some (.case _ .box brs) => brs.length != 1
  | _ => false

/-- Two equations give a variable different constructors. -/
def clashB (Γ : Ctx) (i j : Nat) : Bool :=
  match Γ.eq? i, Γ.eq? j with
  | some (x, s), some (y, s') => x == y && match spine s [], spine s' [] with
    | (.construct _ c [], _), (.construct _ c' [], _) => c != c'
    | _, _ => false
  | _, _ => false

/-! ## `Evals` -/

inductive EC where
  | strict (p : List Dir)
  | vform (s : LBTerm)
  | known (i : Nat)
  | run (fuel : Nat) (s : LBTerm)
  | step (e : EC) (k : KC)
  | sub (e : EC) (p : List Dir)
  deriving Inhabited

/-- The term that has a value if `t` has one. -/
def evalsOut (E : CEnv) (Γ : Ctx) (t : LBTerm) : EC → Option LBTerm
  | .strict p => subAt p t
  | .vform s => if vformB E Γ s then some s else none
  | .known i => (Γ.eq? i).map (·.2)
  | .run fuel s => if closedn 0 s && noFV s && (evalC E fuel s).isSome then some s else none
  | .step e k => match evalsOut E Γ t e with
    | some s => if scopedB Γ s then kstep E Γ k s else none
    | none => none
  | .sub e p => (evalsOut E Γ t e).bind (subAt p)

/-! ## Entries and arguments -/

/-- The entries proved so far, and those of the block whose bodies are checked. -/
structure CEnts where
  done : Array Ent := #[]
  loc : Array Ent := #[]

inductive Ref where
  | done (i : Nat)
  | loc (i : Nat)
  deriving Inhabited, BEq, Repr

def CEnts.get? (C : CEnts) : Ref → Option Ent
  | .done i => C.done[i]?
  | .loc i => C.loc[i]?

inductive AC where
  | fvar
  | erased
  | top (s : LBTerm)
  deriving Inhabited

def argOut (E : CEnv) (Δ : List (FVarId × RT)) (Γ : Ctx) : AC → Arg .pure → RT → Option LBTerm
  | .fvar, .fvar y, A => if typeIn Δ y == some A then some (.fvar y) else none
  | .erased, a, .erased => match a with
    | .fvar y => if typeIn Δ y == some .erased then some .box else none
    | _ => some .box
  | .top s, a, .top =>
    if vformB E Γ s && (match a with | .fvar y => (typeIn Δ y).isSome | _ => true) then some s else none
  | _, _, _ => none

def argsOut (E : CEnv) (Δ : List (FVarId × RT)) (Γ : Ctx) :
    List AC → List (Arg .pure) → List RT → Option (List LBTerm)
  | [], [], [] => some []
  | c :: cs, a :: as, A :: As => match argOut E Δ Γ c a A with
    | some s => (argsOut E Δ Γ cs as As).map (s :: ·)
    | none => none
  | _, _, _ => none

def notSelf : RT → Bool | .self _ => false | _ => true

/-- `B = arrs As A` with `n` arguments. -/
def stripArr : Nat → RT → Option (List RT × RT)
  | 0, A => some ([], A)
  | n + 1, .arr a b => (stripArr n b).map fun (as, A) => (a :: as, A)
  | _, _ => none

def inJ (Γ : Ctx) (x : FVarId) : Bool := Γ.J.any fun (j, J) => j == x || J.ps.contains x

/-- `Fresh`, on names. -/
def freshB (Γ : Ctx) (x : FVarId) : Bool := !inScope Γ x && !inJ Γ x

def freshAll (Γ : Ctx) : List FVarId → Bool
  | [] => true
  | x :: xs => freshB Γ x && !xs.contains x && freshAll Γ xs

/-! ## `LetR` -/

inductive LC where
  | lit | erased | zero
  /-- a literal that is the value of the closed term `s` -/
  | litE (s : LBTerm)
  | ctor (bl : Block) (j : Nat) (as : List AC)
  /-- `pre`: for each pair of the precondition, that its left side has a value, and the steps to its right side -/
  | call (r : Ref) (τ : List RT) (as : List AC) (e : EC) (pre : List (EC × KC))
  | tag (brs : List (List BinderName × LBTerm))
  | pap (r : Ref) (τ : List RT) (as : List AC) (e : EC) (qs : List FVarId) (k : KC)
  | app (as : List AC) (e : EC)
  | proj
  deriving Inhabited

def tauOf (τ : List RT) (i : Nat) : RT := τ.getD i .top

/-- `P` runs `g` on `n` arguments and not on fewer (`ArityOf`). -/
def arityB (P : Prog) (g : Name) (n : Nat) : Bool :=
  (P.ctor? g).isNone && match P.decl? g with
    | some d => (match d.value with | .code _ => true | _ => false) && d.params.size == n
    | none => match P.prim? g with
      | some (m, _) => m == n
      | none => false

/-- `PreR`: the precondition with the arguments `θ` for the parameters. -/
def preB (E : CEnv) (Γ : Ctx) (t : LBTerm) (θ : List (FVarId × LBTerm)) :
    List (LBTerm × LBTerm) → List (EC × KC) → Bool
  | [], [] => true
  | (s, s') :: pre, (e, k) :: cs =>
    (match evalsOut E Γ t e with
      | some u => teq u (fsub θ s)
      | none => false) &&
    (match kstep E Γ k (fsub θ s) with
      | some u => teq u (fsub θ s')
      | none => false) && preB E Γ t θ pre cs
  | _, _ => false

/-- The premises of `LetR.tag` on the constructors: all of the inductive `ind` with `np` parameters. -/
def tagB (E : CEnv) (ind : InductiveId) (np : Nat) (brs : List (List BinderName × LBTerm)) (ctors : List (Name × List RT)) :
    Bool :=
  ctors.all fun (n, _) => match E.ctorOf n, E.T.P.ctor? n with
    | some (ind', c), some (np', nf) => iidEq ind ind' && np' == np && E.tag n == some c && match brs[c]? with
      | some (ns, b) => ns.length == nf && teq b (LM.Init.numL E.T.iid c)
      | none => false
    | _, _ => false

def letOut (E : CEnv) (C : CEnts) (Δ : List (FVarId × RT)) (Γ : Ctx) (t : LBTerm) :
    LC → LetValue .pure → Option (RT × LBTerm)
  | .lit, .lit (.nat n) => some (.nat, LM.Init.numL E.T.iid n)
  | .litE s, .lit (.nat n) => if closedn 0 s && noFV s && litVal E litDepth s == some n then some (.nat, s) else none
  | .erased, .erased => some (.erased, .box)
  | .zero, .const g _ args _ =>
    if g == ``Nat.zero && args.isEmpty then some (.nat, .construct E.T.iid 0 []) else none
  | .ctor bl j cs, .const g _ args _ =>
    match bl[j]?, E.ctorOf g, E.T.P.ctor? g with
    | some ctors, some (ind, c), some (np, nf) =>
      match ctors.find? (·.1 == g), lookupCtor E.T.lenv ind c with
      | some (_, Fs), some (m, i, cd) =>
        if !iidEq ind E.T.iid && g != ``Nat.zero && g != ``Nat.succ && Fs.length == np + nf && m.npars == np &&
            cd.nargs == nf && !i.propositional then
          (argsOut E Δ Γ cs args.toList (Fs.map (fldTy bl))).map fun as =>
            (.mu bl j, mkApps (.construct ind c []) as)
        else none
      | _, _ => none
    | _, _, _ => none
  | .tag brs, .const g _ args _ =>
    if g == `getObjTagNat && (E.T.P.ctor? g).isNone && (E.T.P.decl? g).isNone then
      match args.toList with
      | [a, .fvar y] => match typeIn Δ y with
        | some (.mu bl j) => match bl[j]? with
          | some ((n, Fs) :: ctors) => match E.ctorOf n, E.T.P.ctor? n with
            | some (ind, _), some (np, _) =>
              if (match a with | .fvar x => (typeIn Δ x).isSome | _ => true) && tagB E ind np brs ((n, Fs) :: ctors) then
                some (.nat, .case (ind, np) (.fvar y) brs) else none
            | _, _ => none
          | _ => none
        | _ => none
      | _ => none
    else none
  | .call r τ cs ec pre, .const g _ args _ =>
    match C.get? r with
    | some e =>
      let n := e.ps.length
      if e.g == g && n ≤ args.size && e.As.length == n && τ.all notSelf then
        match stripArr (args.size - n) (e.B.subst (tauOf τ)) with
        | some (As', A) =>
          if args.size == n || (E.T.P.ctor? g).isNone then
            match argsOut E Δ Γ cs args.toList (e.As.map (·.subst (tauOf τ)) ++ As') with
            | some as =>
              let s := mkApps (fsub (e.ps.zip (as.take n)) e.t) (as.drop n)
              match evalsOut E Γ t ec with
              | some s' => if teq s s' && preB E Γ t (e.ps.zip (as.take n)) e.pre pre then some (A, s) else none
              | none => none
            | none => none
          else none
        | none => none
      else none
    | none => none
  | .pap r τ cs ec qs k, .const g _ args _ =>
    match C.get? r, evalsOut E Γ t ec with
    | some e, some s =>
      let n := args.size
      let As := e.As.map (·.subst (tauOf τ))
      if e.g == g && e.pre.isEmpty && arityB E.T.P g e.ps.length &&τ.all notSelf && n + qs.length == e.ps.length &&
          e.As.length == e.ps.length && !qs.isEmpty && freshAll Γ qs && scopedB Γ s then
        match argsOut E Δ Γ cs args.toList (As.take n) with
        | some as =>
          let Γ' := Γ.pars qs (As.drop n)
          match kstep E Γ' k (mkApps s (qs.map .fvar)) with
          | some u => if teq u (fsub (e.ps.zip (as ++ qs.map .fvar)) e.t) then
              some (arrs (As.drop n) (e.B.subst (tauOf τ)), s) else none
          | none => none
        | none => none
      else none
    | _, _ => none
  | .app cs ec, .fvar f args =>
    match (typeIn Δ f).bind (stripArr args.size) with
    | some (As, A) => match argsOut E Δ Γ cs args.toList As with
      | some as =>
        let s := mkApps (.fvar f) as
        match evalsOut E Γ t ec with
        | some s' => if teq s s' then some (A, s) else none
        | none => none
      | none => none
    | none => none
  | .proj, .proj _ i y _ =>
    match typeIn Δ y with
    | some (.mu bl j) => match bl[j]? with
      | some [(name, Fs)] => match E.ctorOf name, E.T.P.ctor? name with
        | some (ind, 0), some (np, nf) => match Fs[np + i]? with
          | some F => if Fs.length == np + nf then some (fldTy bl F, .proj ⟨ind, np, i⟩ (.fvar y)) else none
          | none => none
        | _, _ => none
      | _ => none
    | _ => none
  | _, _ => none

/-! ## `CRel` -/

mutual
inductive CC where
  | conv (k : KC) (c : CC)
  | ghost (z : FVarId) (e : EC) (c : CC)
  | ghostLet (z : FVarId) (lv : LetValue .pure) (l : LC) (c : CC)
  | ghostFun (z : FVarId) (d : FunDecl .pure) (s : LBTerm) (As : List RT) (A : RT) (b c : CC)
  | absurd (p : List Dir)
  | clash (i j : Nat)
  | ret
  | letv (l : LC) (c : CC)
  | func (e : EC) (As : List RT) (A : RT) (b c : CC)
  | jp (As : List RT) (tj : LBTerm) (b c : CC)
  | jmp (as : List AC)
  | casesNat (p : FVarId) (cz cs : CC)
  | cases (alts : CAlts)
  | casesErased (c : CC)
  | split (x : FVarId) (alts : CAlts)
/-- The alternatives of `cases`: the variables of the parameters and of the fields. -/
inductive CAlts where
  | nil
  | cons (vs qs : List FVarId) (c : CC) (rest : CAlts)
end

instance : Inhabited CC := ⟨.ret⟩

def isValFn (d : FunDecl .pure) : Bool := !(funParams d).isEmpty

abbrev Chk := Except String

def need (b : Bool) (msg : String) : Chk Unit := if b then .ok () else .error msg

mutual
/-- `CRel T L C Γ B t c`, along the certificate. -/
def chk (E : CEnv) (C : CEnts) : CC → Ctx → RT → LBTerm → Code .pure → Chk Unit
  | .conv k c, Γ, B, t, code => match kstep E Γ k t with
    | some t' => if scopedB Γ t' then chk E C c Γ B t' code else .error "conv: scope"
    | none => .error "conv: step"
  | .ghost z e c, Γ, B, t, code => match evalsOut E Γ t e with
    | some s => if scopedB Γ s && freshB Γ z then chk E C c (Γ.ghost z .top s) B t code else .error "ghost: scope"
    | none => .error "ghost: evals"
  | .ghostLet z lv l c, Γ, B, t, code => match letOut E C Γ.all Γ t l lv with
    | some (A, s) => if scopedB Γ s && freshB Γ z then chk E C c (Γ.ghost z A s) B t code else .error "ghostLet: fresh"
    | none => .error "ghostLet: value"
  | .ghostFun z d s As A b c, Γ, B, t, code => do
    let ps := funParams d
    need (vformB E Γ s && !ps.isEmpty && As.length == ps.length && freshAll Γ ps && freshB Γ z) "ghostFun"
    chk E C b (Ctx.pars { Γ with D := Γ.all, V := [], J := [] } ps As) A (mkApps s (ps.map .fvar)) d.value
    chk E C c (Γ.ghost z (arrs As A) s) B t code
  | .absurd p, _, _, t, _ => need (noEvalB p t) "absurd"
  | .clash i j, Γ, _, _, _ => need (clashB Γ i j) "clash"
  | .ret, Γ, B, t, .return x => match t with
    | .fvar y => need (x == y && typeIn Γ.D x == some B) "ret: type"
    | _ => .error "ret: term"
  | .letv l c, Γ, B, t, .let d k => match letOut E C Γ.D Γ t l d.value with
    | some (A, s) => if scopedB Γ s && freshB Γ d.fvarId then chk E C c (Γ.bind d.fvarId A s) B t k else .error "let: fresh"
    | none => .error s!"let: value of {d.binderName}"
  | .func e As A b c, Γ, B, t, .fun d k _ => do
    let ps := funParams d
    let some s := evalsOut E Γ t e | .error "fun: value"
    need (scopedB Γ s && !ps.isEmpty && As.length == ps.length && freshAll Γ ps && freshB Γ d.fvarId) "fun"
    chk E C b (Ctx.pars { Γ with J := [] } ps As) A (mkApps s (ps.map .fvar)) d.value
    chk E C c (Γ.bind d.fvarId (arrs As A) s) B t k
  | .jp As tj b c, Γ, B, t, .jp d k => do
    let ps := funParams d
    let Γ' := Γ.pars ps As
    need (As.length == ps.length && freshAll Γ ps && scopedB Γ' tj && freshB Γ d.fvarId && !ps.contains d.fvarId) "jp"
    chk E C b Γ' B tj d.value
    chk E C c { Γ with J := (d.fvarId, ⟨ps, As, tj⟩) :: Γ.J } B t k
  | .jmp cs, Γ, _, t, .jmp j args => match Γ.J.find? (·.1 == j) with
    | some (_, J) => match argsOut E Γ.D Γ cs args.toList J.As with
      | some as => need (teq t (fsub (J.ps.zip as) J.t)) "jmp: term"
      | none => .error "jmp: arguments"
    | none => .error "jmp: no join point"
  | .casesNat p cz cs, Γ, B, t, .cases c =>
    match altFor c.alts.toList ``Nat.zero, altFor c.alts.toList ``Nat.succ with
    | some (_, kz), some (ps, ks) => do
      need (typeIn Γ.D c.discr == some .nat && (ps.isEmpty || ps == [p]) && freshB Γ p) "cases on Nat"
      chk E C cz (Γ.eqn c.discr (.construct E.T.iid 0 [])) B t kz
      chk E C cs ((Γ.fields ps (List.cons p []) (List.cons .nat [])).eqn c.discr (.app (.construct E.T.iid 1 []) (.fvar p))) B t ks
    | _, _ => .error "cases on Nat: alternatives"
  | .cases alts, Γ, B, t, .cases c => match typeIn Γ.D c.discr with
    | some (.mu bl j) => match bl[j]? with
      | some ctors => do
        need ((ctors.map (·.1)).Nodup) "cases: names"
        chkAlts E C alts Γ B t c bl ctors
      | none => .error "cases: block"
    | _ => .error "cases: type"
  | .casesErased cc, Γ, B, t, .cases c => match onlyAlt c.alts.toList with
    | some (ps, code) => do
      need (typeIn Γ.D c.discr == some .erased && freshAll Γ ps) "cases on erased"
      chk E C cc (Γ.pars ps (ps.map fun _ => .erased)) B t code
    | none => .error "cases on erased: alternatives"
  | .split x alts, Γ, B, t, code => match typeIn Γ.all x with
    | some (.mu bl j) => match bl[j]? with
      | some ctors => do
        need ((ctors.map (·.1)).Nodup) "split: names"
        chkSplit E C alts Γ B t code x bl ctors
      | none => .error "split: block"
    | _ => .error "split: type"
  | _, _, _, _, _ => .error "certificate does not fit the code"
def chkSplit (E : CEnv) (C : CEnts) :
    CAlts → Ctx → RT → LBTerm → Code .pure → FVarId → Block → List (Name × List RT) → Chk Unit
  | .nil, _, _, _, _, _, _, [] => .ok ()
  | .cons vs qs cc rest, Γ, B, t, code, x, bl, (n, Fs) :: ctors =>
    match E.ctorOf n, E.T.P.ctor? n with
    | some (ind, ci), some (np, nf) => do
      need (np + qs.length == Fs.length && nf == qs.length && vs.length == np && freshAll Γ (vs ++ qs))
        s!"split at {n}"
      let Ps := (Fs.take np).map (fldTy bl)
      let Γ' : Ctx := { Γ with V := parVars vs Ps ++ Γ.V }
      let Γ'' := (Γ'.fields [] qs ((Fs.drop np).map (fldTy bl))).eqn x
        (mkApps (.construct ind ci []) (parTerms vs Ps ++ qs.map .fvar))
      chk E C cc Γ'' B t code
      chkSplit E C rest Γ B t code x bl ctors
    | _, _ => .error s!"split at {n}: tables"
  | _, _, _, _, _, _, _, _ => .error "split: number"
def chkAlts (E : CEnv) (C : CEnts) :
    CAlts → Ctx → RT → LBTerm → Cases .pure → Block → List (Name × List RT) → Chk Unit
  | .nil, _, _, _, _, _, [] => .ok ()
  | .cons vs qs cc rest, Γ, B, t, c, bl, (n, Fs) :: ctors =>
    match altFor c.alts.toList n, E.ctorOf n, E.T.P.ctor? n with
    | some (ps, code), some (ind, ci), some (np, nf) => do
      need ((ps.isEmpty || ps == qs) && np + qs.length == Fs.length && nf == qs.length && vs.length == np &&
        freshAll Γ (vs ++ qs)) s!"alternative {n}"
      let Ps := (Fs.take np).map (fldTy bl)
      let Γ' : Ctx := { Γ with V := parVars vs Ps ++ Γ.V }
      let Γ'' := (Γ'.fields ps qs ((Fs.drop np).map (fldTy bl))).eqn c.discr
        (mkApps (.construct ind ci []) (parTerms vs Ps ++ qs.map .fvar))
      chk E C cc Γ'' B t code
      chkAlts E C rest Γ B t c bl ctors
    | _, _, _ => .error s!"alternative {n}: tables"
  | _, _, _, _, _, _, _ => .error "alternatives: number"
end

/-! ## `Ents` -/

/-- `zs`: the names for the precondition of the entry. -/
inductive EntC where
  | decl (e : Ent) (zs : List FVarId) (c : CC)
  | block (defs : List (@FixDef LBTerm)) (rs : List FVarId) (es : List (RecEnt × List FVarId × CC))

/-- `PreScoped` and `PreNames`. -/
def preNamesB (e : Ent) (rs zs : List FVarId) : Bool :=
  let Γ := Ctx.pars {} e.ps e.As
  e.pre.all (fun p => scopedB Γ p.1 && scopedB Γ p.2) && zs.length == e.pre.length && decide zs.Nodup &&
    zs.all fun z => !e.ps.contains z && !rs.contains z

def bodyOf? (P : Prog) (e : Ent) : Option (Code .pure) :=
  if (P.ctor? e.g).isSome then none else
  match P.decl? e.g with
  | some d => match d.value with
    | .code body =>
      if declParams d == e.ps && decide (e.ps.Nodup) && e.As.length == e.ps.length then some body else none
    | _ => none
  | none => none

def chkEnt (E : CEnv) (done : Array Ent) : EntC → Chk (Array Ent)
  | .decl e zs c => match bodyOf? E.T.P e with
    | some body => do
      let Γ := Ctx.pars {} e.ps e.As
      need (scopedB Γ e.t && preNamesB e [] zs) s!"{e.g}: scope"
      match chk E { done } c (Γ.pre zs e.pre) e.B e.t body with
      | .ok _ => .ok (done.push e)
      | .error m => .error s!"{e.g}: {m}"
    | none => .error s!"{e.g}: no code"
  | .block defs rs es => do
    need (closednD defs.length defs && defs.all (fun d => noFV d.body) && rs.length == defs.length &&
      decide (rs.Nodup)) "block: fixpoint"
    let loc := (es.map fun (q, _) => { q.e with t := mkApps (.fvar (rs.getD q.i default)) q.tm }).toArray
    for (q, zs, c) in es do
      let Γ := Ctx.pars {} q.e.ps q.e.As
      need ((rs.all fun r => !q.e.ps.contains r) && preNamesB q.e rs zs) s!"{q.e.g}: names"
      need (teq q.e.t (mkApps (.fix defs q.i) q.tm) && q.tm.all (vformB E Γ)) s!"{q.e.g}: term"
      match bodyOf? E.T.P q.e, defs[q.i]? with
      | some body, some d =>
        need (d.principalArgIdx < q.tm.length) s!"{q.e.g}: principal argument"
        match chk E { done, loc } c (({ Γ with V := rs.map (·, .top) } : Ctx).pre zs q.e.pre) q.e.B
            (mkApps (substl (rs.reverse.map .fvar) d.body) q.tm) body with
        | .ok _ => pure ()
        | .error m => throw s!"{q.e.g} (block): {m}"
      | _, _ => throw s!"{q.e.g}: no code"
    return done ++ (es.map (·.1.e)).toArray

/-- `Ents`, from the builtins `C0`. -/
def chkEnts (E : CEnv) : List EntC → Array Ent → Chk (Array Ent)
  | [], done => .ok done
  | c :: cs, done => match chkEnt E done c with
    | .ok done => chkEnts E cs done
    | .error m => .error m

/-- A certificate for a program: the entries and the relation at the root. -/
structure PCert where
  ents : List EntC
  root : CC
  deriving Inhabited

/-- The program with the builtins of the check: those of `Prog.withNat`, and `getObjTagNat` when there is a table `ci` for it. -/
def progOf (ci : Option (Name → Option Nat)) (P : Prog) : Prog := match ci with
  | some ci => withTag ci P.withNat
  | none => P.withNat

def tabOf (ci : Option (Name → Option Nat)) (lenvE : GlobalDeclarations) (P : Prog) : Tab :=
  ⟨lenvE, progOf ci P, Middle.AllProg.natIndP', cnOf lenvE, fun _ => none, fun _ _ => none⟩

def cenvOf (L : Tab → Array Lem) (C0 : Tab → Array Ent) (ci : Option (Name → Option Nat)) (lenvE : GlobalDeclarations)
    (P : Prog) : CEnv :=
  let T := tabOf ci lenvE P
  ⟨T, L T, ctorTable lenvE, C0 T, ci.getD fun _ => none⟩

/-- **The check**: `Related`, from a certificate. `C0` and `L` are the tables. With `ci = none` it is about runs in
`Prog.withNat`, as `klSimE` is; with a table `ci` about runs that have the builtin `getObjTagNat` too. -/
def certRun (L : Tab → Array Lem) (C0 : Tab → Array Ent) (ci : Option (Name → Option Nat)) (lenvE : GlobalDeclarations)
    (tb : LBTerm) (P : Prog) (f : Name) (c : PCert) : Chk Unit := do
  let E := cenvOf L C0 ci lenvE P
  let T := E.T
  need (natOKB T && lenvE.all (fun p => match p.2 with
    | .constantDecl ⟨some b⟩ => closedn 0 b && noFV b
    | _ => true)) "environment"
  need (scopedB {} tb) "root: scope"
  match P.decl? f with
  | some d => match d.value with
    | .code body => do
      need d.params.isEmpty "root: parameters"
      let done ← chkEnts E c.ents (C0 T)
      match chk E { done } c.root {} .nat tb body with
      | .ok _ => .ok ()
      | .error m => .error s!"root: {m}"
    | _ => .error "root: no code"
  | none => .error "root: no declaration"

end LcnfGen
