import LcnfProof.Impure.Semantics
import LcnfProof.PassBN.Semantics
import Middle.Inline.InlDefs

/-!
# A value is computed only on the paths that use it: definitions

`let x := f a; case y | A => … x … | B => …` becomes `case y | A => let x := f a; … | B => …`. The pass goes down the code with a list `D` of bindings
that are not made yet. It makes a binding as soon as every path from here uses it (`now`), and never on a path that does not use it. So a value that
no path uses is not computed at all.

**What the proof needs** is only `clash`: a pending binding is made before a piece of code that mentions its variable, or that binds its variable or one
of its arguments. When to move (`gain`) and when to stop (`now`) are heuristics; `SinkSim.lean` proves the theorem for any answers of theirs.

**Termination.** If `f a` runs forever or is stuck, and the path does not use `x`, then the new program ends and the old one does not. So the pass keeps the
number that a program returns (`sinkDs_num`), and it does **not** keep divergence (`SinkCex.lean`).

**Work.** On no path is a value computed twice: the alternatives of a `cases` exclude each other, and a join point is entered at most once on a path, since its
body cannot jump to itself. If both the body of a join point and the code after it use `x`, a path could use both, so the binding is made before the join
point. Partial applications have their code in other declarations, so nothing moves into a closure.

**Memory.** A call that waits keeps its arguments alive, so later code could find an object shared that it would else update in place. `costs` sees
this, and such a call stays where it is.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Sink

open LcnfProof.Impure

abbrev C := Code .impure
abbrev Ld := LetDecl .impure

/-! ## What must not move past what -/

/-- `d` has the variable `x`, bound or read. -/
def has (d : Ld) (x : FVarId) : Bool := d.fvarId == x || (lvVars d.value).contains x

/-- `d` must be made before the first step of the code. -/
def clash (d : Ld) : C → Bool
  | .let e _ => (lvVars e.value).contains d.fvarId || has d e.fvarId
  | .jp (.mk j _ ps _ _) _ => has d j || ps.toList.any fun p => has d p.fvarId
  | .jmp j as => j == d.fvarId || (argVars as).contains d.fvarId
  | .cases (.mk _ _ z _) => z == d.fvarId
  | .return y => y == d.fvarId
  | .uset x _ y _ _ | .sset x _ _ y _ _ _ => has d x || y == d.fvarId
  | _ => false

/-! ## Heuristics -/

/-- The code of an alternative. -/
def altC : Alt .impure → C
  | .alt _ _ c _ => c
  | .ctorAlt _ c _ => c
  | .default c => c

mutual
/-- The code reads `x`. -/
def reads (x : FVarId) : C → Bool
  | .let e k => (lvVars e.value).contains x || reads x k
  | .jp (.mk _ _ _ _ v) k => reads x v || reads x k
  | .jmp _ as => (argVars as).contains x
  | .cases (.mk _ _ z alts) => z == x || readsAs x alts
  | .return y => y == x
  | .uset z _ y k _ => z == x || y == x || reads x k
  | .sset z _ _ y _ k _ => z == x || y == x || reads x k
  | _ => false

/-- An alternative reads `x`. -/
def readsAs (x : FVarId) : Array (Alt .impure) → Bool
  | ⟨l⟩ => readsAl x l

def readsAl (x : FVarId) : List (Alt .impure) → Bool
  | [] => false
  | a :: l => readsA x a || readsAl x l

def readsA (x : FVarId) : Alt .impure → Bool
  | .alt _ _ c _ => reads x c
  | .ctorAlt _ c _ => reads x c
  | .default c => reads x c
end

mutual
/-- Every path through the code reads `x`, or jumps to a join point of `J`; or the binding of `x` cannot go further, because a join point and the
code after it both read `x`. -/
def every (x : FVarId) (J : List FVarId) : C → Bool
  | .let e k => (lvVars e.value).contains x || every x J k
  | .jp (.mk j _ _ _ v) k => (reads x v && reads x k) || every x (if every x J v then j :: J else J) k
  | .jmp j as => J.contains j || (argVars as).contains x
  | .cases (.mk _ _ z alts) => z == x || everyAs x J alts
  | .return y => y == x
  | .uset z _ y k _ => z == x || y == x || every x J k
  | .sset z _ _ y _ k _ => z == x || y == x || every x J k
  | .unreach _ => true
  | _ => false

/-- `every`, for all alternatives. -/
def everyAs (x : FVarId) (J : List FVarId) : Array (Alt .impure) → Bool
  | ⟨l⟩ => everyAl x J l

def everyAl (x : FVarId) (J : List FVarId) : List (Alt .impure) → Bool
  | [] => true
  | a :: l => everyA x J a && everyAl x J l

def everyA (x : FVarId) (J : List FVarId) : Alt .impure → Bool
  | .alt _ _ c _ => every x J c
  | .ctorAlt _ c _ => every x J c
  | .default c => every x J c
end

/-- An operation on numbers that takes a few machine instructions. It costs less than what the processor loses if it comes after the next test: with
`Nat.sub x 1` moved, the loops of `sort`, `priqueue` and `rbmap` took 1.65 times as long, for 0.01 % less instructions. -/
def cheap (f : Name) : Bool :=
  [``Nat.add, ``Nat.sub, ``Nat.succ, ``Nat.pred, ``Nat.beq, ``Nat.ble, ``Nat.blt, ``Nat.decEq, ``Nat.decLe, ``Nat.decLt].contains f

/-- The values that can move: calls, applications, and objects with fields. A projection stays: it costs nothing, and later it would keep its object. An
operation that is `cheap` stays too. -/
def movable : LetValue .impure → Bool
  | .fap f .. => !cheap f
  | .fvar _ as | .ctor _ as _ | .pap _ as _ => !as.isEmpty
  | _ => false

/-- The binding `d` is made here. -/
def now (c : C) (d : Ld) : Bool := clash d c || every d.fvarId [] c

/-! ### Memory

A call that waits keeps its arguments alive. If the code that it lets pass updates such an object in place, or builds an object in the memory of one, then
it finds the object shared and copies it. So a call does not wait if that can happen on a path that makes the call later (`harm`). An object
or a partial application that waits holds its arguments also when it is made at once, so it has no such cost. -/

/-- A builtin: it takes numbers, and updates nothing. -/
def builtin (f : Name) : Bool := (LcnfProof.PassB.N.natPrimsB f).isSome

/-- The variables of the code that are numbers, because a builtin reads them. -/
partial def numbers : C → List FVarId
  | .let e k => (match e.value with
      | .fap f as _ => if builtin f then argVars as else []
      | _ => []) ++ numbers k
  | .jp d k => numbers d.value ++ numbers k
  | .cases cs => cs.alts.toList.flatMap fun a => numbers (altC a)
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => numbers k
  | _ => []

/-- `S`, and the variables of the code that are parts of an object of `S`, or have one as a part. `J` has the join points with their parameters. -/
partial def parts (J : List (FVarId × List FVarId)) (S : List FVarId) : C → List FVarId
  | .let e k =>
    let holds := match e.value with
      | .oproj .. | .ctor .. | .pap .. => true
      | .fvar _ as => as.isEmpty
      | _ => false
    parts J (if holds && (lvVars e.value).any S.contains then e.fvarId :: S else S) k
  | .jp d k =>
    let J := (d.fvarId, d.params.toList.map (·.fvarId)) :: J
    parts J (parts J S k) d.value
  | .jmp j as => match J.lookup j with
    | some ps => (ps.zip as.toList).foldl (fun S (p, a) => match a with
        | .fvar y => if S.contains y then p :: S else S
        | _ => S) S
    | none => S
  | .cases cs => cs.alts.foldl (fun S a => parts J S (altC a)) S
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => parts J S k
  | _ => S

/-- The code takes an object of `S` apart. -/
partial def opens (S : List FVarId) : C → Bool
  | .let _ k => opens S k
  | .jp d k => opens S d.value || opens S k
  | .cases cs => S.contains cs.discr || cs.alts.any fun a => opens S (altC a)
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => opens S k
  | _ => false

/-- The value can need an object of `S` unshared: a function that gets one, or an object that is built after one was taken apart (`T`). -/
def needs (S : List FVarId) (T : Bool) : LetValue .impure → Bool
  | .fap f as _ => !builtin f && (argVars as).any S.contains
  | .fvar f as => !as.isEmpty && (f :: argVars as).any S.contains
  | .ctor _ as _ => T && !as.isEmpty
  | _ => false

/-- The code reads `x`, or jumps to a join point of `J`. -/
partial def reaches (x : FVarId) (J : List FVarId) : C → Bool
  | .let e k => (lvVars e.value).contains x || reaches x J k
  | .jp d k => reaches x J d.value || reaches x J k
  | .jmp j as => J.contains j || (argVars as).contains x
  | .cases cs => cs.discr == x || cs.alts.any fun a => reaches x J (altC a)
  | .return y => y == x
  | .uset z _ y k _ | .sset z _ _ y _ k _ => z == x || y == x || reaches x J k
  | _ => false

/-- While the binding of `x` waits, the code passes a value that `needs` an object of `S`, and a path from there still uses `x`. `J` has the join points
that use `x`; `T`: an object of `S` was taken apart. -/
partial def harm (x : FVarId) (S J : List FVarId) (T : Bool) : C → Bool
  | .let e k => !(lvVars e.value).contains x &&
      ((needs S T e.value && reaches x J k && !every x [] k) || harm x S J T k)
  | .jp d k => !every x [] (.jp d k) &&
      (harm x S J (T || opens S k) d.value || harm x S (if reaches x J d.value then d.fvarId :: J else J) T k)
  | .cases cs => cs.discr != x && cs.alts.any fun a => harm x S J (T || S.contains cs.discr) (altC a)
  | .uset z _ y k _ | .sset z _ _ y _ k _ => z != x && y != x && harm x S J T k
  | _ => false

/-- The binding is a call, and it does harm to let it wait. -/
def costs (d : Ld) (k : C) : Bool := match d.value with
  | .fap .. | .fvar .. =>
    let N := numbers k
    let S := (lvVars d.value).filter fun y => !N.contains y
    !S.isEmpty && harm d.fvarId (parts [] S k) [] false k
  | _ => false

/-- The binding `d` waits: a path of the rest `k` does not use it, and memory is not lost. -/
def gain (d : Ld) (k : C) : Bool := movable d.value && !every d.fvarId [] k && !costs d k

/-! ## The pass -/

/-- The bindings `ds`, then `c`. -/
def wrap (ds : List Ld) (c : C) : C := ds.foldr (fun d k => .let d k) c

/-- The pending bindings that stay pending. -/
def rest (D : List Ld) (c : C) : List Ld := D.filter fun d => !now c d

mutual
/-- The translation of code, with the pending bindings `D`. With `on = false` no binding waits, and it is the identity (`skC_off`). -/
def skC (on : Bool) (D : List Ld) : C → C
  | .let d k =>
    let R := rest D (.let d k)
    wrap (D.filter (now (.let d k))) (if on && gain d k then skC on (R ++ [d]) k else .let d (skC on R k))
  | .jp (.mk j n ps t v) k =>
    let R := rest D (.jp (.mk j n ps t v) k)
    wrap (D.filter (now (.jp (.mk j n ps t v) k))) (.jp (.mk j n ps t (skC on R v)) (skC on R k))
  | .cases (.mk tn rt z alts) =>
    wrap (D.filter (now (.cases (.mk tn rt z alts)))) (.cases (.mk tn rt z (skAs on (rest D (.cases (.mk tn rt z alts))) alts)))
  | .uset x i y k h => wrap (D.filter (now (.uset x i y k h))) (.uset x i y (skC on (rest D (.uset x i y k h)) k) h)
  | .sset x i o y ty k h => wrap (D.filter (now (.sset x i o y ty k h))) (.sset x i o y ty (skC on (rest D (.sset x i o y ty k h)) k) h)
  | c => wrap (D.filter (now c)) c

def skAs (on : Bool) (D : List Ld) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨skAl on D l⟩

def skAl (on : Bool) (D : List Ld) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => skA on D a :: skAl on D l

def skA (on : Bool) (D : List Ld) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (skC on D c) h
  | .ctorAlt i c h => .ctorAlt i (skC on D c) h
  | .default c => .default (skC on D c)
end

mutual
theorem skC_off : ∀ c : C, skC false [] c = c
  | .let d k => by simp [skC, wrap, rest, skC_off k]
  | .jp (.mk x n ps t v) k => by simp [skC, wrap, rest, skC_off v, skC_off k]
  | .cases (.mk tn rt d ⟨l⟩) => by simp [skC, skAs, wrap, rest, skAl_off l]
  | .uset x i y k h => by simp [skC, wrap, rest, skC_off k]
  | .sset x i off y ty k h => by simp [skC, wrap, rest, skC_off k]
  | .jmp .. => rfl
  | .return _ => rfl
  | .unreach _ => rfl
  | .oset .. => rfl
  | .setTag .. => rfl
  | .inc .. => rfl
  | .dec .. => rfl
  | .del .. => rfl

theorem skAl_off : ∀ l : List (Alt .impure), skAl false [] l = l
  | [] => rfl
  | a :: l => by simp only [skAl, skA_off a, skAl_off l]

theorem skA_off : ∀ a : Alt .impure, skA false [] a = a
  | .alt n ps c h => by simp only [skA, skC_off c]
  | .ctorAlt i c h => by simp only [skA, skC_off c]
  | .default c => by simp only [skA, skC_off c]
end

/-- The functions of `K` stay (`skDecl_keep`). -/
def skDecl (K : Std.HashSet Name) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (skC (!K.contains d.name) [] b)
    | e => e }

theorem skDecl_keep {K : Std.HashSet Name} {d : Decl .impure} (h : K.contains d.name = true) : skDecl K d = d := by
  obtain ⟨_, v, _⟩ := d
  cases v with
  | code b => simp only [skDecl, h, Bool.not_true, skC_off]
  | extern _ => rfl

/-- One pass, where the functions of `K` stay. -/
def sink1 (K : Std.HashSet Name) (ds : Array (Decl .impure)) : Array (Decl .impure) := ds.map (skDecl K)

mutual
/-- Something waits. -/
def moves : C → Bool
  | .let d k => gain d k || moves k
  | .jp (.mk _ _ _ _ v) k => moves v || moves k
  | .cases (.mk _ _ _ alts) => movesAs alts
  | .uset _ _ _ k _ => moves k
  | .sset _ _ _ _ _ k _ => moves k
  | _ => false

def movesAs : Array (Alt .impure) → Bool
  | ⟨l⟩ => movesAl l

def movesAl : List (Alt .impure) → Bool
  | [] => false
  | a :: l => movesA a || movesAl l

def movesA : Alt .impure → Bool
  | .alt _ _ c _ => moves c
  | .ctorAlt _ c _ => moves c
  | .default c => moves c
end

/-- **The passes**, `n` at most: a value whose only use has moved can move in the next one. -/
def sinkDs (K : Std.HashSet Name) : Nat → Array (Decl .impure) → Array (Decl .impure)
  | 0, ds => ds
  | n + 1, ds => if ds.any fun d => !K.contains d.name && match d.value with
      | .code b => moves b
      | _ => false
    then sinkDs K n (sink1 K ds) else ds

end Middle.Inline.Hyd.Sink
