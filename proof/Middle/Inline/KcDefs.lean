import Middle.Known.Defs
import Middle.Uncurry.Dead

/-!
# The shrink reducer on λpure: projection and case of a known constructor

CertiRocq's shrink reducer (`theories/LambdaANF/shrink_cps.v`, `shrink_top`) rewrites λANF terms
by a system of local rules guided by a census of variable uses. Its rules for known constructors
are `Proj_red` (a projection of a variable bound to a constructor is the field) and `Case_red` (a
`case` of a variable bound to a constructor is the selected branch); dead code is removed by
`Constr_dead`, `Prim_dead`, `Proj_dead` and `Fun_dead` when the census counts no use.

On λpure (`Code .impure`, pass B's output after the λpure passes `m4Ds`) this file gives the
known-constructor rules; dead lets are removed by the existing pass `Middle.Dead.deadDs`, whose
syntactic test `mentionsC` plays the part of the census. The translation `kcC K` carries the
known values `K`:

* `let y := ctor i args` adds `(y, ctor i args)` (unless `y` occurs in `args`);
* `let y := lit l` with `l` not a string adds `(y, tag t)`, `t` the number of the literal (the tag
  that a `cases` on `y` reads; an enumeration's constructor is such a literal at this stage);
* a binding of `x` (a `let`, a join point, a join-point parameter, `uset`, `sset`) removes every
  entry for `x` or whose arguments mention `x` (`kill`).

Rules:

* `let z := oproj i y` with `y ↦ ctor _ args`: `args[i] = fvar a` gives `let z := fvar a #[]` (a
  copy; the interpreter applies `a` to no argument, which is `a`'s value); another argument
  (erased) gives `let z := erased`;
* `cases y` with `y ↦ ctor i _` or `y ↦ tag t`: the alternative that `altForTag` selects for
  the tag, when there is one.

After the rewrite the allocation of `y` is often dead: its projections now read the fields, and
its `cases` are gone. `Middle.Dead.deadDs` then drops it (a constructor is a value that runs in
bounded fuel). The pass `kcDs` runs on every declaration with no entry at the start of a body.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline

open LcnfProof.Impure
open Middle.Known (argsMention)

/-- A known value: a constructor with its object arguments, or a number (the tag of a
literal). -/
inductive KV where
  | ctor (i : CtorInfo) (args : Array (Arg .impure))
  | tag (t : Nat)

/-- Known values of variables. -/
abbrev KEnv := List (FVarId × KV)

/-- The known value mentions `x`. -/
def kvMention (x : FVarId) : KV → Bool
  | .ctor _ args => argsMention x args
  | .tag _ => false

/-- The entries that do not mention `x`. -/
def kill (x : FVarId) (K : KEnv) : KEnv :=
  K.filter fun e => e.1 != x && !kvMention x e.2

/-- `kill` for each variable of `ps`. -/
def killAll : List FVarId → KEnv → KEnv
  | [], K => K
  | p :: ps, K => killAll ps (kill p K)

/-- The number that a literal evaluates to (none for a string). -/
def litTag (l : LitValue) : Option Nat :=
  match litVal l with
  | .num n => some n
  | _ => none

/-- The entries after the binding `let x := v`. -/
def extendK (K : KEnv) (x : FVarId) : LetValue .impure → KEnv
  | .ctor i args _ => if argsMention x args then kill x K else (x, .ctor i args) :: kill x K
  | .lit l => match litTag l with
    | some t => (x, .tag t) :: kill x K
    | none => kill x K
  | _ => kill x K

/-- The known value of `y`. -/
def lookupK (K : KEnv) (y : FVarId) : Option KV :=
  (K.find? (·.1 == y)).map (·.2)

/-- The tag of a known value. -/
def KV.tagOf : KV → Nat
  | .ctor i _ => i.cidx
  | .tag t => t

/-- A `let` value: the projection of a known constructor is its field. -/
def kcLV (K : KEnv) : LetValue .impure → LetValue .impure
  | .oproj i y h =>
    match lookupK K y with
    | some (.ctor _ args) =>
      match args[i]? with
      | some (.fvar a) => .fvar a #[]
      | some _ => .erased
      | none => .oproj i y h
    | _ => .oproj i y h
  | v => v

mutual
/-- The translation of code. -/
def kcC (K : KEnv) : Code .impure → Code .impure
  | .let d k => .let { d with value := kcLV K d.value } (kcC (extendK K d.fvarId d.value) k)
  | .jp (.mk x n ps t v) k =>
    .jp (.mk x n ps t (kcC (killAll (ps.toList.map (·.fvarId)) K) v)) (kcC (kill x K) k)
  | .cases (.mk tn rt d alts) =>
    match lookupK K d with
    | some kv =>
      match altForTag (kcAl K alts.toList) kv.tagOf with
      | some c => c
      | none => .cases (.mk tn rt d (kcAs K alts))
    | none => .cases (.mk tn rt d (kcAs K alts))
  | .uset x i y k h => .uset x i y (kcC (kill x K) k) h
  | .sset x i off y ty k h => .sset x i off y ty (kcC (kill x K) k) h
  | c => c

def kcAs (K : KEnv) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨kcAl K l⟩

def kcAl (K : KEnv) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => kcA K a :: kcAl K l

def kcA (K : KEnv) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (kcC K c) h
  | .ctorAlt i c h => .ctorAlt i (kcC K c) h
  | .default c => .default (kcC K c)
end

/-- A declaration with its body translated (no known value at entry). -/
def kcDecl (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (kcC [] b)
    | e => e }

/-- **The pass**: projection and case of known constructors on every declaration. -/
def kcDs (ds : Array (Decl .impure)) : Array (Decl .impure) := ds.map kcDecl

/-- **The shrink reducer**: `kcDs` followed by dead-let elimination (`Middle.Dead.deadDs`). -/
def shrinkDs (ds : Array (Decl .impure)) : Array (Decl .impure) := Middle.Dead.deadDs (kcDs ds)

/-! ## Sizes -/

mutual
/-- The number of `cases` of the code (join-point bodies and alternatives included). -/
def casesC : Code .impure → Nat
  | .let _ k => casesC k
  | .jp (.mk _ _ _ _ v) k => casesC v + casesC k
  | .cases (.mk _ _ _ alts) => casesAs alts + 1
  | .uset _ _ _ k _ => casesC k
  | .sset _ _ _ _ _ k _ => casesC k
  | _ => 0

def casesAs : Array (Alt .impure) → Nat
  | ⟨l⟩ => casesAl l

def casesAl : List (Alt .impure) → Nat
  | [] => 0
  | a :: l => casesA a + casesAl l

def casesA : Alt .impure → Nat
  | .alt _ _ c _ => casesC c
  | .ctorAlt _ c _ => casesC c
  | .default c => casesC c
end

/-- The number of `cases` of a declaration's body. -/
def casesD (d : Decl .impure) : Nat :=
  match d.value with
  | .code b => casesC b
  | .extern _ => 0

/-- The largest number of `cases` of a declaration of `ds`. -/
def maxCases (ds : Array (Decl .impure)) : Nat := (ds.toList.map casesD).foldr max 0

theorem casesD_le_maxCases {ds : Array (Decl .impure)} {d : Decl .impure} (h : d ∈ ds) :
    casesD d ≤ maxCases ds := by
  unfold maxCases
  have hm : d ∈ ds.toList := Array.mem_toList_iff.mpr h
  generalize ds.toList = l at hm ⊢
  induction l with
  | nil => cases hm
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

theorem casesC_le_maxCases {ds : Array (Decl .impure)} {f : Name} {d : Decl .impure}
    {b : Code .impure} (h : ds.find? (·.name == f) = some d) (hv : d.value = .code b) :
    casesC b ≤ maxCases ds := by
  have := casesD_le_maxCases (Array.mem_of_find?_eq_some h)
  simp only [casesD, hv] at this
  exact this

end Middle.Inline
