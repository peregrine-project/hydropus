import Middle.Known.Defs

/-!
# Dead-let elimination on λpure

After uncurrying and fixpoint specialization, the variables that held the curried partial
applications and the rebuilt fixpoint closures are no longer read: `let y := v; k` with `y` not
occurring in the translated `k` is dropped (`deadC dr`) when the drop criterion `dr` accepts `v`.
`mentionsC x c` is a syntactic over-approximation of the reads of `x` (every occurrence counts;
the constructs outside the interpreted fragment count as mentioning every variable).

The criterion of the pass (`dropV (totName ds)`) accepts only values whose evaluation cannot run
out of fuel once the fuel exceeds a bound: literals, `□`, constructors, projections, partial
applications, and calls of names whose call is bounded (`totName`: names without declaration,
which the semantics evaluates as builtins or which are stuck, and declarations whose body is a
chain of such lets ending in `return`, as the wrappers `passB.natw.*` and the constructor functions
`passB.ctor.*`). A closure application or a call of another declaration is kept even when its
result is dead, as CertiRocq's shrinker keeps a dead `Eletapp` (its dead-code rules are
`Constr_dead`, `Prim_val_dead`, `Prim_dead`, `Proj_dead`, `Fun_dead`): a dropped call of a
diverging function would turn a diverging source into a terminating target. The simulation of
terminating runs (`deadDs_evalDecl`) holds for every criterion.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Dead

open Middle.Known (argsMention)

/-- The value mentions `x`. -/
def mentionsV (x : FVarId) : LetValue .impure → Bool
  | .lit _ => false
  | .erased => false
  | .ctor _ as _ => argsMention x as
  | .oproj _ y _ => y == x
  | .uproj _ y _ => y == x
  | .sproj _ _ y _ => y == x
  | .fap _ as _ => argsMention x as
  | .pap _ as _ => argsMention x as
  | .fvar y as => y == x || argsMention x as
  | _ => true

mutual
/-- The code mentions `x`. -/
def mentionsC (x : FVarId) : Code .impure → Bool
  | .let d k => mentionsV x d.value || mentionsC x k
  | .jp (.mk _ _ _ _ v) k => mentionsC x v || mentionsC x k
  | .jmp j as => j == x || argsMention x as
  | .cases (.mk _ _ d alts) => d == x || mentionsAs x alts
  | .return y => y == x
  | .uset y _ z k _ => y == x || z == x || mentionsC x k
  | .sset y _ _ z _ k _ => y == x || z == x || mentionsC x k
  | .unreach _ => false
  | _ => true

def mentionsAs (x : FVarId) : Array (Alt .impure) → Bool
  | ⟨l⟩ => mentionsAl x l

def mentionsAl (x : FVarId) : List (Alt .impure) → Bool
  | [] => false
  | a :: l => mentionsA x a || mentionsAl x l

def mentionsA (x : FVarId) : Alt .impure → Bool
  | .alt _ _ c _ => mentionsC x c
  | .ctorAlt _ c _ => mentionsC x c
  | .default c => mentionsC x c
end

/-- Values computed without a call of a declaration: no call, or a call of a name without
declaration (`hasD` is the test for a declaration). -/
def flatV (hasD : Name → Bool) : LetValue .impure → Bool
  | .lit _ => true
  | .erased => true
  | .ctor _ _ _ => true
  | .oproj _ _ _ => true
  | .uproj _ _ _ => true
  | .sproj _ _ _ _ => true
  | .pap _ _ _ => true
  | .fap f _ _ => !hasD f
  | _ => false

/-- A chain of lets of `flatV` values ending in `return`. -/
def flatC (hasD : Name → Bool) : Code .impure → Bool
  | .let d k => flatV hasD d.value && flatC hasD k
  | .return _ => true
  | _ => false

/-- The name has a declaration in `ds`. -/
def hasDecl (ds : Array (Decl .impure)) (f : Name) : Bool := (ds.find? (·.name == f)).isSome

/-- Names whose call runs in bounded fuel: no declaration (a builtin, or stuck), an `extern`
declaration (stuck), or a declaration whose body is `flatC`. -/
def totName (ds : Array (Decl .impure)) (f : Name) : Bool :=
  match ds.find? (·.name == f) with
  | none => true
  | some d => match d.value with
    | .code b => flatC (hasDecl ds) b
    | .extern _ => true

/-- The drop criterion of the pass: values whose evaluation runs in bounded fuel. -/
def dropV (tn : Name → Bool) : LetValue .impure → Bool
  | .lit _ => true
  | .erased => true
  | .ctor _ _ _ => true
  | .oproj _ _ _ => true
  | .uproj _ _ _ => true
  | .sproj _ _ _ _ => true
  | .pap _ _ _ => true
  | .fap f _ _ => tn f
  | _ => false

mutual
/-- Dead-let elimination with the drop criterion `dr`. -/
def deadC (dr : LetValue .impure → Bool) : Code .impure → Code .impure
  | .let d k =>
    let k' := deadC dr k
    if mentionsC d.fvarId k' || !dr d.value then .let d k' else k'
  | .jp (.mk x n ps t v) k => .jp (.mk x n ps t (deadC dr v)) (deadC dr k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (deadAs dr alts))
  | .uset x i y k h => .uset x i y (deadC dr k) h
  | .sset x i off y ty k h => .sset x i off y ty (deadC dr k) h
  | c => c

def deadAs (dr : LetValue .impure → Bool) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨deadAl dr l⟩

def deadAl (dr : LetValue .impure → Bool) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => deadA dr a :: deadAl dr l

def deadA (dr : LetValue .impure → Bool) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (deadC dr c) h
  | .ctorAlt i c h => .ctorAlt i (deadC dr c) h
  | .default c => .default (deadC dr c)
end

def deadDecl (dr : LetValue .impure → Bool) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (deadC dr b)
    | e => e }

/-- The drop criterion of the pass on `ds`. -/
def dropOf (ds : Array (Decl .impure)) : LetValue .impure → Bool := dropV (totName ds)

/-- **The pass**: dead lets of values that run in bounded fuel. -/
def deadDs (ds : Array (Decl .impure)) : Array (Decl .impure) := ds.map (deadDecl (dropOf ds))

/-- The criterion: every dead let is dropped (calls included). -/
def deadDsAll (ds : Array (Decl .impure)) : Array (Decl .impure) := ds.map (deadDecl fun _ => true)

/-! ## Sizes -/

mutual
/-- The number of `let`s of the code (join-point bodies and alternatives included). -/
def letsC : Code .impure → Nat
  | .let _ k => letsC k + 1
  | .jp (.mk _ _ _ _ v) k => letsC v + letsC k
  | .cases (.mk _ _ _ alts) => letsAs alts
  | .uset _ _ _ k _ => letsC k
  | .sset _ _ _ _ _ k _ => letsC k
  | _ => 0

def letsAs : Array (Alt .impure) → Nat
  | ⟨l⟩ => letsAl l

def letsAl : List (Alt .impure) → Nat
  | [] => 0
  | a :: l => letsA a + letsAl l

def letsA : Alt .impure → Nat
  | .alt _ _ c _ => letsC c
  | .ctorAlt _ c _ => letsC c
  | .default c => letsC c
end

/-- The number of `let`s of a declaration's body. -/
def letsD (d : Decl .impure) : Nat :=
  match d.value with
  | .code b => letsC b
  | .extern _ => 0

/-- The largest number of `let`s of a declaration of `ds`. -/
def maxLets (ds : Array (Decl .impure)) : Nat := (ds.toList.map letsD).foldr max 0

theorem letsD_le_maxLets {ds : Array (Decl .impure)} {d : Decl .impure} (h : d ∈ ds) :
    letsD d ≤ maxLets ds := by
  unfold maxLets
  have hm : d ∈ ds.toList := Array.mem_toList_iff.mpr h
  generalize ds.toList = l at hm ⊢
  induction l with
  | nil => cases hm
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

theorem letsC_le_maxLets {ds : Array (Decl .impure)} {f : Name} {d : Decl .impure}
    {b : Code .impure} (h : ds.find? (·.name == f) = some d) (hv : d.value = .code b) :
    letsC b ≤ maxLets ds := by
  have := letsD_le_maxLets (Array.mem_of_find?_eq_some h)
  simp only [letsD, hv] at this
  exact this

end Middle.Dead
