import LcnfProof.PassB.FuelMono
import LcnfProof.PassB.Compile

/-!
# Constants as shared values on λpure

Pass B compiles a λ□ constant to a declaration without parameters, and each use to a call
`fap c []` that rebuilds the value. The emitter has no mutable globals; this pass gives a
*static* constant (a body of `let`s of literals, `□`, constructor applications and uses of earlier
static constants, then `return`) the semantics of an initialised global by evaluating it once,
in the entry, and passing its value to every other declaration:

* `selK`: the selected constants `K` (static, with an allocating body, whose evaluation at fuel
  `initFuel` returns a value; at most `maxK` of them).
* the declarations of `E` (`eOfP`, `Middle/M4/GlobP.lean`) — those that reach a constant
  of `K` through their body, calls and partial applications (`eStep`, `eIter`,
  checked by `eClosed`; otherwise every declaration) — get the leading parameters `gOf c` (`c ∈ K`); a call `fap f args` and a partial application
  `pap f args` of such a declaration get the arguments `gArgs K` in front (`gLV`); a use `fap c []`
  of a constant of `K` becomes the copy `fvar (gOf c) []`; the other declarations are translated
  without parameters (their bodies read none);
* the entry evaluates the constants of `K` in order (`initCode`) before its translated body;
* the constants of `K` are not changed.

`okB` checks that no binder of the program is of the form `gOf c` (`isG`); otherwise the pass
(`globDsP`, `Middle/M4/GlobP.lean`) is the identity.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Glob

open LcnfProof.Impure

/-- The parameter that carries the value of the constant `c`. -/
def gOf (c : Name) : FVarId := ⟨.num (.str c "_pg_glob") 0⟩

/-- A variable of the form `gOf c`. -/
def isG (x : FVarId) : Bool :=
  match x.name with
  | .num (.str _ "_pg_glob") 0 => true
  | _ => false

theorem isG_gOf (c : Name) : isG (gOf c) = true := by
  simp [isG, gOf]

theorem ne_gOf_of_isG {x : FVarId} (h : isG x = false) (c : Name) : x ≠ gOf c := by
  rintro rfl; rw [isG_gOf] at h; cases h

theorem gOf_inj {c c' : Name} (h : gOf c = gOf c') : c = c' := by
  simp only [gOf, FVarId.mk.injEq, Name.num.injEq, Name.str.injEq] at h
  exact h.1.1

/-! ## Static constants -/

/-- A static `let` value: a literal, `□`, a constructor application, a use of a constant of `K`. -/
def staticLV (K : List Name) : LetValue .impure → Bool
  | .lit _ => true
  | .erased => true
  | .ctor _ _ _ => true
  | .fap c args _ => args.isEmpty && K.contains c
  | _ => false

/-- Static code: `let`s of static values, then `return`. -/
def staticC (K : List Name) : Code .impure → Bool
  | .let d k => staticLV K d.value && staticC K k
  | .return _ => true
  | _ => false

/-- The body allocates: a constructor with object fields, or a use of a constant. -/
def allocC : Code .impure → Bool
  | .let d k =>
    (match d.value with
     | .ctor i _ _ => decide (0 < i.size)
     | .fap _ _ _ => true
     | _ => false) || allocC k
  | _ => false

/-- The fuel of the compile-time check that a constant evaluates. -/
def initFuel : Nat := 1000000

/-- The largest number of selected constants. -/
def maxK : Nat := 16

/-- The evaluation of the constant `c` at fuel `initFuel` returns a value. -/
def evalsB (P : IProg) (c : Name) : Bool :=
  match callDecl P initFuel c [] with
  | .ok _ => true
  | _ => false

/-- The value of the constant `c` (at fuel `initFuel`). -/
def gval (P : IProg) (c : Name) : IVal :=
  match callDecl P initFuel c [] with
  | .ok v => v
  | _ => .erased

/-- The constant `c` can be added to `K`. -/
def constOK (P : IProg) (K : List Name) (c : Name) : Bool :=
  c != LcnfProof.PassB.mainName && !K.contains c &&
    match P.decl? c with
    | some d =>
      d.params.size == 0 &&
        (match d.value with
         | .code b => staticC K b && allocC b && evalsB P c
         | .extern _ => false)
    | none => false

/-- The selected constants, in the order of the names. -/
def selK (P : IProg) (names : List Name) : List Name :=
  names.foldl (fun K c => if K.length < maxK && constOK P K c then K ++ [c] else K) []

/-! ## The translation -/

/-- A declaration that gets the leading parameters: neither a selected constant nor the entry. -/
def ext (K : List Name) (f : Name) : Bool := !K.contains f && f != LcnfProof.PassB.mainName

/-- The leading arguments. -/
def gArgs (K : List Name) : Array (Arg .impure) := (K.map fun c => Arg.fvar (gOf c)).toArray

/-- The leading parameters. -/
def gParams (K : List Name) : Array (Param .impure) :=
  (K.map fun c => LcnfProof.PassB.mkParam (gOf c)).toArray

/-- A declaration of `E` that gets the leading parameters (`E`: the declarations that reach a
selected constant, `eOfP`). -/
def extE (K E : List Name) (f : Name) : Bool := E.contains f && ext K f

/-- A `let` value. -/
def gLV (K E : List Name) : LetValue .impure → LetValue .impure
  | .fap f args h =>
    if args.isEmpty && K.contains f then .fvar (gOf f) #[]
    else if extE K E f then .fap f (gArgs K ++ args) h else .fap f args h
  | .pap f args h => if extE K E f then .pap f (gArgs K ++ args) h else .pap f args h
  | v => v

mutual
/-- The translation of code. -/
def gC (K E : List Name) : Code .impure → Code .impure
  | .let d k => .let { d with value := gLV K E d.value } (gC K E k)
  | .jp (.mk x n ps t v) k => .jp (.mk x n ps t (gC K E v)) (gC K E k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (gAs K E alts))
  | .uset x i y k h => .uset x i y (gC K E k) h
  | .sset x i off y ty k h => .sset x i off y ty (gC K E k) h
  | c => c

def gAs (K E : List Name) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨gAl K E l⟩

def gAl (K E : List Name) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => gA K E a :: gAl K E l

def gA (K E : List Name) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (gC K E c) h
  | .ctorAlt i c h => .ctorAlt i (gC K E c) h
  | .default c => .default (gC K E c)
end

/-- The entry's prelude: `let gOf c := fap c []` for each constant of `K`, in order. -/
def initCode : List Name → Code .impure → Code .impure
  | [], k => k
  | c :: L, k => LcnfProof.PassB.letV (gOf c) (.fap c #[]) (initCode L k)

/-- A declaration: the constants of `K` unchanged, the entry with the prelude, the declarations of
`E` with the leading parameters, the others translated without them. -/
def gDecl (K E : List Name) (d : Decl .impure) : Decl .impure :=
  if K.contains d.name then d
  else if d.name == LcnfProof.PassB.mainName then
    { d with value := match d.value with
      | .code b => .code (initCode K (gC K E b))
      | e => e }
  else if E.contains d.name then
    { d with params := gParams K ++ d.params, value := match d.value with
      | .code b => .code (gC K E b)
      | e => e }
  else
    { d with value := match d.value with
      | .code b => .code (gC K E b)
      | e => e }

/-! ## The check on the binders -/

mutual
/-- No binder of the code is of the form `gOf c`. -/
def bOKC : Code .impure → Bool
  | .let d k => !isG d.fvarId && bOKC k
  | .jp (.mk x _ ps _ v) k => !isG x && ps.toList.all (fun p => !isG p.fvarId) && bOKC v && bOKC k
  | .cases (.mk _ _ _ alts) => bOKAs alts
  | .uset x _ _ k _ => !isG x && bOKC k
  | .sset x _ _ _ _ k _ => !isG x && bOKC k
  | _ => true

def bOKAs : Array (Alt .impure) → Bool
  | ⟨l⟩ => bOKAl l

def bOKAl : List (Alt .impure) → Bool
  | [] => true
  | a :: l => bOKA a && bOKAl l

def bOKA : Alt .impure → Bool
  | .alt _ _ c _ => bOKC c
  | .ctorAlt _ c _ => bOKC c
  | .default c => bOKC c
end

/-- A declaration passes the check on the binders. -/
def bOKD (d : Decl .impure) : Bool :=
  d.params.toList.all (fun p => !isG p.fvarId) &&
    match d.value with
    | .code b => bOKC b
    | .extern _ => true

/-- The check of the program. -/
def okB (ds : Array (Decl .impure)) : Bool := ds.all bOKD

/-- The selected constants of a program. -/
def kOf (ds : Array (Decl .impure)) : List Name :=
  selK (LcnfProof.PassB.progOfDecls ds) (ds.toList.map (·.name))

/-! ## The declarations that get the leading parameters -/

/-- The `let` value reads a leading parameter after the translation: a use of a constant of `K`,
or a call or partial application of a declaration of `E`. -/
def usesLV (K E : List Name) : LetValue .impure → Bool
  | .fap f args _ => (args.isEmpty && K.contains f) || extE K E f
  | .pap f _ _ => extE K E f
  | _ => false

mutual
/-- The code reads a leading parameter after the translation (also inside its join points). -/
def usesC (K E : List Name) : Code .impure → Bool
  | .let d k => usesLV K E d.value || usesC K E k
  | .jp (.mk _ _ _ _ v) k => usesC K E v || usesC K E k
  | .cases (.mk _ _ _ alts) => usesAs K E alts
  | .uset _ _ _ k _ => usesC K E k
  | .sset _ _ _ _ _ k _ => usesC K E k
  | _ => false

def usesAs (K E : List Name) : Array (Alt .impure) → Bool
  | ⟨l⟩ => usesAl K E l

def usesAl (K E : List Name) : List (Alt .impure) → Bool
  | [] => false
  | a :: l => usesA K E a || usesAl K E l

def usesA (K E : List Name) : Alt .impure → Bool
  | .alt _ _ c _ => usesC K E c
  | .ctorAlt _ c _ => usesC K E c
  | .default c => usesC K E c
end

/-- The body of a declaration reads a leading parameter. -/
def usesD (K E : List Name) (d : Decl .impure) : Bool :=
  match d.value with
  | .code b => usesC K E b
  | .extern _ => false

/-- One round: the declarations (neither constants nor the entry) that use a constant of `K` or a
declaration of `E`. -/
def eStep (ds : Array (Decl .impure)) (K E : List Name) : List Name :=
  ds.toList.filterMap fun d => if ext K d.name && usesD K E d then some d.name else none

/-- `n` rounds from the empty set. -/
def eIter (ds : Array (Decl .impure)) (K : List Name) : Nat → List Name
  | 0 => []
  | n + 1 => eStep ds K (eIter ds K n)

/-- Every declaration outside `E` (neither a constant nor the entry) reads no leading parameter. -/
def eClosed (ds : Array (Decl .impure)) (K E : List Name) : Bool :=
  ds.all fun d => !ext K d.name || E.contains d.name || !usesD K E d

/-- The declarations that get the leading parameters: `ds.size + 1` rounds of `eStep`, checked by
`eClosed`; if the check fails, every declaration. -/
def eOf (ds : Array (Decl .impure)) : List Name :=
  let E := eIter ds (kOf ds) (ds.size + 1)
  if eClosed ds (kOf ds) E then E else ds.toList.map (·.name)

/-- **The pass.** -/
def globDs (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  if okB ds then ds.map (gDecl (kOf ds) (eOf ds)) else ds

end Middle.Glob
