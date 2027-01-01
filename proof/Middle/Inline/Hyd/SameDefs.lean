import LcnfProof.Impure.Semantics

/-!
# A constructor of all fields of a known object is the object: definitions

Under `cases z | ctorAlt i => …`, the code `let x := ctor i y₀ … yₙ`, where each `yⱼ` is `oproj j z`, builds a copy of `z`. The pass `sameDs` makes it
`let x := z`, and nothing is allocated. `F` holds what is known on the path (`Ent`): the constructor that a `cases` has selected for a variable, and the
variables that are fields of another one. A binding of a variable ends all that is known about it (`drop`).

**The two values are not equal**, and `SameCex.lean` proves it: `cases` reads only the tag, so `z` may have been built with another `CtorInfo` of the
same tag, or with more fields. The theorem (`SameSim.lean`) says that the program returns the same number.

**Sharing.** After the pass, `x` and `z` are one object with two uses. Here, on λpure, there are no counts yet: they are inserted after this pass, for the
program that the pass returns, and `Route.text_correct` holds for every λpure program that the gate accepts. So the count of the object is right by the
theorem of the insertion, not by an argument about this pass.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Same

open LcnfProof.Impure

/-- What is known of a variable. -/
inductive Ent where
  /-- a `cases` has selected the alternative of `i` for it -/
  | tag (i : CtorInfo)
  /-- it is the object field `j` of `z` -/
  | fld (z : FVarId) (j : Nat)

abbrev Ents := List (FVarId × Ent)

def Ent.on (x : FVarId) : Ent → Bool
  | .tag _ => false
  | .fld z _ => z == x

/-- Without what is known about `x`. -/
def drop (x : FVarId) (F : Ents) : Ents := F.filter fun e => !(e.1 == x) && !e.2.on x

def dropAll : List FVarId → Ents → Ents
  | [], F => F
  | p :: ps, F => dropAll ps (drop p F)

/-- `y` is the field `j` of `z`. -/
def isFld (F : Ents) (z : FVarId) (j : Nat) (y : FVarId) : Bool := F.any fun e => e.1 == y && match e.2 with
  | .fld z' j' => z' == z && j' == j
  | .tag _ => false

/-- `cases` has selected the constructor `i` for `z`. The rule asks for the same constructor, not only for the same tag: objects of different types can
have different sizes. -/
def isTag (F : Ents) (z : FVarId) (i : CtorInfo) : Bool := F.any fun e => e.1 == z && match e.2 with
  | .tag i' => i'.cidx == i.cidx && i'.name == i.name
  | .fld .. => false

/-- The arguments are the fields of `z` from `j` on. -/
def isFlds (F : Ents) (z : FVarId) : Nat → List (Arg .impure) → Bool
  | _, [] => true
  | j, .fvar y :: l => isFld F z j y && isFlds F z (j + 1) l
  | _, _ :: _ => false

/-- The object that has `y` as its first field. -/
def owner (F : Ents) (y : FVarId) : Option FVarId := F.findSome? fun e => match e.2 with
  | .fld z 0 => if e.1 == y then some z else none
  | _ => none

/-- The object whose copy `ctor i as` is. Constructors with scalar fields are left alone: those are written after the allocation. -/
def orig (F : Ents) (i : CtorInfo) (as : List (Arg .impure)) : Option FVarId :=
  match as with
  | .fvar y :: _ => match owner F y with
    | some z => if i.usize == 0 && i.ssize == 0 && isTag F z i && isFlds F z 0 as then some z else none
    | none => none
  | _ => none

/-- With `on = false` nothing changes. -/
def smLV (on : Bool) (F : Ents) : LetValue .impure → LetValue .impure
  | .ctor i as h => match (if on then orig F i as.toList else none) with
    | some z => .fvar z #[]
    | none => .ctor i as h
  | e => e

/-- What is known after `let x := e`. -/
def extF (F : Ents) (x : FVarId) : LetValue .impure → Ents
  | .oproj j z _ => if z == x then drop x F else (x, .fld z j) :: drop x F
  | _ => drop x F

mutual
/-- The translation of code. With `on = false` it is the identity (`smC_off`). -/
def smC (on : Bool) (F : Ents) : Code .impure → Code .impure
  | .let d k => .let { d with value := smLV on F d.value } (smC on (extF F d.fvarId d.value) k)
  | .jp (.mk x n ps t v) k => .jp (.mk x n ps t (smC on (dropAll (ps.toList.map (·.fvarId)) F) v)) (smC on (drop x F) k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (smAs on F d alts))
  | .uset x i y k h => .uset x i y (smC on (drop x F) k) h
  | .sset x i off y ty k h => .sset x i off y ty (smC on (drop x F) k) h
  | c => c

def smAs (on : Bool) (F : Ents) (z : FVarId) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨smAl on F z l⟩

def smAl (on : Bool) (F : Ents) (z : FVarId) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => smA on F z a :: smAl on F z l

def smA (on : Bool) (F : Ents) (z : FVarId) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (smC on F c) h
  | .ctorAlt i c h => .ctorAlt i (smC on ((z, .tag i) :: F) c) h
  | .default c => .default (smC on F c)
end

theorem smLV_off (F : Ents) (e : LetValue .impure) : smLV false F e = e := by cases e <;> rfl

mutual
theorem smC_off (F : Ents) : ∀ c : Code .impure, smC false F c = c
  | .let d k => by simp only [smC, smLV_off, smC_off _ k]
  | .jp (.mk x n ps t v) k => by simp only [smC, smC_off _ v, smC_off _ k]
  | .cases (.mk tn rt d ⟨l⟩) => by simp only [smC, smAs, smAl_off F d l]
  | .uset x i y k h => by simp only [smC, smC_off _ k]
  | .sset x i off y ty k h => by simp only [smC, smC_off _ k]
  | .jmp .. => rfl
  | .return _ => rfl
  | .unreach _ => rfl
  | .oset .. => rfl
  | .setTag .. => rfl
  | .inc .. => rfl
  | .dec .. => rfl
  | .del .. => rfl

theorem smAl_off (F : Ents) (z : FVarId) : ∀ l : List (Alt .impure), smAl false F z l = l
  | [] => rfl
  | a :: l => by simp only [smAl, smA_off F z a, smAl_off F z l]

theorem smA_off (F : Ents) (z : FVarId) : ∀ a : Alt .impure, smA false F z a = a
  | .alt n ps c h => by simp only [smA, smC_off _ c]
  | .ctorAlt i c h => by simp only [smA, smC_off _ c]
  | .default c => by simp only [smA, smC_off _ c]
end

/-- The functions of `K` stay (`smDecl_keep`). -/
def smDecl (K : Std.HashSet Name) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (smC (!K.contains d.name) [] b)
    | e => e }

theorem smDecl_keep {K : Std.HashSet Name} {d : Decl .impure} (h : K.contains d.name = true) : smDecl K d = d := by
  obtain ⟨_, v, _⟩ := d
  cases v <;> simp_all [smDecl, smC_off]

/-- **The pass**, where the functions of `K` stay. -/
def sameDs (K : Std.HashSet Name) (ds : Array (Decl .impure)) : Array (Decl .impure) := ds.map (smDecl K)

end Middle.Inline.Hyd.Same
