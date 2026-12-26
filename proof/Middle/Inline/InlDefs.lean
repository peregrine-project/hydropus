import Middle.Inline.KcDefs

/-!
# Inlining of small known functions on λpure

CertiRocq's `inline.v` (`inline_shrink_loop`) inlines the calls of small known functions and then
shrinks the result, a bounded number of times. On λpure a call is `let z := fap f args; k` with
`f` a declaration. `inlC` replaces it by

  `jp j (z) := k; let p₁ := a₁; …; let pₙ := aₙ; body[return y ↦ jmp j [y]]`

where `p₁ … pₙ` are the parameters of `f`, `aᵢ` the copy `fvar xᵢ #[]` of the argument `xᵢ` (or
`erased` for an erased argument) and `j` a fresh variable. The continuation `k` becomes a join
point, so that it runs in the caller's environment extended with `z`, as in the source.

The inlined body runs in the caller's environment extended with the parameters, where the source
runs it in the parameters alone. The pass inlines only when no variable of the body (bound or
read, parameters included) is bound on the path to the call (`B`, the variables bound so far:
the declaration's parameters, the `let`s, join points and their parameters, `uset`/`sset`), and
`j` is neither in `B` nor in the body. The body has no join point and no jump (`flatVars` returns its
variables): its only exits are `return`s, which become jumps to `j`. These are the static conditions of the
simulation (`Inline/InlSim.lean`); CertiRocq renames the inlined body instead
(`inline.v`, `freshen`).

`inlDs S ds`: one round over every declaration, inlining the declarations of `ds` whose body has
at most `S` constructs (`sizeC`), with the bodies of `ds` (not those of the round's output).
`inlShrinkDs S r ds`: `r` rounds of `inlDs S` followed by the shrink reducer (`shrinkDs`), the
form of `inline_shrink_loop`.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline

open LcnfProof.Impure
open Middle.Known (argsMention)

/-- The variables of an argument list. -/
def argVars (args : Array (Arg .impure)) : List FVarId :=
  args.toList.filterMap fun a => match a with
    | .fvar x => some x
    | _ => none

/-- The variables of a `let` value. -/
def lvVars : LetValue .impure → List FVarId
  | .ctor _ as _ => argVars as
  | .oproj _ y _ => [y]
  | .uproj _ y _ => [y]
  | .sproj _ _ y _ => [y]
  | .fap _ as _ => argVars as
  | .pap _ as _ => argVars as
  | .fvar y as => y :: argVars as
  | _ => []

mutual
/-- A body without join points and jumps, whose constructs are `let`, `cases`, `return`, `uset`,
`sset` and `unreach`: its variables (bound or read), or `none` for another construct. -/
def flatVars : Code .impure → Option (List FVarId)
  | .let d k => (flatVars k).map fun l => d.fvarId :: lvVars d.value ++ l
  | .cases (.mk _ _ dsc alts) => (flatVarsAs alts).map (dsc :: ·)
  | .return y => some [y]
  | .uset x _ y k _ => (flatVars k).map fun l => x :: y :: l
  | .sset x _ _ y _ k _ => (flatVars k).map fun l => x :: y :: l
  | .unreach _ => some []
  | _ => none

def flatVarsAs : Array (Alt .impure) → Option (List FVarId)
  | ⟨l⟩ => flatVarsAl l

def flatVarsAl : List (Alt .impure) → Option (List FVarId)
  | [] => some []
  | a :: l => match flatVarsA a, flatVarsAl l with
    | some x, some y => some (x ++ y)
    | _, _ => none

def flatVarsA : Alt .impure → Option (List FVarId)
  | .alt _ _ _ _ => none
  | .ctorAlt _ c _ => flatVars c
  | .default c => flatVars c
end

mutual
/-- The number of constructs of a body. -/
def sizeC : Code .impure → Nat
  | .let _ k => sizeC k + 1
  | .jp (.mk _ _ _ _ v) k => sizeC v + sizeC k + 1
  | .cases (.mk _ _ _ alts) => sizeAs alts + 1
  | .uset _ _ _ k _ => sizeC k + 1
  | .sset _ _ _ _ _ k _ => sizeC k + 1
  | _ => 1

def sizeAs : Array (Alt .impure) → Nat
  | ⟨l⟩ => sizeAl l

def sizeAl : List (Alt .impure) → Nat
  | [] => 0
  | a :: l => sizeA a + sizeAl l

def sizeA : Alt .impure → Nat
  | .alt _ _ c _ => sizeC c
  | .ctorAlt _ c _ => sizeC c
  | .default c => sizeC c
end

mutual
/-- `return y` becomes `jmp j [y]`. -/
def retToJmp (j : FVarId) : Code .impure → Code .impure
  | .let d k => .let d (retToJmp j k)
  | .cases (.mk tn rt dsc alts) => .cases (.mk tn rt dsc (retToJmpAs j alts))
  | .return y => .jmp j #[.fvar y]
  | .uset x i y k h => .uset x i y (retToJmp j k) h
  | .sset x i off y ty k h => .sset x i off y ty (retToJmp j k) h
  | c => c

def retToJmpAs (j : FVarId) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨retToJmpAl j l⟩

def retToJmpAl (j : FVarId) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => retToJmpA j a :: retToJmpAl j l

def retToJmpA (j : FVarId) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (retToJmp j c) h
  | .ctorAlt i c h => .ctorAlt i (retToJmp j c) h
  | .default c => .default (retToJmp j c)
end

/-- The value of a copy of an argument. -/
def argCopy : Arg .impure → LetValue .impure
  | .fvar x => .fvar x #[]
  | _ => .erased

/-- The parameters bound to copies of the arguments, in order, before `c`. -/
def copies : List (Param .impure) → List (Arg .impure) → Code .impure → Code .impure
  | p :: ps, a :: as, c => .let ⟨p.fvarId, p.binderName, p.type, argCopy a⟩ (copies ps as c)
  | _, _, c => c

/-- The join-point variable of an inlined call: `_inl.j` numbered by the bound variables. -/
def freshJ (B vs : List FVarId) : FVarId := ⟨Name.mkNum `_inl.j (B.length + vs.length)⟩

/-! ## The selection of the inlined declarations -/

/-- The occurrences of `f` in a `let` value. -/
def censusV (f : Name) : LetValue .impure → Nat
  | .fap g _ _ => if g == f then 1 else 0
  | .pap g _ _ => if g == f then 1 else 0
  | _ => 0

mutual
/-- The number of occurrences of the global name `f` in a body (`fap f _` and `pap f _`). -/
def censusC (f : Name) : Code .impure → Nat
  | .let d k => censusV f d.value + censusC f k
  | .jp (.mk _ _ _ _ v) k => censusC f v + censusC f k
  | .cases (.mk _ _ _ alts) => censusAs f alts
  | .uset _ _ _ k _ => censusC f k
  | .sset _ _ _ _ _ k _ => censusC f k
  | _ => 0

def censusAs (f : Name) : Array (Alt .impure) → Nat
  | ⟨l⟩ => censusAl f l

def censusAl (f : Name) : List (Alt .impure) → Nat
  | [] => 0
  | a :: l => censusA f a + censusAl f l

def censusA (f : Name) : Alt .impure → Nat
  | .alt _ _ c _ => censusC f c
  | .ctorAlt _ c _ => censusC f c
  | .default c => censusC f c
end

/-- The census of a global name: its occurrences in the bodies of the declarations
(CertiRocq's `c_count` of `shrink_cps.v`, for top-level functions). -/
def census (ds : Array (Decl .impure)) (f : Name) : Nat :=
  ds.foldl (fun acc d => match d.value with
    | .code b => acc + censusC f b
    | .extern _ => acc) 0

/-- A selection of the declarations to inline: given the declarations of the round, the callee
and its body. The simulation holds for every selection (`Inline/InlSim.lean`). -/
structure InlSel where
  ok : Array (Decl .impure) → Decl .impure → Code .impure → Bool

/-- Bodies with at most `S` constructs (`inline.v`, inlining by size). -/
def InlSel.size (S : Nat) : InlSel := ⟨fun _ _ b => sizeC b ≤ S⟩

/-- Bodies with at most `S` constructs, and declarations with census 1 (`shrink_cps.v`,
`Fun_inline`: a function applied once). -/
def InlSel.sizeOrOnce (S : Nat) : InlSel := ⟨fun ds d b => sizeC b ≤ S || census ds d.name == 1⟩

/-- A numeral is the selection by size. -/
instance (n : Nat) : OfNat InlSel n := ⟨InlSel.size n⟩

/-- An inlinable call of `f` at a point with bound variables `B`: the parameters, the body and
the join-point variable. -/
def inlineable (S : InlSel) (ds : Array (Decl .impure)) (B : List FVarId) (f : Name)
    (args : Array (Arg .impure)) : Option (Array (Param .impure) × Code .impure × FVarId) :=
  match ds.find? (·.name == f) with
  | some d =>
    match d.value with
    | .code body =>
      match flatVars body with
      | some vs =>
        let vsF := d.params.toList.map (·.fvarId) ++ vs
        let j := freshJ B vsF
        if args.size == d.params.size && S.ok ds d body && vsF.all (fun x => !B.contains x)
            && !B.contains j && !vsF.contains j then some (d.params, body, j) else none
      | none => none
    | .extern _ => none
  | none => none

mutual
/-- One round of inlining in code with bound variables `B`. -/
def inlC (S : InlSel) (ds : Array (Decl .impure)) (B : List FVarId) : Code .impure → Code .impure
  | .let d k =>
    match d.value with
    | .fap f args _ =>
      match inlineable S ds B f args with
      | some (ps, body, j) =>
        .jp (.mk j `_inl #[⟨d.fvarId, d.binderName, d.type, false⟩] d.type
            (inlC S ds (d.fvarId :: B) k))
          (copies ps.toList args.toList (retToJmp j body))
      | none => .let d (inlC S ds (d.fvarId :: B) k)
    | _ => .let d (inlC S ds (d.fvarId :: B) k)
  | .jp (.mk x n ps t v) k =>
    .jp (.mk x n ps t (inlC S ds (ps.toList.map (·.fvarId) ++ B) v)) (inlC S ds (x :: B) k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (inlAs S ds B alts))
  | .uset x i y k h => .uset x i y (inlC S ds (x :: B) k) h
  | .sset x i off y ty k h => .sset x i off y ty (inlC S ds (x :: B) k) h
  | c => c

def inlAs (S : InlSel) (ds : Array (Decl .impure)) (B : List FVarId) :
    Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨inlAl S ds B l⟩

def inlAl (S : InlSel) (ds : Array (Decl .impure)) (B : List FVarId) :
    List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => inlA S ds B a :: inlAl S ds B l

def inlA (S : InlSel) (ds : Array (Decl .impure)) (B : List FVarId) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (inlC S ds B c) h
  | .ctorAlt i c h => .ctorAlt i (inlC S ds B c) h
  | .default c => .default (inlC S ds B c)
end

/-- A declaration with its body inlined (the bound variables at entry: its parameters). -/
def inlDecl (S : InlSel) (ds : Array (Decl .impure)) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (inlC S ds (d.params.toList.map (·.fvarId)) b)
    | e => e }

/-- **One round of inlining** of the declarations of `ds` with at most `S` constructs. -/
def inlDs (S : InlSel) (ds : Array (Decl .impure)) : Array (Decl .impure) := ds.map (inlDecl S ds)

/-- `r` rounds of inlining, each followed by the shrink reducer. -/
def inlShrinkDs (S : InlSel) : Nat → Array (Decl .impure) → Array (Decl .impure)
  | 0, ds => ds
  | r + 1, ds => inlShrinkDs S r (shrinkDs (inlDs S ds))

end Middle.Inline
