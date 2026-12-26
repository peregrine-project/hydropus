import LcnfProof.ProgModel.SlowLit
import LcnfProof.ProgModel.SlowFInd
import LcnfProof.ProgModel.TrK

/-!
# The Metalean block of a Lean inductive type, generated

`genBlock E B hE k d` computes, from the Lean declarations of a single-sort inductive block
(`BlockData`: the type, its constructors in order, its recursor), a Metalean signature `sigOf d`
and block `Inductive ζ (sigOf d)`, after Metalean's `analyzeBlock` (`ML Frontend/Inductive.lean:227`)
over the Lean terms: the parameters and indices are the leading `Π`-binders of the type, a
constructor field is recursive when the body of its type (under its own `Π`-binders) is headed by
the inductive, the ordinary fields come first in Metalean's order and the recursive ones last
(`ordersOf`, Metalean's `metaOrderOf`), and the level of each ordinary field is the sort that the
fuelled checker `SlowF` infers for its translated type. Field types, telescopes and indices are
translated by `trGen` in a local context that maps each Lean bound variable to its Metalean
variable (a recursive field, which the ordinary fields do not reference in a well-formed block, to a
placeholder).

The generator is not trusted: nothing is proved about it. Where a translation fails it puts a
placeholder in the block, and the checks of `EnvCheck.lean` (`IndBlock`, `InductiveWF`,
`ConstTyped`) decide whether the generated block is the Lean block's Metalean form.
-/

open Lean Metalean

namespace EraseProof.ProgModel.Gen

open EraseProof.ProgModel.SlowF EraseProof.ProgModel.QEnv

/-! ## The Lean side -/

/-- The `Π`-binder domains of a type, outermost first, and its body, for exactly `k` binders. -/
def piTele : Nat → Lean.Expr → Option (List Lean.Expr × Lean.Expr)
  | 0, e => some ([], e)
  | k + 1, .forallE _ d b _ => (piTele k b).map fun (ds, r) => (d :: ds, r)
  | _ + 1, _ => none

/-- All `Π`-binder domains of a type, outermost first, and its body. -/
def piAll : Lean.Expr → List Lean.Expr × Lean.Expr
  | .forallE _ d b _ => let (ds, r) := piAll b; (d :: ds, r)
  | e => ([], e)

/-- A single-sort inductive block of Lean declarations. -/
structure BlockData where
  iv : InductiveVal
  cvs : List ConstructorVal
  rv : RecursorVal

/-- The field domains of a constructor (after its parameters). -/
def fieldTys (np : Nat) (cv : ConstructorVal) : List Lean.Expr :=
  ((piTele (np + cv.numFields) cv.type).map fun (ds, _) => ds.drop np).getD []

/-- The result type of a constructor. -/
def ctorResult (np : Nat) (cv : ConstructorVal) : Lean.Expr :=
  ((piTele (np + cv.numFields) cv.type).map (·.2)).getD (.sort .zero)

/-- A field type whose body is headed by the inductive `I`. -/
def isRecTy (I : Name) (t : Lean.Expr) : Bool :=
  match (piAll t).2.getAppFn with
  | .const c _ => c == I
  | _ => false

/-- Lean positions of the ordinary fields, in order. -/
def ordPos (I : Name) (np : Nat) (cv : ConstructorVal) : List Nat :=
  ((fieldTys np cv).zipIdx.filter fun (t, _) => !isRecTy I t).map (·.2)

/-- Lean positions of the recursive fields, in order. -/
def recPos (I : Name) (np : Nat) (cv : ConstructorVal) : List Nat :=
  ((fieldTys np cv).zipIdx.filter fun (t, _) => isRecTy I t).map (·.2)

/-- Metalean's field order of a constructor: for each Metalean position, the Lean position
(the ordinary fields, then the recursive ones; Metalean's `metaOrderOf`). -/
def ordersOf (I : Name) (np : Nat) (cv : ConstructorVal) : List Nat :=
  ordPos I np cv ++ recPos I np cv

/-- The number of `Π`-binders of a recursive field's type. -/
def recArity (t : Lean.Expr) : Nat := (piAll t).1.length

/-- The shape of a constructor. -/
def ctorSigOf (I : Name) (np : Nat) (cv : ConstructorVal) : CtorSig 1 where
  nfields := (ordPos I np cv).length
  nrecFields := (recPos I np cv).length
  recursiveArity r := recArity (((fieldTys np cv)[(recPos I np cv).getD r.val 0]?).getD (.sort .zero))
  recursiveTarget _ := 0

/-- The constructor at a position (a placeholder outside the list). -/
def ctorAt (d : BlockData) (c : Nat) : ConstructorVal :=
  d.cvs.getD c default

/-- The Metalean signature of a single-sort block. -/
def sigOf (d : BlockData) : IndSig where
  nlevels := d.iv.levelParams.length
  nparams := d.iv.numParams
  nsorts := 1
  nindices _ := d.iv.numIndices
  nctors _ := d.cvs.length
  ctors _ c := ctorSigOf d.iv.name d.iv.numParams (ctorAt d c.val)

/-! ## Local contexts -/

variable {ζ : Sigs} (E : Env ζ) (B : Binds ζ)

/-- A placeholder local (a recursive field that the term does not reference). -/
def dummyDecl {ℓ n : Nat} : MLDecl ζ ℓ n := .vlet (.sort .zero)

/-- The local context of a Lean term whose bound variables (innermost first) denote the
Metalean variables `ids` (`none`: a placeholder). -/
def mkDelta {ℓ n : Nat} (ids : List (Option Nat)) : MLCtx ζ ℓ n :=
  ids.map fun
    | some i => if h : i < n then (none, .vlam ⟨i, h⟩) else (none, dummyDecl)
    | none => (none, dummyDecl)

/-- The local context after `k` λ/Π binders. -/
def lamCtx {ℓ : Nat} : (k : Nat) → MLCtx ζ ℓ k
  | 0 => []
  | k + 1 => (lamCtx k).pushLam none

/-- A placeholder telescope. -/
def dummyTele {ℓ : Nat} (b : Nat) : (k : Nat) → Ctx ζ ℓ b (b + k)
  | 0 => .nil
  | k + 1 => (dummyTele b k).snoc (.sort .zero)

variable (lps : List Name)

/-- The largest `Nat` literal of a term (`natLitM` of a literal is that deep). -/
def litBoundG : Lean.Expr → Nat
  | .lit (.natVal n) => n
  | .app f a => max (litBoundG f) (litBoundG a)
  | .lam _ t b _ | .forallE _ t b _ => max (litBoundG t) (litBoundG b)
  | .letE _ t v b _ => max (litBoundG t) (max (litBoundG v) (litBoundG b))
  | .mdata _ e | .proj _ _ e => litBoundG e
  | _ => 0

/-- The translation of a Lean term by `trGen` with `largeOf`, a placeholder where it fails or
where the term has a literal above `100000`. -/
def tr {n : Nat} (Δ : MLCtx ζ lps.length n) (e : Lean.Expr) : Metalean.Expr ζ lps.length n :=
  if litBoundG e ≤ 100000 then (trGen E B lps (largeOf E B) Δ e).getD (.sort .zero) else .sort .zero

/-- A telescope of Lean domains (outermost first, each under the previous ones), translated
from the local context `Δ` over `b` variables. -/
def teleOf {b : Nat} (Δ : MLCtx ζ lps.length b) :
    (k : Nat) → List Lean.Expr → Ctx ζ lps.length b (b + k) × MLCtx ζ lps.length (b + k)
  | 0, _ => (.nil, Δ)
  | k + 1, ds =>
    let (Γ, Δ') := teleOf Δ k ds
    ((Γ.snoc (tr E B lps Δ' (ds.getD k (.sort .zero)))), Δ'.pushLam none)

/-! ## The block -/

variable (d : BlockData)

/-- The Lean parameter domains and the index domains of the type, and its sort. -/
def typeTele : List Lean.Expr × Lean.Expr :=
  ((piTele (d.iv.numParams + d.iv.numIndices) d.iv.type)).getD ([], .sort .zero)

/-- The parameters. -/
def paramsOf : Ctx ζ lps.length 0 d.iv.numParams :=
  cast (by rw [Nat.zero_add]) (teleOf E B lps (b := 0) [] d.iv.numParams (typeTele d).1).1

/-- The indices. -/
def indicesOf : Ctx ζ lps.length d.iv.numParams (d.iv.numParams + d.iv.numIndices) :=
  (teleOf E B lps (lamCtx d.iv.numParams) d.iv.numIndices ((typeTele d).1.drop d.iv.numParams)).1

/-- The sort of the block. -/
def levelOf : Metalean.Level lps.length :=
  match (typeTele d).2 with
  | .sort u => (TrLevel lps u).getD .zero
  | _ => .zero

/-- The Metalean variables of the Lean bound variables of a constructor field at Lean position
`j` (innermost first): the fields before it, then the parameters. `ords` maps an ordinary
field's Lean position to its Metalean variable. -/
def fieldIds (np : Nat) (ords : List Nat) (j : Nat) : List (Option Nat) :=
  (List.range j).reverse.map (fun q => (ords.idxOf? q).map (np + ·)) ++
    (List.range np).reverse.map some

/-- The type of the ordinary field `f` of the constructor `cv`. -/
def ordTy (cv : ConstructorVal) (f : Nat) : Metalean.Expr ζ lps.length (d.iv.numParams + f) :=
  let np := d.iv.numParams
  let ords := ordPos d.iv.name np cv
  let j := ords.getD f 0
  tr E B lps (mkDelta (fieldIds np ords j)) (((fieldTys np cv)[j]?).getD (.sort .zero))

/-- The ordinary fields before `f`, as a telescope over the parameters. -/
def ordTele (cv : ConstructorVal) : (f : Nat) → Ctx ζ lps.length d.iv.numParams (d.iv.numParams + f)
  | 0 => .nil
  | f + 1 => (ordTele cv f).snoc (ordTy E B lps d cv f)

/-- The level of the ordinary field `f`: the sort `SlowF` infers for its type in the context of
the parameters and the earlier ordinary fields. -/
def ordLevel (k : Nat) (hE : EnvWF E) (cv : ConstructorVal) (f : Nat) : Metalean.Level lps.length :=
  match checkCtxF (EraseProof.ProgModel.SlowW.recSel k) hE (Γ := .nil) ctxWF_nil
      (paramsOf E B lps d ++ ordTele E B lps d cv f) with
  | .ok ⟨hΓ⟩ =>
    match (EraseProof.ProgModel.SlowW.recSel k).checkIsType (Γ := paramsOf E B lps d ++ ordTele E B lps d cv f) hE
        (by simpa using hΓ) (ordTy E B lps d cv f) with
    | .ok ⟨l, _⟩ => l
    | .error _ => .zero
  | .error _ => .zero

/-- A recursive field: the telescope of its type's `Π`-binders and the indices of its body. -/
def recFieldOf (cv : ConstructorVal) (nf : Nat) (r : Nat) (a : Nat) (ni : Nat) :
    Ctx ζ lps.length (d.iv.numParams + nf) (d.iv.numParams + nf + a) ×
      (Fin ni → Metalean.Expr ζ lps.length (d.iv.numParams + nf + a)) :=
  let np := d.iv.numParams
  let ords := ordPos d.iv.name np cv
  let j := (recPos d.iv.name np cv).getD r 0
  let t := ((fieldTys np cv)[j]?).getD (.sort .zero)
  let (ds, body) := piAll t
  let Δ : MLCtx ζ lps.length (np + nf) := mkDelta (fieldIds np ords j)
  let (Γ, Δ') := teleOf E B lps Δ a ds
  let idx := body.getAppArgs.toList.drop np
  (Γ, fun i => tr E B lps Δ' (idx.getD i.val (.sort .zero)))

/-- The target indices of a constructor (its result's arguments after the parameters). -/
def targetOf (cv : ConstructorVal) (nf : Nat) (ni : Nat) :
    Fin ni → Metalean.Expr ζ lps.length (d.iv.numParams + nf) :=
  let np := d.iv.numParams
  let ords := ordPos d.iv.name np cv
  let idx := (ctorResult np cv).getAppArgs.toList.drop np
  let Δ : MLCtx ζ lps.length (np + nf) := mkDelta (fieldIds np ords cv.numFields)
  fun i => tr E B lps Δ (idx.getD i.val (.sort .zero))

/-- The generated block, at the level parameters of the inductive type. -/
def genBlock (k : Nat) (hE : EnvWF E) : Inductive ζ (sigOf d) where
  params := paramsOf E B d.iv.levelParams d
  indices _ := indicesOf E B d.iv.levelParams d
  level := levelOf d.iv.levelParams d
  ctors _ c :=
    let cv := ctorAt d c.val
    { ordinary := fun f => ⟨ordTy E B d.iv.levelParams d cv f.val,
        ordLevel E B d.iv.levelParams d k hE cv f.val⟩
      recursive := fun r =>
        let p := recFieldOf E B d.iv.levelParams d cv _ r.val _ d.iv.numIndices
        ⟨p.1, p.2⟩
      targetIndices := targetOf E B d.iv.levelParams d cv _ d.iv.numIndices }

end EraseProof.ProgModel.Gen
