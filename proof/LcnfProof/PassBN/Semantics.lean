import Asm.Nat.Enc
import LcnfProof.PassB.Compile

/-!
# λ□env with `Nat` primitives

The λ□env semantics of pass B's input when the eraser emits `Nat` under `nat := .machine`
(`AsmNat.enc`: a `primInt` up to `2 ^ 62 - 1`, above it `λ limbs. limbs d₀ … dₘ`) and leaves the
`Nat` operations as axioms realised by `AsmNat.RNat`.

* `encV n`: the λ□env value of `enc n` (a `prim`, or a closure in the empty environment);
  `decV`: the number that a value encodes (a `primInt`, or a closure whose `λ` is a limb spine with
  the binder `limbs` and at least one limb, `encLit?`).
* `EvalEnv`/`ApplyV` (namespace `LcnfProof.PassB.N`): evaluation of a λ□ term in an environment of
  values, and application of a value to a value; the values are those of `LBEnv/Semantics.lean`. Two
  points concern numbers. The rule `natOp` evaluates a saturated
  application `c a₁ … aₙ` (`n = op.ar ≥ 1`) of an axiom `c` (an entry without body) that `RNat`
  realises: the arguments evaluate to values encoding numbers `xs` (`NatArgs`, a judgement on the
  spine of the application), the result is the value of `op.f xs` (`resV`). The β-rule `ApplyV.clos` applies
  only closures that encode no number (`decV (.clos ρ na b) = none`): a number is not a function.
* `natPrimsB`: the builtins of the λpure programs of pass B, one per operation of `natOps`, with
  λpure's result (`builtinRes`: a number is `num`, a `Bool` or `Decidable` result the scalar `0`
  or `1`). `natResI`: the result in pass B's representation, after the conversion that pass B emits
  behind a direct call (the constructor object of a `Bool`, `Decidable.intro □ b □`).
-/

open Lean Lean.Compiler.LCNF EraseProof LcnfProof.LBEnv LcnfProof.Impure LcnfProof.PassB
open AsmNat

namespace LcnfProof.PassB.N

/-! ## Encodings of numbers in λ□env -/

/-- The number of a `λ`-term that is a limb spine: binder `limbs`, at least one limb. -/
def encLit? : LBTerm → Option Nat
  | .lambda (.named s) b =>
    if s = "limbs" then
      match spine b with
      | some (d :: ds) => some (AsmNat.toNat (d :: ds))
      | _ => none
    else none
  | _ => none

/-- The number that a λ□env value encodes. -/
def decV : EVal → Option Nat
  | .prim ⟨.primInt, b⟩ => some b.toNat
  | .clos _ na b => encLit? (.lambda na b)
  | _ => none

/-- The λ□env value of `enc n`. -/
def encV (n : Nat) : EVal :=
  if n ≤ smallMax then .prim ⟨.primInt, BitVec.ofNat 63 n⟩
  else .clos [] limbBinder (mkApps (.bvar 0) ((limbs n).map primN))

/-- The λ□env value of a result of a `Nat` operation. -/
def resV : NatRes → EVal
  | .nat n => encV n
  | .bool b => .con boolInd (if b then 1 else 0) []
  | .dec b => .con decInd 0 [.box, .con boolInd (if b then 1 else 0) [], .box]

/-- The constructor of a `Bool` or `Decidable` result is declared in `lenv` with the arity of its
value. -/
def ResOK (lenv : GlobalDeclarations) : NatRes → Prop
  | .nat _ => True
  | .bool b => ∃ mib oib cb, lookupCtor lenv boolInd (if b then 1 else 0) = some (mib, oib, cb) ∧
      mib.npars + cb.nargs = 0
  | .dec b => (∃ mib oib cb, lookupCtor lenv decInd 0 = some (mib, oib, cb) ∧
      mib.npars + cb.nargs = 3) ∧
    ∃ mib oib cb, lookupCtor lenv boolInd (if b then 1 else 0) = some (mib, oib, cb) ∧
      mib.npars + cb.nargs = 0

/-- The operation of `natOps` that realises the axiom `c`. -/
def natOpOf (c : Kername) : Option NatOp :=
  natOps.find? fun op => toKername op.name == c

/-! ## λ□env with realised `Nat` axioms -/

mutual
/-- λ□env evaluation with the `Nat` axioms realised (see the module docstring). -/
inductive EvalEnv (lenv : GlobalDeclarations) : List EVal → LBTerm → EVal → Prop
  | bvar {ρ : List EVal} {i : Nat} {v : EVal} : ρ[i]? = some v → EvalEnv lenv ρ (.bvar i) v
  | box {ρ : List EVal} : EvalEnv lenv ρ .box .box
  | prim {ρ : List EVal} {p : PrimVal} : EvalEnv lenv ρ (.prim p) (.prim p)
  | lambda {ρ : List EVal} {na : BinderName} {b : LBTerm} :
      EvalEnv lenv ρ (.lambda na b) (.clos ρ na b)
  | fix {ρ : List EVal} {mfix : List (@FixDef LBTerm)} {idx : Nat} :
      EvalEnv lenv ρ (.fix mfix idx) (.cfix ρ mfix idx)
  | construct {ρ : List EVal} {ind : InductiveId} {c : Nat} :
      (lookupCtor lenv ind c).isSome = true → EvalEnv lenv ρ (.construct ind c []) (.con ind c [])
  | const {ρ : List EVal} {kn : Kername} {decl : ConstantBody} {body : LBTerm} {v : EVal} :
      lookupConst lenv kn = some decl → decl.cst_body = some body → EvalEnv lenv [] body v →
      EvalEnv lenv ρ (.const kn) v
  | letIn {ρ : List EVal} {na : BinderName} {b0 b1 : LBTerm} {v0 v : EVal} :
      EvalEnv lenv ρ b0 v0 → EvalEnv lenv (v0 :: ρ) b1 v → EvalEnv lenv ρ (.letIn na b0 b1) v
  | app {ρ : List EVal} {f a : LBTerm} {vf va v : EVal} :
      EvalEnv lenv ρ f vf → EvalEnv lenv ρ a va → ApplyV lenv vf va v →
      EvalEnv lenv ρ (.app f a) v
  | caseCon {ρ : List EVal} {ind : InductiveId} {pars c : Nat} {discr : LBTerm}
      {brs : List (List BinderName × LBTerm)} {br : List BinderName × LBTerm} {vs : List EVal}
      {cdecl : ConstructorBody} {v : EVal} :
      EvalEnv lenv ρ discr (.con ind c vs) →
      ctorIsPropParsDecl lenv ind c = some (false, pars, cdecl) → brs[c]? = some br →
      vs.length = pars + cdecl.nargs → (vs.drop pars).length = br.1.length →
      EvalEnv lenv ((vs.drop pars).reverse ++ ρ) br.2 v →
      EvalEnv lenv ρ (.case (ind, pars) discr brs) v
  | caseBox {ρ : List EVal} {ind : InductiveId} {pars : Nat} {discr : LBTerm}
      {brs : List (List BinderName × LBTerm)} {n : List BinderName} {f : LBTerm} {v : EVal} :
      EvalEnv lenv ρ discr .box → indIsPropAndPars lenv ind = some (true, pars) →
      brs = [(n, f)] → EvalEnv lenv (List.replicate n.length .box ++ ρ) f v →
      EvalEnv lenv ρ (.case (ind, pars) discr brs) v
  | projCon {ρ : List EVal} {p : ProjectionInfo} {discr : LBTerm} {vs : List EVal}
      {cdecl : ConstructorBody} {v : EVal} :
      EvalEnv lenv ρ discr (.con p.indType 0 vs) →
      ctorIsPropParsDecl lenv p.indType 0 = some (false, p.paramCount, cdecl) →
      vs.length = p.paramCount + cdecl.nargs → vs[p.paramCount + p.fieldIdx]? = some v →
      EvalEnv lenv ρ (.proj p discr) v
  | projBox {ρ : List EVal} {p : ProjectionInfo} {discr : LBTerm} :
      EvalEnv lenv ρ discr .box → indIsPropAndPars lenv p.indType = some (true, p.paramCount) →
      EvalEnv lenv ρ (.proj p discr) .box
  /-- A realised axiom applied to as many encoded numbers as its arity (at least one). -/
  | natOp {ρ : List EVal} {op : NatOp} {f a : LBTerm} {va : EVal} {xs : List Nat} {x : Nat} :
      NatArgs lenv ρ f op xs → EvalEnv lenv ρ a va → decV va = some x →
      op.ar = xs.length + 1 → ResOK lenv (op.f (xs ++ [x])) →
      EvalEnv lenv ρ (.app f a) (resV (op.f (xs ++ [x])))

/-- `NatArgs lenv ρ f op xs`: `f` is `c a₁ … aₖ` for an axiom `c` that the operation `op` realises,
and the arguments evaluate, from left to right, to encodings of the numbers `xs`. -/
inductive NatArgs (lenv : GlobalDeclarations) : List EVal → LBTerm → NatOp → List Nat → Prop
  | head {ρ : List EVal} {c : Kername} {op : NatOp} :
      lookupConst lenv c = some ⟨none⟩ → natOpOf c = some op → NatArgs lenv ρ (.const c) op []
  | arg {ρ : List EVal} {op : NatOp} {f a : LBTerm} {va : EVal} {xs : List Nat} {x : Nat} :
      NatArgs lenv ρ f op xs → EvalEnv lenv ρ a va → decV va = some x →
      NatArgs lenv ρ (.app f a) op (xs ++ [x])

/-- Application of a value to a value; a closure that encodes a number is not applied. -/
inductive ApplyV (lenv : GlobalDeclarations) : EVal → EVal → EVal → Prop
  | box {va : EVal} : ApplyV lenv .box va .box
  | clos {ρ : List EVal} {na : BinderName} {b : LBTerm} {va v : EVal} :
      decV (.clos ρ na b) = none → EvalEnv lenv (va :: ρ) b v → ApplyV lenv (.clos ρ na b) va v
  | cfix {ρ : List EVal} {mfix : List (@FixDef LBTerm)} {idx : Nat} {d : @FixDef LBTerm}
      {vfn va v : EVal} :
      mfix[idx]? = some d → EvalEnv lenv (fixEnv mfix ρ) d.body vfn → ApplyV lenv vfn va v →
      ApplyV lenv (.cfix ρ mfix idx) va v
  | con {ind : InductiveId} {c : Nat} {vs : List EVal} {va : EVal}
      {mdecl : MutualInductiveBody} {idecl : OneInductiveBody} {cdecl : ConstructorBody} :
      lookupCtor lenv ind c = some (mdecl, idecl, cdecl) → vs.length < mdecl.npars + cdecl.nargs →
      ApplyV lenv (.con ind c vs) va (.con ind c (vs ++ [va]))
end

/-! ## The builtins of pass B's λpure programs -/

/-- The value `□` of pass B. -/
def boxI : IVal := .pap boxName []

/-- The λpure value of a result in pass B's representation: a number, or the constructor object
of a `Bool`/`Decidable`. -/
def natResI : NatRes → IVal
  | .nat n => .num n
  | .bool b => .ctor (ctorInfo boolInd (if b then 1 else 0) 0) [] []
  | .dec b => .ctor (ctorInfo decInd 0 3)
      [boxI, .ctor (ctorInfo boolInd (if b then 1 else 0) 0) [] [], boxI] []

/-- The number of a λpure value. -/
def numOf? : IVal → Option Nat
  | .num n => some n
  | _ => none

/-- The value of a result in λpure's builtins: a number, or the scalar `0`/`1` of `Bool` (also for a
`Decidable` result). -/
def builtinRes : NatRes → IVal
  | .nat n => .num n
  | .bool b => .num (if b then 1 else 0)
  | .dec b => .num (if b then 1 else 0)

/-- The builtin function of an operation: the arguments are numbers, the result is `builtinRes` of
the operation's value. -/
def gI (op : NatOp) (ws : List IVal) : Option IVal :=
  if ws.length = op.ar then (ws.mapM numOf?).map fun xs => builtinRes (op.f xs) else none

/-- **The builtins of pass B's λpure programs**: the operations of `natOps`, by their Lean names. -/
def natPrimsB (f : Name) : Option (Nat × (List IVal → Option IVal)) :=
  (natOps.find? fun op => op.name == f).map fun op => (op.ar, gI op)

theorem mapM_numOf (xs : List Nat) : (xs.map IVal.num).mapM numOf? = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mapM_cons, numOf?, ih]
    rfl

theorem gI_num (op : NatOp) (xs : List Nat) (h : xs.length = op.ar) :
    gI op (xs.map .num) = some (builtinRes (op.f xs)) := by
  simp only [gI, List.length_map, h, ↓reduceIte, mapM_numOf, Option.map_some]

end LcnfProof.PassB.N
