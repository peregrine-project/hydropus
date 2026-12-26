import LcnfProof.Sim.Fragment

/-!
# The kernel term of a first-order value and its erasure

`#erase_lcnf_certify f` (`LcnfProof/Checked.lean`) builds, for the first-order LCNF value `v` of
a parameterless `f`, a kernel term `e` (the Lean value of `f`, checked by `f.kernel_value : f = e`):
a `Nat` is the raw literal `.lit (.natVal n)`, a constructor value `.ctor c args` is the constant
`c` applied to its parameters (read from the type) and to the terms of its fields.

This module relates that term to the readback of `v`. `kernelErase F e acc` is the structural
erasure of a kernel term, in the representation of the translation: a raw `Nat` literal is the
63-bit integer `natTerm n` (as `Erasure.visitLiteral` emits it), a constant spine headed by a
constructor is the λ□ constructor of `ctorTab` applied to the erased arguments (parameters
included), everything else is `□`. It follows `EraseProof.foErase`
(`proof/EraseProof/FirstOrder.lean`), with two differences:

* `foErase` reads the inductive through `IndIdOf` and an `EvalEnv`, which live in
  `EraseProof/Spec.lean` and import Metalean; `kernelErase` reads it through `ctorTab`, the table of
  `readback`, over `find? : Name → Option ConstantInfo`. Both give the block `mutualBlockKername
  iv.all` and the position of the inductive in `iv.all`, and the constructor index `cidx`.
* `foErase` has no case for literals (its first-order values `FirstOrderValue` contain none) and
  returns `□` for a constructor of an inductive declared in `Prop` (`propInd`). `kernelErase` maps a
  raw `Nat` literal to `natTerm n`, and does not test `Prop`: the kernel terms built by the command
  are values of inductives whose LCNF values are first order, so no constructor of a `Prop`
  inductive occurs at a constructor node (its value would be `.erased`, which the command rejects
  as a field).

The correspondence is stated on `LBTerm` directly (`kernelErase_readback`): if `e` is related to
`v` by `KRel` (literal for a number; constructor spine, argument by argument, for a constructor
value; any term whose erasure is `□` for an erased value), then `kernelErase F e [] = readback F v`.
The command proves the instance `f.kernel_erase` by the kernel's evaluation.
-/

open Lean Erasure Erasure.FromLCNF

namespace LcnfProof.Checked

/-- The structural erasure of a kernel term, with the erasures `acc` of the arguments already
peeled off its spine. -/
def kernelErase (F : Name → Option ConstantInfo) : Expr → List LBTerm → LBTerm
  | .app f a, acc => kernelErase F f (kernelErase F a [] :: acc)
  | .const c _, acc =>
    match ctorTab F c with
    | some (ind, cidx, _, _) => EraseProof.mkApps (.construct ind cidx []) acc
    | none => .box
  | .lit (.natVal n), [] => natTerm n
  | _, _ => .box

/-- The erasure of a spine erases its arguments. -/
theorem kernelErase_foldl (F : Name → Option ConstantInfo) :
    ∀ (es : List Expr) (h : Expr) (acc : List LBTerm),
      kernelErase F (es.foldl .app h) acc = kernelErase F h (es.map (kernelErase F · []) ++ acc)
  | [], _, _ => rfl
  | e :: es, h, acc => by
    rw [List.foldl_cons, kernelErase_foldl F es (.app h e) acc, List.map_cons, kernelErase]
    rfl

mutual
/-- `e` is a kernel term of the LCNF value `v`. -/
inductive KRel (F : Name → Option ConstantInfo) : Val → Expr → Prop
  | nat (n : Nat) : KRel F (.nat n) (.lit (.natVal n))
  | erased {e : Expr} : kernelErase F e [] = .box → KRel F .erased e
  | ctor {c : Name} {us : List Level} {args : List Val} {es : List Expr} :
      KRelL F args es → KRel F (.ctor c args) (es.foldl .app (.const c us))
/-- Argument by argument. -/
inductive KRelL (F : Name → Option ConstantInfo) : List Val → List Expr → Prop
  | nil : KRelL F [] []
  | cons {v : Val} {e : Expr} {vs : List Val} {es : List Expr} :
      KRel F v e → KRelL F vs es → KRelL F (v :: vs) (e :: es)
end

mutual
/-- The erasure of a kernel term of `v` is the readback of `v`. -/
theorem kernelErase_readback {F : Name → Option ConstantInfo} :
    ∀ {v : Val} {e : Expr}, KRel F v e → kernelErase F e [] = readback F v
  | _, _, .nat n => by rw [kernelErase, readback]
  | _, _, .erased h => by rw [h, readback]
  | _, _, @KRel.ctor _ c us args es h => by
    rw [kernelErase_foldl, List.append_nil, kernelErase, readback, kernelEraseL_readbackL h]
    cases ctorTab F c with
    | none => rfl
    | some t => rfl
theorem kernelEraseL_readbackL {F : Name → Option ConstantInfo} :
    ∀ {vs : List Val} {es : List Expr}, KRelL F vs es →
      es.map (kernelErase F · []) = readbackL F vs
  | _, _, .nil => by rw [List.map_nil, readbackL]
  | _, _, .cons h hs => by
    rw [List.map_cons, kernelErase_readback h, kernelEraseL_readbackL hs, readbackL]
end

end LcnfProof.Checked
