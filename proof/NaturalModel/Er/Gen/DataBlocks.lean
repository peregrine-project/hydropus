import EraseProof.Test.NV1Model
import EraseProof.Test.NVQPBlocks

/-!
# The blocks of `Bool`, `List`, `Prod` and `Subtype` at fixed signatures

`dataBlock?`: the environment of a program has these blocks at the signatures of this file. So a comparison of a head with one of them reduces in
Lean's kernel, which does not hold for a signature that is computed from the declaration.
-/

set_option autoImplicit false

open Metalean

namespace KleeneReal

/-- `inductive List (α : Type u) : Type u | nil | cons (a : α) (l : List α)`. -/
abbrev lSig : IndSig where
  nlevels := 1
  nparams := 1
  nsorts := 1
  nindices _ := 0
  nctors _ := 2
  ctors _ c := match c with
    | ⟨0, _⟩ => ⟨0, 0, Fin.elim0, Fin.elim0⟩
    | ⟨_ + 1, _⟩ => ⟨1, 1, fun _ => 0, fun _ => 0⟩

@[reducible] def lBlock {ζ : Sigs} : Inductive ζ lSig where
  params := .snoc .nil (.sort (.succ (.param 0)))
  indices _ := .nil
  level := .succ (.param 0)
  ctors _ c := match c with
    | ⟨0, _⟩ => ⟨fun f => f.elim0, fun f => f.elim0, fun i => i.elim0⟩
    | ⟨_ + 1, _⟩ => ⟨fun _ => ⟨.var 0, .succ (.param 0)⟩, fun _ => ⟨.nil, fun i => i.elim0⟩, fun i => i.elim0⟩

/-- `structure Subtype {α : Sort u} (p : α → Prop) : Sort (max 1 u)`, with the fields `val : α` and `property : p val`. -/
abbrev subSig : IndSig where
  nlevels := 1
  nparams := 2
  nsorts := 1
  nindices _ := 0
  nctors _ := 1
  ctors _ _ := ⟨2, 0, Fin.elim0, Fin.elim0⟩

@[reducible] def subBlock {ζ : Sigs} : Inductive ζ subSig where
  params := .snoc (.snoc .nil (.sort (.param 0))) (.forallE (.var 0) (.sort .zero))
  indices _ := .nil
  level := .max (.succ .zero) (.param 0)
  ctors _ _ := {
    ordinary
      | ⟨0, _⟩ => ⟨.var ⟨0, by simp⟩, .param 0⟩
      | ⟨1, _⟩ => ⟨.app (.var ⟨1, by simp⟩) (.var ⟨2, by simp⟩), .zero⟩
    recursive f := Fin.elim0 f
    targetIndices i := Fin.elim0 i }

/-- The blocks of the types of data. -/
def dataBlock? (n : Lean.Name) : Option (Σ ι : IndSig, ∀ ζ : Sigs, Inductive ζ ι) :=
  if n == ``Bool then some ⟨EraseProof.Test.NV1.bSig, fun _ => EraseProof.Test.NV1.bBlock⟩
  else if n == ``List then some ⟨lSig, fun _ => lBlock⟩
  else if n == ``Prod then some ⟨EraseProof.Test.NVS.ppSig, fun _ => EraseProof.Test.NVQP.prBlock⟩
  else if n == ``Subtype then some ⟨subSig, fun _ => subBlock⟩
  else none

end KleeneReal
