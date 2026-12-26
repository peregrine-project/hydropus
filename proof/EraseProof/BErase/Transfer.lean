import EraseProof.BErase.Defs

/-!
# Environments that differ only in definition bodies

`set_option erase.reduceInstances true` and `erase.ifsAsCases` replace the bodies of some
definitions of the program `P` by new bodies that Lean's kernel checks equal to the old ones, giving
the program `P'`. On the Metalean side `P` is the Lean form of an environment `E` and `P'` of an
environment `E'` over the same signature. `BodiesAgree E E'` is the Metalean form of the kernel's
check: the constants have the same types, the inductive blocks and the quotient entries are the
same, and each definition body of `E'` is definitionally equal in `E` to the corresponding body
of `E`. Then every judgement of `E'` is a judgement of `E` (`BodiesAgree.transfer`): induction
on the derivation, where the δ rule of `E'` is the δ rule of `E` followed by the hypothesis.
-/

open Metalean

namespace EraseProof

variable {ζ : Sigs}

/-- `E'` is `E` with definition bodies replaced by bodies definitionally equal in `E`: the
Metalean form of the kernel's check `∀ fs, v[fs] = v'[fs] := fun fs => rfl` that
`erase.reduceInstances` makes for each rewritten body (`fs` is empty for a definition that is not
recursive; a recursive definition is erased through its compiled pre-definition, which is not an
entry of `E`). -/
structure BodiesAgree (E E' : Env ζ) : Prop where
  constType : ∀ {kind : ConstKind} {nlevels : Nat} (η : Head ζ (.const kind nlevels)),
    (E'.get η).constType = (E.get η).constType
  block : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), (E'.get η).block = (E.get η).block
  eqHead : ∀ η : Head ζ .quot, (E'.get η).eqHead = (E.get η).eqHead
  defValue : ∀ {nlevels : Nat} (η : Head ζ (.const .def nlevels)),
    E[.nil] ⊢ (E.get η).defValue ≡ (E'.get η).defValue : (E.get η).constType

/-- The hypothesis on a body, at levels `ls` and in a context `Γ`. -/
theorem BodiesAgree.body {E E' : Env ζ} (h : BodiesAgree E E') {ℓ n nlevels : Nat}
    {Γ : Ctx ζ ℓ 0 n} (η : Head ζ (.const .def nlevels)) (ls : Fin nlevels → Level ℓ) :
    E[Γ] ⊢ ((E.get η).defValue{ls}).wkClosed ≡ ((E'.get η).defValue{ls}).wkClosed :
      ((E.get η).constType{ls}).wkClosed := by
  have h0 : E[.nil] ⊢ (E.get η).defValue{ls} ≡ (E'.get η).defValue{ls} :
      (E.get η).constType{ls} := (h.defValue η).instLevel ls
  exact Defeq.wkClosed h0

/-- Every judgement of `E'` is a judgement of `E`. -/
theorem BodiesAgree.transfer {E E' : Env ζ} (h : BodiesAgree E E') {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {a b T : Expr ζ ℓ n} (d : E'[Γ] ⊢ a ≡ b : T) : E[Γ] ⊢ a ≡ b : T := by
  induction_cases d with c =>
    simp -failIfUnchanged only [h.block, h.constType, h.eqHead] at *
    first
    | (apply c <;> assumption)
    | (rename_i ih₁ _
       exact .trans (.delta ih₁ ((h.body _ _).trans (h.body _ _).symm)) (h.body _ _))

end EraseProof
