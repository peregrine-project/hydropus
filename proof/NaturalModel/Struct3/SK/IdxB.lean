import NaturalModel.Struct3.SK.ProdBRun

/-!
# An indexed family over `B`

`inductive IB : B → Type | mk : IB B.t` as a Metalean block over the head of `B` (`ibBlock ηB`: no
parameters, one index of type `B`, one constructor without fields whose target index is `B.t`),
its well-formedness and the typing of its terms in any environment whose heads hold `B` and it.
-/

namespace NaturalModel.Struct3.SK.IB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1

/-! ## The block -/

abbrev ibSig : IndSig :=
  { nlevels := 0, nparams := 0, nsorts := 1, nindices _ := 1, nctors _ := 1,
    ctors _ _ := bCtorSig }

/-- `inductive IB : B → Type | mk : IB B.t` over the head `ηB` of `B`. -/
@[reducible] def ibBlock {ζ : Sigs} (ηB : Head ζ (.inductive bSig)) : Inductive ζ ibSig where
  params := .nil
  indices _ := #t[mB ηB]
  level := .succ .zero
  ctors _ _ := { ordinary := fun f => Fin.elim0 f, recursive := fun f => Fin.elim0 f,
                 targetIndices := fun _ => mT ηB }

@[simp] theorem ibBlock_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) (ηB : Head ζ₁ (.inductive bSig)) :
    (ibBlock ηB).map pre = ibBlock (ηB.map pre) := by
  dsimp [Inductive.map]
  congr
  · funext s
    simp [mB, Expr.map]
  · funext s c
    dsimp [Ctor.map]
    congr
    · funext i; exact Fin.elim0 i
    · funext i; exact Fin.elim0 i
    · funext i
      simp [mT, Expr.map]

variable {ζ : Sigs} {E : Env ζ} {ηB : Head ζ (.inductive bSig)} {ηI : Head ζ (.inductive ibSig)}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem ibBlock_wf (hb : (E.get ηB).block = bBlock) : InductiveWF E (ibBlock ηB) :=
  ⟨.nil, fun _ => .snoc .nil ⟨_, trivial, indB_typed hb⟩, fun _ _ =>
    { ordinary := fun f => Fin.elim0 f, recursive := fun f => Fin.elim0 f,
      targetIndices := fun i => by
        fin_cases i
        exact typed_of_eq (ctorB_typed (s := 0) (c := 1) (ls := Fin.elim0) (ps := Fin.elim0)
          (fds := Fin.elim0) (recFds := Fin.elim0) (is := Fin.elim0) hb)
          (by nvsimp [mB, mT, Ctx.proj, Inductive.indexType]) }⟩

/-! ## Terms -/

/-- `IB b`, `IB.mk`. -/
def mI (ηI : Head ζ (.inductive ibSig)) (b : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ind ηI 0 Fin.elim0 Fin.elim0 ![b]
def mK (ηI : Head ζ (.inductive ibSig)) : Expr ζ ℓ n :=
  .ctor ηI 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0

theorem indI_typed (hi : (E.get ηI).block = ibBlock ηB)
    {b : Expr ζ ℓ n} (hbv : E[Γ] ⊢ b : mB ηB) : E[Γ] ⊢ mI ηI b : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := E) (Γ := Γ) (η := ηI) (s := 0) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (is₁ := ![b]) (is₂ := ![b]) (fun p => Fin.elim0 p)
    (fun i => by
      fin_cases i; rw [hi]
      exact typed_of_eq hbv (by nvsimp [mB, Inductive.indexType, Ctx.proj]))
  rw [hi] at h
  simpa [mI] using h

theorem tgt_eqI (hi : (E.get ηI).block = ibBlock ηB) :
    ((E.get ηI).block.ctors 0 0).targetIndex (ℓ := ℓ) (n := n) Fin.elim0 Fin.elim0 Fin.elim0 =
      ![mT ηB] := by
  rw [hi]
  funext i
  fin_cases i
  simp [Ctor.targetIndex, mT, Expr.subst]

theorem ctorI_typed (hi : (E.get ηI).block = ibBlock ηB) (hb : (E.get ηB).block = bBlock) :
    E[Γ] ⊢ mK ηI : mI ηI (mT ηB) := by
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := ηI) (s := 0) (c := 0) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0)
    (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
    (fieldLevels := fun f => Fin.elim0 f) (recFieldLevels := fun f => Fin.elim0 f)
    (fun p => Fin.elim0 p) (fun f => Fin.elim0 f) (fun f => Fin.elim0 f) (fun f => Fin.elim0 f)
    (fun f => Fin.elim0 f)
    (by
      rw [tgt_eqI hi]
      have := indI_typed (Γ := Γ) (ηI := ηI) hi (b := mT ηB) (ctorB_typed hb)
      rw [hi]
      simpa [mI] using this)
  rw [tgt_eqI hi] at h
  exact h

end NaturalModel.Struct3.SK.IB
