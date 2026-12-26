import NaturalModel.Struct3.SK.IdxBRun

/-!
# A block with two sorts

`mutual inductive MA | ma; inductive MC | mc₀ | mc₁ end` as one Metalean block (`mBlock`: two sorts,
no parameters or indices, constructors without fields), its well-formedness and the typing of its
terms. With one code per type (Metalean's `SmallModel`) the trees of the two sorts could be presented as each other;
with codes per block and arguments (`SK/`) each sort has its own code and relation.
-/

namespace NaturalModel.Struct3.SK.MB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1

/-! ## The block -/

abbrev mCtorSig : CtorSig 2 :=
  { nfields := 0, nrecFields := 0, recursiveArity := ![], recursiveTarget := ![] }

abbrev mSig : IndSig :=
  { nlevels := 0, nparams := 0, nsorts := 2, nindices _ := 0, nctors s := s.val + 1,
    ctors _ _ := mCtorSig }

/-- The two sorts `MA` (one constructor) and `MC` (two constructors). -/
@[reducible] def mBlock {ζ : Sigs} : Inductive ζ mSig where
  params := .nil
  indices _ := .nil
  level := .succ .zero
  ctors _ _ := { ordinary := fun f => Fin.elim0 f, recursive := fun f => Fin.elim0 f,
                 targetIndices := fun i => Fin.elim0 i }

@[simp] theorem mBlock_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) :
    (@mBlock ζ₁).map pre = @mBlock ζ₂ := by
  dsimp [Inductive.map]
  congr
  funext s c
  dsimp [Ctor.map]
  congr <;> funext i <;> exact Fin.elim0 i

theorem mBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (mBlock (ζ := ζ)) :=
  ⟨.nil, fun _ => .nil, fun _ _ =>
    { ordinary := fun f => Fin.elim0 f, recursive := fun f => Fin.elim0 f,
      targetIndices := fun i => Fin.elim0 i }⟩

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive mSig)} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem indM_typed (hb : (E.get η).block = mBlock) {s : Fin 2}
    {ls : Fin mSig.nlevels → Level ℓ} {ps : Fin mSig.nparams → Expr ζ ℓ n}
    {is : Fin (mSig.nindices s) → Expr ζ ℓ n} :
    E[Γ] ⊢ .ind η s ls ps is : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := E) (Γ := Γ) (η := η) (s := s) (ls := ls) (ps₁ := ps) (ps₂ := ps)
    (is₁ := is) (is₂ := is) (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
  rw [hb] at h
  simpa using h

theorem ctorM_typed (_hb : (E.get η).block = mBlock) {s : Fin 2} {c : Fin (mSig.nctors s)}
    {ls : Fin mSig.nlevels → Level ℓ} {ps : Fin mSig.nparams → Expr ζ ℓ n}
    {fds : Fin (mSig.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (mSig.ctors s c).nrecFields → Expr ζ ℓ n}
    {is : Fin (mSig.nindices s) → Expr ζ ℓ n} :
    E[Γ] ⊢ .ctor η s c ls ps fds recFds : .ind η s ls ps is := by
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := η) (s := s) (c := c) (ls := ls)
    (ps₁ := ps) (ps₂ := ps) (fds₁ := fds) (fds₂ := fds) (recFds₁ := recFds) (recFds₂ := recFds)
    (fieldLevels := fun f => Fin.elim0 f) (recFieldLevels := fun f => Fin.elim0 f)
    (fun p => Fin.elim0 p) (fun f => Fin.elim0 f) (fun f => Fin.elim0 f) (fun f => Fin.elim0 f)
    (fun f => Fin.elim0 f) (Defeq.indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i))
  convert h using 2

/-- The mutual block eliminates into every sort: its level is `1`. -/
theorem largeElimM (hb : (E.get η).block = mBlock) : (E.get η).block.LargeElim := by
  rw [hb]
  exact Or.inr fun ν => by
    simp only [Level.one, Level.eval_succ, Level.eval_zero]
    exact Nat.one_le_iff_ne_zero.mpr fun h => by simp at h

theorem recAllowedM (hb : (E.get η).block = mBlock) {l : Level ℓ} :
    (E.get η).block.RecAllowed l :=
  Or.inl (largeElimM hb)

theorem motiveType_M (hb : (E.get η).block = mBlock) {ls : Fin 0 → Level ℓ}
    {ps : Fin 0 → Expr ζ ℓ n} {l : Level ℓ} (s : Fin 2) :
    (E.get η).block.motiveType η ls ps l s = .forallE (.ind η s ls ps Fin.elim0) (.sort l) := by
  rw [hb]
  simp! [Inductive.motiveType, Inductive.motiveTele, Ctx.pi, Inductive.indexTele]

theorem caseFnType_M (hb : (E.get η).block = mBlock) {ls : Fin 0 → Level ℓ}
    {ps : Fin 0 → Expr ζ ℓ n} {ms : Fin 2 → Expr ζ ℓ n} (s : Fin 2) (c : Fin (mSig.nctors s)) :
    (E.get η).block.caseFnType η ls ps ms s c =
      .app (ms s) (.ctor η s c ls ps Fin.elim0 Fin.elim0) := by
  rw [hb]
  nvsimp [Ctx.pi, Tele.foldr, RecField.ihType, RecField.instantiatedType,
    RecField.instantiatedTelescope, CtorSig.fieldRecursive, CtorSig.fieldParams, Expr.boundVars,
    Ctor.ihType, Ctor.ihTypeWith, Expr.applyBound, Expr.wkN, funext_iff, Fin.forall_fin_one,
    Ctor.ordinaryTeleAux, Ctx.substN, CtorSig.caseParams, CtorSig.caseOrdinary,
    CtorSig.caseRecursive, Ctx.instL, CtorSig.fieldOrdinary, Expr.subst, Subst.liftN, Expr.instL,
    Ctor.targetIndex, Inductive.motiveResult]

end NaturalModel.Struct3.SK.MB
