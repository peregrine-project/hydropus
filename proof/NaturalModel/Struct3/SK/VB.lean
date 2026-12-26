import NaturalModel.Struct3.SK.ListBRun

/-!
# A recursive field with an index

`inductive V : B → Type | base : V B.f | step (e : V B.f) : V B.t` as a Metalean block over the head
of `B` (`vBlock ηB`: one index of type `B`, the constructor `step` with one recursive field at the
index `B.f`), its well-formedness and the typing of its terms.
-/

namespace NaturalModel.Struct3.SK.VB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1

/-! ## The block -/

abbrev vSig : IndSig :=
  { nlevels := 0, nparams := 0, nsorts := 1, nindices _ := 1, nctors _ := 2,
    ctors _ c := if c.val = 0 then
        { nfields := 0, nrecFields := 0, recursiveArity := ![], recursiveTarget := ![] }
      else { nfields := 0, nrecFields := 1, recursiveArity := ![0], recursiveTarget := ![0] } }

/-- `inductive V : B → Type | base : V B.f | step (e : V B.f) : V B.t` over the head `ηB`. -/
@[reducible] def vBlock {ζ : Sigs} (ηB : Head ζ (.inductive bSig)) : Inductive ζ vSig where
  params := .nil
  indices _ := #t[mB ηB]
  level := .succ .zero
  ctors
    | _, ⟨0, _⟩ => { ordinary := fun f => Fin.elim0 f, recursive := fun f => Fin.elim0 f,
                     targetIndices := fun _ => mF ηB }
    | _, ⟨1, _⟩ => { ordinary := fun f => Fin.elim0 f,
                     recursive := fun
                       | ⟨0, _⟩ => ⟨.nil, fun _ => mF ηB⟩
                       | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega),
                     targetIndices := fun _ => mT ηB }

@[simp] theorem vBlock_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) (ηB : Head ζ₁ (.inductive bSig)) :
    (vBlock ηB).map pre = vBlock (ηB.map pre) := by
  dsimp [Inductive.map]
  congr
  · funext s
    simp [mB, Expr.map]
  · funext s c
    fin_cases s; fin_cases c
    · dsimp [Ctor.map]
      congr
      · funext i; exact Fin.elim0 i
      · funext i; exact Fin.elim0 i
      · funext i; simp [mF, Expr.map]
    · dsimp [Ctor.map]
      congr
      all_goals first
        | (funext i; exact Fin.elim0 i)
        | (funext f; fin_cases f; dsimp [RecField.map]; congr; funext i; simp [mF, Expr.map])
        | (funext i; simp [mT, Expr.map]; done)

variable {ζ : Sigs} {E : Env ζ} {ηB : Head ζ (.inductive bSig)} {ηV : Head ζ (.inductive vSig)}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem vBlock_wf (hb : (E.get ηB).block = bBlock) : InductiveWF E (vBlock ηB) := by
  refine ⟨.nil, fun _ => .snoc .nil ⟨_, trivial, indB_typed hb⟩, fun s c => ?_⟩
  have hF : ∀ {k : Nat} {Δ : Ctx ζ 0 0 k}, E[Δ] ⊢ (mF ηB : Expr ζ 0 k) : mB ηB := fun {k Δ} =>
    ctorB_typed (s := 0) (c := 0) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hb
  have hT : ∀ {k : Nat} {Δ : Ctx ζ 0 0 k}, E[Δ] ⊢ (mT ηB : Expr ζ 0 k) : mB ηB := fun {k Δ} =>
    ctorB_typed (s := 0) (c := 1) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hb
  fin_cases s; fin_cases c
  · constructor
    · intro f; exact Fin.elim0 f
    · intro f; exact Fin.elim0 f
    · intro i; fin_cases i
      exact typed_of_eq hF (by nvsimp [mB, mF, Ctx.proj, Inductive.indexType])
  · constructor
    · intro f; exact Fin.elim0 f
    · intro f; fin_cases f
      refine ⟨.nil, fun i => ?_⟩
      fin_cases i
      exact typed_of_eq hF (by nvsimp [mB, mF, Ctx.proj, Inductive.indexType])
    · intro i; fin_cases i
      exact typed_of_eq hT (by nvsimp [mB, mT, Ctx.proj, Inductive.indexType])

/-! ## Terms -/

/-- `V b`, `V.base`, `V.step e`. -/
def mV (ηV : Head ζ (.inductive vSig)) (b : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ind ηV 0 Fin.elim0 Fin.elim0 ![b]
def mBase (ηV : Head ζ (.inductive vSig)) : Expr ζ ℓ n :=
  .ctor ηV 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
def mStep (ηV : Head ζ (.inductive vSig)) (e : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ctor ηV 0 1 Fin.elim0 Fin.elim0 Fin.elim0 ![e]

theorem indV_typed (hv : (E.get ηV).block = vBlock ηB)
    {b : Expr ζ ℓ n} (hbv : E[Γ] ⊢ b : mB ηB) : E[Γ] ⊢ mV ηV b : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := E) (Γ := Γ) (η := ηV) (s := 0) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (is₁ := ![b]) (is₂ := ![b]) (fun p => Fin.elim0 p)
    (fun i => by
      fin_cases i; rw [hv]
      exact typed_of_eq hbv (by nvsimp [mB, Inductive.indexType, Ctx.proj]))
  rw [hv] at h
  simpa [mV] using h

theorem tgt_eqV0 (hv : (E.get ηV).block = vBlock ηB) :
    ((E.get ηV).block.ctors 0 0).targetIndex (ℓ := ℓ) (n := n) Fin.elim0 Fin.elim0 Fin.elim0 =
      ![mF ηB] := by
  rw [hv]
  funext i
  fin_cases i
  simp [Ctor.targetIndex, mF, Expr.subst]

theorem base_typed (hv : (E.get ηV).block = vBlock ηB) (hb : (E.get ηB).block = bBlock) :
    E[Γ] ⊢ mBase ηV : mV ηV (mF ηB) := by
  have hFt : E[Γ] ⊢ (mF ηB : Expr ζ ℓ n) : mB ηB :=
    ctorB_typed (s := 0) (c := 0) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hb
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := ηV) (s := 0) (c := 0) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0)
    (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
    (fieldLevels := fun f => Fin.elim0 f) (recFieldLevels := fun f => Fin.elim0 f)
    (fun p => Fin.elim0 p) (fun f => Fin.elim0 f) (fun f => Fin.elim0 f) (fun f => Fin.elim0 f)
    (fun f => Fin.elim0 f)
    (by
      rw [tgt_eqV0 hv]
      have := indV_typed (Γ := Γ) (ηV := ηV) hv hFt
      rw [hv]
      simpa [mV] using this)
  rw [tgt_eqV0 hv] at h
  exact h

theorem tgt_eqV1 (hv : (E.get ηV).block = vBlock ηB) :
    ((E.get ηV).block.ctors 0 1).targetIndex (ℓ := ℓ) (n := n) Fin.elim0 Fin.elim0 Fin.elim0 =
      ![mT ηB] := by
  rw [hv]
  funext i
  fin_cases i
  simp [Ctor.targetIndex, mT, Expr.subst]

theorem step_typed (hv : (E.get ηV).block = vBlock ηB) (hb : (E.get ηB).block = bBlock)
    {e : Expr ζ ℓ n} (he : E[Γ] ⊢ e : mV ηV (mF ηB)) : E[Γ] ⊢ mStep ηV e : mV ηV (mT ηB) := by
  have hFt : E[Γ] ⊢ (mF ηB : Expr ζ ℓ n) : mB ηB :=
    ctorB_typed (s := 0) (c := 0) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hb
  have hTt : E[Γ] ⊢ (mT ηB : Expr ζ ℓ n) : mB ηB :=
    ctorB_typed (s := 0) (c := 1) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hb
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := ηV) (s := 0) (c := 1) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0)
    (recFds₁ := ![e]) (recFds₂ := ![e])
    (fieldLevels := fun f => Fin.elim0 f) (recFieldLevels := ![.succ .zero])
    (fun p => Fin.elim0 p) (fun f => Fin.elim0 f)
    (fun i => by
      rw [hv]; fin_cases i
      refine typed_of_eq he ?_
      rw [Ctor.recursiveFieldExpr_eq]
      nvsimp [mV, mF, Ctx.pi, Tele.foldr, RecField.instantiatedType,
        RecField.instantiatedTelescope, RecField.instantiatedIndices, Ctx.substN, Ctx.instL,
        InstLevel.inst, Expr.instL, Expr.subst, Expr.rename, Expr.wkN, funext_iff, Ctx.ofEntries])
    (fun f => Fin.elim0 f)
    (fun i => by
      rw [hv]; fin_cases i
      have := indV_typed (Γ := Γ) (ηV := ηV) hv hFt
      convert this using 2
      all_goals first
        | rfl
        | nvsimp [mV, mF, Ctx.pi, Tele.foldr, Ctor.recursiveFieldExpr, RecField.instantiatedType,
            RecField.instantiatedTelescope, RecField.instantiatedIndices, Ctx.substN, Ctx.instL,
            InstLevel.inst, Expr.instL, Expr.subst, Expr.rename, Expr.wkN, funext_iff])
    (by
      rw [tgt_eqV1 hv]
      have := indV_typed (Γ := Γ) (ηV := ηV) hv hTt
      rw [hv]
      simpa [mV] using this)
  rw [tgt_eqV1 hv] at h
  exact h

/-! ## The recursor's types -/

theorem motiveType_V (hv : (E.get ηV).block = vBlock ηB) {n : Nat} (l : Level 0) :
    (E.get ηV).block.motiveType ηV Fin.elim0 (Fin.elim0 : Fin 0 → Expr ζ 0 n) l 0 =
      .forallE (mB ηB) (.forallE (.ind ηV 0 Fin.elim0 Fin.elim0 ![.var (Fin.last n)])
        (.sort l)) := by
  rw [hv]
  nvsimp [Inductive.motiveType, Inductive.motiveTele, Ctx.pi, Inductive.indexTele, mB]
  funext i; fin_cases i; rfl

theorem caseFnType_baseV (hv : (E.get ηV).block = vBlock ηB) {n : Nat} (ms : Fin 1 → Expr ζ 0 n) :
    (E.get ηV).block.caseFnType ηV Fin.elim0 Fin.elim0 ms 0 0 =
      .app (.app (ms 0) (mF ηB)) (mBase ηV) := by
  rw [hv]
  nvsimp [Ctx.pi, Tele.foldr, RecField.ihType, RecField.instantiatedType,
    RecField.instantiatedTelescope, CtorSig.fieldRecursive, CtorSig.fieldParams, Expr.boundVars,
    Ctor.ihType, Ctor.ihTypeWith, Expr.applyBound, Expr.wkN, funext_iff, Fin.forall_fin_one,
    Ctor.ordinaryTeleAux, Ctx.substN, CtorSig.caseParams, CtorSig.caseOrdinary,
    CtorSig.caseRecursive, Ctx.instL, CtorSig.fieldOrdinary, Expr.subst, Subst.liftN, Expr.instL,
    mF, mBase, Ctor.targetIndex, Inductive.motiveResult]
  rw [Expr.apps_last, Expr.apps_zero]
  congr 2 <;> funext i <;> exact i.elim0

theorem caseFnType_stepV (hv : (E.get ηV).block = vBlock ηB) {n : Nat} (ms : Fin 1 → Expr ζ 0 n) :
    (E.get ηV).block.caseFnType ηV Fin.elim0 Fin.elim0 ms 0 1 =
      .forallE (mV ηV (mF ηB))
        (.forallE (.app (.app (ms 0).wk (mF ηB)) (.var (Fin.last n)))
          (.app (.app (ms 0).wk.wk (mT ηB)) (mStep ηV (.var (Fin.castSucc (Fin.last n)))))) := by
  rw [hv]
  nvsimp [Ctx.pi, Tele.foldr, RecField.ihType, RecField.instantiatedType,
    RecField.instantiatedTelescope, CtorSig.fieldRecursive, CtorSig.fieldParams, Expr.boundVars,
    Ctor.ihType, Ctor.ihTypeWith, Expr.applyBound, Expr.wkN, funext_iff, Fin.forall_fin_one,
    Ctor.ordinaryTeleAux, Ctx.substN, CtorSig.caseParams, CtorSig.caseOrdinary,
    CtorSig.caseRecursive, Ctx.instL, CtorSig.fieldOrdinary, Expr.subst, Subst.liftN, Expr.instL,
    mF, mT, mV, mStep, Ctor.targetIndex, Inductive.motiveResult, RecField.instantiatedIndices]
  simp [Expr.apps_last, Expr.apps_zero, RecField.instantiatedIndices, Expr.subst, Expr.instL,
    funext_iff, Fin.forall_fin_one, CtorSig.caseParams, CtorSig.fieldParams, Fin.ext_iff]

end NaturalModel.Struct3.SK.VB
