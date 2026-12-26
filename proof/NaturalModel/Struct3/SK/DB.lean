import NaturalModel.Struct3.SK.VBRun

/-!
# An index given by a field

`inductive D : B → Type | base : D B.f | step (b : B) (d : D b) : D b` as a Metalean block over the
head of `B` (`dBlock ηB`): the constructor `step` has an ordinary field `b : B`, and both its
recursive field and its target sit at the index `b`. Its well-formedness.
-/

namespace NaturalModel.Struct3.SK.DB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1

/-! ## The block -/

abbrev dSig : IndSig :=
  { nlevels := 0, nparams := 0, nsorts := 1, nindices _ := 1, nctors _ := 2,
    ctors _ c := if c.val = 0 then
        { nfields := 0, nrecFields := 0, recursiveArity := ![], recursiveTarget := ![] }
      else { nfields := 1, nrecFields := 1, recursiveArity := ![0], recursiveTarget := ![0] } }

/-- `inductive D : B → Type | base : D B.f | step (b : B) (d : D b) : D b` over the head `ηB`. -/
@[reducible] def dBlock {ζ : Sigs} (ηB : Head ζ (.inductive bSig)) : Inductive ζ dSig where
  params := .nil
  indices _ := #t[mB ηB]
  level := .succ .zero
  ctors
    | _, ⟨0, _⟩ => { ordinary := fun f => Fin.elim0 f, recursive := fun f => Fin.elim0 f,
                     targetIndices := fun _ => mF ηB }
    | _, ⟨1, _⟩ => { ordinary := fun _ => ⟨mB ηB, .succ .zero⟩,
                     recursive := fun
                       | ⟨0, _⟩ => ⟨.nil, fun _ => .var ⟨0, Nat.zero_lt_one⟩⟩
                       | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega),
                     targetIndices := fun _ => .var ⟨0, Nat.zero_lt_one⟩ }

@[simp] theorem dBlock_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) (ηB : Head ζ₁ (.inductive bSig)) :
    (dBlock ηB).map pre = dBlock (ηB.map pre) := by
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
        | (funext i; simp [mB, Expr.map, Field.map]; done)
        | (funext f; fin_cases f; rfl)

variable {ζ : Sigs} {E : Env ζ} {ηB : Head ζ (.inductive bSig)} {ηD : Head ζ (.inductive dSig)}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem dBlock_wf (hb : (E.get ηB).block = bBlock) : InductiveWF E (dBlock ηB) := by
  refine ⟨.nil, fun _ => .snoc .nil ⟨_, trivial, indB_typed hb⟩, fun s c => ?_⟩
  have hF : ∀ {k : Nat} {Δ : Ctx ζ 0 0 k}, E[Δ] ⊢ (mF ηB : Expr ζ 0 k) : mB ηB := fun {k Δ} =>
    ctorB_typed (s := 0) (c := 0) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hb
  have hv0 : E[(Ctx.nil : Ctx ζ 0 0 0).snoc (mB ηB)] ⊢ (.var ⟨0, Nat.zero_lt_one⟩ : Expr ζ 0 1) :
      mB ηB := by
    refine var_of_get ((show E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok from .nil).snoc ⟨_, indB_typed hb⟩) _ ?_
    simp [Ctx.get, mB, Expr.wk, Expr.wkFrom]
  fin_cases s; fin_cases c
  · constructor
    · intro f; exact Fin.elim0 f
    · intro f; exact Fin.elim0 f
    · intro i; fin_cases i
      exact typed_of_eq hF (by nvsimp [mB, mF, Ctx.proj, Inductive.indexType])
  · constructor
    · intro f; fin_cases f
      exact ⟨indB_typed hb, (by first | exact fun ν => by simp | exact Or.inr fun ν => by simp | exact Or.inl rfl)⟩
    · intro f; fin_cases f
      refine ⟨.nil, fun i => ?_⟩
      fin_cases i
      exact typed_of_eq hv0 (by nvsimp [mB, Ctx.proj, Inductive.indexType])
    · intro i; fin_cases i
      exact typed_of_eq hv0 (by nvsimp [mB, Ctx.proj, Inductive.indexType])

/-! ## Terms -/

@[simp] theorem addCases_elim0_one {α : Type _} (b : α) :
    Fin.addCases (m := 0) (n := 1) (motive := fun _ => α) Fin.elim0 ![b] 0 = b := rfl

/-- `D b`, `D.base`, `D.step b d`. -/
def mD (ηD : Head ζ (.inductive dSig)) (b : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ind ηD 0 Fin.elim0 Fin.elim0 ![b]
def mBaseD (ηD : Head ζ (.inductive dSig)) : Expr ζ ℓ n :=
  .ctor ηD 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
def mStepD (ηD : Head ζ (.inductive dSig)) (b d : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ctor ηD 0 1 Fin.elim0 Fin.elim0 ![b] ![d]

theorem indD_typed (hd : (E.get ηD).block = dBlock ηB)
    {b : Expr ζ ℓ n} (hbv : E[Γ] ⊢ b : mB ηB) : E[Γ] ⊢ mD ηD b : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := E) (Γ := Γ) (η := ηD) (s := 0) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (is₁ := ![b]) (is₂ := ![b]) (fun p => Fin.elim0 p)
    (fun i => by
      fin_cases i; rw [hd]
      exact typed_of_eq hbv (by nvsimp [mB, Inductive.indexType, Ctx.proj]))
  rw [hd] at h
  simpa [mD] using h

theorem tgt_eqD0 (hd : (E.get ηD).block = dBlock ηB) :
    ((E.get ηD).block.ctors 0 0).targetIndex (ℓ := ℓ) (n := n) Fin.elim0 Fin.elim0 Fin.elim0 =
      ![mF ηB] := by
  rw [hd]
  funext i
  fin_cases i
  simp [Ctor.targetIndex, mF, Expr.subst]

theorem baseD_typed (hd : (E.get ηD).block = dBlock ηB) (hb : (E.get ηB).block = bBlock) :
    E[Γ] ⊢ mBaseD ηD : mD ηD (mF ηB) := by
  have hFt : E[Γ] ⊢ (mF ηB : Expr ζ ℓ n) : mB ηB :=
    ctorB_typed (s := 0) (c := 0) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hb
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := ηD) (s := 0) (c := 0) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0)
    (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
    (fieldLevels := fun f => Fin.elim0 f) (recFieldLevels := fun f => Fin.elim0 f)
    (fun p => Fin.elim0 p) (fun f => Fin.elim0 f) (fun f => Fin.elim0 f) (fun f => Fin.elim0 f)
    (fun f => Fin.elim0 f)
    (by
      rw [tgt_eqD0 hd]
      have := indD_typed (Γ := Γ) (ηD := ηD) hd hFt
      rw [hd]
      simpa [mD] using this)
  rw [tgt_eqD0 hd] at h
  exact h

theorem tgt_eqD1 (hd : (E.get ηD).block = dBlock ηB) (b : Expr ζ ℓ n) :
    ((E.get ηD).block.ctors 0 1).targetIndex (ℓ := ℓ) (n := n) Fin.elim0 Fin.elim0 ![b] = ![b] := by
  rw [hd]
  funext i
  fin_cases i
  simp [Ctor.targetIndex, Expr.subst, Fin.append]

theorem stepD_typed (hd : (E.get ηD).block = dBlock ηB) (hb : (E.get ηB).block = bBlock)
    {b e : Expr ζ ℓ n} (hbv : E[Γ] ⊢ b : mB ηB) (he : E[Γ] ⊢ e : mD ηD b) :
    E[Γ] ⊢ mStepD ηD b e : mD ηD b := by
  have hBt : E[Γ] ⊢ (mB ηB : Expr ζ ℓ n) : .sort (.succ .zero) := indB_typed hb
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := ηD) (s := 0) (c := 1) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := ![b]) (fds₂ := ![b])
    (recFds₁ := ![e]) (recFds₂ := ![e])
    (fieldLevels := ![.succ .zero]) (recFieldLevels := ![.succ .zero])
    (fun p => Fin.elim0 p)
    (fun i => by
      rw [hd]; fin_cases i
      refine typed_of_eq hbv ?_
      nvsimp [mB, Expr.instL, Expr.subst, Ctor.ordinaryFieldExpr, Ctor.fieldType])
    (fun i => by
      rw [hd]; fin_cases i
      refine typed_of_eq he ?_
      rw [Ctor.recursiveFieldExpr_eq]
      nvsimp [mD, Ctx.pi, Tele.foldr, RecField.instantiatedType,
        RecField.instantiatedTelescope, RecField.instantiatedIndices, Ctx.substN, Ctx.instL,
        InstLevel.inst, Expr.instL, Expr.subst, Expr.rename, Expr.wkN, funext_iff, Fin.append, Subst.liftN,
        Ctx.ofEntries])
    (fun i => by
      rw [hd]; fin_cases i
      convert hBt using 2
      all_goals first
        | rfl
        | nvsimp [mB, Ctor.ordinaryFieldExpr, Ctor.fieldType, Expr.instL, Expr.subst, funext_iff])
    (fun i => by
      rw [hd]; fin_cases i
      have := indD_typed (Γ := Γ) (ηD := ηD) hd hbv
      convert this using 2
      all_goals first
        | rfl
        | nvsimp [mD, Ctx.pi, Tele.foldr, Ctor.recursiveFieldExpr, RecField.instantiatedType,
            RecField.instantiatedTelescope, RecField.instantiatedIndices, Ctx.substN, Ctx.instL,
            InstLevel.inst, Expr.instL, Expr.subst, Expr.rename, Expr.wkN, funext_iff, Fin.append, Subst.liftN])
    (by
      rw [tgt_eqD1 hd]
      have := indD_typed (Γ := Γ) (ηD := ηD) hd hbv
      rw [hd]
      simpa [mD] using this)
  rw [tgt_eqD1 hd] at h
  exact h

/-! ## The recursor's types -/

theorem motiveType_D (hd : (E.get ηD).block = dBlock ηB) {n : Nat} (l : Level 0) :
    (E.get ηD).block.motiveType ηD Fin.elim0 (Fin.elim0 : Fin 0 → Expr ζ 0 n) l 0 =
      .forallE (mB ηB) (.forallE (.ind ηD 0 Fin.elim0 Fin.elim0 ![.var (Fin.last n)])
        (.sort l)) := by
  rw [hd]
  nvsimp [Inductive.motiveType, Inductive.motiveTele, Ctx.pi, Inductive.indexTele, mB]
  funext i; fin_cases i; rfl

theorem caseFnType_baseD (hd : (E.get ηD).block = dBlock ηB) {n : Nat} (ms : Fin 1 → Expr ζ 0 n) :
    (E.get ηD).block.caseFnType ηD Fin.elim0 Fin.elim0 ms 0 0 =
      .app (.app (ms 0) (mF ηB)) (mBaseD ηD) := by
  rw [hd]
  nvsimp [Ctx.pi, Tele.foldr, RecField.ihType, RecField.instantiatedType,
    RecField.instantiatedTelescope, CtorSig.fieldRecursive, CtorSig.fieldParams, Expr.boundVars,
    Ctor.ihType, Ctor.ihTypeWith, Expr.applyBound, Expr.wkN, funext_iff, Fin.forall_fin_one,
    Ctor.ordinaryTeleAux, Ctx.substN, CtorSig.caseParams, CtorSig.caseOrdinary,
    CtorSig.caseRecursive, Ctx.instL, CtorSig.fieldOrdinary, Expr.subst, Subst.liftN, Expr.instL,
    mF, mBaseD, Ctor.targetIndex, Inductive.motiveResult]
  rw [Expr.apps_last, Expr.apps_zero]
  congr 2 <;> funext i <;> exact i.elim0

/-- The type of the minor premise of `step`: `(b : B) → (d : D b) → m b d → m b (step b d)`. -/
abbrev stepTyD (ηB : Head ζ (.inductive bSig)) (ηD : Head ζ (.inductive dSig)) {n : Nat}
    (m : Expr ζ 0 n) : Expr ζ 0 n :=
  .forallE (mB ηB) (.forallE (mD ηD (.var (Fin.last n)))
    (.forallE (.app (.app m.wk.wk (.var ⟨n, by omega⟩)) (.var (Fin.last (n + 1))))
      (.app (.app m.wk.wk.wk (.var ⟨n, by omega⟩))
        (mStepD ηD (.var ⟨n, by omega⟩) (.var ⟨n + 1, by omega⟩)))))

theorem caseFnType_stepD (hd : (E.get ηD).block = dBlock ηB) {n : Nat} (ms : Fin 1 → Expr ζ 0 n) :
    (E.get ηD).block.caseFnType ηD Fin.elim0 Fin.elim0 ms 0 1 = stepTyD ηB ηD (ms 0) := by
  rw [hd]
  nvsimp [Ctx.pi, Tele.foldr, RecField.ihType, RecField.instantiatedType,
    RecField.instantiatedTelescope, CtorSig.fieldRecursive, CtorSig.fieldParams, Expr.boundVars,
    Ctor.ihType, Ctor.ihTypeWith, Expr.applyBound, Expr.wkN, funext_iff, Fin.forall_fin_one,
    Ctor.ordinaryTeleAux, Ctx.substN, CtorSig.caseParams, CtorSig.caseOrdinary,
    CtorSig.caseRecursive, Ctx.instL, CtorSig.fieldOrdinary, Expr.subst, Subst.liftN, Expr.instL,
    mF, mB, mD, mStepD, Ctor.targetIndex, Inductive.motiveResult, RecField.instantiatedIndices]
  simp [Expr.apps_last, Expr.apps_zero, RecField.instantiatedIndices, Expr.subst, Fin.ext_iff]
  refine ⟨rfl, ?_, ?_⟩ <;>
    simp [Fin.append, Fin.addCases, CtorSig.caseOrdinary, CtorSig.fieldOrdinary, Subst.liftN,
      Expr.wkN, Expr.wk, Expr.wkFrom, Expr.rename, Fin.ext_iff]

end NaturalModel.Struct3.SK.DB
