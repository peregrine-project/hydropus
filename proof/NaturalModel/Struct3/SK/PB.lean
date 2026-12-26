import NaturalModel.Struct3.SK.DBRun

/-!
# A parameter, an index given by a field, and recursion

`inductive VecB (α : Type) : B → Type | nil : VecB α B.f | cons (b : B) (a : α) (v : VecB α b) :
VecB α b` as a Metalean block over the head of `B` (`pBlock ηB`): the parameter `α`, the ordinary
fields `b : B` and `a : α`, the recursive field and the target at the index `b`. Its
well-formedness, the typing of its terms and the types of its recursor.
-/

namespace NaturalModel.Struct3.SK.PV

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1

/-! ## The block -/

abbrev pSig : IndSig :=
  { nlevels := 0, nparams := 1, nsorts := 1, nindices _ := 1, nctors _ := 2,
    ctors _ c := if c.val = 0 then
        { nfields := 0, nrecFields := 0, recursiveArity := ![], recursiveTarget := ![] }
      else { nfields := 2, nrecFields := 1, recursiveArity := ![0], recursiveTarget := ![0] } }

/-- `VecB (α : Type) : B → Type | nil : VecB α B.f | cons (b : B) (a : α) (v : VecB α b) :
VecB α b` over the head `ηB`. -/
@[reducible] def pBlock {ζ : Sigs} (ηB : Head ζ (.inductive bSig)) : Inductive ζ pSig where
  params := #t[.sort (.succ .zero)]
  indices _ := #t[mB ηB]
  level := .succ .zero
  ctors
    | _, ⟨0, _⟩ => { ordinary := fun f => Fin.elim0 f, recursive := fun f => Fin.elim0 f,
                     targetIndices := fun _ => mF ηB }
    | _, ⟨1, _⟩ => { ordinary := fun
                       | ⟨0, _⟩ => ⟨mB ηB, .succ .zero⟩
                       | ⟨1, _⟩ => ⟨.var ⟨0, by simp⟩, .succ .zero⟩
                       | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega),
                     recursive := fun
                       | ⟨0, _⟩ => ⟨.nil, fun _ => .var ⟨1, by simp⟩⟩
                       | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega),
                     targetIndices := fun _ => .var ⟨1, by simp⟩ }

@[simp] theorem pBlock_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) (ηB : Head ζ₁ (.inductive bSig)) :
    (pBlock ηB).map pre = pBlock (ηB.map pre) := by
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
        | (funext f; fin_cases f <;> simp [mB, Expr.map, Field.map]; done)
        | (funext f; fin_cases f; rfl)

variable {ζ : Sigs} {E : Env ζ} {ηB : Head ζ (.inductive bSig)} {ηP : Head ζ (.inductive pSig)}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem pBlock_wf (hb : (E.get ηB).block = bBlock) : InductiveWF E (pBlock ηB) := by
  have h0 : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok := .nil
  have hA : E[(Ctx.nil : Ctx ζ 0 0 0).snoc (.sort (.succ .zero))] ⊢ ok := h0.snoc ⟨_, .sortDF⟩
  refine ⟨.snoc .nil ⟨_, trivial, .sortDF⟩, fun _ => .snoc .nil ⟨_, trivial, indB_typed hb⟩,
    fun s c => ?_⟩
  have hF : ∀ {k : Nat} {Δ : Ctx ζ 0 0 k}, E[Δ] ⊢ (mF ηB : Expr ζ 0 k) : mB ηB := fun {k Δ} =>
    ctorB_typed (s := 0) (c := 0) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hb
  have hT : ∀ {k : Nat} {Δ : Ctx ζ 0 0 k}, E[Δ] ⊢ (mT ηB : Expr ζ 0 k) : mB ηB := fun {k Δ} =>
    ctorB_typed (s := 0) (c := 1) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hb
  have hAB : E[((Ctx.nil : Ctx ζ 0 0 0).snoc (.sort (.succ .zero))).snoc (mB ηB)] ⊢ ok :=
    hA.snoc ⟨_, indB_typed hb⟩
  have hα : E[((Ctx.nil : Ctx ζ 0 0 0).snoc (.sort (.succ .zero))).snoc (mB ηB)] ⊢
      (.var ⟨0, by omega⟩ : Expr ζ 0 2) : .sort (.succ .zero) := by
    refine var_of_get hAB _ ?_
    simp [Ctx.get, Expr.wk, Expr.wkFrom]
  have hABa : E[(((Ctx.nil : Ctx ζ 0 0 0).snoc (.sort (.succ .zero))).snoc (mB ηB)).snoc
      (.var ⟨0, by omega⟩)] ⊢ ok := hAB.snoc ⟨_, hα⟩
  have hb1 : E[(((Ctx.nil : Ctx ζ 0 0 0).snoc (.sort (.succ .zero))).snoc (mB ηB)).snoc
      (.var ⟨0, by omega⟩)] ⊢ (.var ⟨1, by omega⟩ : Expr ζ 0 3) : mB ηB := by
    refine var_of_get hABa _ ?_
    simp [Ctx.get, mB, Expr.wk, Expr.wkFrom]
  fin_cases s; fin_cases c
  · constructor
    · intro f; exact Fin.elim0 f
    · intro f; exact Fin.elim0 f
    · intro i; fin_cases i
      exact typed_of_eq hF (by nvsimp [mB, mF, Ctx.proj, Inductive.indexType])
  · constructor
    · intro f; fin_cases f
      · exact ⟨indB_typed hb, (by first | exact fun ν => by simp | exact Or.inr fun ν => by simp | exact Or.inl rfl)⟩
      · exact ⟨typed_of_eq hα (by rfl), (by first | exact fun ν => by simp | exact Or.inr fun ν => by simp | exact Or.inl rfl)⟩
    · intro f; fin_cases f
      refine ⟨.nil, fun i => ?_⟩
      fin_cases i
      exact typed_of_eq hb1 (by nvsimp [mB, Ctx.proj, Inductive.indexType])
    · intro i; fin_cases i
      exact typed_of_eq hb1 (by nvsimp [mB, Ctx.proj, Inductive.indexType])

/-! ## Terms -/

/-- `VecB A b`, `nil`, `cons b a v`. -/
def mP (ηP : Head ζ (.inductive pSig)) (A b : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ind ηP 0 Fin.elim0 ![A] ![b]
def mNil (ηP : Head ζ (.inductive pSig)) (A : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ctor ηP 0 0 Fin.elim0 ![A] Fin.elim0 Fin.elim0
def mCons (ηP : Head ζ (.inductive pSig)) (A b a v : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ctor ηP 0 1 Fin.elim0 ![A] ![b, a] ![v]

theorem paramType_P {ℓ n : Nat} (ls : Fin 0 → Level ℓ) (ps : Fin 1 → Expr ζ ℓ n) (p : Fin 1) :
    (pBlock ηB).paramType ls ps p = .sort (.succ .zero) := by
  fin_cases p; rfl

theorem paramP (hp : (E.get ηP).block = pBlock ηB) {A : Expr ζ ℓ n}
    (hA : E[Γ] ⊢ A : .sort (.succ .zero)) :
    ∀ p, E[Γ] ⊢ (![A] : Fin 1 → Expr ζ ℓ n) p : (E.get ηP).block.paramType Fin.elim0 ![A] p := by
  intro p; fin_cases p; rw [hp]
  exact typed_of_eq hA (by nvsimp [Inductive.paramType, Ctx.proj])

theorem indP_typed (hp : (E.get ηP).block = pBlock ηB) {A b : Expr ζ ℓ n}
    (hA : E[Γ] ⊢ A : .sort (.succ .zero)) (hbv : E[Γ] ⊢ b : mB ηB) :
    E[Γ] ⊢ mP ηP A b : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := E) (Γ := Γ) (η := ηP) (s := 0) (ls := Fin.elim0)
    (ps₁ := ![A]) (ps₂ := ![A]) (is₁ := ![b]) (is₂ := ![b]) (paramP hp hA)
    (fun i => by
      fin_cases i; rw [hp]
      exact typed_of_eq hbv (by nvsimp [mB, Inductive.indexType, Ctx.proj]))
  rw [hp] at h
  simpa [mP] using h

theorem tgt_eqP0 (hp : (E.get ηP).block = pBlock ηB) (A : Expr ζ ℓ n) :
    ((E.get ηP).block.ctors 0 0).targetIndex (ℓ := ℓ) (n := n) Fin.elim0 ![A] Fin.elim0 =
      ![mF ηB] := by
  rw [hp]
  funext i
  fin_cases i
  simp [Ctor.targetIndex, mF, Expr.subst]

theorem tgt_eqP1 (hp : (E.get ηP).block = pBlock ηB) (A b a : Expr ζ ℓ n) :
    ((E.get ηP).block.ctors 0 1).targetIndex (ℓ := ℓ) (n := n) Fin.elim0 ![A] ![b, a] =
      ![b] := by
  rw [hp]
  funext i
  fin_cases i
  simp [Ctor.targetIndex, Expr.subst, Fin.append]
  rfl

theorem nil_typed (hp : (E.get ηP).block = pBlock ηB) (hb : (E.get ηB).block = bBlock)
    {A : Expr ζ ℓ n} (hA : E[Γ] ⊢ A : .sort (.succ .zero)) :
    E[Γ] ⊢ mNil ηP A : mP ηP A (mF ηB) := by
  have hFt : E[Γ] ⊢ (mF ηB : Expr ζ ℓ n) : mB ηB :=
    ctorB_typed (s := 0) (c := 0) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hb
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := ηP) (s := 0) (c := 0) (ls := Fin.elim0)
    (ps₁ := ![A]) (ps₂ := ![A]) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0)
    (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
    (fieldLevels := fun f => Fin.elim0 f) (recFieldLevels := fun f => Fin.elim0 f)
    (paramP hp hA) (fun f => Fin.elim0 f) (fun f => Fin.elim0 f) (fun f => Fin.elim0 f)
    (fun f => Fin.elim0 f)
    (by
      rw [tgt_eqP0 hp]
      have := indP_typed (Γ := Γ) (ηP := ηP) hp hA hFt
      rw [hp]
      simpa [mP] using this)
  rw [tgt_eqP0 hp] at h
  exact h

theorem cons_typed (hp : (E.get ηP).block = pBlock ηB) (hb : (E.get ηB).block = bBlock)
    {A b a v : Expr ζ ℓ n} (hA : E[Γ] ⊢ A : .sort (.succ .zero)) (hbv : E[Γ] ⊢ b : mB ηB)
    (ha : E[Γ] ⊢ a : A) (hv : E[Γ] ⊢ v : mP ηP A b) :
    E[Γ] ⊢ mCons ηP A b a v : mP ηP A b := by
  have hTt : E[Γ] ⊢ (mT ηB : Expr ζ ℓ n) : mB ηB :=
    ctorB_typed (s := 0) (c := 1) (ls := Fin.elim0) (ps := Fin.elim0) (fds := Fin.elim0)
      (recFds := Fin.elim0) (is := Fin.elim0) hb
  have hBt : E[Γ] ⊢ (mB ηB : Expr ζ ℓ n) : .sort (.succ .zero) := indB_typed hb
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := ηP) (s := 0) (c := 1) (ls := Fin.elim0)
    (ps₁ := ![A]) (ps₂ := ![A]) (fds₁ := ![b, a]) (fds₂ := ![b, a])
    (recFds₁ := ![v]) (recFds₂ := ![v])
    (fieldLevels := ![.succ .zero, .succ .zero]) (recFieldLevels := ![.succ .zero])
    (paramP hp hA)
    (fun i => by
      rw [hp]; fin_cases i
      · refine typed_of_eq hbv ?_
        nvsimp [mB, Expr.instL, Expr.subst, Ctor.ordinaryFieldExpr, Ctor.fieldType]
      · refine typed_of_eq ha ?_
        nvsimp [Expr.instL, Expr.subst, Fin.append, Ctor.ordinaryFieldExpr, Ctor.fieldType]
        try rfl)
    (fun i => by
      rw [hp]; fin_cases i
      refine typed_of_eq hv ?_
      rw [Ctor.recursiveFieldExpr_eq]
      nvsimp [mP, Ctx.pi, Tele.foldr, RecField.instantiatedType,
        RecField.instantiatedTelescope, RecField.instantiatedIndices, Ctx.substN, Ctx.instL,
        InstLevel.inst, Expr.instL, Expr.subst, Expr.rename, Expr.wkN, funext_iff, Fin.append,
        Ctx.ofEntries]
      try rfl)
    (fun i => by
      rw [hp]; fin_cases i
      · convert hBt using 2
        all_goals first
          | rfl
          | nvsimp [mB, Ctor.ordinaryFieldExpr, Ctor.fieldType, Expr.instL, Expr.subst, funext_iff]
      · convert hA using 2
        all_goals first
          | rfl
          | nvsimp [Ctor.ordinaryFieldExpr, Ctor.fieldType, Expr.instL, Expr.subst, funext_iff])
    (fun i => by
      rw [hp]; fin_cases i
      have := indP_typed (Γ := Γ) (ηP := ηP) hp hA hbv
      convert this using 2
      all_goals first
        | rfl
        | (nvsimp [mP, Ctx.pi, Tele.foldr, Ctor.recursiveFieldExpr, RecField.instantiatedType,
            RecField.instantiatedTelescope, RecField.instantiatedIndices, Ctx.substN, Ctx.instL,
            InstLevel.inst, Expr.instL, Expr.subst, Expr.rename, Expr.wkN, funext_iff,
            Fin.append]; done)
        | (nvsimp [mP, Ctx.pi, Tele.foldr, Ctor.recursiveFieldExpr, RecField.instantiatedType,
            RecField.instantiatedTelescope, RecField.instantiatedIndices, Ctx.substN, Ctx.instL,
            InstLevel.inst, Expr.instL, Expr.subst, Expr.rename, Expr.wkN, funext_iff,
            Fin.append]; rfl))
    (by
      rw [tgt_eqP1 hp]
      have := indP_typed (Γ := Γ) (ηP := ηP) hp hA hbv
      rw [hp]
      simpa [mP] using this)
  rw [tgt_eqP1 hp] at h
  exact h

/-! ## The recursor's types -/

theorem motiveType_P (hp : (E.get ηP).block = pBlock ηB) {n : Nat} (A : Expr ζ 0 n) (l : Level 0) :
    (E.get ηP).block.motiveType ηP Fin.elim0 ![A] l 0 =
      .forallE (mB ηB) (.forallE (.ind ηP 0 Fin.elim0 ![A.wk] ![.var (Fin.last n)])
        (.sort l)) := by
  rw [hp]
  nvsimp [Inductive.motiveType, Inductive.motiveTele, Ctx.pi, Inductive.indexTele, mB]
  constructor <;> funext i <;> fin_cases i <;> rfl

theorem caseFnType_nilP (hp : (E.get ηP).block = pBlock ηB) {n : Nat} (A : Expr ζ 0 n)
    (ms : Fin 1 → Expr ζ 0 n) :
    (E.get ηP).block.caseFnType ηP Fin.elim0 ![A] ms 0 0 =
      .app (.app (ms 0) (mF ηB)) (mNil ηP A) := by
  rw [hp]
  nvsimp [Ctx.pi, Tele.foldr, RecField.ihType, RecField.instantiatedType,
    RecField.instantiatedTelescope, CtorSig.fieldRecursive, CtorSig.fieldParams, Expr.boundVars,
    Ctor.ihType, Ctor.ihTypeWith, Expr.applyBound, Expr.wkN, funext_iff, Fin.forall_fin_one,
    Ctor.ordinaryTeleAux, Ctx.substN, CtorSig.caseParams, CtorSig.caseOrdinary,
    CtorSig.caseRecursive, Ctx.instL, CtorSig.fieldOrdinary, Expr.subst, Subst.liftN, Expr.instL,
    mF, mNil, Ctor.targetIndex, Inductive.motiveResult]
  rw [Expr.apps_last, Expr.apps_zero]
  congr 2 <;> funext i <;> exact i.elim0

/-- The type of the minor premise of `cons`:
`(b : B) → (a : A) → (v : VecB A b) → m b v → m b (cons b a v)`. -/
abbrev consTyP (ηB : Head ζ (.inductive bSig)) (ηP : Head ζ (.inductive pSig)) {n : Nat}
    (A m : Expr ζ 0 n) : Expr ζ 0 n :=
  .forallE (mB ηB) (.forallE A.wk (.forallE (mP ηP A.wk.wk (.var ⟨n, by omega⟩))
    (.forallE (.app (.app m.wk.wk.wk (.var ⟨n, by omega⟩)) (.var ⟨n + 2, by omega⟩))
      (.app (.app m.wk.wk.wk.wk (.var ⟨n, by omega⟩))
        (mCons ηP A.wk.wk.wk.wk (.var ⟨n, by omega⟩) (.var ⟨n + 1, by omega⟩)
          (.var ⟨n + 2, by omega⟩))))))

theorem caseFnType_consP (hp : (E.get ηP).block = pBlock ηB) {n : Nat} (A : Expr ζ 0 n)
    (ms : Fin 1 → Expr ζ 0 n) :
    (E.get ηP).block.caseFnType ηP Fin.elim0 ![A] ms 0 1 = consTyP ηB ηP A (ms 0) := by
  rw [hp]
  nvsimp [Ctx.pi, Tele.foldr, RecField.ihType, RecField.instantiatedType,
    RecField.instantiatedTelescope, CtorSig.fieldRecursive, CtorSig.fieldParams, Expr.boundVars,
    Ctor.ihType, Ctor.ihTypeWith, Expr.applyBound, Expr.wkN, funext_iff, Fin.forall_fin_one,
    Ctor.ordinaryTeleAux, Ctx.substN, CtorSig.caseParams, CtorSig.caseOrdinary,
    CtorSig.caseRecursive, Ctx.instL, CtorSig.fieldOrdinary, Expr.subst, Subst.liftN, Expr.instL,
    mF, mB, mT, mP, mCons, Ctor.targetIndex, Inductive.motiveResult, RecField.instantiatedIndices]
  simp [Expr.apps_last, Expr.apps_zero, RecField.instantiatedIndices, Expr.subst, Fin.ext_iff]
  refine ⟨?_, ?_⟩ <;>
    simp [Fin.append, Fin.addCases, CtorSig.caseOrdinary, CtorSig.fieldOrdinary, Subst.liftN,
      Expr.wkN, Expr.wk, Expr.wkFrom, Expr.rename, Fin.ext_iff, Expr.boundVars]

end NaturalModel.Struct3.SK.PV
