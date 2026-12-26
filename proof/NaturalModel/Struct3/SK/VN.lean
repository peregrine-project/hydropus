import NaturalModel.Struct3.SK.PBRun
import NaturalModel.Struct3.SK.NatSKProg

/-!
# `Vector (α : Type) : Nat → Type`

`inductive Vec (α : Type) : Nat → Type | nil : Vec α 0 | cons (n : Nat) (a : α) (v : Vec α n) :
Vec α (n + 1)` as a Metalean block over the head of `Nat` (`vnBlock ηN`): the parameter `α`, the
ordinary fields `n : Nat` and `a : α`, the recursive field at the index `n` and the target at the
index `succ n`. Its well-formedness, the typing of its terms and the types of its recursor (as
`PB.lean` for `VecB`, with the index in `Nat`).
-/

namespace NaturalModel.Struct3.SK.VN

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS indN_typed mN_typed mZ_typed mS_typed)

/-! ## The block -/

abbrev vnSig : IndSig :=
  { nlevels := 0, nparams := 1, nsorts := 1, nindices _ := 1, nctors _ := 2,
    ctors _ c := if c.val = 0 then
        { nfields := 0, nrecFields := 0, recursiveArity := ![], recursiveTarget := ![] }
      else { nfields := 2, nrecFields := 1, recursiveArity := ![0], recursiveTarget := ![0] } }

/-- `Vec (α : Type) : Nat → Type | nil : Vec α 0 | cons (n : Nat) (a : α) (v : Vec α n) :
Vec α (n + 1)` over the head `ηN` of `Nat`. -/
@[reducible] def vnBlock {ζ : Sigs} (ηN : Head ζ (.inductive nSig)) : Inductive ζ vnSig where
  params := #t[.sort (.succ .zero)]
  indices _ := #t[mN ηN]
  level := .succ .zero
  ctors
    | _, ⟨0, _⟩ => { ordinary := fun f => Fin.elim0 f, recursive := fun f => Fin.elim0 f,
                     targetIndices := fun _ => mZ ηN }
    | _, ⟨1, _⟩ => { ordinary := fun
                       | ⟨0, _⟩ => ⟨mN ηN, .succ .zero⟩
                       | ⟨1, _⟩ => ⟨.var ⟨0, by simp⟩, .succ .zero⟩
                       | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega),
                     recursive := fun
                       | ⟨0, _⟩ => ⟨.nil, fun _ => .var ⟨1, by simp⟩⟩
                       | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega),
                     targetIndices := fun _ => mS ηN (.var ⟨1, by simp⟩) }

theorem mN_map {ζ₁ ζ₂ : Sigs} {ℓ n : Nat} (pre : ζ₁ ⟶ ζ₂) (ηN : Head ζ₁ (.inductive nSig)) :
    (mN ηN : Expr ζ₁ ℓ n).map pre = mN (ηN.map pre) := by
  simp [mN, Expr.map]

theorem mZ_map {ζ₁ ζ₂ : Sigs} {ℓ n : Nat} (pre : ζ₁ ⟶ ζ₂) (ηN : Head ζ₁ (.inductive nSig)) :
    (mZ ηN : Expr ζ₁ ℓ n).map pre = mZ (ηN.map pre) := by
  simp [mZ, Expr.map]

theorem mS_map {ζ₁ ζ₂ : Sigs} {ℓ n : Nat} (pre : ζ₁ ⟶ ζ₂) (ηN : Head ζ₁ (.inductive nSig))
    (a : Expr ζ₁ ℓ n) : (mS ηN a).map pre = mS (ηN.map pre) (a.map pre) := by
  simp only [mS, Expr.map]; congr 1 <;>
    first | rfl | (funext i; exact i.elim0) | (funext i; fin_cases i; rfl)

@[simp] theorem vnBlock_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) (ηN : Head ζ₁ (.inductive nSig)) :
    (vnBlock ηN).map pre = vnBlock (ηN.map pre) := by
  dsimp [Inductive.map]
  congr
  · funext s
    simp [mN_map]
  · funext s c
    fin_cases s; fin_cases c
    · dsimp [Ctor.map]
      congr
      · funext i; exact Fin.elim0 i
      · funext i; exact Fin.elim0 i
      · funext i; exact mZ_map pre ηN
    · dsimp [Ctor.map]
      congr
      all_goals first
        | (funext f; fin_cases f <;> simp [mN_map, Field.map]; done)
        | (funext f; fin_cases f; rfl)
        | (funext f; exact mS_map pre ηN _)

variable {ζ : Sigs} {E : Env ζ} {ηN : Head ζ (.inductive nSig)} {ηV : Head ζ (.inductive vnSig)}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem vnBlock_wf (hn : (E.get ηN).block = nBlock) : InductiveWF E (vnBlock ηN) := by
  have h0 : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok := .nil
  have hA : E[(Ctx.nil : Ctx ζ 0 0 0).snoc (.sort (.succ .zero))] ⊢ ok := h0.snoc ⟨_, .sortDF⟩
  refine ⟨.snoc .nil ⟨_, trivial, .sortDF⟩, fun _ => .snoc .nil ⟨_, trivial, indN_typed hn⟩,
    fun s c => ?_⟩
  have hF : ∀ {k : Nat} {Δ : Ctx ζ 0 0 k}, E[Δ] ⊢ (mZ ηN : Expr ζ 0 k) : mN ηN := fun {k Δ} =>
    mZ_typed hn
  have hAB : E[((Ctx.nil : Ctx ζ 0 0 0).snoc (.sort (.succ .zero))).snoc (mN ηN)] ⊢ ok :=
    hA.snoc ⟨_, indN_typed hn⟩
  have hα : E[((Ctx.nil : Ctx ζ 0 0 0).snoc (.sort (.succ .zero))).snoc (mN ηN)] ⊢
      (.var ⟨0, by omega⟩ : Expr ζ 0 2) : .sort (.succ .zero) := by
    refine var_of_get hAB _ ?_
    simp [Ctx.get, Expr.wk, Expr.wkFrom]
  have hABa : E[(((Ctx.nil : Ctx ζ 0 0 0).snoc (.sort (.succ .zero))).snoc (mN ηN)).snoc
      (.var ⟨0, by omega⟩)] ⊢ ok := hAB.snoc ⟨_, hα⟩
  have hb1 : E[(((Ctx.nil : Ctx ζ 0 0 0).snoc (.sort (.succ .zero))).snoc (mN ηN)).snoc
      (.var ⟨0, by omega⟩)] ⊢ (.var ⟨1, by omega⟩ : Expr ζ 0 3) : mN ηN := by
    refine var_of_get hABa _ ?_
    simp [Ctx.get, mN, Expr.wk, Expr.wkFrom]
  fin_cases s; fin_cases c
  · constructor
    · intro f; exact Fin.elim0 f
    · intro f; exact Fin.elim0 f
    · intro i; fin_cases i
      exact typed_of_eq hF (by nvsimp [mN, mZ, Ctx.proj, Inductive.indexType])
  · constructor
    · intro f; fin_cases f
      · exact ⟨indN_typed hn, (by first | exact fun ν => by simp | exact Or.inr fun ν => by simp | exact Or.inl rfl)⟩
      · exact ⟨typed_of_eq hα (by rfl), (by first | exact fun ν => by simp | exact Or.inr fun ν => by simp | exact Or.inl rfl)⟩
    · intro f; fin_cases f
      refine ⟨.nil, fun i => ?_⟩
      fin_cases i
      exact typed_of_eq hb1 (by nvsimp [mN, Ctx.proj, Inductive.indexType])
    · intro i; fin_cases i
      exact typed_of_eq (mS_typed hn hb1) (by nvsimp [mN, Ctx.proj, Inductive.indexType])

/-! ## Terms -/

/-- `Vec A k`, `nil`, `cons k a v`. -/
def mV (ηV : Head ζ (.inductive vnSig)) (A b : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ind ηV 0 Fin.elim0 ![A] ![b]
def mVNil (ηV : Head ζ (.inductive vnSig)) (A : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ctor ηV 0 0 Fin.elim0 ![A] Fin.elim0 Fin.elim0
def mVCons (ηV : Head ζ (.inductive vnSig)) (A b a v : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ctor ηV 0 1 Fin.elim0 ![A] ![b, a] ![v]

theorem paramType_V {ℓ n : Nat} (ls : Fin 0 → Level ℓ) (ps : Fin 1 → Expr ζ ℓ n) (p : Fin 1) :
    (vnBlock ηN).paramType ls ps p = .sort (.succ .zero) := by
  fin_cases p; rfl

theorem paramV (hp : (E.get ηV).block = vnBlock ηN) {A : Expr ζ ℓ n}
    (hA : E[Γ] ⊢ A : .sort (.succ .zero)) :
    ∀ p, E[Γ] ⊢ (![A] : Fin 1 → Expr ζ ℓ n) p : (E.get ηV).block.paramType Fin.elim0 ![A] p := by
  intro p; fin_cases p; rw [hp]
  exact typed_of_eq hA (by nvsimp [Inductive.paramType, Ctx.proj])

theorem indV_typed (hp : (E.get ηV).block = vnBlock ηN) {A b : Expr ζ ℓ n}
    (hA : E[Γ] ⊢ A : .sort (.succ .zero)) (hbv : E[Γ] ⊢ b : mN ηN) :
    E[Γ] ⊢ mV ηV A b : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := E) (Γ := Γ) (η := ηV) (s := 0) (ls := Fin.elim0)
    (ps₁ := ![A]) (ps₂ := ![A]) (is₁ := ![b]) (is₂ := ![b]) (paramV hp hA)
    (fun i => by
      fin_cases i; rw [hp]
      exact typed_of_eq hbv (by nvsimp [mN, Inductive.indexType, Ctx.proj]))
  rw [hp] at h
  simpa [mV] using h

theorem tgt_eqV0 (hp : (E.get ηV).block = vnBlock ηN) (A : Expr ζ ℓ n) :
    ((E.get ηV).block.ctors 0 0).targetIndex (ℓ := ℓ) (n := n) Fin.elim0 ![A] Fin.elim0 =
      ![mZ ηN] := by
  rw [hp]
  funext i
  fin_cases i
  simp [Ctor.targetIndex, mZ, Expr.subst]

theorem tgt_eqV1 (hp : (E.get ηV).block = vnBlock ηN) (A b a : Expr ζ ℓ n) :
    ((E.get ηV).block.ctors 0 1).targetIndex (ℓ := ℓ) (n := n) Fin.elim0 ![A] ![b, a] =
      ![mS ηN b] := by
  rw [hp]
  funext i
  fin_cases i
  simp [Ctor.targetIndex, Expr.subst, Fin.append, mS]
  funext j; fin_cases j; rfl

theorem nil_typed (hp : (E.get ηV).block = vnBlock ηN) (hn : (E.get ηN).block = nBlock)
    {A : Expr ζ ℓ n} (hA : E[Γ] ⊢ A : .sort (.succ .zero)) :
    E[Γ] ⊢ mVNil ηV A : mV ηV A (mZ ηN) := by
  have hFt : E[Γ] ⊢ (mZ ηN : Expr ζ ℓ n) : mN ηN := mZ_typed hn
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := ηV) (s := 0) (c := 0) (ls := Fin.elim0)
    (ps₁ := ![A]) (ps₂ := ![A]) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0)
    (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
    (fieldLevels := fun f => Fin.elim0 f) (recFieldLevels := fun f => Fin.elim0 f)
    (paramV hp hA) (fun f => Fin.elim0 f) (fun f => Fin.elim0 f) (fun f => Fin.elim0 f)
    (fun f => Fin.elim0 f)
    (by
      rw [tgt_eqV0 hp]
      have := indV_typed (Γ := Γ) (ηV := ηV) hp hA hFt
      rw [hp]
      simpa [mV] using this)
  rw [tgt_eqV0 hp] at h
  exact h

theorem cons_typed (hp : (E.get ηV).block = vnBlock ηN) (hn : (E.get ηN).block = nBlock)
    {A b a v : Expr ζ ℓ n} (hA : E[Γ] ⊢ A : .sort (.succ .zero)) (hbv : E[Γ] ⊢ b : mN ηN)
    (ha : E[Γ] ⊢ a : A) (hv : E[Γ] ⊢ v : mV ηV A b) :
    E[Γ] ⊢ mVCons ηV A b a v : mV ηV A (mS ηN b) := by
  have hSb : E[Γ] ⊢ mS ηN b : mN ηN := mS_typed hn hbv
  have hBt : E[Γ] ⊢ (mN ηN : Expr ζ ℓ n) : .sort (.succ .zero) := indN_typed hn
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := ηV) (s := 0) (c := 1) (ls := Fin.elim0)
    (ps₁ := ![A]) (ps₂ := ![A]) (fds₁ := ![b, a]) (fds₂ := ![b, a])
    (recFds₁ := ![v]) (recFds₂ := ![v])
    (fieldLevels := ![.succ .zero, .succ .zero]) (recFieldLevels := ![.succ .zero])
    (paramV hp hA)
    (fun i => by
      rw [hp]; fin_cases i
      · refine typed_of_eq hbv ?_
        nvsimp [mN, Expr.instL, Expr.subst, Ctor.ordinaryFieldExpr, Ctor.fieldType]
      · refine typed_of_eq ha ?_
        nvsimp [Expr.instL, Expr.subst, Fin.append, Ctor.ordinaryFieldExpr, Ctor.fieldType]
        try rfl)
    (fun i => by
      rw [hp]; fin_cases i
      refine typed_of_eq hv ?_
      rw [Ctor.recursiveFieldExpr_eq]
      nvsimp [mV, Ctx.pi, Tele.foldr, RecField.instantiatedType,
        RecField.instantiatedTelescope, RecField.instantiatedIndices, Ctx.substN, Ctx.instL,
        InstLevel.inst, Expr.instL, Expr.subst, Expr.rename, Expr.wkN, funext_iff, Fin.append,
        Ctx.ofEntries]
      try rfl)
    (fun i => by
      rw [hp]; fin_cases i
      · convert hBt using 2
        all_goals first
          | rfl
          | nvsimp [mN, Ctor.ordinaryFieldExpr, Ctor.fieldType, Expr.instL, Expr.subst, funext_iff]
      · convert hA using 2
        all_goals first
          | rfl
          | nvsimp [Ctor.ordinaryFieldExpr, Ctor.fieldType, Expr.instL, Expr.subst, funext_iff])
    (fun i => by
      rw [hp]; fin_cases i
      have := indV_typed (Γ := Γ) (ηV := ηV) hp hA hbv
      convert this using 2
      all_goals first
        | rfl
        | (nvsimp [mV, Ctx.pi, Tele.foldr, Ctor.recursiveFieldExpr, RecField.instantiatedType,
            RecField.instantiatedTelescope, RecField.instantiatedIndices, Ctx.substN, Ctx.instL,
            InstLevel.inst, Expr.instL, Expr.subst, Expr.rename, Expr.wkN, funext_iff,
            Fin.append]; done)
        | (nvsimp [mV, Ctx.pi, Tele.foldr, Ctor.recursiveFieldExpr, RecField.instantiatedType,
            RecField.instantiatedTelescope, RecField.instantiatedIndices, Ctx.substN, Ctx.instL,
            InstLevel.inst, Expr.instL, Expr.subst, Expr.rename, Expr.wkN, funext_iff,
            Fin.append]; rfl))
    (by
      rw [tgt_eqV1 hp]
      have := indV_typed (Γ := Γ) (ηV := ηV) hp hA hSb
      rw [hp]
      simpa [mV] using this)
  rw [tgt_eqV1 hp] at h
  exact h

/-! ## The recursor's types -/

theorem motiveType_V (hp : (E.get ηV).block = vnBlock ηN) {n : Nat} (A : Expr ζ 0 n) (l : Level 0) :
    (E.get ηV).block.motiveType ηV Fin.elim0 ![A] l 0 =
      .forallE (mN ηN) (.forallE (.ind ηV 0 Fin.elim0 ![A.wk] ![.var (Fin.last n)])
        (.sort l)) := by
  rw [hp]
  nvsimp [Inductive.motiveType, Inductive.motiveTele, Ctx.pi, Inductive.indexTele, mN]
  constructor <;> funext i <;> fin_cases i <;> rfl

theorem caseFnType_nilV (hp : (E.get ηV).block = vnBlock ηN) {n : Nat} (A : Expr ζ 0 n)
    (ms : Fin 1 → Expr ζ 0 n) :
    (E.get ηV).block.caseFnType ηV Fin.elim0 ![A] ms 0 0 =
      .app (.app (ms 0) (mZ ηN)) (mVNil ηV A) := by
  rw [hp]
  nvsimp [Ctx.pi, Tele.foldr, RecField.ihType, RecField.instantiatedType,
    RecField.instantiatedTelescope, CtorSig.fieldRecursive, CtorSig.fieldParams, Expr.boundVars,
    Ctor.ihType, Ctor.ihTypeWith, Expr.applyBound, Expr.wkN, funext_iff, Fin.forall_fin_one,
    Ctor.ordinaryTeleAux, Ctx.substN, CtorSig.caseParams, CtorSig.caseOrdinary,
    CtorSig.caseRecursive, Ctx.instL, CtorSig.fieldOrdinary, Expr.subst, Subst.liftN, Expr.instL,
    mZ, mVNil, Ctor.targetIndex, Inductive.motiveResult]
  rw [Expr.apps_last, Expr.apps_zero]
  congr 2 <;> funext i <;> exact i.elim0

/-- The type of the minor premise of `cons`:
`(k : Nat) → (a : A) → (v : Vec A k) → m k v → m (k + 1) (cons k a v)`. -/
abbrev consTyV (ηN : Head ζ (.inductive nSig)) (ηV : Head ζ (.inductive vnSig)) {n : Nat}
    (A m : Expr ζ 0 n) : Expr ζ 0 n :=
  .forallE (mN ηN) (.forallE A.wk (.forallE (mV ηV A.wk.wk (.var ⟨n, by omega⟩))
    (.forallE (.app (.app m.wk.wk.wk (.var ⟨n, by omega⟩)) (.var ⟨n + 2, by omega⟩))
      (.app (.app m.wk.wk.wk.wk (mS ηN (.var ⟨n, by omega⟩)))
        (mVCons ηV A.wk.wk.wk.wk (.var ⟨n, by omega⟩) (.var ⟨n + 1, by omega⟩)
          (.var ⟨n + 2, by omega⟩))))))

theorem caseFnType_consV (hp : (E.get ηV).block = vnBlock ηN) {n : Nat} (A : Expr ζ 0 n)
    (ms : Fin 1 → Expr ζ 0 n) :
    (E.get ηV).block.caseFnType ηV Fin.elim0 ![A] ms 0 1 = consTyV ηN ηV A (ms 0) := by
  rw [hp]
  nvsimp [Ctx.pi, Tele.foldr, RecField.ihType, RecField.instantiatedType,
    RecField.instantiatedTelescope, CtorSig.fieldRecursive, CtorSig.fieldParams, Expr.boundVars,
    Ctor.ihType, Ctor.ihTypeWith, Expr.applyBound, Expr.wkN, funext_iff, Fin.forall_fin_one,
    Ctor.ordinaryTeleAux, Ctx.substN, CtorSig.caseParams, CtorSig.caseOrdinary,
    CtorSig.caseRecursive, Ctx.instL, CtorSig.fieldOrdinary, Expr.subst, Subst.liftN, Expr.instL,
    mZ, mN, mS, mV, mVCons, Ctor.targetIndex, Inductive.motiveResult, RecField.instantiatedIndices]
  simp [Expr.apps_last, Expr.apps_zero, RecField.instantiatedIndices, Expr.subst, Fin.ext_iff]
  refine ⟨?_, ?_⟩ <;>
    simp [Fin.append, Fin.addCases, CtorSig.caseOrdinary, CtorSig.fieldOrdinary, Subst.liftN,
      Expr.wkN, Expr.wk, Expr.wkFrom, Expr.rename, Fin.ext_iff, Expr.boundVars]
  funext i; fin_cases i; rfl

end NaturalModel.Struct3.SK.VN
