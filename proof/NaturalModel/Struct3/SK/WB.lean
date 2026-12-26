import NaturalModel.Struct3.SK.MutBProg

/-!
# A recursive field of positive arity

`inductive W | leaf | node (f : B → W)` as a Metalean block over the head of `B` (`wBlock ηB`: no
parameters or indices, one sort, the constructor `node` with one recursive field of arity one whose
binder has type `B`), its well-formedness and the typing of its terms.
-/

namespace NaturalModel.Struct3.SK.WB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1

/-! ## The block -/

abbrev wSig : IndSig :=
  { nlevels := 0, nparams := 0, nsorts := 1, nindices _ := 0, nctors _ := 2,
    ctors _ c := if c.val = 0 then
        { nfields := 0, nrecFields := 0, recursiveArity := ![], recursiveTarget := ![] }
      else { nfields := 0, nrecFields := 1, recursiveArity := ![1], recursiveTarget := ![0] } }

/-- `inductive W | leaf | node (f : B → W)` over the head `ηB` of `B`. -/
@[reducible] def wBlock {ζ : Sigs} (ηB : Head ζ (.inductive bSig)) : Inductive ζ wSig where
  params := .nil
  indices _ := .nil
  level := .succ .zero
  ctors
    | _, ⟨0, _⟩ => { ordinary := fun f => Fin.elim0 f, recursive := fun f => Fin.elim0 f,
                     targetIndices := fun i => Fin.elim0 i }
    | _, ⟨1, _⟩ => { ordinary := fun f => Fin.elim0 f,
                     recursive := fun
                       | ⟨0, _⟩ => ⟨Ctx.nil.snoc (mB ηB), fun i => Fin.elim0 i⟩
                       | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega),
                     targetIndices := fun i => Fin.elim0 i }

@[simp] theorem wBlock_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) (ηB : Head ζ₁ (.inductive bSig)) :
    (wBlock ηB).map pre = wBlock (ηB.map pre) := by
  dsimp [Inductive.map]
  congr
  funext s c
  fin_cases s; fin_cases c
  · dsimp [Ctor.map]
    congr <;> funext i <;> exact Fin.elim0 i
  · dsimp [Ctor.map]
    congr
    · funext i; exact Fin.elim0 i
    · funext f
      match f with
      | ⟨0, _⟩ =>
        dsimp [RecField.map]
        congr
        · simp [mB, Expr.map, Ctx.map]
        · funext i; exact Fin.elim0 i
      | ⟨k + 1, h⟩ => exact absurd (show k + 1 < 1 from h) (by omega)
    · funext i; exact Fin.elim0 i

variable {ζ : Sigs} {E : Env ζ} {ηB : Head ζ (.inductive bSig)} {ηW : Head ζ (.inductive wSig)}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem wBlock_wf (hb : (E.get ηB).block = bBlock) : InductiveWF E (wBlock ηB) :=
  ⟨.nil, fun _ => .nil, fun s c => by
    fin_cases s; fin_cases c
    · exact ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩
    · refine ⟨fun f => Fin.elim0 f, fun f => ?_, fun i => Fin.elim0 i⟩
      match f with
      | ⟨0, _⟩ => exact ⟨.snoc .nil ⟨_, fun ν => by simp, indB_typed hb⟩, fun i => Fin.elim0 i⟩
      | ⟨k + 1, h⟩ => exact absurd (show k + 1 < 1 from h) (by omega)⟩

/-! ## Terms -/

/-- `W`, `W.leaf`, `W.node f`. -/
def mW (ηW : Head ζ (.inductive wSig)) : Expr ζ ℓ n := .ind ηW 0 Fin.elim0 Fin.elim0 Fin.elim0
def mL (ηW : Head ζ (.inductive wSig)) : Expr ζ ℓ n :=
  .ctor ηW 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
def mNd (ηW : Head ζ (.inductive wSig)) (f : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ctor ηW 0 1 Fin.elim0 Fin.elim0 Fin.elim0 ![f]

theorem indW_typed (hw : (E.get ηW).block = wBlock ηB) {s : Fin 1}
    {ls : Fin wSig.nlevels → Level ℓ} {ps : Fin wSig.nparams → Expr ζ ℓ n}
    {is : Fin (wSig.nindices s) → Expr ζ ℓ n} :
    E[Γ] ⊢ .ind ηW s ls ps is : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := E) (Γ := Γ) (η := ηW) (s := s) (ls := ls) (ps₁ := ps) (ps₂ := ps)
    (is₁ := is) (is₂ := is) (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
  rw [hw] at h
  simpa using h

theorem mW_typed (hw : (E.get ηW).block = wBlock ηB) : E[Γ] ⊢ mW ηW : .sort (.succ .zero) :=
  indW_typed hw

theorem mL_typed (_hw : (E.get ηW).block = wBlock ηB) : E[Γ] ⊢ mL ηW : mW ηW := by
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := ηW) (s := 0) (c := 0) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0)
    (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
    (fieldLevels := fun f => Fin.elim0 f) (recFieldLevels := fun f => Fin.elim0 f)
    (fun p => Fin.elim0 p) (fun f => Fin.elim0 f) (fun f => Fin.elim0 f) (fun f => Fin.elim0 f)
    (fun f => Fin.elim0 f) (Defeq.indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i))
  convert h using 2 <;> first | rfl | (simp only [mW]; congr 1; funext i; exact i.elim0)

theorem mNd_typed (hw : (E.get ηW).block = wBlock ηB) (hb : (E.get ηB).block = bBlock)
    {f : Expr ζ ℓ n} (hf : E[Γ] ⊢ f : .forallE (mB ηB) (mW ηW)) :
    E[Γ] ⊢ mNd ηW f : mW ηW := by
  have hd := Defeq.ctorDF (E := E) (Γ := Γ) (η := ηW) (s := 0) (c := 1) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0)
    (recFds₁ := ![f]) (recFds₂ := ![f])
    (fieldLevels := fun f => Fin.elim0 f) (recFieldLevels := ![.imax (.succ .zero) (.succ .zero)])
    (fun p => Fin.elim0 p) (fun f => Fin.elim0 f)
    (fun i => by
      rw [hw]; fin_cases i
      refine typed_of_eq hf ?_
      rw [Ctor.recursiveFieldExpr_eq]
      nvsimp [mB, mW, Ctx.pi, Tele.foldr, RecField.instantiatedType, RecField.instantiatedTelescope,
        RecField.instantiatedIndices, Ctx.substN, Ctx.instL, InstLevel.inst, Expr.instL, Expr.subst,
        Expr.rename, Expr.wkN, funext_iff, Ctx.ofEntries])
    (fun f => Fin.elim0 f)
    (fun i => by
      rw [hw]; fin_cases i
      have h := Defeq.forallEDF (indB_typed (Γ := Γ) (s := 0) (ls := Fin.elim0) (ps := Fin.elim0)
        (is := Fin.elim0) hb)
        (indW_typed (Γ := Γ.snoc (mB ηB)) (s := 0) (ls := Fin.elim0) (ps := Fin.elim0)
          (is := Fin.elim0) hw)
        (indW_typed (Γ := Γ.snoc (mB ηB)) (s := 0) (ls := Fin.elim0) (ps := Fin.elim0)
          (is := Fin.elim0) hw)
      convert h using 2
      all_goals first
        | rfl
        | nvsimp [mB, mW, Ctx.pi, Tele.foldr, Ctor.recursiveFieldExpr,
            RecField.instantiatedType, RecField.instantiatedTelescope,
            RecField.instantiatedIndices, Ctx.substN, Ctx.instL, InstLevel.inst, Expr.instL,
            Expr.subst, Expr.rename, Expr.wkN, funext_iff])
    (Defeq.indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i))
  convert hd using 2 <;> first | rfl | (simp only [mW]; congr 1; funext i; exact i.elim0)

end NaturalModel.Struct3.SK.WB
