import NaturalModel.Struct3.ProjRec
import NaturalModel.Struct3.EmitNVL
import NaturalModel.Struct3.PBRun.Run
import NaturalModel.Struct3.EmitAlpha
import NaturalModel.Struct3.EntryCheck

open Metalean.OldSet

set_option autoImplicit false

/-!
# A structure projection as a λ□ constant: `PB.b`

    inductive B | f | t
    structure PB where
      a : B
      b : B
    #erase (PB.b (PB.mk B.f B.t) : B) config {nat := .peano}

The eraser emits the λ□ constant `PB.b := λ self. proj (PB, 0, 1) self` and the main term
`PB.b (PB.mk B.f B.t)`. In Metalean `PB.b` is the definition
`fun self => PB.rec (motive := fun _ => B) (fun _ b => b) self`. The environment assembles `B`,
`PB` with the projection-aware recursor erasure (`ProjRec.Asm.snocPR`) and `PB.b` as a λ□ constant
(`Asm.defnK`); the erasure `erS` of `PB.b`'s body is the eraser's up to binder names.
-/

namespace NaturalModel.Struct3.EmitPB

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS pfL pfL_ok InFrag Uses erSS_eq)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.SK.GRI (fl1 law1)
open NaturalModel.Struct3.Multi
open EraseProof.Test.NV1 (iidB bodyB bSig bBlock mB mT mF ζ1 E1 ηB1 hb1 indB_typed)
open NaturalModel.Struct3.EmitNVL (Ep0)

universe u

/-! ## The block `PB` -/

/-- The signature of `PB`: no levels, no parameters, one sort, one constructor with two ordinary
fields. -/
abbrev pbSig : IndSig :=
  genSigX 0 0 1 (fun _ => 1) (fun _ => 0) 1 (fl1 1) (fun _ => 2) (fun _ => 0)
    (fun _ f => f.elim0) (fun _ f => f.elim0)

/-- `structure PB where a : B; b : B`, over `B`'s head `η`. -/
@[reducible] def pbBlockG {ζ : Sigs} (η : Head ζ (.inductive bSig)) : Inductive ζ pbSig where
  params := .nil
  indices _ := .nil
  level := .succ .zero
  ctors _ _ := {
    ordinary := fun f => match f with
      | ⟨0, _⟩ => ⟨mB η, .succ .zero⟩
      | ⟨1, _⟩ => ⟨mB η, .succ .zero⟩
    recursive f := Fin.elim0 f
    targetIndices i := Fin.elim0 i }

@[simp] theorem pbBlockG_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) (η : Head ζ₁ (.inductive bSig)) :
    (pbBlockG η).map pre = pbBlockG (η.map pre) := by
  dsimp [Inductive.map]
  congr
  funext s c
  refine Fin.cases ?_ (fun i => Fin.elim0 i) s
  refine Fin.cases ?_ (fun i => Fin.elim0 i) c
  dsimp [Ctor.map, Field.map]
  congr
  · funext f
    refine Fin.cases ?_ (fun f => ?_) f
    · simp [mB]
    · refine Fin.cases ?_ (fun i => Fin.elim0 i) f
      simp [mB]
  · funext i; exact Fin.elim0 i
  · funext i; exact Fin.elim0 i

/-- `PB` after `B`. -/
abbrev pbBlock : Inductive ζ1 pbSig := pbBlockG ηB1

theorem pbBlock_wf : InductiveWF E1 pbBlock :=
  ⟨.nil,
    fun _ => .nil,
    fun _ _ => {
      ordinary := fun f => match f with
        | ⟨0, _⟩ => ⟨indB_typed hb1, by first | exact Or.inl rfl | exact Or.inr fun ν => by simp⟩
        | ⟨1, _⟩ => ⟨indB_typed hb1, by first | exact Or.inl rfl | exact Or.inr fun ν => by simp⟩
      recursive f := Fin.elim0 f
      targetIndices i := Fin.elim0 i }⟩

theorem pbSig_ne : pbSig ≠ bSig := fun h => by
  have := congrArg SK.GP.recShape h; simp [SK.GP.recShape, fl1] at this

abbrev ζ2 : Sigs := ζ1.snoc (.inductive pbSig)
def E2 : Env ζ2 := E1.snoc (.inductive pbBlock)
abbrev ηB2 : Head ζ2 (.inductive bSig) := .there .here
abbrev ηPB2 : Head ζ2 (.inductive pbSig) := .here

theorem hb2 : (E2.get ηB2).block = bBlock := by simp! [E2, E1, Env.get, Entry.block]
theorem hpb2 : (E2.get ηPB2).block = pbBlockG ηB2 := by
  simp! [E2, Env.get, Entry.block]
theorem wf2 : EnvWF E2 := .snoc (.snoc .nil (.inductive (EraseProof.Test.NV1.bBlock_wf _)))
  (.inductive pbBlock_wf)

/-! ## The λ□ declarations -/

def iidPB : InductiveId := ⟨mutualBlockKername [`PB], 0⟩
def knPBb : Kername := toKername `PB.b

/-- `PB`'s λ□ body as `GEnv` reads it (no projection names). -/
def bodyPB : OneInductiveBody :=
  bodyGN (Erasure.nameToString `PB) 1 (fun _ => Erasure.nameToString `PB.mk) (fun _ => 2)

/-- The λ□ body of `PB.b`. -/
def sPBb : LBTerm := .lambda .anon (.proj ⟨iidPB, 0, 1⟩ (.bvar 0))

/-- The λ□ declarations: `B`, the constant `PB.b`, `PB`. -/
def lenvPB : GlobalDeclarations :=
  [(mutualBlockKername [`B], .inductiveDecl ⟨.finite, 0, [bodyB]⟩),
    (knPBb, .constantDecl ⟨some sPBb⟩),
    (mutualBlockKername [`PB], .inductiveDecl ⟨.finite, 0, [bodyPB]⟩)]

def ρPB : RParams := ⟨defaultFlags, lenvPB, fun _ _ => .box, fun _ _ => .box⟩

theorem gPB : GEnvC ρPB iidPB 1 (fun c => (fun _ => 2) c + (fun _ => 0) c) :=
  ⟨⟨rfl, Erasure.nameToString `PB, fun _ => Erasure.nameToString `PB.mk, rfl⟩⟩

theorem bEnvPB : BEnv ρPB := ⟨rfl, rfl, rfl⟩

theorem lenvClosedPB : LenvClosed ρPB.lenv := by
  intro kn cb b h hb
  unfold lookupConst at h
  split at h
  · rename_i cb' heq
    have hm := List.mem_of_find?_eq_some heq
    simp only [ρPB, lenvPB, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with h1 | h1 | h1
    · simp at h1
    · simp only [Prod.mk.injEq, GlobalDecl.constantDecl.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      simp only [Option.some.injEq] at h
      subst h
      simp only [Option.some.injEq] at hb
      subst hb
      exact ⟨rfl, fun _ => rfl⟩
    · simp at h1
  · cases h

theorem hnpPB : ∀ p, indIsPropAndPars ρPB.lenv iidPB ≠ some (true, p) := by
  intro p h
  have : indIsPropAndPars ρPB.lenv iidPB = some (false, 0) := by decide +kernel
  rw [this] at h
  simp at h

/-! ## The assembly -/

def bPB : GBlk ρPB where
  ζ := ζ1
  nl := 0
  np := 0
  ns := 1
  Ns _ := 1
  ni _ := 0
  N := 1
  fl := fl1 1
  k _ := 2
  j _ := 0
  ar _ f := f.elim0
  tg _ f := f.elim0
  iid := iidPB
  genv := gPB
  I := pbBlock

def LPB : List (GBlk ρPB) := [bPB]

theorem lokPB : LOK LPB where
  pw := List.pairwise_singleton _ _
  neB := by
    simp only [LPB, List.mem_singleton]
    rintro b rfl
    exact pbSig_ne

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

noncomputable abbrev HPB1 : HeadSem ζ1 (MR hm hi ρPB) :=
  (HeadSem.trivial .nil _).snoc ((IndL hm hi LPB).sem Env.nil (HeadSem.trivial .nil _) bBlock)
noncomputable abbrev HPB2 : HeadSem ζ2 (MR hm hi ρPB) :=
  (HPB1 hm hi).snoc ((IndL hm hi LPB).sem E1 (HPB1 hm hi) pbBlock)

abbrev EpPB2 : ErParams ζ2 :=
  ProjRec.EpSnocPR (N := 1) (EpSnocB Ep0) iidPB (fun _ => 2) 2 (fun _ c => c)

theorem asmPB2 : Asm hm hi LPB E2 (HPB2 hm hi) EpPB2 := by
  have a1 : Asm hm hi LPB E1 (HPB1 hm hi) (EpSnocB Ep0) :=
    (Asm.nil Ep0).snocB hm hi (closed_nil Ep0)
  exact ProjRec.Asm.snocPR hm hi bPB (by simp [LPB]) (fun _ i => i.elim0) (fun _ => rfl) 2
    (fun _ => rfl) lenvClosedPB hnpPB a1 (EpSnocB_closed (closed_nil Ep0)) rfl pbBlock rfl
    pbBlock_wf (fun _ => 0) (fun _ => rfl) (law1 1) (fun _ c => c) (fun _ _ => rfl)

/-! ## Terms of `PB` -/

section Terms
variable {n : Nat} {Γ : Ctx ζ2 0 0 n}

/-- `PB`. -/
def mPB {n : Nat} : Expr ζ2 0 n := .ind ηPB2 0 Fin.elim0 Fin.elim0 Fin.elim0
/-- `PB.mk a b`. -/
def mkPB {n : Nat} (a b : Expr ζ2 0 n) : Expr ζ2 0 n :=
  .ctor ηPB2 0 0 Fin.elim0 Fin.elim0 ![a, b] Fin.elim0

theorem hB2 : E2[Γ] ⊢ mB ηB2 : .sort (.succ .zero) := indB_typed hb2

theorem mPB_typed : E2[Γ] ⊢ mPB : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := E2) (Γ := Γ) (η := ηPB2) (s := 0) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (is₁ := Fin.elim0) (is₂ := Fin.elim0)
    (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
  rw [hpb2] at h
  simpa [mPB] using h

theorem mkPB_typed {a b : Expr ζ2 0 n} (ha : E2[Γ] ⊢ a : mB ηB2) (hb : E2[Γ] ⊢ b : mB ηB2) :
    E2[Γ] ⊢ mkPB a b : mPB := by
  have h := Defeq.ctorDF (E := E2) (Γ := Γ) (η := ηPB2) (s := 0) (c := 0) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := ![a, b]) (fds₂ := ![a, b])
    (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
    (fieldLevels := ![.succ .zero, .succ .zero]) (recFieldLevels := fun f => Fin.elim0 f)
    (fun p => Fin.elim0 p)
    (fun f => by
      fin_cases f <;> rw [hpb2]
      · simp [Expr.subst, mB]
        exact EraseProof.Test.NV1.typed_of_eq ha (by
          unfold mB; congr 1 <;> funext i <;> exact i.elim0)
      · simp [Expr.subst, mB]
        exact EraseProof.Test.NV1.typed_of_eq hb (by
          unfold mB; congr 1 <;> funext i <;> exact i.elim0))
    (fun f => Fin.elim0 f)
    (fun f => by
      fin_cases f <;> rw [hpb2]
      · simp [Ctor.ordinaryFieldExpr, Expr.subst]; exact indB_typed hb2
      · simp [Ctor.ordinaryFieldExpr, Expr.subst]; exact indB_typed hb2)
    (fun f => Fin.elim0 f)
    (by
      have := mPB_typed (Γ := Γ)
      rw [hpb2]
      convert this using 2
      all_goals first
        | rfl
        | (unfold mPB; congr 1; funext i; exact i.elim0)
        | simp)
  unfold mkPB mPB
  convert h using 2

end Terms

/-! ## The definition `PB.b` -/

section Def
variable {n : Nat} {Γ : Ctx ζ2 0 0 n}

/-- `fun _ : PB => B`. -/
def motPB {n : Nat} : Expr ζ2 0 n := .lam mPB (mB ηB2)

theorem mB_inst2 (a : Expr ζ2 0 n) : (mB ηB2 : Expr ζ2 0 (n + 1)).inst a = mB ηB2 := by
  unfold mB; simp only [Expr.inst, Expr.subst]; congr 1 <;> funext i <;> exact i.elim0

theorem motPB_beta {a : Expr ζ2 0 n} (ha : E2[Γ] ⊢ a : mPB) :
    E2[Γ] ⊢ .app motPB a ≡ mB ηB2 : .sort (.succ .zero) := by
  have h := Defeq.beta (t := mPB) (e' := mB ηB2) (t' := .sort (.succ .zero)) mPB_typed
    .sortDF hB2 ha .sortDF (by rw [mB_inst2]; exact hB2)
  rw [mB_inst2] at h
  exact h

theorem motPB_typed : E2[Γ] ⊢ motPB : .forallE mPB (.sort (.succ .zero)) :=
  .lamDF mPB_typed .sortDF .sortDF hB2 hB2

theorem caseFnType_PB (ms : Fin 1 → Expr ζ2 0 n) :
    (E2.get ηPB2).block.caseFnType ηPB2 Fin.elim0 Fin.elim0 ms 0 0 =
      .forallE (mB ηB2) (.forallE (mB ηB2) (.app (ms 0).wk.wk
        (.ctor ηPB2 0 0 Fin.elim0 Fin.elim0 (fun f => .var (Fin.natAdd n f)) Fin.elim0))) := by
  rw [hpb2]
  nvsimp [Inductive.caseFnType, Inductive.caseType, Ctx.pi, Tele.foldr, Inductive.motiveResult,
    Expr.apps_zero, CtorSig.fieldParams, Expr.boundVars, Expr.applyBound, Expr.wkN, funext_iff,
    Ctor.ordinaryTeleAux, CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive,
    Ctx.substN, InstLevel.inst, Tele.snoc, Ctor.ordinaryTele, Ctx.instL, CtorSig.fieldOrdinary,
    CtorSig.fieldRecursive, mB]

theorem motiveType_PB {l : Level 0} :
    (E2.get ηPB2).block.motiveType ηPB2 Fin.elim0 (Fin.elim0 : Fin 0 → Expr ζ2 0 n) l 0 =
      .forallE mPB (.sort l) := by
  rw [hpb2]
  simp! [Inductive.motiveType, Inductive.motiveTele, Ctx.pi, Inductive.indexTele, mPB]

end Def

abbrev Γ1 : Ctx ζ2 0 0 1 := #t[mPB]

/-- `fun _ b => b`, under `self`. -/
def minPB : Expr ζ2 0 1 := .lam (mB ηB2) (.lam (mB ηB2) (.var ⟨2, by decide⟩))

theorem hΓ1 : E2[Γ1] ⊢ ok := .snoc .nil ⟨_, mPB_typed⟩

theorem minPB_typed : E2[Γ1] ⊢ minPB : .forallE (mB ηB2) (.forallE (mB ηB2) (mB ηB2)) := by
  have h2 : E2[(#t[mPB, mB ηB2] : Ctx ζ2 0 0 2)] ⊢ ok := .snoc hΓ1 ⟨_, hB2⟩
  have h3 : E2[(#t[mPB, mB ηB2, mB ηB2] : Ctx ζ2 0 0 3)] ⊢ ok := .snoc h2 ⟨_, hB2⟩
  have hv : E2[(#t[mPB, mB ηB2, mB ηB2] : Ctx ζ2 0 0 3)] ⊢ .var ⟨2, by decide⟩ : mB ηB2 :=
    EraseProof.Test.NV1.var_of_get h3 ⟨2, by decide⟩
      (by simp [Ctx.get, mB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff])
  have hin : E2[(#t[mPB, mB ηB2] : Ctx ζ2 0 0 2)] ⊢ .lam (mB ηB2) (.var ⟨2, by decide⟩) :
      .forallE (mB ηB2) (mB ηB2) :=
    .lamDF hB2 hB2 hB2 hv hv
  exact .lamDF hB2 (.forallEDF hB2 hB2 hB2) (.forallEDF hB2 hB2 hB2) hin hin

theorem minTyPB_defeq :
    E2[Γ1] ⊢ .forallE (mB ηB2) (.forallE (mB ηB2)
        (.app motPB (mkPB (.var ⟨1, by decide⟩) (.var ⟨2, by decide⟩)))) ≡
      .forallE (mB ηB2) (.forallE (mB ηB2) (mB ηB2)) :
      .sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))) := by
  have h2 : E2[(#t[mPB, mB ηB2] : Ctx ζ2 0 0 2)] ⊢ ok := .snoc hΓ1 ⟨_, hB2⟩
  have h3 : E2[(#t[mPB, mB ηB2, mB ηB2] : Ctx ζ2 0 0 3)] ⊢ ok := .snoc h2 ⟨_, hB2⟩
  have hv1 : E2[(#t[mPB, mB ηB2, mB ηB2] : Ctx ζ2 0 0 3)] ⊢ .var ⟨1, by decide⟩ : mB ηB2 :=
    EraseProof.Test.NV1.var_of_get h3 ⟨1, by decide⟩
      (by simp [Ctx.get, mB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff])
  have hv2 : E2[(#t[mPB, mB ηB2, mB ηB2] : Ctx ζ2 0 0 3)] ⊢ .var ⟨2, by decide⟩ : mB ηB2 :=
    EraseProof.Test.NV1.var_of_get h3 ⟨2, by decide⟩
      (by simp [Ctx.get, mB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff])
  have hβ := motPB_beta (mkPB_typed hv1 hv2)
  have hin : E2[(#t[mPB, mB ηB2] : Ctx ζ2 0 0 2)] ⊢
      .forallE (mB ηB2) (.app motPB (mkPB (.var ⟨1, by decide⟩) (.var ⟨2, by decide⟩))) ≡
      .forallE (mB ηB2) (mB ηB2) : .sort (.imax (.succ .zero) (.succ .zero)) :=
    .forallEDF hB2 hβ hβ
  exact .forallEDF hB2 hin hin

/-- `PB.rec (motive := fun _ => B) (fun _ b => b) self`, under `self`. -/
def recrPB : Expr ζ2 0 1 :=
  .recr ηPB2 0 Fin.elim0 (.succ .zero) Fin.elim0 (fun _ => motPB) (fun _ _ => minPB) Fin.elim0
    (.var ⟨0, by decide⟩)

theorem selfPB_typed : E2[Γ1] ⊢ .var ⟨0, by decide⟩ : mPB :=
  EraseProof.Test.NV1.var_of_get hΓ1 ⟨0, by decide⟩
    (by simp [Ctx.get, mPB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff])

theorem recrPB_typed : E2[Γ1] ⊢ recrPB : mB ηB2 := by
  have h := Defeq.recrDF (E := E2) (Γ := Γ1) (η := ηPB2) (s := 0) (ls := Fin.elim0)
    (l := .succ .zero) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms₁ := fun _ => motPB)
    (ms₂ := fun _ => motPB) (mins₁ := fun _ _ => minPB) (mins₂ := fun _ _ => minPB)
    (is₁ := Fin.elim0) (is₂ := Fin.elim0) (maj₁ := .var ⟨0, by decide⟩) (maj₂ := .var ⟨0, by decide⟩)
    (by rw [hpb2]; exact Or.inl (Or.inr fun ν => by
      simp only [Level.one, Level.eval_succ, Level.eval_zero]
      exact Nat.one_le_iff_ne_zero.mpr fun h => by simp at h))
    (fun p => Fin.elim0 p) ?_ ?_ (fun i => Fin.elim0 i) selfPB_typed ?_
  · have h' := EraseProof.Test.NV1.typed_of_eq h (T' := .app motPB (.var ⟨0, by decide⟩)) (by
      simp only [Metalean.Inductive.motiveResult, Expr.apps_zero])
    exact .defeqDF (motPB_beta selfPB_typed) h'
  · intro s; obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [motiveType_PB]; exact motPB_typed
  · intro s c; obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain rfl : c = 0 := Subsingleton.elim _ _
    rw [caseFnType_PB]
    refine EraseProof.Test.NV1.typed_of_eq (.defeqDF minTyPB_defeq.symm minPB_typed) ?_
    simp [motPB, mPB, mB, mkPB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff, Fin.forall_fin_two]
  · exact .appDF mPB_typed .sortDF motPB_typed selfPB_typed .sortDF

/-- `PB.b`'s value `fun self => PB.rec (fun _ b => b) self` and type `PB → B`. -/
def bodyPBb : Expr ζ2 0 0 := .lam mPB recrPB
def tyPBb : Expr ζ2 0 0 := .forallE mPB (mB ηB2)

theorem bodyPBb_typed : E2[.nil] ⊢ bodyPBb : tyPBb :=
  .lamDF mPB_typed hB2 hB2 recrPB_typed recrPB_typed

abbrev ζ3 : Sigs := ζ2.snoc (.const .def 0)
def E3 : Env ζ3 := E2.snoc (.def tyPBb bodyPBb)
theorem wf3 : EnvWF E3 := .snoc wf2 (.def ⟨_, .forallEDF mPB_typed hB2 hB2⟩ bodyPBb_typed)


/-! ## The program -/

abbrev ηB3 : Head ζ3 (.inductive bSig) := .there (.there .here)
abbrev ηPB3 : Head ζ3 (.inductive pbSig) := .there .here
theorem hb3 : (E3.get ηB3).block = bBlock := by simp! [E3, E2, E1, Env.get, Entry.block]
theorem hpb3 : (E3.get ηPB3).block = pbBlockG ηB3 := by simp! [E3, E2, Env.get, Entry.block]

section Terms3
variable {n : Nat} {Γ : Ctx ζ3 0 0 n}

/-- `PB`. -/
def mPB3 {n : Nat} : Expr ζ3 0 n := .ind ηPB3 0 Fin.elim0 Fin.elim0 Fin.elim0
/-- `PB.mk a b`. -/
def mkPB3 {n : Nat} (a b : Expr ζ3 0 n) : Expr ζ3 0 n :=
  .ctor ηPB3 0 0 Fin.elim0 Fin.elim0 ![a, b] Fin.elim0

theorem hB3 : E3[Γ] ⊢ mB ηB3 : .sort (.succ .zero) := indB_typed hb3

theorem mPB3_typed : E3[Γ] ⊢ mPB3 : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := E3) (Γ := Γ) (η := ηPB3) (s := 0) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (is₁ := Fin.elim0) (is₂ := Fin.elim0)
    (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
  rw [hpb3] at h
  simpa [mPB3] using h

theorem mkPB3_typed {a b : Expr ζ3 0 n} (ha : E3[Γ] ⊢ a : mB ηB3) (hb : E3[Γ] ⊢ b : mB ηB3) :
    E3[Γ] ⊢ mkPB3 a b : mPB3 := by
  have h := Defeq.ctorDF (E := E3) (Γ := Γ) (η := ηPB3) (s := 0) (c := 0) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := ![a, b]) (fds₂ := ![a, b])
    (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
    (fieldLevels := ![.succ .zero, .succ .zero]) (recFieldLevels := fun f => Fin.elim0 f)
    (fun p => Fin.elim0 p)
    (fun f => by
      fin_cases f <;> rw [hpb3]
      · simp [Expr.subst, mB]
        exact EraseProof.Test.NV1.typed_of_eq ha (by
          unfold mB; congr 1 <;> funext i <;> exact i.elim0)
      · simp [Expr.subst, mB]
        exact EraseProof.Test.NV1.typed_of_eq hb (by
          unfold mB; congr 1 <;> funext i <;> exact i.elim0))
    (fun f => Fin.elim0 f)
    (fun f => by
      fin_cases f <;> rw [hpb3]
      · simp [Ctor.ordinaryFieldExpr, Expr.subst]; exact indB_typed hb3
      · simp [Ctor.ordinaryFieldExpr, Expr.subst]; exact indB_typed hb3)
    (fun f => Fin.elim0 f)
    (by
      have := mPB3_typed (Γ := Γ)
      rw [hpb3]
      convert this using 2
      all_goals first
        | rfl
        | (unfold mPB3; congr 1; funext i; exact i.elim0)
        | simp)
  unfold mkPB3 mPB3
  convert h using 2

end Terms3

theorem mB_inst3 {n : Nat} (a : Expr ζ3 0 n) : (mB ηB3 : Expr ζ3 0 (n + 1)).inst a = mB ηB3 := by
  unfold mB; simp only [Expr.inst, Expr.subst]; congr 1 <;> funext i <;> exact i.elim0

/-- The program `PB.b (PB.mk B.f B.t)`. -/
def tPB : Expr ζ3 0 0 := .app (.const .here Fin.elim0) (mkPB3 (mF ηB3) (mT ηB3))

theorem constPB_typed : E3[(.nil : Ctx ζ3 0 0 0)] ⊢ (.const .here Fin.elim0 : Expr ζ3 0 0) :
    .forallE mPB3 (mB ηB3) :=
  EraseProof.Test.NV1.const_typed wf3 .here Fin.elim0
    (by simp! [E3, Env.get, Entry.constType, tyPBb, mPB, mPB3, mB])

theorem tPB_typed : E3[.nil] ⊢ tPB : mB ηB3 := by
  have hf := constPB_typed
  have ha : E3[(.nil : Ctx ζ3 0 0 0)] ⊢ mkPB3 (mF ηB3) (mT ηB3) : mPB3 :=
    mkPB3_typed (EraseProof.Test.NV1.ctorB_typed hb3) (EraseProof.Test.NV1.ctorB_typed hb3)
  have h := Defeq.appDF mPB3_typed hB3 hf ha (by rw [mB_inst3]; exact hB3)
  exact EraseProof.Test.NV1.typed_of_eq h (mB_inst3 _)

theorem tPB_frag : InFrag tPB :=
  ⟨trivial, fun f => by fin_cases f <;> exact ⟨fun f => f.elim0, fun f => f.elim0⟩, fun f => f.elim0⟩

theorem bodyPBb_frag : InFrag bodyPBb := ⟨fun _ _ => trivial, trivial⟩

/-! ## `PB.b` as a λ□ constant, and the bridge -/

open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)

/-- **The erasure of `PB.b`'s value is the projection** (kernel). -/
theorem erS_bodyPBb : erS EpPB2 (pfL E2) Ctx.nil bodyPBb = sPBb := by
  rw [← erSS_eq EpPB2 (pfL E2) bodyPBb .nil bodyPBb_frag]
  exact lbEqB_sound (by decide +kernel)

def A2 : Allow ζ2 := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩
def A3 : Allow ζ3 := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩

noncomputable abbrev HPB3 : HeadSem ζ3 (MR hm hi ρPB) :=
  (HPB2 hm hi).snoc (defSem E2 (MR hm hi ρPB) (HPB2 hm hi) bodyPBb)

abbrev EpPB3 : ErParams ζ3 := PropAx.EpSnoc (sig := .const .def 0) EpPB2 (.const knPBb)

/-- **`B`, `PB` (`Asm.snocPR`), `PB.b` erased to the λ□ constant `PB.b`**. -/
theorem asmPB3 : Asm hm hi LPB E3 (HPB3 hm hi) EpPB3 :=
  (asmPB2 hm hi).defnK wf3 bodyPBb_frag A2
    (ListProp.uses_all _ A2 (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _) knPBb (by rw [erS_bodyPBb]; rfl)

/-- **The main term `#erase` emits is the erasure `erS` up to binder names** (kernel). -/
theorem erS_tPB : erS EpPB3 (pfL E3) Ctx.nil tPB =
    .app (.const knPBb) (erSS EpPB3 (pfL E3) Ctx.nil (mkPB3 (mF ηB3) (mT ηB3) : Expr ζ3 0 0)) := by
  have hp1 : pfL E3 Ctx.nil tPB = false := by
    simpa using ((pfL_ok wf3) _ _ _ _ .nil tPB_typed (indB_typed hb3)).not.2 (by simp)
  have hp2 : pfL E3 Ctx.nil (.const .here Fin.elim0 : Expr ζ3 0 0) = false := by
    simpa using ((pfL_ok wf3) _ _ _ _ .nil constPB_typed
      (.forallEDF mPB3_typed hB3 hB3)).not.2 (by simp [Nat.imax])
  have hfa : InFrag (mkPB3 (mF ηB3) (mT ηB3) : Expr ζ3 0 0) := by
    unfold mkPB3
    exact ⟨fun f => by fin_cases f <;> exact ⟨fun f => f.elim0, fun f => f.elim0⟩, fun f => f.elim0⟩
  unfold tPB at hp1 ⊢
  rw [NaturalModel.Struct3.erS]
  change NaturalModel.Struct3.boxIf (pfL E3) Ctx.nil _
    (.app (erS EpPB3 (pfL E3) Ctx.nil (.const .here Fin.elim0))
      (erS EpPB3 (pfL E3) Ctx.nil (mkPB3 (mF ηB3) (mT ηB3)))) = _
  rw [NaturalModel.Struct3.boxIf_of_not hp1, ← erSS_eq EpPB3 (pfL E3) _ .nil hfa]
  rw [NaturalModel.Struct3.erS]
  change (.app (NaturalModel.Struct3.boxIf (pfL E3) Ctx.nil _ (EpPB3.cst .here)) _ : LBTerm) = _
  rw [NaturalModel.Struct3.boxIf_of_not hp2]
  rfl

theorem alphaPB : Anon.an PBRun.tbPB = Anon.an (erS EpPB3 (pfL E3) Ctx.nil tPB) := by
  rw [erS_tPB]
  exact lbEqB_sound (by decide +kernel)


/-- **The body `#erase` emits for `PB.b` is the erasure `erS` up to binder names.** -/
theorem alphaBodyPB : Anon.an PBRun.bodyPBbE = Anon.an sPBb := rfl

/-- The run of the emitted main term in the declarations without parameters (kernel). -/
theorem hevPB : Ev ρPB PBRun.tbPB (.construct iidB 1 List.nil) := by
  refine NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) (ListProp.eq_of_isCtorVal ?_)
  decide +kernel

/-- The run of the emitted main term in the emitted declarations (kernel). -/
theorem hevPBE : LBEval defaultFlags PBRun.lenvPBE PBRun.tbPB (.construct iidB 1 List.nil) := by
  refine NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) (ListProp.eq_of_isCtorVal ?_)
  decide +kernel

theorem HSPB3 : HeadSound E3 (MR hm hi ρPB) (HPB3 hm hi) ν0 :=
  have h := (asmPB3 hm hi).inv hm hi lokPB bEnvPB
  headSound_of_ok h.1 (h.2.1.ok h.1) ν0

/-- **The meta-theorem at a structure projection erased to a λ□ constant**: the run of
the eraser (kernel), the emitted main term and the body of `PB.b` equal to the erasures `erS` up to
binder names (the declarations differ further only in `PB`'s projection names, which λ□
evaluation does not read), the runs of the emitted term in both declaration lists, and
`⟦PB.b (PB.mk B.f B.t)⟧ = ⟦B.t⟧`. -/
theorem vdecide_pb_joint :
    Erasure.eraseEntry PBRun.view PBRun.cfg PBRun.e = pure (.untyped PBRun.lenvPBE (some PBRun.tbPB), []) ∧
    Anon.an PBRun.tbPB = Anon.an (erS EpPB3 (pfL E3) Ctx.nil tPB) ∧
    Anon.an PBRun.bodyPBbE = Anon.an sPBb ∧
    LBEval defaultFlags PBRun.lenvPBE PBRun.tbPB (.construct iidB 1 List.nil) ∧
    den E3 (MR hm hi ρPB) (HPB3 hm hi) ν0 Ctx.nil tPB Fin.elim0 =
      den E3 (MR hm hi ρPB) (HPB3 hm hi) ν0 Ctx.nil (mT ηB3) Fin.elim0 :=
  ⟨PBRun.hrun, alphaPB, alphaBodyPB, hevPBE,
    EmitAlpha.vdecide_alpha hm hi lokPB bEnvPB (asmPB3 hm hi) A3 tPB_typed tPB_frag
      (ListProp.uses_all _ A3 (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) _ _)
      (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρPB wf3 (HSPB3 hm hi) hb3
        (wL_B hm hi lokPB _ _) (fun _ _ _ _ _ _ => rfl))
      alphaPB hevPB⟩

/-- **`EntryCheck.vdecide_entry` at `PB.b`**: the run of the eraser, the run of the emitted main
term and the α-check (declarations up to binder and projection names) in one kernel evaluation. -/
theorem vdecide_pb_entry :
    (∃ lenvE tb inl, Erasure.eraseEntry PBRun.view PBRun.cfg PBRun.e =
        pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρPB.fl lenvE tb (.construct iidB 1 List.nil)) ∧
    den E3 (MR hm hi ρPB) (HPB3 hm hi) ν0 Ctx.nil tPB Fin.elim0 =
      den E3 (MR hm hi ρPB) (HPB3 hm hi) ν0 Ctx.nil (mT ηB3) Fin.elim0 :=
  EntryCheck.vdecide_entry hm hi lokPB bEnvPB (asmPB3 hm hi) A3 (fun _ => 0) tPB_typed tPB_frag
    (ListProp.uses_all _ A3 (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρPB wf3 (HSPB3 hm hi) hb3
      (wL_B hm hi lokPB _ _) (fun _ _ _ _ _ _ => rfl))
    erS_tPB 1000 (by decide +kernel)

end NaturalModel.Struct3.EmitPB
