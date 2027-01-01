import NaturalModel.Struct3.EmitPB
import NaturalModel.Struct3.DBRun.Run
import NaturalModel.Struct3.EmitAlpha
import NaturalModel.Struct3.EntryCheck

open Metalean.OldSet

set_option autoImplicit false

/-!
# A projection of a structure with a parameter as a λ□ constant: `DB.d`

    inductive B | f | t
    structure DB (p : Prop) where
      d : B
    #erase (DB.d (DB.mk (p := ∀ q : Prop, q) B.t) : B) config {nat := .peano}

The erasure emits `DB.d := λ p self. proj (DB, 1, 0) self` (the parameter count `1`) and the main
term `DB.d □ (DB.mk □ B.t)`. This is the shape of `Decidable.decide p inst` in a Lean core where
`Decidable` is a structure. The declarations of the meta-theorem have `npars = 0`; the parameter boxes are
`ParBox.ap` (`vdecide_alpha_par`).
-/

namespace NaturalModel.Struct3.EmitDB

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

/-! ## The block `DB` -/

abbrev dbSig : IndSig :=
  genSigX 0 1 1 (fun _ => 1) (fun _ => 0) 1 (fl1 1) (fun _ => 1) (fun _ => 0)
    (fun _ f => f.elim0) (fun _ f => f.elim0)

/-- `structure DB (p : Prop) where d : B`, over `B`'s head `η`. -/
@[reducible] def dbBlockG {ζ : Sigs} (η : Head ζ (.inductive bSig)) : Inductive ζ dbSig where
  params := #t[.prop]
  indices _ := .nil
  level := .succ .zero
  ctors _ _ := {
    ordinary := fun f => match f with
      | ⟨0, _⟩ => ⟨mB η, .succ .zero⟩
    recursive f := Fin.elim0 f
    targetIndices i := Fin.elim0 i }

@[simp] theorem dbBlockG_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) (η : Head ζ₁ (.inductive bSig)) :
    (dbBlockG η).map pre = dbBlockG (η.map pre) := by
  dsimp [Inductive.map]
  congr
  funext s c
  refine Fin.cases ?_ (fun i => Fin.elim0 i) s
  refine Fin.cases ?_ (fun i => Fin.elim0 i) c
  dsimp [Ctor.map, Field.map]
  congr
  · funext f
    refine Fin.cases ?_ (fun i => Fin.elim0 i) f
    simp [mB]
  · funext i; exact Fin.elim0 i
  · funext i; exact Fin.elim0 i

abbrev dbBlock : Inductive ζ1 dbSig := dbBlockG ηB1

theorem dbBlock_wf : InductiveWF E1 dbBlock :=
  ⟨.snoc .nil ⟨_, trivial, .sortDF⟩,
    fun _ => .nil,
    fun _ _ => {
      ordinary := fun f => match f with
        | ⟨0, _⟩ => ⟨indB_typed hb1, by first | exact Or.inl rfl | exact Or.inr fun ν => by simp⟩
      recursive f := Fin.elim0 f
      targetIndices i := Fin.elim0 i }⟩

theorem dbSig_ne : dbSig ≠ bSig := fun h => by
  have := congrArg SK.GP.recShape h; simp [SK.GP.recShape] at this

abbrev ζ2 : Sigs := ζ1.snoc (.inductive dbSig)
def E2 : Env ζ2 := E1.snoc (.inductive dbBlock)
abbrev ηB2 : Head ζ2 (.inductive bSig) := .there .here
abbrev ηDB2 : Head ζ2 (.inductive dbSig) := .here

theorem hb2 : (E2.get ηB2).block = bBlock := by simp! [E2, E1, Env.get, Entry.block]
theorem hdb2 : (E2.get ηDB2).block = dbBlockG ηB2 := by simp! [E2, Env.get, Entry.block]
theorem wf2 : EnvWF E2 := .snoc (.snoc .nil (.inductive (EraseProof.Test.NV1.bBlock_wf _)))
  (.inductive dbBlock_wf)

/-! ## The λ□ declarations (without parameters) -/

def iidDB : InductiveId := ⟨mutualBlockKername [`DB], 0⟩
def knDBd : Kername := toKername `DB.d

def bodyDB : OneInductiveBody :=
  bodyGN (Erasure.nameToString `DB) 1 (fun _ => Erasure.nameToString `DB.mk) (fun _ => 1)

/-- The λ□ body of `DB.d` in the declarations without parameters. -/
def sDBd : LBTerm := .lambda .anon (.lambda .anon (.proj ⟨iidDB, 0, 0⟩ (.bvar 0)))

def lenvDB : GlobalDeclarations :=
  [(mutualBlockKername [`B], .inductiveDecl ⟨.finite, 0, [bodyB]⟩),
    (knDBd, .constantDecl ⟨some sDBd⟩),
    (mutualBlockKername [`DB], .inductiveDecl ⟨.finite, 0, [bodyDB]⟩)]

def ρDB : RParams := ⟨defaultFlags, lenvDB, fun _ _ => .box, fun _ _ => .box⟩

theorem gDB : GEnvC ρDB iidDB 1 (fun c => (fun _ => 1) c + (fun _ => 0) c) :=
  ⟨⟨rfl, Erasure.nameToString `DB, fun _ => Erasure.nameToString `DB.mk, rfl⟩⟩

theorem bEnvDB : BEnv ρDB := ⟨rfl, rfl, rfl⟩

theorem lenvClosedDB : LenvClosed ρDB.lenv := by
  intro kn cb b h hb
  unfold lookupConst at h
  split at h
  · rename_i cb' heq
    have hm := List.mem_of_find?_eq_some heq
    simp only [ρDB, lenvDB, List.mem_cons, List.mem_nil_iff, or_false] at hm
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

theorem hnpDB : ∀ p, indIsPropAndPars ρDB.lenv iidDB ≠ some (true, p) := by
  intro p h
  have : indIsPropAndPars ρDB.lenv iidDB = some (false, 0) := by decide +kernel
  rw [this] at h
  simp at h

def bDB : GBlk ρDB where
  ζ := ζ1
  nl := 0
  np := 1
  ns := 1
  Ns _ := 1
  ni _ := 0
  N := 1
  fl := fl1 1
  k _ := 1
  j _ := 0
  ar _ f := f.elim0
  tg _ f := f.elim0
  iid := iidDB
  genv := gDB
  I := dbBlock

def LDB : List (GBlk ρDB) := [bDB]

theorem lokDB : LOK LDB where
  pw := List.pairwise_singleton _ _
  neB := by
    simp only [LDB, List.mem_singleton]
    rintro b rfl
    exact dbSig_ne

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

noncomputable abbrev HDB1 : HeadSem ζ1 (MR hm hi ρDB) :=
  (HeadSem.trivial .nil _).snoc ((IndL hm hi LDB).sem Env.nil (HeadSem.trivial .nil _) bBlock)
noncomputable abbrev HDB2 : HeadSem ζ2 (MR hm hi ρDB) :=
  (HDB1 hm hi).snoc ((IndL hm hi LDB).sem E1 (HDB1 hm hi) dbBlock)

abbrev EpDB2 : ErParams ζ2 :=
  ProjRec.EpSnocPR (N := 1) (EpSnocB Ep0) iidDB (fun _ => 1) 1 (fun _ c => c)

theorem asmDB2 : Asm hm hi LDB E2 (HDB2 hm hi) EpDB2 := by
  have a1 : Asm hm hi LDB E1 (HDB1 hm hi) (EpSnocB Ep0) :=
    (Asm.nil Ep0).snocB hm hi (closed_nil Ep0)
  exact ProjRec.Asm.snocPR hm hi bDB (by simp [LDB]) (fun _ i => i.elim0) (fun _ => rfl) 1
    (fun _ => rfl) lenvClosedDB hnpDB a1 (EpSnocB_closed (closed_nil Ep0)) rfl dbBlock rfl
    dbBlock_wf (fun _ => 0) (fun _ => rfl) (law1 1) (fun _ c => c) (fun _ _ => rfl)

/-! ## Terms of `DB` -/

section Terms
variable {n : Nat} {Γ : Ctx ζ2 0 0 n}

/-- `DB a`. -/
def mDB {n : Nat} (a : Expr ζ2 0 n) : Expr ζ2 0 n := .ind ηDB2 0 Fin.elim0 ![a] Fin.elim0
/-- `DB.mk (p := a) d`. -/
def mkDB {n : Nat} (a d : Expr ζ2 0 n) : Expr ζ2 0 n :=
  .ctor ηDB2 0 0 Fin.elim0 ![a] ![d] Fin.elim0

theorem hB2 : E2[Γ] ⊢ mB ηB2 : .sort (.succ .zero) := indB_typed hb2

theorem mDB_typed {a : Expr ζ2 0 n} (ha : E2[Γ] ⊢ a : .prop) : E2[Γ] ⊢ mDB a : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := E2) (Γ := Γ) (η := ηDB2) (s := 0) (ls := Fin.elim0)
    (ps₁ := ![a]) (ps₂ := ![a]) (is₁ := Fin.elim0) (is₂ := Fin.elim0)
    (fun p => by fin_cases p; rw [hdb2]; simpa [Inductive.paramType] using ha)
    (fun i => Fin.elim0 i)
  rw [hdb2] at h
  simpa [mDB] using h

theorem mkDB_typed {a d : Expr ζ2 0 n} (ha : E2[Γ] ⊢ a : .prop) (hd : E2[Γ] ⊢ d : mB ηB2) :
    E2[Γ] ⊢ mkDB a d : mDB a := by
  have h := Defeq.ctorDF (E := E2) (Γ := Γ) (η := ηDB2) (s := 0) (c := 0) (ls := Fin.elim0)
    (ps₁ := ![a]) (ps₂ := ![a]) (fds₁ := ![d]) (fds₂ := ![d])
    (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
    (fieldLevels := ![.succ .zero]) (recFieldLevels := fun f => Fin.elim0 f)
    (fun p => by fin_cases p; rw [hdb2]; simpa [Inductive.paramType] using ha)
    (fun f => by
      fin_cases f; rw [hdb2]
      simp [Expr.subst, mB]
      exact EraseProof.Test.NV1.typed_of_eq hd (by
        unfold mB; congr 1 <;> funext i <;> exact i.elim0))
    (fun f => Fin.elim0 f)
    (fun f => by
      fin_cases f; rw [hdb2]
      simp [Ctor.ordinaryFieldExpr, Expr.subst]; exact indB_typed hb2)
    (fun f => Fin.elim0 f)
    (by
      have := mDB_typed ha
      rw [hdb2]
      convert this using 2
      all_goals first
        | rfl
        | (unfold mDB; congr 1; funext i; exact i.elim0)
        | simp)
  unfold mkDB mDB
  convert h using 2

end Terms

/-! ## The definition `DB.d` -/

section Def
variable {n : Nat} {Γ : Ctx ζ2 0 0 n}

theorem mB_inst2 (a : Expr ζ2 0 n) : (mB ηB2 : Expr ζ2 0 (n + 1)).inst a = mB ηB2 := by
  unfold mB; simp only [Expr.inst, Expr.subst]; congr 1 <;> funext i <;> exact i.elim0

theorem caseFnType_DB (ps : Fin 1 → Expr ζ2 0 n) (ms : Fin 1 → Expr ζ2 0 n) :
    (E2.get ηDB2).block.caseFnType ηDB2 Fin.elim0 ps ms 0 0 =
      .forallE (mB ηB2) (.app (ms 0).wk
        (.ctor ηDB2 0 0 Fin.elim0 (fun i => (ps i).wk) (fun f => .var (Fin.natAdd n f)) Fin.elim0)) := by
  rw [hdb2]
  nvsimp [Inductive.caseFnType, Inductive.caseType, Ctx.pi, Tele.foldr, Inductive.motiveResult,
    Expr.apps_zero, CtorSig.fieldParams, Expr.boundVars, Expr.applyBound, Expr.wkN, funext_iff,
    Ctor.ordinaryTeleAux, CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive,
    Ctx.substN, InstLevel.inst, Tele.snoc, Ctor.ordinaryTele, Ctx.instL, CtorSig.fieldOrdinary,
    CtorSig.fieldRecursive, mB]

theorem motiveType_DB {l : Level 0} (ps : Fin 1 → Expr ζ2 0 n) :
    (E2.get ηDB2).block.motiveType ηDB2 Fin.elim0 ps l 0 =
      .forallE (.ind ηDB2 0 Fin.elim0 ps Fin.elim0) (.sort l) := by
  rw [hdb2]
  simp! [Inductive.motiveType, Inductive.motiveTele, Ctx.pi, Inductive.indexTele]

end Def

abbrev Γp : Ctx ζ2 0 0 1 := #t[.prop]
abbrev Γ2 : Ctx ζ2 0 0 2 := #t[.prop, mDB #0]

theorem hΓp : E2[Γp] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
theorem hp1 : E2[Γp] ⊢ (#0 : Expr ζ2 0 1) : .prop :=
  EraseProof.Test.NV1.var_of_get hΓp ⟨0, by decide⟩ (by simp [Ctx.get, Expr.wk, Expr.rename])
theorem hΓ2 : E2[Γ2] ⊢ ok := .snoc hΓp ⟨_, mDB_typed hp1⟩
theorem hp2 : E2[Γ2] ⊢ (#0 : Expr ζ2 0 2) : .prop :=
  EraseProof.Test.NV1.var_of_get hΓ2 ⟨0, by decide⟩ (by simp [Ctx.get, Expr.wk, Expr.rename])
theorem hself2 : E2[Γ2] ⊢ (#1 : Expr ζ2 0 2) : mDB #0 :=
  EraseProof.Test.NV1.var_of_get hΓ2 ⟨1, by decide⟩
    (by simp [Ctx.get, mDB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff, Fin.forall_fin_one])

/-- `fun _ : DB p => B`, under `p` and `self`. -/
def motDB : Expr ζ2 0 2 := .lam (mDB #0) (mB ηB2)
/-- `fun d => d`, under `p` and `self`. -/
def minDB : Expr ζ2 0 2 := .lam (mB ηB2) (.var ⟨2, by decide⟩)
/-- `DB.rec (motive := fun _ => B) (fun d => d) self`, under `p` and `self`. -/
def recrDB : Expr ζ2 0 2 :=
  .recr ηDB2 0 Fin.elim0 (.succ .zero) ![#0] (fun _ => motDB) (fun _ _ => minDB) Fin.elim0 #1

theorem motDB_beta {n : Nat} {Γ : Ctx ζ2 0 0 n} {p a : Expr ζ2 0 n} (hp : E2[Γ] ⊢ p : .prop)
    (ha : E2[Γ] ⊢ a : mDB p) :
    E2[Γ] ⊢ .app (.lam (mDB p) (mB ηB2)) a ≡ mB ηB2 : .sort (.succ .zero) := by
  have h := Defeq.beta (t := mDB p) (e' := mB ηB2) (t' := .sort (.succ .zero)) (mDB_typed hp)
    .sortDF hB2 ha .sortDF (by rw [mB_inst2]; exact hB2)
  rw [mB_inst2] at h
  exact h

theorem motDB_typed : E2[Γ2] ⊢ motDB : .forallE (mDB #0) (.sort (.succ .zero)) :=
  .lamDF (mDB_typed hp2) .sortDF .sortDF hB2 hB2

theorem minDB_typed : E2[Γ2] ⊢ minDB : .forallE (mB ηB2) (mB ηB2) := by
  have h3 : E2[(Γ2.snoc (mB ηB2) : Ctx ζ2 0 0 3)] ⊢ ok := .snoc hΓ2 ⟨_, hB2⟩
  have hv : E2[(Γ2.snoc (mB ηB2) : Ctx ζ2 0 0 3)] ⊢ .var ⟨2, by decide⟩ : mB ηB2 :=
    EraseProof.Test.NV1.var_of_get h3 ⟨2, by decide⟩
      (by simp [Ctx.get, mB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff])
  exact .lamDF hB2 hB2 hB2 hv hv

theorem minTyDB_defeq :
    E2[Γ2] ⊢ .forallE (mB ηB2) (.app (.lam (mDB #0) (mB ηB2)) (mkDB #0 (.var ⟨2, by decide⟩))) ≡
      .forallE (mB ηB2) (mB ηB2) : .sort (.imax (.succ .zero) (.succ .zero)) := by
  have h3 : E2[(Γ2.snoc (mB ηB2) : Ctx ζ2 0 0 3)] ⊢ ok := .snoc hΓ2 ⟨_, hB2⟩
  have hp3 : E2[(Γ2.snoc (mB ηB2) : Ctx ζ2 0 0 3)] ⊢ (#0 : Expr ζ2 0 3) : .prop :=
    EraseProof.Test.NV1.var_of_get h3 ⟨0, by decide⟩ (by simp [Ctx.get, Expr.wk, Expr.rename])
  have hv : E2[(Γ2.snoc (mB ηB2) : Ctx ζ2 0 0 3)] ⊢ .var ⟨2, by decide⟩ : mB ηB2 :=
    EraseProof.Test.NV1.var_of_get h3 ⟨2, by decide⟩
      (by simp [Ctx.get, mB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff])
  have hβ := motDB_beta hp3 (mkDB_typed hp3 hv)
  exact .forallEDF hB2 hβ hβ

theorem recrDB_typed : E2[Γ2] ⊢ recrDB : mB ηB2 := by
  have h := Defeq.recrDF (E := E2) (Γ := Γ2) (η := ηDB2) (s := 0) (ls := Fin.elim0)
    (l := .succ .zero) (ps₁ := ![#0]) (ps₂ := ![#0]) (ms₁ := fun _ => motDB)
    (ms₂ := fun _ => motDB) (mins₁ := fun _ _ => minDB) (mins₂ := fun _ _ => minDB)
    (is₁ := Fin.elim0) (is₂ := Fin.elim0) (maj₁ := #1) (maj₂ := #1)
    (by rw [hdb2]; exact Or.inl (Or.inr fun ν => by
      simp only [Level.one, Level.eval_succ, Level.eval_zero]
      exact Nat.one_le_iff_ne_zero.mpr fun h => by simp at h))
    (fun p => by fin_cases p; rw [hdb2]; simpa [Inductive.paramType] using hp2) ?_ ?_
    (fun i => Fin.elim0 i) (by simpa [mDB] using hself2) ?_
  · have h' := EraseProof.Test.NV1.typed_of_eq h (T' := .app motDB #1) (by
      simp only [Metalean.Inductive.motiveResult, Expr.apps_zero])
    exact .defeqDF (motDB_beta hp2 hself2) h'
  · intro s; obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [motiveType_DB]
    simpa [mDB] using motDB_typed
  · intro s c; obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain rfl : c = 0 := Subsingleton.elim _ _
    rw [caseFnType_DB]
    refine EraseProof.Test.NV1.typed_of_eq (.defeqDF minTyDB_defeq.symm minDB_typed) ?_
    simp [motDB, mDB, mB, mkDB, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff, Fin.forall_fin_one]
  · exact .appDF (mDB_typed hp2) .sortDF motDB_typed hself2 .sortDF

/-- `DB.d`'s value `fun p self => DB.rec (fun d => d) self` and type `(p : Prop) → DB p → B`. -/
def bodyDBd : Expr ζ2 0 0 := .lam .prop (.lam (mDB #0) recrDB)
def tyDBd : Expr ζ2 0 0 := .forallE .prop (.forallE (mDB #0) (mB ηB2))

theorem bodyDBd_typed : E2[.nil] ⊢ bodyDBd : tyDBd :=
  .lamDF .sortDF (.forallEDF (mDB_typed hp1) hB2 hB2) (.forallEDF (mDB_typed hp1) hB2 hB2)
    (.lamDF (mDB_typed hp1) hB2 hB2 recrDB_typed recrDB_typed)
    (.lamDF (mDB_typed hp1) hB2 hB2 recrDB_typed recrDB_typed)

abbrev ζ3 : Sigs := ζ2.snoc (.const .def 0)
def E3 : Env ζ3 := E2.snoc (.def tyDBd bodyDBd)
theorem wf3 : EnvWF E3 :=
  .snoc wf2 (.def ⟨_, .forallEDF .sortDF (.forallEDF (mDB_typed hp1) hB2 hB2)
    (.forallEDF (mDB_typed hp1) hB2 hB2)⟩ bodyDBd_typed)


/-! ## The program -/

abbrev ηB3 : Head ζ3 (.inductive bSig) := .there (.there .here)
abbrev ηDB3 : Head ζ3 (.inductive dbSig) := .there .here
theorem hb3 : (E3.get ηB3).block = bBlock := by simp! [E3, E2, E1, Env.get, Entry.block]
theorem hdb3 : (E3.get ηDB3).block = dbBlockG ηB3 := by simp! [E3, E2, Env.get, Entry.block]

section Terms3
variable {n : Nat} {Γ : Ctx ζ3 0 0 n}

/-- `DB a`. -/
def mDB3 {n : Nat} (a : Expr ζ3 0 n) : Expr ζ3 0 n := .ind ηDB3 0 Fin.elim0 ![a] Fin.elim0
/-- `DB.mk (p := a) d`. -/
def mkDB3 {n : Nat} (a d : Expr ζ3 0 n) : Expr ζ3 0 n :=
  .ctor ηDB3 0 0 Fin.elim0 ![a] ![d] Fin.elim0

theorem hB3 : E3[Γ] ⊢ mB ηB3 : .sort (.succ .zero) := indB_typed hb3

theorem mDB3_typed {a : Expr ζ3 0 n} (ha : E3[Γ] ⊢ a : .prop) : E3[Γ] ⊢ mDB3 a : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := E3) (Γ := Γ) (η := ηDB3) (s := 0) (ls := Fin.elim0)
    (ps₁ := ![a]) (ps₂ := ![a]) (is₁ := Fin.elim0) (is₂ := Fin.elim0)
    (fun p => by fin_cases p; rw [hdb3]; simpa [Inductive.paramType] using ha)
    (fun i => Fin.elim0 i)
  rw [hdb3] at h
  simpa [mDB3] using h

theorem mkDB3_typed {a d : Expr ζ3 0 n} (ha : E3[Γ] ⊢ a : .prop) (hd : E3[Γ] ⊢ d : mB ηB3) :
    E3[Γ] ⊢ mkDB3 a d : mDB3 a := by
  have h := Defeq.ctorDF (E := E3) (Γ := Γ) (η := ηDB3) (s := 0) (c := 0) (ls := Fin.elim0)
    (ps₁ := ![a]) (ps₂ := ![a]) (fds₁ := ![d]) (fds₂ := ![d])
    (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
    (fieldLevels := ![.succ .zero]) (recFieldLevels := fun f => Fin.elim0 f)
    (fun p => by fin_cases p; rw [hdb3]; simpa [Inductive.paramType] using ha)
    (fun f => by
      fin_cases f; rw [hdb3]
      simp [Expr.subst, mB]
      exact EraseProof.Test.NV1.typed_of_eq hd (by
        unfold mB; congr 1 <;> funext i <;> exact i.elim0))
    (fun f => Fin.elim0 f)
    (fun f => by
      fin_cases f; rw [hdb3]
      simp [Ctor.ordinaryFieldExpr, Expr.subst]; exact indB_typed hb3)
    (fun f => Fin.elim0 f)
    (by
      have := mDB3_typed ha
      rw [hdb3]
      convert this using 2
      all_goals first
        | rfl
        | (unfold mDB3; congr 1; funext i; exact i.elim0)
        | simp)
  unfold mkDB3 mDB3
  convert h using 2

end Terms3

theorem mB_inst3 {n : Nat} (a : Expr ζ3 0 n) : (mB ηB3 : Expr ζ3 0 (n + 1)).inst a = mB ηB3 := by
  unfold mB; simp only [Expr.inst, Expr.subst]; congr 1 <;> funext i <;> exact i.elim0

/-- The proposition `∀ q : Prop, q`. -/
def pAll : Expr ζ3 0 0 := .forallE .prop #0

theorem pAll_typed : E3[.nil] ⊢ pAll : .prop := by
  have h1 : E3[(#t[.prop] : Ctx ζ3 0 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  have hv : E3[(#t[.prop] : Ctx ζ3 0 0 1)] ⊢ (#0 : Expr ζ3 0 1) : .prop :=
    EraseProof.Test.NV1.var_of_get h1 ⟨0, by decide⟩ (by simp [Ctx.get, Expr.wk, Expr.rename])
  have h := Defeq.forallEDF (E := E3) (Γ := .nil) .sortDF hv hv
  rw [Level.imax_zero] at h
  exact h

theorem constDB_typed : E3[(.nil : Ctx ζ3 0 0 0)] ⊢ (.const .here Fin.elim0 : Expr ζ3 0 0) :
    .forallE .prop (.forallE (mDB3 #0) (mB ηB3)) :=
  EraseProof.Test.NV1.const_typed wf3 .here Fin.elim0
    (by
      simp! [E3, Env.get, Entry.constType, tyDBd, mDB, mDB3, mB]
      funext i; fin_cases i; rfl)

/-- `DB.d pAll` and the program `DB.d (DB.mk (p := pAll) B.t)`. -/
def cP : Expr ζ3 0 0 := .app (.const .here Fin.elim0) pAll
def tDB : Expr ζ3 0 0 := .app cP (mkDB3 pAll (mT ηB3))

theorem cP_typed : E3[.nil] ⊢ cP : .forallE (mDB3 pAll) (mB ηB3) := by
  have hcod : E3[(#t[.prop] : Ctx ζ3 0 0 1)] ⊢ .forallE (mDB3 #0) (mB ηB3) :
      .sort (.imax (.succ .zero) (.succ .zero)) := by
    have h1 : E3[(#t[.prop] : Ctx ζ3 0 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
    have hv : E3[(#t[.prop] : Ctx ζ3 0 0 1)] ⊢ (#0 : Expr ζ3 0 1) : .prop :=
      EraseProof.Test.NV1.var_of_get h1 ⟨0, by decide⟩ (by simp [Ctx.get, Expr.wk, Expr.rename])
    exact .forallEDF (mDB3_typed hv) hB3 hB3
  have hinst : E3[.nil] ⊢ (Expr.forallE (mDB3 #0) (mB ηB3) : Expr ζ3 0 1).inst pAll ≡
      (Expr.forallE (mDB3 #0) (mB ηB3) : Expr ζ3 0 1).inst pAll :
      .sort (.imax (.succ .zero) (.succ .zero)) := by
    have e : (Expr.forallE (mDB3 #0) (mB ηB3) : Expr ζ3 0 1).inst pAll =
        .forallE (mDB3 pAll) (mB ηB3) := by
      simp [Expr.inst, Expr.subst, mDB3, mB, funext_iff]
      first | rfl | simp [Subst.extend] | (funext i; fin_cases i; rfl)
    rw [e]
    exact .forallEDF (mDB3_typed pAll_typed) hB3 hB3
  have h := Defeq.appDF .sortDF hcod constDB_typed pAll_typed hinst
  exact EraseProof.Test.NV1.typed_of_eq h (by
    simp [Expr.inst, Expr.subst, mDB3, mB, funext_iff]
    first | rfl | simp [Subst.extend] | (funext i; fin_cases i; rfl))

theorem tDB_typed : E3[.nil] ⊢ tDB : mB ηB3 := by
  have ha : E3[(.nil : Ctx ζ3 0 0 0)] ⊢ mkDB3 pAll (mT ηB3) : mDB3 pAll :=
    mkDB3_typed pAll_typed (EraseProof.Test.NV1.ctorB_typed hb3)
  have h := Defeq.appDF (mDB3_typed pAll_typed) hB3 cP_typed ha (by rw [mB_inst3]; exact hB3)
  exact EraseProof.Test.NV1.typed_of_eq h (mB_inst3 _)

/-! ## `DB.d` as a λ□ constant, and the bridge with parameter boxes -/

open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)

theorem bodyDBd_frag : InFrag bodyDBd := ⟨fun _ _ => trivial, trivial⟩

/-- **The erasure of `DB.d`'s value is the projection** (kernel). -/
theorem erS_bodyDBd : erS EpDB2 (pfL E2) Ctx.nil bodyDBd = sDBd := by
  rw [← erSS_eq EpDB2 (pfL E2) bodyDBd .nil bodyDBd_frag]
  exact lbEqB_sound (by decide +kernel)

def A2 : Allow ζ2 := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩
def A3 : Allow ζ3 := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩

noncomputable abbrev HDB3 : HeadSem ζ3 (MR hm hi ρDB) :=
  (HDB2 hm hi).snoc (defSem E2 (MR hm hi ρDB) (HDB2 hm hi) bodyDBd)

abbrev EpDB3 : ErParams ζ3 := PropAx.EpSnoc (sig := .const .def 0) EpDB2 (.const knDBd)

/-- **`B`, `DB` (`Asm.snocPR`), `DB.d` erased to the λ□ constant `DB.d`** (`Asm.defnK`). -/
theorem asmDB3 : Asm hm hi LDB E3 (HDB3 hm hi) EpDB3 :=
  (asmDB2 hm hi).defnK wf3 bodyDBd_frag A2
    (ListProp.uses_all _ A2 (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _) knDBd (by rw [erS_bodyDBd]; rfl)

/-- The parameter counts of the emitted blocks: one for `DB`. -/
def npDB (kn : Kername) : Nat := if kn == mutualBlockKername [`DB] then 1 else 0

/-- The evaluation parameters over the declarations with the parameters. -/
def ρDBE : RParams := ⟨defaultFlags, ParBox.mapLenv npDB lenvDB, fun _ _ => .box, fun _ _ => .box⟩

theorem tDB_frag : InFrag tDB :=
  ⟨⟨trivial, trivial⟩, fun f => by fin_cases f; exact ⟨fun f => f.elim0, fun f => f.elim0⟩,
    fun f => f.elim0⟩

/-- The erasure of the program, unfolded at the nodes where `pfL` does not reduce. -/
theorem erS_tDB : erS EpDB3 (pfL E3) Ctx.nil tDB =
    .app (.app (.const knDBd) .box) (erSS EpDB3 (pfL E3) Ctx.nil (mkDB3 pAll (mT ηB3) : Expr ζ3 0 0)) := by
  have hp1 : pfL E3 Ctx.nil tDB = false := by
    simpa using ((pfL_ok wf3) _ _ _ _ .nil tDB_typed (indB_typed hb3)).not.2 (by simp)
  have hp2 : pfL E3 Ctx.nil cP = false := by
    simpa using ((pfL_ok wf3) _ _ _ _ .nil cP_typed
      (.forallEDF (mDB3_typed pAll_typed) hB3 hB3)).not.2 (by simp [Nat.imax])
  have hp3 : pfL E3 Ctx.nil (.const .here Fin.elim0 : Expr ζ3 0 0) = false := by
    have h1 : E3[(#t[.prop] : Ctx ζ3 0 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
    have hv : E3[(#t[.prop] : Ctx ζ3 0 0 1)] ⊢ (#0 : Expr ζ3 0 1) : .prop :=
      EraseProof.Test.NV1.var_of_get h1 ⟨0, by decide⟩ (by simp [Ctx.get, Expr.wk])
    simpa using ((pfL_ok wf3) _ _ _ _ .nil constDB_typed
      (.forallEDF .sortDF (.forallEDF (mDB3_typed hv) hB3 hB3)
        (.forallEDF (mDB3_typed hv) hB3 hB3))).not.2 (by simp [Nat.imax])
  have hfa : InFrag (mkDB3 pAll (mT ηB3) : Expr ζ3 0 0) := by
    unfold mkDB3
    exact ⟨fun f => by fin_cases f; exact ⟨fun f => f.elim0, fun f => f.elim0⟩, fun f => f.elim0⟩
  unfold tDB at hp1 ⊢
  rw [NaturalModel.Struct3.erS]
  change NaturalModel.Struct3.boxIf (pfL E3) Ctx.nil _
    (.app (erS EpDB3 (pfL E3) Ctx.nil cP) (erS EpDB3 (pfL E3) Ctx.nil (mkDB3 pAll (mT ηB3)))) = _
  rw [NaturalModel.Struct3.boxIf_of_not hp1, ← erSS_eq EpDB3 (pfL E3) _ .nil hfa]
  unfold cP at hp2 ⊢
  rw [NaturalModel.Struct3.erS]
  change (.app (NaturalModel.Struct3.boxIf (pfL E3)
    Ctx.nil _ (.app (erS EpDB3 (pfL E3) Ctx.nil (.const .here Fin.elim0))
      (erS EpDB3 (pfL E3) Ctx.nil pAll))) _ : LBTerm) = _
  rw [NaturalModel.Struct3.boxIf_of_not hp2]
  rw [NaturalModel.Struct3.erS]
  change (.app (.app (NaturalModel.Struct3.boxIf
    (pfL E3) Ctx.nil _ (EpDB3.cst .here)) (erS EpDB3 (pfL E3) Ctx.nil pAll)) _ : LBTerm) = _
  rw [NaturalModel.Struct3.boxIf_of_not hp3]
  have hpa : erS EpDB3 (pfL E3) Ctx.nil pAll = .box := by unfold pAll; rw [NaturalModel.Struct3.erS]
  rw [hpa]
  rfl

/-- **The main term `#erase` emits is the erasure `erS` with the parameters as boxes, up to binder
names** (kernel). -/
theorem alphaDB : Anon.an DBRun.tbDB = Anon.an (ParBox.ap npDB (erS EpDB3 (pfL E3) Ctx.nil tDB)) := by
  rw [erS_tDB]
  exact lbEqB_sound (by decide +kernel)


/-- **The body `#erase` emits for `DB.d` is the erasure with the parameter count, up to binder names.** -/
theorem alphaBodyDB : Anon.an DBRun.bodyDBdE = Anon.an (ParBox.ap npDB sDBd) := by
  exact lbEqB_sound (by decide +kernel)

/-- The run of the emitted main term in the declarations with the parameters (kernel). -/
theorem hevDB : Ev ρDBE DBRun.tbDB (.construct iidB 1 List.nil) := by
  refine NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) (ListProp.eq_of_isCtorVal ?_)
  decide +kernel

/-- The run of the emitted main term in the emitted declarations (kernel). -/
theorem hevDBE : LBEval defaultFlags DBRun.lenvDBE DBRun.tbDB (.construct iidB 1 List.nil) := by
  refine NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) (ListProp.eq_of_isCtorVal ?_)
  decide +kernel

theorem HSDB3 : HeadSound E3 (MR hm hi ρDB) (HDB3 hm hi) ν0 :=
  have h := (asmDB3 hm hi).inv hm hi lokDB bEnvDB
  headSound_of_ok h.1 (h.2.1.ok h.1) ν0

/-- **The meta-theorem at a projection of a structure with a parameter, erased to a λ□
constant** (the shape of `Decidable.decide p inst`): the run of the eraser (kernel), the emitted
main term and the body of `DB.d` equal to the erasures `erS` with the parameters as boxes, up to
binder names (the declarations differ further only in `DB`'s projection names), the runs of the
emitted term, and `⟦DB.d (DB.mk B.t)⟧ = ⟦B.t⟧` (`vdecide_alpha_par`). -/
theorem vdecide_db_joint :
    Erasure.eraseEntry DBRun.view DBRun.cfg DBRun.e = pure (.untyped DBRun.lenvDBE (some DBRun.tbDB), []) ∧
    Anon.an DBRun.tbDB = Anon.an (ParBox.ap npDB (erS EpDB3 (pfL E3) Ctx.nil tDB)) ∧
    Anon.an DBRun.bodyDBdE = Anon.an (ParBox.ap npDB sDBd) ∧
    LBEval defaultFlags DBRun.lenvDBE DBRun.tbDB (.construct iidB 1 List.nil) ∧
    den E3 (MR hm hi ρDB) (HDB3 hm hi) ν0 Ctx.nil tDB Fin.elim0 =
      den E3 (MR hm hi ρDB) (HDB3 hm hi) ν0 Ctx.nil (mT ηB3) Fin.elim0 :=
  ⟨DBRun.hrun, alphaDB, alphaBodyDB, hevDBE,
    EmitAlpha.vdecide_alpha_par hm hi lokDB bEnvDB (asmDB3 hm hi) A3 npDB (ρE := ρDBE) rfl rfl
      tDB_typed tDB_frag
      (ListProp.uses_all _ A3 (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
        (fun _ => trivial) _ _)
      (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρDB wf3 (HSDB3 hm hi) hb3
        (wL_B hm hi lokDB _ _) (fun _ _ _ _ _ _ => rfl))
      alphaDB hevDB⟩

/-- **`EntryCheck.vdecide_entry` at `DB.d`**: the run of the eraser, the run of the emitted main
term and the α-check with the parameter boxes (declarations up to binder and projection names)
in one kernel evaluation. -/
theorem vdecide_db_entry :
    (∃ lenvE tb inl, Erasure.eraseEntry DBRun.view DBRun.cfg DBRun.e =
        pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρDB.fl lenvE tb (.construct iidB 1 List.nil)) ∧
    den E3 (MR hm hi ρDB) (HDB3 hm hi) ν0 Ctx.nil tDB Fin.elim0 =
      den E3 (MR hm hi ρDB) (HDB3 hm hi) ν0 Ctx.nil (mT ηB3) Fin.elim0 :=
  EntryCheck.vdecide_entry hm hi lokDB bEnvDB (asmDB3 hm hi) A3 npDB tDB_typed tDB_frag
    (ListProp.uses_all _ A3 (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρDB wf3 (HSDB3 hm hi) hb3
      (wL_B hm hi lokDB _ _) (fun _ _ _ _ _ _ => rfl))
    erS_tDB 1000 (by decide +kernel)

end NaturalModel.Struct3.EmitDB
