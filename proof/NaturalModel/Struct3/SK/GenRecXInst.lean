import NaturalModel.Struct3.SK.GenRecXEnv
import NaturalModel.Struct3.SK.GenRecMInst
import NaturalModel.Struct3.SK.GenRecAll
import NaturalModel.Struct3.SK.GenPropLarge
import NaturalModel.Struct3.SK.GenRecXHead

/-!
# Blocks with indices through the generic theorems

* The identity type `IdP (A : Type) (a : A) : A → Type | refl : IdP A a a` (`idBlock`): `OCId`,
  `adequacy_Id`.
* `VP (Bt : Type) (bf bt : Bt) : Bt → Type | base : VP bf | step (e : VP bf) : VP bt`
  (`vpBlock`, `V` with the index type and its two values as parameters): a recursive field
  at an index. `OCVP`.
* `VecL (α N : Type) (z : N) (sc : N → N) : N → Type | nil : VecL z
  | cons (n : N) (a : α) (v : VecL n) : VecL (sc n)` (`vecBlock`, `Vec α n` with the index type
  and its constructors as parameters): ordinary fields, a recursive field at an index given by a
  field, a target index computed from a field. `OCVec`.
* `OrP (a b : Prop) : Prop | inl (h : a) | inr (h : b)` (`orBlock`): a block of propositions without
  large elimination, through `OC_prop`. `OCOr`.
* `AndP (a b : Prop) : Prop | intro (ha : a) (hb : b)` (`andBlock`): a propositional block with
  large elimination, through `headOC_propLarge`. `OCAnd`.
* `AndP` followed by `VecL` in one environment (`EAV`): `OCAV`, assembled from the certificates of
  the two heads (`headOC_genX` with `AndP` in the prefix, `headOC_propLarge` moved to the
  extension).

Only the validity of the blocks, their levels and the flat numbering are proved here.
-/

namespace NaturalModel.Struct3.SK.GRI

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP

universe u

/-- One sort with one constructor: `fl s c = c`. -/
def fl1 (N : Nat) (_ : Fin 1) (c : Fin N) : Fin N := c

/-- The flat numbering of a block with one sort. -/
def law1 (N : Nat) : FlatLaw 1 (fun _ => N) N (fl1 N) where
  unfl i := ⟨0, i⟩
  left _ := rfl
  right s c := by
    obtain rfl : s = 0 := Subsingleton.elim _ _
    rfl
  flatten x := by
    simp [List.ofFn_succ]

theorem varGet {ζ : Sigs} {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    (v : Var n) {T : Expr ζ 0 n} (h : Γ.get v = T) : E[Γ] ⊢ .var v : T :=
  h ▸ hΓ.var v

/-! ## The identity type -/

abbrev idSig : IndSig := genSigX 0 2 1 (fun _ => 1) (fun _ => 1) 1 (fl1 1) (fun _ => 0) (fun _ => 0)
  (fun _ _ => 0) (fun _ _ => 0)

/-- `IdP (A : Type) (a : A) : A → Type | refl : IdP A a a`. -/
@[reducible] def idBlock {ζ : Sigs} : Inductive ζ idSig where
  params := #t[.sort (.succ .zero), .var 0]
  indices _ := #t[.var 0]
  level := .succ .zero
  ctors _ _ :=
    { ordinary := fun f => f.elim0
      recursive := fun f => f.elim0
      targetIndices := fun _ => .var 1 }

theorem idBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (idBlock (ζ := ζ)) := by
  have h1 : E[(#t[.sort (.succ .zero)] : Ctx ζ 0 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  have h2 : E[(#t[.sort (.succ .zero), .var 0] : Ctx ζ 0 0 2)] ⊢ ok := .snoc h1 ⟨_, .var .sortDF⟩
  refine ⟨.snoc (.snoc .nil ⟨_, trivial, .sortDF⟩) ⟨_, trivial, .var .sortDF⟩,
    fun _ => .snoc .nil ⟨.succ .zero, trivial, varGet h2 0 rfl⟩, fun _ _ => ⟨fun f => f.elim0,
    fun f => f.elim0, fun i => ?_⟩⟩
  fin_cases i
  exact varGet h2 1 rfl

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **`OpenCasesX` for the identity type from the generic theorem.** -/
theorem OCId : OpenCasesX (ERX (fun {_} => idBlock)) (HRX hm hi (fun {_} => idBlock))
    (SR hm hi (ρG 1 (fun c => (fun _ => 0) c + (fun _ => 0) c))) (EpX iidG (fun _ c => c))
    (canonPf (ERX (fun {_} => idBlock))) ARX :=
  OCX hm hi (fun {_} => idBlock) (idBlock_wf _) (fun _ => 0) (fun _ => rfl) (law1 1)
    (fun _ c => c) (fun _ _ => rfl)

/-- **Adequacy for the identity type** at closed arguments `A`, `a` and index `b`. -/
theorem adequacy_Id {A a b t : Expr (ζX 0 2 1 (fun _ => 1) (fun _ => 1) 1 (fl1 1) (fun _ => 0) (fun _ => 0)
      (fun _ _ => 0) (fun _ _ => 0)) 0 0}
    (hty : (ERX (fun {_} => idBlock))[.nil] ⊢ t : .ind Head.here 0 Fin.elim0 ![A, a] ![b])
    (hu : Uses (canonPf (ERX (fun {_} => idBlock))) ARX Ctx.nil t) :
    (∃ w, Ev (ρG 1 (fun c => (fun _ => 0) c + (fun _ => 0) c))
      (erS (EpX iidG (fun _ c => c)) (canonPf (ERX (fun {_} => idBlock))) Ctx.nil t) w) ∧
      ∀ w, Ev (ρG 1 (fun c => (fun _ => 0) c + (fun _ => 0) c))
          (erS (EpX iidG (fun _ c => c)) (canonPf (ERX (fun {_} => idBlock))) Ctx.nil t) w →
        ∃ tr : Block.Tree Env.nil (MR hm hi (ρG 1 (fun c => (fun _ => 0) c + (fun _ => 0) c)))
            (HeadSem.trivial .nil (MR hm hi (ρG 1 (fun c => (fun _ => 0) c + (fun _ => 0) c))))
            idBlock (fun i => (Fin.elim0 i : Level 0).eval ν0)
            (fun p => den (ERX (fun {_} => idBlock))
              (MR hm hi (ρG 1 (fun c => (fun _ => 0) c + (fun _ => 0) c)))
              (HRX hm hi (fun {_} => idBlock)) ν0 Ctx.nil (![A, a] p) Fin.elim0)
            ⟨0, fun i => den (ERX (fun {_} => idBlock))
              (MR hm hi (ρG 1 (fun c => (fun _ => 0) c + (fun _ => 0) c)))
              (HRX hm hi (fun {_} => idBlock)) ν0 Ctx.nil (![b] i) Fin.elim0⟩,
          RGtX hm hi tr w ∧
          den (ERX (fun {_} => idBlock)) (MR hm hi (ρG 1 (fun c => (fun _ => 0) c + (fun _ => 0) c)))
              (HRX hm hi (fun {_} => idBlock)) ν0 Ctx.nil t Fin.elim0 =
            Block.treeVal Env.nil (MR hm hi (ρG 1 (fun c => (fun _ => 0) c + (fun _ => 0) c)))
              (HeadSem.trivial .nil (MR hm hi (ρG 1 (fun c => (fun _ => 0) c + (fun _ => 0) c))))
              idBlock _ _ (SKG hm hi (WGX hm hi (fun {_} => idBlock))) _ tr :=
  adequacy_X hm hi (fun {_} => idBlock) (idBlock_wf _) (fun _ => 0) (fun _ => rfl) (law1 1)
    (fun _ c => c) (fun _ _ => rfl) hty hu

/-! ## A recursive field at an index -/

abbrev vpSig : IndSig := genSigX 0 3 1 (fun _ => 2) (fun _ => 1) 2 (fl1 2) (fun _ => 0) (fun c => c.val)
  (fun _ _ => 0) (fun _ _ => 0)

/-- `VP (Bt : Type) (bf bt : Bt) : Bt → Type | base : VP bf | step (e : VP bf) : VP bt`. -/
@[reducible] def vpBlock {ζ : Sigs} : Inductive ζ vpSig where
  params := #t[.sort (.succ .zero), .var 0, .var 0]
  indices _ := #t[.var 0]
  level := .succ .zero
  ctors _ c := match c with
    | ⟨0, _⟩ => { ordinary := fun f => f.elim0, recursive := fun f => f.elim0,
                  targetIndices := fun _ => .var 1 }
    | ⟨1, _⟩ => { ordinary := fun f => f.elim0,
                  recursive := fun _ => ⟨.nil, fun _ => .var 1⟩,
                  targetIndices := fun _ => .var 2 }

theorem vpBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (vpBlock (ζ := ζ)) := by
  have h1 : E[(#t[.sort (.succ .zero)] : Ctx ζ 0 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  have h2 : E[(#t[.sort (.succ .zero), .var 0] : Ctx ζ 0 0 2)] ⊢ ok := .snoc h1 ⟨_, .var .sortDF⟩
  have h3 : E[(#t[.sort (.succ .zero), .var 0, .var 0] : Ctx ζ 0 0 3)] ⊢ ok :=
    .snoc h2 ⟨.succ .zero, varGet h2 0 rfl⟩
  refine ⟨.snoc (.snoc (.snoc .nil ⟨_, trivial, .sortDF⟩) ⟨_, trivial, .var .sortDF⟩)
      ⟨.succ .zero, trivial, varGet h2 0 rfl⟩,
    fun _ => .snoc .nil ⟨.succ .zero, trivial, varGet h3 0 rfl⟩, fun s c => ?_⟩
  fin_cases s; fin_cases c
  · exact ⟨fun f => f.elim0, fun f => f.elim0, fun i => by fin_cases i; exact varGet h3 1 rfl⟩
  · refine ⟨fun f => f.elim0, fun f => ⟨.nil, fun i => ?_⟩, fun i => ?_⟩
    · fin_cases i; exact varGet h3 1 rfl
    · fin_cases i; exact varGet h3 2 rfl

/-- **`OpenCasesX` for `VP` from the generic theorem.** -/
theorem OCVP : OpenCasesX (ERX (fun {_} => vpBlock)) (HRX hm hi (fun {_} => vpBlock))
    (SR hm hi (ρG 2 (fun c => (fun _ => 0) c + c.val))) (EpX iidG (fun _ c => c))
    (canonPf (ERX (fun {_} => vpBlock))) ARX :=
  OCX hm hi (fun {_} => vpBlock) (vpBlock_wf _) (fun _ => 0) (fun _ => rfl) (law1 2)
    (fun _ c => c) (fun _ _ => rfl)

/-! ## Vectors -/

abbrev vecSig : IndSig := genSigX 0 4 1 (fun _ => 2) (fun _ => 1) 2 (fl1 2) (fun c => 2 * c.val)
  (fun c => c.val) (fun _ _ => 0) (fun _ _ => 0)

/-- `VecL (α N : Type) (z : N) (sc : N → N) : N → Type | nil : VecL z
| cons (n : N) (a : α) (v : VecL n) : VecL (sc n)`. Variables are de Bruijn levels. -/
@[reducible] def vecBlock {ζ : Sigs} : Inductive ζ vecSig where
  params := #t[.sort (.succ .zero), .sort (.succ .zero), .var 1, .forallE (.var 1) (.var 1)]
  indices _ := #t[.var 1]
  level := .succ .zero
  ctors _ c := match c with
    | ⟨0, _⟩ => { ordinary := fun f => f.elim0, recursive := fun f => f.elim0,
                  targetIndices := fun _ => .var 2 }
    | ⟨1, _⟩ => { ordinary := fun f => match f with
                    | ⟨0, _⟩ => ⟨.var 1, .succ .zero⟩
                    | ⟨1, _⟩ => ⟨.var 0, .succ .zero⟩,
                  recursive := fun _ => ⟨.nil, fun _ => .var 4⟩,
                  targetIndices := fun _ => .app (.var 3) (.var 4) }

theorem vecBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (vecBlock (ζ := ζ)) := by
  have h1 : E[(#t[.sort (.succ .zero)] : Ctx ζ 0 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  have h2 : E[(#t[.sort (.succ .zero), .sort (.succ .zero)] : Ctx ζ 0 0 2)] ⊢ ok :=
    .snoc h1 ⟨_, .sortDF⟩
  have h3 : E[(#t[.sort (.succ .zero), .sort (.succ .zero), .var 1] : Ctx ζ 0 0 3)] ⊢ ok :=
    .snoc h2 ⟨.succ .zero, varGet h2 1 rfl⟩
  have h2' : E[(#t[.sort (.succ .zero), .sort (.succ .zero), .var 1] : Ctx ζ 0 0 3)] ⊢
      .var 1 : .sort (.succ .zero) := varGet h3 1 rfl
  have hpi : E[(#t[.sort (.succ .zero), .sort (.succ .zero), .var 1] : Ctx ζ 0 0 3)] ⊢
      .forallE (.var 1) (.var 1) : .sort (.imax (.succ .zero) (.succ .zero)) :=
    .forallEDF h2' (varGet (.snoc h3 ⟨_, h2'⟩) 1 rfl) (varGet (.snoc h3 ⟨_, h2'⟩) 1 rfl)
  have h4 : E[(#t[.sort (.succ .zero), .sort (.succ .zero), .var 1, .forallE (.var 1) (.var 1)] :
      Ctx ζ 0 0 4)] ⊢ ok := .snoc h3 ⟨_, hpi⟩
  have hN4 : E[(#t[.sort (.succ .zero), .sort (.succ .zero), .var 1, .forallE (.var 1) (.var 1)] :
      Ctx ζ 0 0 4)] ⊢ .var 1 : .sort (.succ .zero) := varGet h4 1 rfl
  have h5 : E[(#t[.sort (.succ .zero), .sort (.succ .zero), .var 1, .forallE (.var 1) (.var 1), .var 1] :
      Ctx ζ 0 0 5)] ⊢ ok := .snoc h4 ⟨_, hN4⟩
  have hA5 : E[(#t[.sort (.succ .zero), .sort (.succ .zero), .var 1, .forallE (.var 1) (.var 1), .var 1] :
      Ctx ζ 0 0 5)] ⊢ .var 0 : .sort (.succ .zero) := varGet h5 0 rfl
  have h6 : E[(#t[.sort (.succ .zero), .sort (.succ .zero), .var 1, .forallE (.var 1) (.var 1), .var 1,
      .var 0] : Ctx ζ 0 0 6)] ⊢ ok := .snoc h5 ⟨_, hA5⟩
  have happ := EraseProof.Test.NV1.app_typed (varGet h6 3 rfl) (varGet h6 4 rfl)
  refine ⟨.snoc (.snoc (.snoc (.snoc .nil ⟨_, trivial, .sortDF⟩) ⟨_, trivial, .sortDF⟩)
      ⟨.succ .zero, trivial, varGet h2 1 rfl⟩) ⟨_, trivial, hpi⟩,
    fun _ => .snoc .nil ⟨.succ .zero, trivial, hN4⟩, fun s c => ?_⟩
  fin_cases s; fin_cases c
  · exact ⟨fun f => f.elim0, fun f => f.elim0, fun i => by fin_cases i; exact varGet h4 2 rfl⟩
  · refine ⟨fun f => ?_, fun f => ⟨.nil, fun i => ?_⟩, fun i => ?_⟩
    · fin_cases f
      · exact ⟨hN4, (by first | exact fun ν => by simp | exact Or.inr fun ν => by simp | exact Or.inl rfl)⟩
      · exact ⟨hA5, (by first | exact fun ν => by simp | exact Or.inr fun ν => by simp | exact Or.inl rfl)⟩
    · fin_cases i; exact varGet h6 4 rfl
    · fin_cases i; exact happ

/-- **`OpenCasesX` for `VecL` from the generic theorem.** -/
theorem OCVec : OpenCasesX (ERX (fun {_} => vecBlock)) (HRX hm hi (fun {_} => vecBlock))
    (SR hm hi (ρG 2 (fun c => 2 * c.val + c.val))) (EpX iidG (fun _ c => c))
    (canonPf (ERX (fun {_} => vecBlock))) ARX :=
  OCX hm hi (fun {_} => vecBlock) (vecBlock_wf _) (fun _ => 0) (fun _ => rfl) (law1 2)
    (fun _ c => c) (fun _ _ => rfl)

/-! ## A block of propositions -/

abbrev orSig : IndSig where
  nlevels := 0
  nparams := 2
  nsorts := 1
  nindices _ := 0
  nctors _ := 2
  ctors _ _ :=
    { nfields := 1
      nrecFields := 0
      recursiveArity := Fin.elim0
      recursiveTarget := Fin.elim0 }

/-- `OrP (a b : Prop) : Prop | inl (h : a) | inr (h : b)`. -/
@[reducible] def orBlock {ζ : Sigs} : Inductive ζ orSig where
  params := #t[.sort .zero, .sort .zero]
  indices _ := .nil
  level := .zero
  ctors _ c := match c with
    | ⟨0, _⟩ => { ordinary := fun _ => ⟨.var 0, .zero⟩, recursive := fun f => f.elim0,
                  targetIndices := fun i => i.elim0 }
    | ⟨1, _⟩ => { ordinary := fun _ => ⟨.var 1, .zero⟩, recursive := fun f => f.elim0,
                  targetIndices := fun i => i.elim0 }

theorem orBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (orBlock (ζ := ζ)) := by
  have h1 : E[(#t[.sort .zero] : Ctx ζ 0 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  have h2 : E[(#t[.sort .zero, .sort .zero] : Ctx ζ 0 0 2)] ⊢ ok := .snoc h1 ⟨_, .sortDF⟩
  refine ⟨.snoc (.snoc .nil ⟨_, trivial, .sortDF⟩) ⟨_, trivial, .sortDF⟩, fun _ => .nil,
    fun s c => ?_⟩
  fin_cases s; fin_cases c
  · exact ⟨fun f => by fin_cases f; exact ⟨varGet h2 0 rfl, (by first | exact fun ν => by simp | exact Or.inr fun ν => by simp | exact Or.inl rfl)⟩, fun f => f.elim0,
      fun i => i.elim0⟩
  · exact ⟨fun f => by fin_cases f; exact ⟨varGet h2 1 rfl, (by first | exact fun ν => by simp | exact Or.inr fun ν => by simp | exact Or.inl rfl)⟩, fun f => f.elim0,
      fun i => i.elim0⟩

theorem orBlock_not_subsingleton : ¬ (orBlock (ζ := Sigs.nil)).Subsingleton := fun h => by
  have := h.unique 0 ⟨0, by decide⟩ ⟨1, by decide⟩
  simp at this

/-- The head values of `Env.nil.snoc (.inductive orBlock)`. -/
noncomputable def HOr : HeadSem (Sigs.nil.snoc (.inductive orSig)) (MR hm hi (ρG 1 fun _ => 0)) :=
  (HeadSem.trivial .nil (MR hm hi (ρG 1 fun _ => 0))).snoc (sig := .inductive orSig)
    ((structInterpK (SKG hm hi (fun {_} _ _ {_} _ _ _ _ _ _ => True))).sem Env.nil
      (HeadSem.trivial .nil (MR hm hi (ρG 1 fun _ => 0))) orBlock)

/-- **`OpenCasesX` for `OrP` through `OC_prop`**, for every erasure and every `A`. -/
theorem OCOr (Ep : ErParams (Sigs.nil.snoc (.inductive orSig)))
    (A : Allow (Sigs.nil.snoc (.inductive orSig))) :
    OpenCasesX (Env.nil.snoc (.inductive orBlock)) (HOr hm hi) (SR hm hi (ρG 1 fun _ => 0)) Ep
      (canonPf (Env.nil.snoc (.inductive orBlock))) A :=
  OC_prop (SR hm hi (ρG 1 fun _ => 0)) orBlock (fun _ => rfl) orBlock_not_subsingleton
    (.snoc .nil (.inductive (orBlock_wf _)))
    (headSound_of_ok (.snoc .nil (.inductive (orBlock_wf _)))
      ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
        (kleene.{u} (ρG 1 fun _ => 0)))
        (Ind := structInterpK (SKG hm hi (fun {_} _ _ {_} _ _ _ _ _ _ => True)))).ind.ok
        (.snoc .nil (.inductive (orBlock_wf _)))) ν0) Ep A

/-! ## A propositional block with large elimination -/

abbrev andSig : IndSig := NaturalModel.Struct3.propSigN 0 2 1 (fun _ => 2) (fun _ => 0)

/-- `AndP (a b : Prop) : Prop | intro (ha : a) (hb : b)`. -/
@[reducible] def andBlock {ζ : Sigs} : Inductive ζ andSig where
  params := #t[.sort .zero, .sort .zero]
  indices _ := .nil
  level := .zero
  ctors _ _ :=
    { ordinary := fun f => match f with
        | ⟨0, _⟩ => ⟨.var 0, .zero⟩
        | ⟨1, _⟩ => ⟨.var 1, .zero⟩
      recursive := fun f => f.elim0
      targetIndices := fun i => i.elim0 }

theorem andBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (andBlock (ζ := ζ)) := by
  have h1 : E[(#t[.sort .zero] : Ctx ζ 0 0 1)] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  have h2 : E[(#t[.sort .zero, .sort .zero] : Ctx ζ 0 0 2)] ⊢ ok := .snoc h1 ⟨_, .sortDF⟩
  have h3 : E[(#t[.sort .zero, .sort .zero, .var 0] : Ctx ζ 0 0 3)] ⊢ ok :=
    .snoc h2 ⟨_, varGet h2 0 rfl⟩
  refine ⟨.snoc (.snoc .nil ⟨_, trivial, .sortDF⟩) ⟨_, trivial, .sortDF⟩, fun _ => .nil,
    fun s c => ⟨fun f => ?_, fun f => f.elim0, fun i => i.elim0⟩⟩
  fin_cases f
  · exact ⟨varGet h2 0 rfl, (by first | exact fun ν => by simp | exact Or.inr fun ν => by simp | exact Or.inl rfl)⟩
  · exact ⟨varGet h3 1 rfl, (by first | exact fun ν => by simp | exact Or.inr fun ν => by simp | exact Or.inl rfl)⟩

/-- The head values of `Env.nil.snoc (.inductive andBlock)`. -/
noncomputable def HAnd : HeadSem (Sigs.nil.snoc (.inductive andSig)) (MR hm hi (ρG 1 fun _ => 0)) :=
  (HeadSem.trivial .nil (MR hm hi (ρG 1 fun _ => 0))).snoc (sig := .inductive andSig)
    ((structInterpK (SKG hm hi (fun {_} _ _ {_} _ _ _ _ _ _ => True))).sem Env.nil
      (HeadSem.trivial .nil (MR hm hi (ρG 1 fun _ => 0))) andBlock)

/-- The erasure: the recursor to the minor premise applied to two boxes. -/
def EpAnd : ErParams (Sigs.nil.snoc (.inductive andSig)) where
  cst _ := .box
  ctor _ _ _ _ := .box
  recr _ s xs _ := NaturalModel.Struct3.appBoxes 2 (xs.getD s .box)

/-- **`OpenCasesX` for `AndP` through `headOC_propLarge`**, for every `A`. -/
theorem OCAnd (A : Allow (Sigs.nil.snoc (.inductive andSig))) :
    OpenCasesX (Env.nil.snoc (.inductive andBlock)) (HAnd hm hi) (SR hm hi (ρG 1 fun _ => 0)) EpAnd
      (canonPf (Env.nil.snoc (.inductive andBlock))) A :=
  NaturalModel.Struct3.openCasesX_of_headOC _ (.snoc .nil (.inductive (andBlock_wf _)))
    (headSound_of_ok (.snoc .nil (.inductive (andBlock_wf _)))
      ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
        (kleene.{u} (ρG 1 fun _ => 0)))
        (Ind := structInterpK (SKG hm hi (fun {_} _ _ {_} _ _ _ _ _ _ => True)))).ind.ok
        (.snoc .nil (.inductive (andBlock_wf _)))) ν0)
    (fun θ => by
      cases θ with
      | here =>
        exact NaturalModel.Struct3.SK.headOC_propLarge _ (SKG hm hi (fun {_} _ _ {_} _ _ _ _ _ _ => True))
          andBlock rfl (fun _ f => by fin_cases f <;> rfl) (.snoc .nil (.inductive (andBlock_wf _)))
          (HS0X (ρ := ρG 1 (fun c => (fun _ => 0) c + (fun _ => 0) c)) hm hi) (fun _ _ _ => rfl)
      | there θ => exact nomatch θ) A

/-! ## Two blocks: `AndP`, then `VecL` -/

/-- The relation family of `VecL`. -/
noncomputable abbrev WAV : TreeRelK (MR hm hi (ρG 2 (fun c => 2 * c.val + c.val))) LBTerm :=
  WGX hm hi (fun {_} => vecBlock)

noncomputable abbrev SmAV := SKG hm hi (WAV hm hi)

abbrev EA1 : Env (Sigs.nil.snoc (.inductive andSig)) := Env.nil.snoc (.inductive andBlock)

/-- `AndP`, then `VecL`. -/
abbrev EAV : Env ((Sigs.nil.snoc (.inductive andSig)).snoc (.inductive vecSig)) :=
  EA1.snoc (.inductive vecBlock)

noncomputable abbrev HA1 : HeadSem (Sigs.nil.snoc (.inductive andSig))
    (MR hm hi (ρG 2 (fun c => 2 * c.val + c.val))) :=
  (HeadSem.trivial .nil (MR hm hi (ρG 2 (fun c => 2 * c.val + c.val)))).snoc (sig := .inductive andSig)
    ((structInterpK (SmAV hm hi)).sem Env.nil
      (HeadSem.trivial .nil (MR hm hi (ρG 2 (fun c => 2 * c.val + c.val)))) andBlock)

noncomputable abbrev HAV : HeadSem ((Sigs.nil.snoc (.inductive andSig)).snoc (.inductive vecSig))
    (MR hm hi (ρG 2 (fun c => 2 * c.val + c.val))) :=
  (HA1 hm hi).snoc (sig := .inductive vecSig) ((structInterpK (SmAV hm hi)).sem EA1 (HA1 hm hi) vecBlock)

/-- The erasure of `EAV`: `VecL` as `EpX`, `AndP` as `EpAnd`. -/
def EpAV : ErParams ((Sigs.nil.snoc (.inductive andSig)).snoc (.inductive vecSig)) where
  cst _ := .box
  ctor η _ c args := match η with
    | .here => mkApps (.construct iidG c List.nil) args
    | .there _ => .box
  recr η s xs m := match η with
    | .here => mkApps (.app (recGP 2 (fun c => 2 * c.val) (fun c => c.val) (fun _ _ => 0)) m) xs
    | .there _ => NaturalModel.Struct3.appBoxes 2 (xs.getD s .box)

theorem wfA1 : EnvWF EA1 := .snoc .nil (.inductive (andBlock_wf _))
theorem wfAV : EnvWF EAV := .snoc wfA1 (.inductive (vecBlock_wf _))

theorem HSA1 (ℓ : Nat) (ν : Param ℓ → Nat) :
    HeadSound EA1 (MR hm hi (ρG 2 (fun c => 2 * c.val + c.val))) (HA1 hm hi) ν :=
  headSound_of_ok wfA1 ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
    (kleene.{u} (ρG 2 (fun c => 2 * c.val + c.val)))) (Ind := structInterpK (SmAV hm hi))).ind.ok
    wfA1) ν

theorem HSAV : HeadSound EAV (MR hm hi (ρG 2 (fun c => 2 * c.val + c.val))) (HAV hm hi) ν0 :=
  headSound_of_ok wfAV ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
    (kleene.{u} (ρG 2 (fun c => 2 * c.val + c.val)))) (Ind := structInterpK (SmAV hm hi))).ind.ind.ok
    wfAV) ν0

/-- **`OpenCasesX` for `AndP` followed by `VecL`, from the certificates of the two heads.** -/
theorem OCAV (A : Allow ((Sigs.nil.snoc (.inductive andSig)).snoc (.inductive vecSig))) :
    OpenCasesX EAV (HAV hm hi) (SR hm hi (ρG 2 (fun c => 2 * c.val + c.val))) EpAV (canonPf EAV) A := by
  refine NaturalModel.Struct3.openCasesX_of_headOC _ wfAV (HSAV hm hi) (fun θ => ?_) A
  cases θ with
  | here =>
    exact headOC_genX hm hi (WAV hm hi) vecBlock (fun _ => 0) (fun _ => rfl)
      (fun _ _ _ t v => wGX_iff hm hi (fun {_} => vecBlock) t v)
      (fun us pv x => small_tree_of_wf (SmAV hm hi) wfA1 (vecBlock_wf _) (HSA1 hm hi _ us) rfl pv x)
      wfAV (fun ν => HSA1 hm hi _ ν) (law1 2) (fun _ c => c) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl)
  | there θ =>
    cases θ with
    | here =>
      refine NaturalModel.Struct3.headOC_there _ (HeadSem.extends_snoc _ _)
        (Ep := EpAnd) ⟨(fun η => nomatch η), fun η _ _ _ => ?_, fun η _ _ _ => ?_⟩
        (NaturalModel.Struct3.SK.headOC_propLarge _ (SmAV hm hi) andBlock rfl
          (fun _ f => by fin_cases f <;> rfl) wfA1
          (HS0X (ρ := ρG 2 (fun c => 2 * c.val + c.val)) hm hi) (fun _ _ _ => rfl))
      · cases η with
        | here => rfl
        | there η => exact nomatch η
      · cases η with
        | here => rfl
        | there η => exact nomatch η
    | there θ => exact nomatch θ

end NaturalModel.Struct3.SK.GRI
