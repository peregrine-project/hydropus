import NaturalModel.Struct3.BlockKB
import NaturalModel.Struct3.PropExtProg

open Metalean.OldSet

/-!
# `B` declared after `Eq`, `Iff` and `propext`, with an informative relation

The environment `EQ` of `PropExtProg.lean` (`Eq`, `Iff`, the axiom `propext`, then `B`) in the
assembly tower with the relations chosen with the block (`asmIndK`, the relation family `WFl`:
the enumeration relation on every block whose constructors have no fields). `B` is not declared
first, which the relation of run 1 (`relBI`) required.

* `mK`, `HSK`: a model of `EQ` and `HeadSound`;
* `OCK`: `OpenCases` with the constructors and the recursor of `B` allowed (`real_ctorBK`,
  `real_recrBK` of `BlockKB.lean`);
* `vdecide_propextK`: `⟦(fun (h : propextType) => B.t) propext⟧ = ⟦B.t⟧` from the run of the
  erasure; with the coarse relation of `PropExtProg.lean` only the realizability of the result
  was proved;
* `vdecide_negK`: `⟦B.rec (motive := fun _ => B) B.t B.f B.f⟧ = ⟦B.t⟧`;
* `adequacy_BK`: every closed term of type `B` whose kept nodes are constructors and recursors of
  `B` has an erasure that evaluates, every result is `construct iidB c []`, and the term's value is
  that of the constructor `c`.
-/

namespace NaturalModel.Struct3.PropExtK

open Metalean Metalean.StructSemantics Metalean.ClassicalEnv EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed ev_app_lambda final_box)
open NaturalModel.Struct3.NV0 (ρB final_ctorB)
open NaturalModel.Struct3.VDecideB (MI SI brs0 closednB_brs0 ev_caseB)
open NaturalModel.Struct3.PropExtProg
open NaturalModel.Struct3.BlockBI (motiveType_B caseFnType_B)
open NaturalModel.Struct3.BlockKB

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- The λ□ name of every block: `iidB`. -/
def nmB {M : StructModel.{u}} (_ : BKey M) : InductiveId := iidB

/-- The relation family. -/
abbrev WK : TreeRel (MI hm hi) LBTerm := fun D => WFl ρB nmB D

/-- The block interpretation with relations chosen with the block. -/
noncomputable abbrev IndK : IndInterp (MI hm hi) :=
  asmIndK hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρB)
    (fun D => relP (κ := κ) (WK hm hi) D)

noncomputable def HK1 : HeadSem ζQ1 (MI hm hi) :=
  (HeadSem.trivial .nil (MI hm hi)).snoc (sig := .inductive Eq.sig)
    ((IndK hm hi).sem Env.nil (HeadSem.trivial .nil (MI hm hi)) Eq.block)

noncomputable def HK2 : HeadSem ζQ2 (MI hm hi) :=
  (HK1 hm hi).snoc (sig := .inductive Iff.sig) ((IndK hm hi).sem EQ1 (HK1 hm hi) Iff.block)

noncomputable def HK3 : HeadSem ζQ3 (MI hm hi) :=
  (HK2 hm hi).snoc (sig := .const .axiom 0) (fun _ => none)

/-- The head values of `EQ`. -/
noncomputable def HK : HeadSem ζQ (MI hm hi) :=
  (HK3 hm hi).snoc (sig := .inductive bSig) ((IndK hm hi).sem EQ3 (HK3 hm hi) bBlock)

theorem mK2 : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρB))
    (IndK hm hi) EQ2 (HK2 hm hi) :=
  Models.nil.ind.ind

theorem mK3 : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρB))
    (IndK hm hi) EQ3 (HK3 hm hi) :=
  (mK2 hm hi).val (entry := .axiom (propextType Head.here.there Head.here)) (fun _ => none)
    (by decide) fun us =>
      (propext_valid wfQ2 heq2 hiff2
        ((IndK hm hi).eqValid _ wfQ2 (((mK2 hm hi).ok wfQ2).ind _) heq2)
        ((asmIndK_classical hm hi _ (kleene.{u} ρB) _).iffValid _ wfQ2
          (((mK2 hm hi).ok wfQ2).ind _) hiff2) us).mem_none

/-- **A model of `EQ`**, with relations chosen with the block. -/
theorem mK : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρB))
    (IndK hm hi) EQ (HK hm hi) :=
  (mK3 hm hi).ind

theorem HSK : HeadSound EQ (MI hm hi) (HK hm hi) ν0 :=
  headSound_of_ok wfQ ((mK hm hi).ok wfQ) ν0

theorem hWBK : ∀ us pv xi t v, WK hm hi (DB hm hi ρB EQ3 (HK3 hm hi)) us pv xi t v ↔
    WEnum ρB iidB _ us pv xi t v :=
  wFl_iff ρB nmB (fieldless_B _ _)

theorem hHcK : ∀ s c us pv fv rv, (HK hm hi).ctor ηBQ s c us pv fv rv =
    Block.ctorVal EQ3 (MI hm hi) (HK3 hm hi) bBlock us pv
      (SKB hm hi ρB EQ3 (HK3 hm hi) (WK hm hi)) s c fv rv := fun _ _ _ _ _ _ => rfl

/-- The erasure of the heads: constructors become `construct iidB c args`, recursors the
canonical case analysis. -/
def EpK : ErParams ζQ where
  cst _ := .box
  ctor _ _ c args := .construct iidB c args
  recr _ _ ms m := .case (iidB, 0) m (brs0 ms)

theorem hcK : EpK.Closed where
  cst _ := rfl
  ctor _ _ _ _ args h := NV0.closednL_of args h
  recr _ _ _ _ _ hms hm := by
    simp only [EpK, closedn, Bool.and_eq_true]
    exact ⟨hm, closednB_brs0 _ hms⟩

/-- Constructors and recursor allowed: those of `B`. -/
def okB : ∀ {ι : IndSig}, Head ζQ (.inductive ι) → Prop
  | _, .here => True
  | _, .there _ => False

def AK : Allow ζQ := ⟨fun _ => False, okB, okB, fun _ => False⟩

/-- **`OpenCases` with the constructors and the recursor of `B`.** -/
theorem OCK : OpenCases EQ (HK hm hi) (SI hm hi) EpK (canonPf EQ) AK where
  const ht _ := oc_const_none wfQ (HSK hm hi) (canonPf_ok wfQ) (fun _ h => h) ht
  delta ht ihv := oc_delta_none wfQ (HSK hm hi) (canonPf_ok wfQ) (fun _ h => h) ht ihv
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wfQ (HSK hm hi) (canonPf_ok wfQ) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wfQ (HSK hm hi) (canonPf_ok wfQ) (fun _ h => h)
      (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor := by
    intro n Γ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ _ _ _ _
    cases η with
    | here =>
      exact fun hΓ => by
        obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
        exact ⟨fun _ => real_ctorBK hm hi ρB wfQ (HSK hm hi) hbQ (hWBK hm hi) (hHcK hm hi) hΓ final_ctorB
            (fun _ _ => rfl),
          fun _ => real_ctorBK hm hi ρB wfQ (HSK hm hi) hbQ (hWBK hm hi) (hHcK hm hi) hΓ final_ctorB
            (fun _ _ => rfl)⟩
    | there η => exact oc_ctor_none_at wfQ (HSK hm hi) (canonPf_ok wfQ) (fun h => h) hd
  recr := by
    intro n Γ ι η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj
      hres _ _ ihmins _ ihmaj
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    cases η with
    | here =>
      intro hΓ
      refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
        rcases hu with hp | ⟨-, humins, humaj⟩
      · exact real_pf wfQ (HSK hm hi) (canonPf_ok wfQ) hΓ hd.left hp
      · exact real_recrBK hm hi ρB wfQ (HSK hm hi) hbQ (hWBK hm hi) (hHcK hm hi) (fun hc => ev_caseB hc)
          (fun _ _ _ => rfl)
          hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
          (fun s c => (hmins s c).left) hmaj.left hres.left hd.left
          (fun s c => (hmins s c).left) hmaj.left
          (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
      · exact real_pf wfQ (HSK hm hi) (canonPf_ok wfQ) hΓ hd.right hp
      · exact real_recrBK hm hi ρB wfQ (HSK hm hi) hbQ (hWBK hm hi) (hHcK hm hi) (fun hc => ev_caseB hc)
          (fun _ _ _ => rfl)
          hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
          (fun s c => (hmins s c).left) hmaj.left hres.left hd.symm
          (fun s c => (hmins s c).symm) hmaj.symm
          (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
    | there η => exact oc_recr_none_at wfQ (HSK hm hi) (canonPf_ok wfQ) (fun h => h) hd

/-! ## `propext` in an erased position -/

theorem uses_tPK : Uses (canonPf EQ) AK Ctx.nil tP := by
  unfold tP
  rw [Uses]
  refine Or.inr ⟨?_, ?_⟩
  · rw [Uses]
    refine Or.inr ?_
    unfold mT
    rw [Uses]
    exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
  · rw [Uses]
    exact Or.inl pf_const

theorem tP_eraseK : erS EpK (canonPf EQ) Ctx.nil tP =
    .app (.lambda .anon (.construct iidB 1 List.nil)) .box := by
  have hpa : canonPf EQ Ctx.nil tP = false := by
    simpa using ((canonPf_ok wfQ) _ _ _ _ .nil tP_typed (indB_typed hbQ)).not.2 (by simp)
  have hpl : canonPf EQ Ctx.nil (.lam PT (mT ηBQ)) = false := by
    simpa using ((canonPf_ok wfQ) _ _ _ _ .nil lam_typed
      (.forallEDF propextType_typed (indB_typed hbQ) (indB_typed hbQ))).not.2
        (by simp [Level.eval_imax])
  have hΓ0 : EQ[(Ctx.nil : Ctx ζQ 0 0 0)] ⊢ ok := .nil
  have hΓ : EQ[(Ctx.nil : Ctx ζQ 0 0 0).snoc PT] ⊢ ok := hΓ0.snoc ⟨_, propextType_typed⟩
  have hty : EQ[(Ctx.nil : Ctx ζQ 0 0 0).snoc PT] ⊢ mT ηBQ : .ind ηBQ 0 Fin.elim0 Fin.elim0
      Fin.elim0 := ctorB_typed hbQ
  have hpt : canonPf EQ ((Ctx.nil : Ctx ζQ 0 0 0).snoc PT) (mT ηBQ) = false := by
    simpa using ((canonPf_ok wfQ) _ _ _ _ hΓ hty (indB_typed hbQ)).not.2 (by simp)
  unfold tP at hpa ⊢
  rw [erS_app, boxIf_of_not hpa, erS_lam, boxIf_of_not hpl, erS_of_pf pf_const]
  unfold mT at hpt ⊢
  rw [erS, boxIf_of_not hpt]
  simp [EpK]

theorem tP_evalK : Ev ρB (erS EpK (canonPf EQ) Ctx.nil tP) (.construct iidB 1 List.nil) := by
  rw [tP_eraseK]
  exact (ev_app_lambda ρB (final_box ρB)).2 (final_ctorB 1 (Or.inr rfl)).1

/-- **The meta-theorem on the `propext` program with `B` declared last**: from the run of the
erasure, `⟦tP⟧ = ⟦B.t⟧`. The tower is the only hypothesis. -/
theorem vdecide_propextK :
    den EQ (MI hm hi) (HK hm hi) ν0 Ctx.nil tP Fin.elim0 =
      den EQ (MI hm hi) (HK hm hi) ν0 Ctx.nil (mT ηBQ) Fin.elim0 :=
  vdecide_struct wfQ (HSK hm hi) (canonPf_ok wfQ) hcK (OCK hm hi) tP_typed uses_tPK
    (hfo_BK hm hi ρB wfQ (HSK hm hi) hbQ (hWBK hm hi) (hHcK hm hi)) tP_evalK

/-! ## A program with the recursor -/

/-- The motive `fun _ : B => B`. -/
def motBK : Expr ζQ 0 0 := .lam (mB ηBQ) (mB ηBQ)

/-- The minor premises: `B.t` for `B.f`, `B.f` for `B.t`. -/
def minsBK : (s : Fin bSig.nsorts) → Fin (bSig.nctors s) → Expr ζQ 0 0 :=
  fun _ c => if c.val = 0 then mT ηBQ else mF ηBQ

/-- **The program** `B.rec (motive := fun _ => B) B.t B.f B.f`. -/
def tNK : Expr ζQ 0 0 := .recr ηBQ 0 Fin.elim0 (.succ .zero) Fin.elim0 (fun _ => motBK) minsBK
  Fin.elim0 (mF ηBQ)

theorem motBK_typed : EQ[.nil] ⊢ motBK : .forallE (mB ηBQ) (.sort (.succ .zero)) :=
  .lamDF (indB_typed hbQ) .sortDF .sortDF (indB_typed hbQ) (indB_typed hbQ)

/-- `motBK c ≡ B`. -/
theorem motBK_beta {c : Expr ζQ 0 0} (hc : EQ[.nil] ⊢ c : mB ηBQ) :
    EQ[.nil] ⊢ .app motBK c ≡ mB ηBQ : .sort (.succ .zero) := by
  have h := Defeq.beta (indB_typed hbQ) .sortDF (indB_typed hbQ) hc
    (by simp [Expr.inst, Expr.subst]; exact .sortDF) (by rw [mB_inst]; exact indB_typed hbQ)
  rw [mB_inst] at h
  simpa [Expr.inst, Expr.subst, motBK, mB] using h

theorem tNK_typed : EQ[.nil] ⊢ tNK : mB ηBQ := by
  have hms : ∀ s, EQ[.nil] ⊢ (fun _ => motBK) s :
      (EQ.get ηBQ).block.motiveType ηBQ Fin.elim0 Fin.elim0 (.succ .zero) s := by
    intro s
    obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [motiveType_B hbQ]
    exact motBK_typed
  have hmins : ∀ s c, EQ[.nil] ⊢ minsBK s c :
      (EQ.get ηBQ).block.caseFnType ηBQ Fin.elim0 Fin.elim0 (fun _ => motBK) s c := by
    intro s c
    obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [caseFnType_B hbQ]
    have hc : EQ[.nil] ⊢ (.ctor ηBQ 0 c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 : Expr ζQ 0 0) :
        mB ηBQ := ctorB_typed hbQ
    refine Defeq.defeqDF (motBK_beta hc).symm ?_
    unfold minsBK
    split
    · exact ctorB_typed hbQ
    · exact ctorB_typed hbQ
  have hmaj : EQ[.nil] ⊢ (mF ηBQ : Expr ζQ 0 0) : .ind ηBQ 0 Fin.elim0 Fin.elim0 Fin.elim0 :=
    ctorB_typed hbQ
  have hres : EQ[.nil] ⊢ Inductive.motiveResult ((fun _ => motBK) 0) Fin.elim0 (mF ηBQ) :
      .sort (.succ .zero) := by
    simp only [Inductive.motiveResult, Expr.apps_zero]
    exact (motBK_beta hmaj).left
  have h := Defeq.recrDF (ps₂ := Fin.elim0) (is₂ := Fin.elim0) (recAllowedB hbQ)
    (fun p => p.elim0) hms hmins (fun i => i.elim0) hmaj hres
  simp only [Inductive.motiveResult, Expr.apps_zero] at h
  exact Defeq.defeqDF (motBK_beta hmaj) h

theorem uses_tNK : Uses (canonPf EQ) AK Ctx.nil tNK := by
  unfold tNK
  rw [Uses]
  refine Or.inr ⟨trivial, fun s c => ?_, ?_⟩
  · unfold minsBK
    split
    · unfold mT; rw [Uses]; exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
    · unfold mF; rw [Uses]; exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
  · unfold mF; rw [Uses]; exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

theorem erS_ctorK {s : Fin 1} {c : Fin (bSig.nctors s)} :
    erS EpK (canonPf EQ) Ctx.nil (.ctor ηBQ s c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 :
      Expr ζQ 0 0) = .construct iidB c.val List.nil := by
  have hty : EQ[.nil] ⊢ (.ctor ηBQ s c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 : Expr ζQ 0 0) :
      .ind ηBQ s Fin.elim0 Fin.elim0 Fin.elim0 := ctorB_typed hbQ
  have hp : canonPf EQ Ctx.nil (.ctor ηBQ s c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0) = false := by
    simpa using ((canonPf_ok wfQ) _ _ _ _ .nil hty (indB_typed hbQ)).not.2 (by simp)
  rw [erS, boxIf_of_not hp]
  simp [EpK]

/-- The erasure of the program. -/
theorem tNK_erase : erS EpK (canonPf EQ) Ctx.nil tNK =
    .case (iidB, 0) (.construct iidB 0 List.nil)
      (brs0 (.construct iidB 1 List.nil :: .construct iidB 0 List.nil :: List.nil)) := by
  have hp : canonPf EQ Ctx.nil tNK = false := by
    simpa using ((canonPf_ok wfQ) _ _ _ _ .nil tNK_typed (indB_typed hbQ)).not.2 (by simp)
  unfold tNK at hp ⊢
  rw [erS, boxIf_of_not hp]
  have h0 : erS EpK (canonPf EQ) Ctx.nil (minsBK 0 0) = .construct iidB 1 List.nil := by
    unfold minsBK mT; simp only [Fin.val_zero, ite_true]; exact erS_ctorK
  have h1 : erS EpK (canonPf EQ) Ctx.nil (minsBK 0 1) = .construct iidB 0 List.nil := by
    unfold minsBK mF
    simp only [show ((1 : Fin 2).val = 0) = False from by decide, ite_false]
    exact erS_ctorK
  have hmaj : erS EpK (canonPf EQ) Ctx.nil (mF ηBQ) = .construct iidB 0 List.nil := by
    unfold mF; exact erS_ctorK
  show LBTerm.case (iidB, 0) (erS EpK (canonPf EQ) Ctx.nil (mF ηBQ)) (brs0 _) = _
  rw [hmaj]
  congr 2
  simp [List.ofFn_succ, h0, h1]

/-- The erasure of the program evaluates to `construct iidB 1 []`. -/
theorem tNK_eval : Ev ρB (erS EpK (canonPf EQ) Ctx.nil tNK) (.construct iidB 1 List.nil) := by
  rw [tNK_erase]
  have hd := (final_ctorB 0 (Or.inl rfl))
  refine (ev_caseB (Or.inl rfl) hd.1 hd.2 (b := .construct iidB 1 List.nil) rfl _).2 ?_
  exact (final_ctorB 1 (Or.inr rfl)).1

/-- **The meta-theorem on a program with the recursor of `B` declared last.** -/
theorem vdecide_negK :
    den EQ (MI hm hi) (HK hm hi) ν0 Ctx.nil tNK Fin.elim0 =
      den EQ (MI hm hi) (HK hm hi) ν0 Ctx.nil (mT ηBQ) Fin.elim0 :=
  vdecide_struct wfQ (HSK hm hi) (canonPf_ok wfQ) hcK (OCK hm hi) tNK_typed uses_tNK
    (hfo_BK hm hi ρB wfQ (HSK hm hi) hbQ (hWBK hm hi) (hHcK hm hi)) tNK_eval

/-- **Adequacy for `B` declared last.** -/
theorem adequacy_BK {t : Expr ζQ 0 0} (hty : EQ[.nil] ⊢ t : mB ηBQ)
    (hu : Uses (canonPf EQ) AK Ctx.nil t) :
    (∃ w, Ev ρB (erS EpK (canonPf EQ) Ctx.nil t) w) ∧
      ∀ w, Ev ρB (erS EpK (canonPf EQ) Ctx.nil t) w → ∃ c : Fin 2,
        w = .construct iidB c.val List.nil ∧
        den EQ (MI hm hi) (HK hm hi) ν0 Ctx.nil t Fin.elim0 =
          den EQ (MI hm hi) (HK hm hi) ν0 Ctx.nil (.ctor ηBQ 0 c Fin.elim0 Fin.elim0 Fin.elim0
            Fin.elim0) Fin.elim0 := by
  have C := ((real_fundamental wfQ (HSK hm hi) (canonPf_ok wfQ) hcK (OCK hm hi) hty) .nil).1 hu
    Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨-, hr⟩ := C.2 w hw
  have hΓ0 : EQ[(Ctx.nil : Ctx ζQ 0 0 0)] ⊢ ok := .nil
  unfold mB at hr
  obtain ⟨c, hcw, hval⟩ := maj_realK hm hi ρB wfQ (HSK hm hi) hbQ (hWBK hm hi) (hHcK hm hi) hΓ0
    (s := 0) (ls := Fin.elim0) (ps := Fin.elim0) (is := Fin.elim0) (γ := Fin.elim0) trivial
    ((SI hm hi).relO_mem hr)
  exact ⟨c, hcw w hr, hval⟩

end NaturalModel.Struct3.PropExtK
