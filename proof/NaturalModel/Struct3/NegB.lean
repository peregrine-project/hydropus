import NaturalModel.Struct3.RecB
import NaturalModel.Struct3.QuotReal

open Metalean.OldSet

/-!
# A program with a recursor: `neg B.f` with `B.casesOn` inlined

`tN := B.rec (motive := fun _ : B => B) B.t B.f B.f` in the environment `ER` (`B`, `Eq`, `Iff`,
`propext`): NV-1's `B.neg B.f` with the definitions `B.casesOn` and `B.neg` unfolded (NV-1 with
the two definitions as constants is `NV1F.lean`). Allowed outside proofs: the constructors and the
recursor of `B` (`AN`).

* `OCN`: `OpenCases` for `AN` (constructors and recursor of `B` realised, `real_ctorBI`,
  `real_recrB`; everything else not allowed);
* `tN_erase`: the erasure is `case (iidB, 0) (construct iidB 0 []) [([], construct iidB 1 []),
  ([], construct iidB 0 [])]`; `tN_eval`: it evaluates to `construct iidB 1 []`;
* `vdecide_neg`: `⟦tN⟧ = ⟦B.t⟧`, from `vdecide_struct`. The tower is the only hypothesis;
* `b_adequacy`: for every closed term of type `B` whose kept nodes are constructors and recursors
  of `B`, the erasure evaluates, every result is `construct iidB c []`, and the value of the term
  is that of the constructor `c`.
-/

namespace NaturalModel.Struct3.VDecideB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.NV0 (ρB final_ctorB)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- Recursors allowed: that of `B`. -/
def recrOKR : ∀ {ι : IndSig}, Head ζR (.inductive ι) → Prop
  | _, .there (.there (.there .here)) => True
  | _, _ => False

/-- Constructors and the recursor of `B` outside proofs. -/
def AN : Allow ζR := ⟨fun _ => False, ctorOKR, recrOKR, fun _ => False⟩

/-- **`OpenCases` with the recursor of `B`.** -/
theorem OCN : OpenCases ER (HR hm hi) (SI hm hi) EpR (canonPf ER) AN where
  const ht _ := oc_const_none wfR (HSR hm hi) (canonPf_ok wfR) (fun _ h => h) ht
  delta ht ihv := oc_delta_none wfR (HSR hm hi) (canonPf_ok wfR) (fun _ h => h) ht ihv
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wfR (HSR hm hi) (canonPf_ok wfR) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wfR (HSR hm hi) (canonPf_ok wfR) (fun _ h => h)
      (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor := by
    intro n Γ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ _ _ _ _
    cases η with
    | there η =>
      cases η with
      | here => exact oc_ctor_none_at wfR (HSR hm hi) (canonPf_ok wfR) (fun h => h) hd
      | there η =>
        cases η with
        | here => exact oc_ctor_none_at wfR (HSR hm hi) (canonPf_ok wfR) (fun h => h) hd
        | there η =>
          cases η with
          | here =>
            exact fun hΓ => by
              obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
              exact ⟨fun _ => real_ctorBI hm hi hΓ, fun _ => real_ctorBI hm hi hΓ⟩
          | there η => exact nomatch η
  recr := by
    intro n Γ ι η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj
      hres _ _ ihmins _ ihmaj
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    cases η with
    | there η =>
      cases η with
      | here => exact oc_recr_none_at wfR (HSR hm hi) (canonPf_ok wfR) (fun h => h) hd
      | there η =>
        cases η with
        | here => exact oc_recr_none_at wfR (HSR hm hi) (canonPf_ok wfR) (fun h => h) hd
        | there η =>
          cases η with
          | here =>
            intro hΓ
            refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
              rcases hu with hp | ⟨-, humins, humaj⟩
            · exact real_pf wfR (HSR hm hi) (canonPf_ok wfR) hΓ hd.left hp
            · exact real_recrB hm hi hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
                (fun s c => (hmins s c).left) hmaj.left hres.left hd.left
                (fun s c => (hmins s c).left) hmaj.left
                (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
            · exact real_pf wfR (HSR hm hi) (canonPf_ok wfR) hΓ hd.right hp
            · exact real_recrB hm hi hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
                (fun s c => (hmins s c).left) hmaj.left hres.left hd.symm
                (fun s c => (hmins s c).symm) hmaj.symm
                (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
          | there η => exact nomatch η

/-! ## The program -/

/-- The motive `fun _ : B => B`. -/
def motB : Expr ζR 0 0 := .lam (mB ηBR) (mB ηBR)

/-- The minor premises: `B.t` for `B.f`, `B.f` for `B.t`. -/
def minsB : (s : Fin bSig.nsorts) → Fin (bSig.nctors s) → Expr ζR 0 0 :=
  fun _ c => if c.val = 0 then mT ηBR else mF ηBR

/-- **The program** `B.rec (motive := fun _ => B) B.t B.f B.f`. -/
def tN : Expr ζR 0 0 := .recr ηBR 0 Fin.elim0 (.succ .zero) Fin.elim0 (fun _ => motB) minsB
  Fin.elim0 (mF ηBR)

theorem motB_typed : ER[.nil] ⊢ motB : .forallE (mB ηBR) (.sort (.succ .zero)) :=
  .lamDF (indB_typed hbR) .sortDF .sortDF (indB_typed hbR) (indB_typed hbR)

/-- `motB c ≡ B`. -/
theorem motB_beta {c : Expr ζR 0 0} (hc : ER[.nil] ⊢ c : mB ηBR) :
    ER[.nil] ⊢ .app motB c ≡ mB ηBR : .sort (.succ .zero) := by
  have h := Defeq.beta (indB_typed hbR) .sortDF (indB_typed hbR) hc
    (by simp [Expr.inst, Expr.subst]; exact .sortDF) (by rw [mB_instR]; exact indB_typed hbR)
  rw [mB_instR] at h
  simpa [Expr.inst, Expr.subst, motB, mB] using h

theorem tN_typed : ER[.nil] ⊢ tN : mB ηBR := by
  have hms : ∀ s, ER[.nil] ⊢ (fun _ => motB) s :
      (ER.get ηBR).block.motiveType ηBR Fin.elim0 Fin.elim0 (.succ .zero) s := by
    intro s
    obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [motiveType_B]
    exact motB_typed
  have hmins : ∀ s c, ER[.nil] ⊢ minsB s c :
      (ER.get ηBR).block.caseFnType ηBR Fin.elim0 Fin.elim0 (fun _ => motB) s c := by
    intro s c
    obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [caseFnType_B]
    have hc : ER[.nil] ⊢ (.ctor ηBR 0 c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 : Expr ζR 0 0) :
        mB ηBR := ctorB_typed hbR
    refine Defeq.defeqDF (motB_beta hc).symm ?_
    unfold minsB
    split
    · exact ctorB_typed hbR
    · exact ctorB_typed hbR
  have hmaj : ER[.nil] ⊢ (mF ηBR : Expr ζR 0 0) : .ind ηBR 0 Fin.elim0 Fin.elim0 Fin.elim0 :=
    ctorB_typed hbR
  have hres : ER[.nil] ⊢ Inductive.motiveResult ((fun _ => motB) 0) Fin.elim0 (mF ηBR) :
      .sort (.succ .zero) := by
    simp only [Inductive.motiveResult, Expr.apps_zero]
    exact (motB_beta hmaj).left
  have h := Defeq.recrDF (ps₂ := Fin.elim0) (is₂ := Fin.elim0) (recAllowedB hbR)
    (fun p => p.elim0) hms hmins (fun i => i.elim0) hmaj hres
  simp only [Inductive.motiveResult, Expr.apps_zero] at h
  exact Defeq.defeqDF (motB_beta hmaj) h

theorem uses_tN : Uses (canonPf ER) AN Ctx.nil tN := by
  unfold tN
  rw [Uses]
  refine Or.inr ⟨trivial, fun s c => ?_, ?_⟩
  · unfold minsB
    split
    · unfold mT; rw [Uses]; exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
    · unfold mF; rw [Uses]; exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
  · unfold mF; rw [Uses]; exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

theorem erS_ctorR {s : Fin 1} {c : Fin (bSig.nctors s)} :
    erS EpR (canonPf ER) Ctx.nil (.ctor ηBR s c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 :
      Expr ζR 0 0) = .construct iidB c.val List.nil := by
  have hty : ER[.nil] ⊢ (.ctor ηBR s c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 : Expr ζR 0 0) :
      .ind ηBR s Fin.elim0 Fin.elim0 Fin.elim0 := ctorB_typed hbR
  have hp : canonPf ER Ctx.nil (.ctor ηBR s c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0) = false := by
    simpa using ((canonPf_ok wfR) _ _ _ _ .nil hty (indB_typed hbR)).not.2 (by simp)
  rw [erS, boxIf_of_not hp]
  simp [EpR]

/-- The erasure of the program. -/
theorem tN_erase : erS EpR (canonPf ER) Ctx.nil tN =
    .case (iidB, 0) (.construct iidB 0 List.nil)
      (brs0 (.construct iidB 1 List.nil :: .construct iidB 0 List.nil :: List.nil)) := by
  have hp : canonPf ER Ctx.nil tN = false := by
    simpa using ((canonPf_ok wfR) _ _ _ _ .nil tN_typed (indB_typed hbR)).not.2 (by simp)
  unfold tN at hp ⊢
  rw [erS, boxIf_of_not hp]
  have h0 : erS EpR (canonPf ER) Ctx.nil (minsB 0 0) = .construct iidB 1 List.nil := by
    unfold minsB mT; simp only [Fin.val_zero, ite_true]; exact erS_ctorR
  have h1 : erS EpR (canonPf ER) Ctx.nil (minsB 0 1) = .construct iidB 0 List.nil := by
    unfold minsB mF
    simp only [show ((1 : Fin 2).val = 0) = False from by decide, ite_false]
    exact erS_ctorR
  have hmaj : erS EpR (canonPf ER) Ctx.nil (mF ηBR) = .construct iidB 0 List.nil := by
    unfold mF; exact erS_ctorR
  show LBTerm.case (iidB, 0) (erS EpR (canonPf ER) Ctx.nil (mF ηBR)) (brs0 _) = _
  rw [hmaj]
  congr 2
  simp [List.ofFn_succ, h0, h1]

/-- The erasure of the program evaluates to `construct iidB 1 []`. -/
theorem tN_eval : Ev ρB (erS EpR (canonPf ER) Ctx.nil tN) (.construct iidB 1 List.nil) := by
  rw [tN_erase]
  have hd := (final_ctorB 0 (Or.inl rfl))
  refine (ev_caseB (Or.inl rfl) hd.1 hd.2 (b := .construct iidB 1 List.nil) rfl _).2 ?_
  exact (final_ctorB 1 (Or.inr rfl)).1

/-- **The meta-theorem on a program with a recursor**: from the run of the erasure,
`⟦B.rec (fun _ => B) B.t B.f B.f⟧ = ⟦B.t⟧`. The tower is the only hypothesis. -/
theorem vdecide_neg :
    den ER (MI hm hi) (HR hm hi) ν0 Ctx.nil tN Fin.elim0 =
      den ER (MI hm hi) (HR hm hi) ν0 Ctx.nil (mT ηBR) Fin.elim0 :=
  vdecide_struct wfR (HSR hm hi) (canonPf_ok wfR) hcR (OCN hm hi) tN_typed uses_tN
    (hfo_B hm hi) tN_eval

/-- **Adequacy for `B`**: a closed term of type `B` whose kept nodes are constructors and
recursors of `B` has an erasure that evaluates, every result is `construct iidB c []`, and the
value of the term is that of the constructor `c`. The tower is the only hypothesis. -/
theorem b_adequacy {t : Expr ζR 0 0} (hty : ER[.nil] ⊢ t : mB ηBR)
    (hu : Uses (canonPf ER) AN Ctx.nil t) :
    (∃ w, Ev ρB (erS EpR (canonPf ER) Ctx.nil t) w) ∧
      ∀ w, Ev ρB (erS EpR (canonPf ER) Ctx.nil t) w → ∃ c : Fin 2,
        w = .construct iidB c.val List.nil ∧
        den ER (MI hm hi) (HR hm hi) ν0 Ctx.nil t Fin.elim0 =
          den ER (MI hm hi) (HR hm hi) ν0 Ctx.nil (.ctor ηBR 0 c Fin.elim0 Fin.elim0 Fin.elim0
            Fin.elim0) Fin.elim0 := by
  have C := ((real_fundamental wfR (HSR hm hi) (canonPf_ok wfR) hcR (OCN hm hi) hty) .nil).1 hu
    Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨-, hr⟩ := C.2 w hw
  have hΓ0 : ER[(Ctx.nil : Ctx ζR 0 0 0)] ⊢ ok := .nil
  unfold mB at hr
  obtain ⟨c, hcw, hval⟩ := maj_real hm hi hΓ0 (s := 0) (ls := Fin.elim0) (ps := Fin.elim0)
    (is := Fin.elim0) (γ := Fin.elim0) trivial ((SI hm hi).relO_mem hr)
  exact ⟨c, hcw w hr, hval⟩

end NaturalModel.Struct3.VDecideB
