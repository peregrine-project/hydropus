import NaturalModel.Struct3.Choice

/-!
# The canonical recursor of `B`

The erasure of a recursor application of `B` is the λ□ case analysis
`case (iidB, 0) maj [([], m₀), ([], m₁)]` (`EpR`): MetaRocq's `iota` rule selects the branch of the
constructor that the major premise evaluates to (`ev_caseB`). With the informative relation of
`B` (`VDecideB.lean`) a realizer of the major premise is the constructor value of its tree, so
the selected branch realises the minor premise of that constructor, which is the value of the
recursor (Metalean's `ι` rule, `sound` at an instance of `Defeq.iota`). `real_recrB`.
-/

namespace NaturalModel.Struct3.VDecideB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed ev_app_lambda final_box)
open NaturalModel.Struct3.NV0 (ρB final_ctorB)

universe u

theorem csubstB_brs0 (t : LBTerm) (k : Nat) : ∀ ms : List LBTerm,
    csubstB t k (brs0 ms) = brs0 (ms.map (csubst t k))
  | [] => rfl
  | a :: as => by
    simp only [brs0, List.map_cons, csubstB, List.length_nil, Nat.add_zero]
    exact congrArg _ (csubstB_brs0 t k as)

theorem substl_case : ∀ (σ : List LBTerm) (d : LBTerm) (ms : List LBTerm),
    substl σ (.case (iidB, 0) d (brs0 ms)) =
      .case (iidB, 0) (substl σ d) (brs0 (ms.map (substl σ)))
  | [], d, ms => by
    have h : ms.map (substl []) = ms := by
      induction ms with
      | nil => rfl
      | cons a as ih => simp only [List.map_cons, ih]; rfl
    rw [h]
    rfl
  | t :: σ, d, ms => by
    show substl σ (csubst t 0 (.case (iidB, 0) d (brs0 ms))) = _
    rw [csubst, csubstB_brs0, substl_case σ, List.map_map]
    rfl

/-- **Case analysis on a constructor value of `B`.** -/
theorem ev_caseB {d : LBTerm} {c : Nat} (hc : c = 0 ∨ c = 1)
    (hd : Ev ρB d (.construct iidB c List.nil))
    (hdet : ∀ w, Ev ρB d w → w = .construct iidB c List.nil) {ms : List LBTerm} {b : LBTerm}
    (hb : ms[c]? = some b) (r : LBTerm) :
    Ev ρB (.case (iidB, 0) d (brs0 ms)) r ↔ Ev ρB b r := by
  have hbr : (brs0 ms)[c]? = some ([], b) := by simp [brs0, hb]
  change LBEval ρB.fl ρB.lenv _ _ at hd
  change ∀ w, LBEval ρB.fl ρB.lenv _ w → _ at hdet
  change LBEval ρB.fl ρB.lenv _ _ ↔ LBEval ρB.fl ρB.lenv _ _
  constructor
  · intro h
    cases h with
    | iota _ hdisc hcp hbr' _ _ hres =>
      have e := hdet _ hdisc
      obtain ⟨hargs, hhead⟩ := NaturalModel.SetModel.Real.mkApps_eq_of_notApp
        (t := .construct iidB c List.nil) (fun _ _ h => LBTerm.noConfusion h) _ _ e
      subst hargs
      cases hhead
      rw [hbr] at hbr'
      cases hbr'
      simpa [iotaRed, substl] using hres
    | iotaBlock hfl => exact absurd hfl (by simp [ρB, defaultFlags])
    | iotaSing _ hdisc => exact absurd (hdet _ hdisc) (fun h => LBTerm.noConfusion h)
    | atom ha => simp [lbAtom] at ha
  · intro h
    rcases hc with rfl | rfl
    · exact LBEval.iota (args := List.nil) rfl hd rfl hbr rfl rfl (by simpa [iotaRed, substl] using h)
    · exact LBEval.iota (args := List.nil) rfl hd rfl hbr rfl rfl (by simpa [iotaRed, substl] using h)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

theorem ctorIdx_lt {us : Fin 0 → ℕ} {pv : Fin 0 → (MI hm hi).Obj} {xi : IdxSet (MI hm hi) bSig}
    (t : TreeB hm hi us pv xi) : ctorIdx hm hi t < 2 := by
  cases t with
  | sup x a f => exact a.1.isLt

/-- **A value of `B` with a realizer is a constructor value**, and its realizers are the
constructor's λ□ value. -/
theorem maj_real {n : Nat} {Γ : Ctx ζR 0 0 n} (hΓ : ER[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin bSig.nlevels → Level 0} {ps : Fin bSig.nparams → Expr ζR 0 n}
    {is : Fin (bSig.nindices s) → Expr ζR 0 n} {γ : Fin n → (MI hm hi).Obj}
    (hγ : CtxVal ER (MI hm hi) (HR hm hi) ν0 Γ γ) {o : (MI hm hi).Obj}
    (hmem : (MI hm hi).Mem o ((MI hm hi).decode
      (den ER (MI hm hi) (HR hm hi) ν0 Γ (.ind ηBR s ls ps is) γ))) :
    ∃ c : Fin (bSig.nctors s), (∀ w, (SI hm hi).RelO ((MI hm hi).decode
        (den ER (MI hm hi) (HR hm hi) ν0 Γ (.ind ηBR s ls ps is) γ)) o w →
          w = .construct iidB c.val List.nil) ∧
      o = den ER (MI hm hi) (HR hm hi) ν0 Γ (.ctor ηBR s c ls ps Fin.elim0 Fin.elim0) γ := by
  obtain ⟨xi0, hs0, -, -, -, hA0⟩ := ctor_value hm hi hΓ (s := s) (c := 0) (ls := ls) (ps := ps)
    (fds := Fin.elim0) (recFds := Fin.elim0) (is := is) hγ
  rw [hA0] at hmem ⊢
  obtain ⟨y, hy⟩ := hmem
  let c : Fin (bSig.nctors s) := ⟨ctorIdx hm hi (((SmI hm hi).codeEquiv hs0) y), ctorIdx_lt hm hi _⟩
  obtain ⟨xi1, hs1, t1, ht1, hct1, hA1⟩ := ctor_value hm hi hΓ (s := s) (c := c) (ls := ls)
    (ps := ps) (fds := Fin.elim0) (recFds := Fin.elim0) (is := is) hγ
  obtain rfl : xi0 = xi1 := (args_eq hm hi Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 xi0 xi1).2.2
  refine ⟨c, fun w hw => ?_, ?_⟩
  · obtain ⟨y', hy', hr⟩ := hw
    obtain rfl : y' = y := (MI hm hi).enc_inj _ (hy'.trans hy.symm)
    exact ((rel_codeF hm hi _ (kleene.{u} ρB) (relBI hm hi) hs0 _ _).1 hr).2 _ _ _ rfl
  · have h3 : ((SmI hm hi).codeEquiv hs0) y = t1 := tree_ext hm hi _ _ hct1.symm
    rw [ht1, ← hy, ← ((SmI hm hi).codeEquiv hs0).symm_apply_apply y, h3]

section Iota

variable {n : Nat} {s : Fin 1} {ls : Fin bSig.nlevels → Level 0} {l : Level 0}
  {ps : Fin bSig.nparams → Expr ζR 0 n} {ms : Fin bSig.nsorts → Expr ζR 0 n}
  {mins : (s : Fin bSig.nsorts) → Fin (bSig.nctors s) → Expr ζR 0 n}

theorem motiveType_B : (ER.get ηBR).block.motiveType ηBR ls ps l s =
    .forallE (.ind ηBR s ls ps Fin.elim0) (.sort l) := by
  rw [hbR]
  simp! [Inductive.motiveType, Inductive.motiveTele, Ctx.pi, Inductive.indexTele]

theorem iotaType_B (c : Fin (bSig.nctors s)) :
    (ER.get ηBR).block.iotaType ηBR ls ps ms s c Fin.elim0 Fin.elim0 =
      .app (ms s) (.ctor ηBR s c ls ps Fin.elim0 Fin.elim0) := by
  simp [Inductive.iotaType, Inductive.motiveResult]

theorem caseFnType_B (c : Fin (bSig.nctors s)) :
    (ER.get ηBR).block.caseFnType ηBR ls ps ms s c =
      .app (ms s) (.ctor ηBR s c ls ps Fin.elim0 Fin.elim0) := by
  rw [← iotaType_B, hbR]
  show (bBlock (ζ := ζR)).caseType ηBR ls ps ms s c = _
  simp only [Inductive.caseType, Inductive.iotaType]
  congr 1
  · funext i; exact i.elim0
  · congr 1 <;> funext i <;> exact i.elim0

theorem iotaRhs_B (c : Fin (bSig.nctors s)) :
    (ER.get ηBR).block.iotaRhs ηBR ls l ps ms mins s c Fin.elim0 Fin.elim0 = mins s c := by
  rw [hbR]
  simp [Inductive.iotaRhs]

/-- **The `ι` rule of `B`** at a constructor. -/
theorem iota_B {Γ : Ctx ζR 0 0 n} (hal : (ER.get ηBR).block.RecAllowed l)
    (hps : ∀ p, ER[Γ] ⊢ ps p : (ER.get ηBR).block.paramType ls ps p)
    (hms : ∀ s, ER[Γ] ⊢ ms s : (ER.get ηBR).block.motiveType ηBR ls ps l s)
    (hmins : ∀ s c, ER[Γ] ⊢ mins s c : (ER.get ηBR).block.caseFnType ηBR ls ps ms s c)
    (c : Fin (bSig.nctors s)) :
    ER[Γ] ⊢ .recr ηBR s ls l ps ms mins
        (fun index => ((ER.get ηBR).block.ctors s c).targetIndex ls ps Fin.elim0 index)
        (.ctor ηBR s c ls ps Fin.elim0 Fin.elim0) ≡ mins s c :
      .app (ms s) (.ctor ηBR s c ls ps Fin.elim0 Fin.elim0) := by
  have hms' : ER[Γ] ⊢ ms s : .forallE (.ind ηBR s ls ps Fin.elim0) (.sort l) := by
    rw [← motiveType_B]; exact hms s
  have happ : ER[Γ] ⊢ .app (ms s) (.ctor ηBR s c ls ps Fin.elim0 Fin.elim0) : .sort l := by
    have hc : ER[Γ] ⊢ .ctor ηBR s c ls ps Fin.elim0 Fin.elim0 : .ind ηBR s ls ps Fin.elim0 :=
      ctorB_typed hbR
    have h := Defeq.appDF (indB_typed hbR) .sortDF hms' hc .sortDF
    simpa [Expr.inst, Expr.subst] using h
  have hty : ER[Γ] ⊢ (ER.get ηBR).block.iotaType ηBR ls ps ms s c Fin.elim0 Fin.elim0 :
      .sort l := by rw [iotaType_B]; exact happ
  have hl : ER[Γ] ⊢ (ER.get ηBR).block.iotaLhs ηBR ls l ps ms mins s c Fin.elim0 Fin.elim0 :
      (ER.get ηBR).block.iotaType ηBR ls ps ms s c Fin.elim0 Fin.elim0 :=
    Defeq.recrDF hal hps hms hmins (fun i => i.elim0) (ctorB_typed hbR) hty
  have hr : ER[Γ] ⊢ (ER.get ηBR).block.iotaRhs ηBR ls l ps ms mins s c Fin.elim0 Fin.elim0 :
      (ER.get ηBR).block.iotaType ηBR ls ps ms s c Fin.elim0 Fin.elim0 := by
    rw [iotaRhs_B, iotaType_B, ← caseFnType_B]; exact hmins s c
  -- Upstream's `iota` needs `LargeElim`; with `l = 0` both sides are proofs of `iotaType`.
  have h : ER[Γ] ⊢ (ER.get ηBR).block.iotaLhs ηBR ls l ps ms mins s c Fin.elim0 Fin.elim0 ≡
      (ER.get ηBR).block.iotaRhs ηBR ls l ps ms mins s c Fin.elim0 Fin.elim0 :
      (ER.get ηBR).block.iotaType ηBR ls ps ms s c Fin.elim0 Fin.elim0 := by
    rcases hal with hle | rfl
    · exact Defeq.iota hle hps hms hmins (fds := Fin.elim0) (recFds := Fin.elim0)
        (fun f => f.elim0) (fun f => f.elim0) hty hl hr
    · exact Defeq.proofIrrel hty hl hr
  rw [iotaRhs_B, iotaType_B] at h
  exact h

end Iota

/-- **The recursor of `B` is realised by the canonical case analysis.** The node may have
arguments convertible to typed ones (the right side of `recrDF`). -/
theorem real_recrB {n : Nat} {Γ : Ctx ζR 0 0 n} (hΓ : ER[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin bSig.nlevels → Level 0} {l : Level 0}
    {ps : Fin bSig.nparams → Expr ζR 0 n} {ms : Fin bSig.nsorts → Expr ζR 0 n}
    {mins : (s : Fin bSig.nsorts) → Fin (bSig.nctors s) → Expr ζR 0 n}
    {is : Fin (bSig.nindices s) → Expr ζR 0 n} {maj : Expr ζR 0 n}
    (hal : (ER.get ηBR).block.RecAllowed l)
    (hps : ∀ p, ER[Γ] ⊢ ps p : (ER.get ηBR).block.paramType ls ps p)
    (hms : ∀ s, ER[Γ] ⊢ ms s : (ER.get ηBR).block.motiveType ηBR ls ps l s)
    (hmins : ∀ s c, ER[Γ] ⊢ mins s c : (ER.get ηBR).block.caseFnType ηBR ls ps ms s c)
    (hmaj : ER[Γ] ⊢ maj : .ind ηBR s ls ps is)
    (hres : ER[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : ER[Γ] ⊢ .recr ηBR s ls l ps' ms' mins' is' maj' ≡ .recr ηBR s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, ER[Γ] ⊢ mins' s c ≡ mins s c : (ER.get ηBR).block.caseFnType ηBR ls ps ms s c)
    (hmaj' : ER[Γ] ⊢ maj' ≡ maj : .ind ηBR s ls ps is)
    (ihmins : ∀ s c, Real ER (HR hm hi) (SI hm hi) EpR (canonPf ER) Γ (mins' s c)
      ((ER.get ηBR).block.caseFnType ηBR ls ps ms s c))
    (ihmaj : Real ER (HR hm hi) (SI hm hi) EpR (canonPf ER) Γ maj' (.ind ηBR s ls ps is)) :
    Real ER (HR hm hi) (SI hm hi) EpR (canonPf ER) Γ (.recr ηBR s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof wfR (HSR hm hi) (canonPf_ok wfR) hΓ hd'.left hres hl
  have hp : canonPf ER Γ (.recr ηBR s ls l ps' ms' mins' is' maj') = false := by
    simpa using ((canonPf_ok wfR) Γ _ _ l hΓ hd'.left hres).not.2 hl
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  obtain rfl : s = 0 := Subsingleton.elim _ _
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS EpR (canonPf ER) Γ (mins' s c)) =
      erS EpR (canonPf ER) Γ (mins' 0 0) :: erS EpR (canonPf ER) Γ (mins' 0 1) :: List.nil := by
    simp [List.ofFn_succ]
  rw [erS, boxIf_of_not hp, hL]
  rw [show ∀ x y m, EpR.recr ηBR (0 : Fin 1).val (x :: y :: List.nil) m =
      LBTerm.case (iidB, 0) m (brs0 (x :: y :: List.nil)) from fun _ _ _ => rfl, substl_case]
  have CA := ihmaj γ σ hσ
  obtain ⟨c, hcw, hval⟩ := maj_real hm hi hΓ hγ (snd wfR (HSR hm hi) hΓ hmaj hγ).2
  have hdet : ∀ w, Ev ρB (substl σ (erS EpR (canonPf ER) Γ maj')) w →
      w = .construct iidB c.val List.nil := fun w hw => by
    have h := (CA.2 w hw).2
    rw [(snd wfR (HSR hm hi) hΓ hmaj' hγ).1] at h
    exact hcw w h
  obtain ⟨w0, hw0⟩ := CA.1
  have hw0' := hdet w0 hw0
  subst hw0'
  have hc2 : c.val = 0 ∨ c.val = 1 := by
    have h := c.isLt; simp only [bSig] at h; omega
  have hb : ((erS EpR (canonPf ER) Γ (mins' 0 0) :: erS EpR (canonPf ER) Γ (mins' 0 1) ::
      List.nil).map (substl σ))[c.val]? = some (substl σ (erS EpR (canonPf ER) Γ (mins' 0 c))) := by
    rcases hc2 with h | h
    · have : c = 0 := Fin.ext h
      subst this; rfl
    · have : c = 1 := Fin.ext h
      subst this; rfl
  have hiff := ev_caseB hc2 hw0 hdet hb
  have CM := ihmins 0 c γ σ hσ
  -- values and types
  have hiota := snd wfR (HSR hm hi) hΓ (iota_B hal hps hms hmins c) hγ
  have hv : den ER (MI hm hi) (HR hm hi) ν0 Γ (mins' 0 c) γ =
      den ER (MI hm hi) (HR hm hi) ν0 Γ (.recr ηBR 0 ls l ps' ms' mins' is' maj') γ := by
    rw [(snd wfR (HSR hm hi) hΓ (hmins' 0 c) hγ).1, ← hiota.1, (snd wfR (HSR hm hi) hΓ hd' hγ).1,
      den_recr, den_recr, hval]
    congr 1
    funext i; exact i.elim0
  have ht : (MI hm hi).decode (den ER (MI hm hi) (HR hm hi) ν0 Γ
        ((ER.get ηBR).block.caseFnType ηBR ls ps ms 0 c) γ) =
      (MI hm hi).decode (den ER (MI hm hi) (HR hm hi) ν0 Γ
        (Inductive.motiveResult (ms 0) is maj) γ) := by
    rw [caseFnType_B]
    simp only [Inductive.motiveResult, Expr.apps_zero, den_app, hval]
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨r, hr⟩ := CM.1
    exact ⟨r, (hiff r).2 hr⟩
  · obtain ⟨hvr, hrr⟩ := CM.2 r ((hiff r).1 hr)
    rw [hv, ht] at hrr
    exact ⟨hvr, hrr⟩

end NaturalModel.Struct3.VDecideB
