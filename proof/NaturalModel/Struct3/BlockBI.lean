import NaturalModel.Struct3.NegB

open Metalean.OldSet

/-!
# The block `B` declared first, in any environment

The lemmas of `VDecideB.lean` and `RecB.lean` for every environment `E` that declares `B` first:
its head values at `ηB` are the block values over the empty base environment (`hHc`), and its
`ErParams` erase the constructors to `construct` and the recursor to the canonical case analysis
(`hEpc`, `hEpr`). With the informative relation `relBI`: `ctor_value`, `real_ctorBI`, `hfo_B`,
`maj_real`, `iota_B`, `real_recrB`.
-/

namespace NaturalModel.Struct3.BlockBI

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.NV0 (ρB final_ctorB)
open NaturalModel.Struct3.VDecideB (MI SI SmI TreeB ctorIdx relBI args_eq ctorIdx_cast tree_ext
  ctorVal_spec ty_eq_of_enc ctorIdx_lt brs0 ev_caseB substl_case)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  {ζ : Sigs} {E : Env ζ} {ηB : Head ζ (.inductive bSig)}

section Iota

variable (hb : (E.get ηB).block = bBlock)
include hb

variable {n : Nat} {s : Fin 1} {ls : Fin bSig.nlevels → Level 0} {l : Level 0}
  {ps : Fin bSig.nparams → Expr ζ 0 n} {ms : Fin bSig.nsorts → Expr ζ 0 n}
  {mins : (s : Fin bSig.nsorts) → Fin (bSig.nctors s) → Expr ζ 0 n}

theorem motiveType_B : (E.get ηB).block.motiveType ηB ls ps l s =
    .forallE (.ind ηB s ls ps Fin.elim0) (.sort l) := by
  rw [hb]
  simp! [Inductive.motiveType, Inductive.motiveTele, Ctx.pi, Inductive.indexTele]

omit hb in
theorem iotaType_B (c : Fin (bSig.nctors s)) :
    (E.get ηB).block.iotaType ηB ls ps ms s c Fin.elim0 Fin.elim0 =
      .app (ms s) (.ctor ηB s c ls ps Fin.elim0 Fin.elim0) := by
  simp [Inductive.iotaType, Inductive.motiveResult]

theorem caseFnType_B (c : Fin (bSig.nctors s)) :
    (E.get ηB).block.caseFnType ηB ls ps ms s c =
      .app (ms s) (.ctor ηB s c ls ps Fin.elim0 Fin.elim0) := by
  rw [← iotaType_B, hb]
  show (bBlock (ζ := ζ)).caseType ηB ls ps ms s c = _
  simp only [Inductive.caseType, Inductive.iotaType]
  congr 1
  · funext i; exact i.elim0
  · congr 1 <;> funext i <;> exact i.elim0

theorem iotaRhs_B (c : Fin (bSig.nctors s)) :
    (E.get ηB).block.iotaRhs ηB ls l ps ms mins s c Fin.elim0 Fin.elim0 = mins s c := by
  rw [hb]
  simp [Inductive.iotaRhs]

/-- **The `ι` rule of `B`** at a constructor. -/
theorem iota_B {Γ : Ctx ζ 0 0 n} (hal : (E.get ηB).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get ηB).block.paramType ls ps p)
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get ηB).block.motiveType ηB ls ps l s)
    (hmins : ∀ s c, E[Γ] ⊢ mins s c : (E.get ηB).block.caseFnType ηB ls ps ms s c)
    (c : Fin (bSig.nctors s)) :
    E[Γ] ⊢ .recr ηB s ls l ps ms mins
        (fun index => ((E.get ηB).block.ctors s c).targetIndex ls ps Fin.elim0 index)
        (.ctor ηB s c ls ps Fin.elim0 Fin.elim0) ≡ mins s c :
      .app (ms s) (.ctor ηB s c ls ps Fin.elim0 Fin.elim0) := by
  have hms' : E[Γ] ⊢ ms s : .forallE (.ind ηB s ls ps Fin.elim0) (.sort l) := by
    rw [← motiveType_B hb]; exact hms s
  have happ : E[Γ] ⊢ .app (ms s) (.ctor ηB s c ls ps Fin.elim0 Fin.elim0) : .sort l := by
    have hc : E[Γ] ⊢ .ctor ηB s c ls ps Fin.elim0 Fin.elim0 : .ind ηB s ls ps Fin.elim0 :=
      ctorB_typed hb
    have h := Defeq.appDF (indB_typed hb) .sortDF hms' hc .sortDF
    simpa [Expr.inst, Expr.subst] using h
  have hty : E[Γ] ⊢ (E.get ηB).block.iotaType ηB ls ps ms s c Fin.elim0 Fin.elim0 :
      .sort l := by rw [iotaType_B]; exact happ
  have hl : E[Γ] ⊢ (E.get ηB).block.iotaLhs ηB ls l ps ms mins s c Fin.elim0 Fin.elim0 :
      (E.get ηB).block.iotaType ηB ls ps ms s c Fin.elim0 Fin.elim0 :=
    Defeq.recrDF hal hps hms hmins (fun i => i.elim0) (ctorB_typed hb) hty
  have hr : E[Γ] ⊢ (E.get ηB).block.iotaRhs ηB ls l ps ms mins s c Fin.elim0 Fin.elim0 :
      (E.get ηB).block.iotaType ηB ls ps ms s c Fin.elim0 Fin.elim0 := by
    rw [iotaRhs_B hb, iotaType_B, ← caseFnType_B hb]; exact hmins s c
  -- upstream's ι rule is for large-eliminating blocks; into `Prop` both sides are proofs
  rcases hal with hLE | rfl
  · have h := Defeq.iota hLE hps hms hmins (fds := Fin.elim0) (recFds := Fin.elim0)
      (fun f => f.elim0) (fun f => f.elim0) hty hl hr
    rw [iotaRhs_B hb, iotaType_B] at h
    exact h
  · have h := Defeq.proofIrrel hty hl hr
    rw [iotaRhs_B hb, iotaType_B] at h
    exact h

end Iota

variable {H : HeadSem ζ (MI hm hi)} (hE : EnvWF E) (HS : HeadSound E (MI hm hi) H ν0)
  (hb : (E.get ηB).block = bBlock)
  (hHc : ∀ s c us pv fv rv, H.ctor ηB s c us pv fv rv =
    Block.ctorVal Env.nil (MI hm hi) (HeadSem.trivial .nil (MI hm hi)) bBlock us pv (SmI hm hi)
      s c fv rv)
  {Ep : ErParams ζ}
include hE HS hb hHc

section B

variable {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1} {c : Fin (bSig.nctors s)}
  {ls : Fin bSig.nlevels → Level 0} {ps : Fin bSig.nparams → Expr ζ 0 n}
  {fds : Fin (bSig.ctors s c).nfields → Expr ζ 0 n}
  {recFds : Fin (bSig.ctors s c).nrecFields → Expr ζ 0 n}
  {is : Fin (bSig.nindices s) → Expr ζ 0 n} {γ : Fin n → (MI hm hi).Obj}
include hΓ

/-- The value of a constructor of `B`, and the semantic type `⟦B⟧`. -/
theorem ctor_value (hγ : CtxVal E (MI hm hi) H ν0 Γ γ) :
    ∃ (xi : IdxSet (MI hm hi) bSig) (hs : (SmI hm hi).Small 0 (TreeB hm hi
        (fun i => (ls i).eval ν0) (fun p => den E (MI hm hi) H ν0 Γ (ps p) γ) xi))
      (t : TreeB hm hi _ _ xi),
      den E (MI hm hi) H ν0 Γ (.ctor ηB s c ls ps fds recFds) γ =
        (MI hm hi).enc ⟨1, (SmI hm hi).code hs⟩ (((SmI hm hi).codeEquiv hs).symm t) ∧
      ctorIdx hm hi t = c.val ∧
      (MI hm hi).decode (den E (MI hm hi) H ν0 Γ (.ind ηB s ls ps is) γ) =
        ⟨1, (SmI hm hi).code hs⟩ := by
  have hty : E[Γ] ⊢ .ctor ηB s c ls ps fds recFds : .ind ηB s ls ps is := ctorB_typed hb
  have hind : E[Γ] ⊢ .ind ηB s ls ps is : .sort (.succ .zero) := indB_typed hb
  have hdec := decode_of_typ hE (HS) hΓ hind hγ
  have e : den E (MI hm hi) H ν0 Γ (.ctor ηB s c ls ps fds recFds) γ =
      Block.ctorVal Env.nil (MI hm hi) (HeadSem.trivial .nil (MI hm hi)) bBlock
        (fun i => (ls i).eval ν0) (fun p => den E (MI hm hi) H ν0 Γ (ps p) γ) (SmI hm hi)
        s c (fun f => den E (MI hm hi) H ν0 Γ (fds f) γ)
        (fun f => den E (MI hm hi) H ν0 Γ (recFds f) γ) := by
    rw [den_ctor, hHc]
  obtain ⟨y, hy⟩ := (snd hE (HS) hΓ hty hγ).2
  have h1 : ((MI hm hi).decode (den E (MI hm hi) H ν0 Γ (.ind ηB s ls ps is) γ)).1 ≠ 0 := by
    rw [hdec]; simp
  have hne : Block.ctorVal Env.nil (MI hm hi) (HeadSem.trivial .nil (MI hm hi)) bBlock
      (fun i => (ls i).eval ν0) (fun p => den E (MI hm hi) H ν0 Γ (ps p) γ) (SmI hm hi)
      s c (fun f => den E (MI hm hi) H ν0 Γ (fds f) γ)
      (fun f => den E (MI hm hi) H ν0 Γ (recFds f) γ) ≠ none := by
    rw [← e, ← hy, (MI hm hi).enc_ne_zero h1]; simp
  obtain ⟨xi, hs, t, ht, hct⟩ := ctorVal_spec hm hi _ _ s c _ _ hne
  exact ⟨xi, hs, t, e.trans ht, hct, ty_eq_of_enc h1 (hy.trans (e.trans ht))⟩

/-- **A constructor of `B` is realised by its erasure**, with the informative relation. -/
theorem real_ctorBI
    (hEpc : ∀ s c : Nat, Ep.ctor ηB s c List.nil = .construct iidB c List.nil) : Real E H (SI hm hi) Ep (canonPf E) Γ
    (.ctor ηB s c ls ps fds recFds) (.ind ηB s ls ps is) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hty : E[Γ] ⊢ .ctor ηB s c ls ps fds recFds : .ind ηB s ls ps is := ctorB_typed hb
  have hp : canonPf E Γ (.ctor ηB s c ls ps fds recFds) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty (indB_typed hb)).not.2 (by simp)
  have her : erS Ep (canonPf E) Γ (.ctor ηB s c ls ps fds recFds) =
      .construct iidB c.val List.nil := by
    rw [erS, boxIf_of_not hp]; simp [hEpc]
  have hc : c.val = 0 ∨ c.val = 1 := by
    have h := c.isLt; simp only [bSig] at h; omega
  have hv : Val ρB (.construct iidB c.val List.nil) := ⟨final_ctorB c.val hc, rfl⟩
  rw [her, substl_closed _ _ rfl]
  refine compR_val ρB hv ?_
  obtain ⟨xi, hs, t, ht, hct, hA⟩ := ctor_value hm hi hE HS hb hHc hΓ (is := is) (fds := fds) (recFds := recFds) hγ
  rw [hA, ht]
  refine (SI hm hi).relO_enc.2 ((rel_codeF hm hi _ (kleene.{u} ρB) (relBI hm hi) hs _ _).2 ?_)
  rw [Equiv.apply_symm_apply]
  exact ⟨hv, fun _ _ _ e' => by rw [ctorIdx_cast, hct]⟩

end B

/-- **First-order realizers of `B`**: a value of `B` realised by `construct iidB 1 []` is
`⟦B.t⟧`. -/
theorem hfo_B (o : (MI hm hi).Obj)
    (ho : (SI hm hi).RelO ((MI hm hi).decode
      (den E (MI hm hi) H ν0 Ctx.nil (mB ηB) Fin.elim0)) o (.construct iidB 1 List.nil)) :
    o = den E (MI hm hi) H ν0 Ctx.nil (mT ηB) Fin.elim0 := by
  have hΓ0 : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok := .nil
  obtain ⟨xi, hs, t, ht, hct, hA⟩ := ctor_value hm hi hE HS hb hHc hΓ0 (s := 0) (c := 1) (ls := Fin.elim0)
    (ps := Fin.elim0) (fds := Fin.elim0) (recFds := Fin.elim0) (is := Fin.elim0)
    (γ := Fin.elim0) trivial
  unfold mB at ho
  unfold mT
  rw [hA] at ho
  obtain ⟨z, hz, hr⟩ := ho
  have hr' := (rel_codeF hm hi _ (kleene.{u} ρB) (relBI hm hi) hs _ _).1 hr
  have h1 := hr'.2 _ _ _ rfl
  simp only [cast_eq, LBTerm.construct.injEq, true_and, and_true] at h1
  have h3 : ((SmI hm hi).codeEquiv hs) z = t := tree_ext hm hi _ _ (h1.symm.trans hct.symm)
  rw [← hz, ← ((SmI hm hi).codeEquiv hs).symm_apply_apply z, h3, ← ht]


/-- **A value of `B` with a realizer is a constructor value**, and its realizers are the
constructor's λ□ value. -/
theorem maj_real {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin bSig.nlevels → Level 0} {ps : Fin bSig.nparams → Expr ζ 0 n}
    {is : Fin (bSig.nindices s) → Expr ζ 0 n} {γ : Fin n → (MI hm hi).Obj}
    (hγ : CtxVal E (MI hm hi) H ν0 Γ γ) {o : (MI hm hi).Obj}
    (hmem : (MI hm hi).Mem o ((MI hm hi).decode
      (den E (MI hm hi) H ν0 Γ (.ind ηB s ls ps is) γ))) :
    ∃ c : Fin (bSig.nctors s), (∀ w, (SI hm hi).RelO ((MI hm hi).decode
        (den E (MI hm hi) H ν0 Γ (.ind ηB s ls ps is) γ)) o w →
          w = .construct iidB c.val List.nil) ∧
      o = den E (MI hm hi) H ν0 Γ (.ctor ηB s c ls ps Fin.elim0 Fin.elim0) γ := by
  obtain ⟨xi0, hs0, -, -, -, hA0⟩ := ctor_value hm hi hE HS hb hHc hΓ (s := s) (c := 0) (ls := ls) (ps := ps)
    (fds := Fin.elim0) (recFds := Fin.elim0) (is := is) hγ
  rw [hA0] at hmem ⊢
  obtain ⟨y, hy⟩ := hmem
  let c : Fin (bSig.nctors s) := ⟨ctorIdx hm hi (((SmI hm hi).codeEquiv hs0) y), ctorIdx_lt hm hi _⟩
  obtain ⟨xi1, hs1, t1, ht1, hct1, hA1⟩ := ctor_value hm hi hE HS hb hHc hΓ (s := s) (c := c) (ls := ls)
    (ps := ps) (fds := Fin.elim0) (recFds := Fin.elim0) (is := is) hγ
  obtain rfl : xi0 = xi1 := (args_eq hm hi Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 xi0 xi1).2.2
  refine ⟨c, fun w hw => ?_, ?_⟩
  · obtain ⟨y', hy', hr⟩ := hw
    obtain rfl : y' = y := (MI hm hi).enc_inj _ (hy'.trans hy.symm)
    exact ((rel_codeF hm hi _ (kleene.{u} ρB) (relBI hm hi) hs0 _ _).1 hr).2 _ _ _ rfl
  · have h3 : ((SmI hm hi).codeEquiv hs0) y = t1 := tree_ext hm hi _ _ hct1.symm
    rw [ht1, ← hy, ← ((SmI hm hi).codeEquiv hs0).symm_apply_apply y, h3]

/-- **The recursor of `B` is realised by the canonical case analysis.** The node may have
arguments convertible to typed ones (the right side of `recrDF`). -/
theorem real_recrB
    (hEpr : ∀ s ms m, Ep.recr ηB s ms m = .case (iidB, 0) m (brs0 ms)) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin bSig.nlevels → Level 0} {l : Level 0}
    {ps : Fin bSig.nparams → Expr ζ 0 n} {ms : Fin bSig.nsorts → Expr ζ 0 n}
    {mins : (s : Fin bSig.nsorts) → Fin (bSig.nctors s) → Expr ζ 0 n}
    {is : Fin (bSig.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hal : (E.get ηB).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get ηB).block.paramType ls ps p)
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get ηB).block.motiveType ηB ls ps l s)
    (hmins : ∀ s c, E[Γ] ⊢ mins s c : (E.get ηB).block.caseFnType ηB ls ps ms s c)
    (hmaj : E[Γ] ⊢ maj : .ind ηB s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr ηB s ls l ps' ms' mins' is' maj' ≡ .recr ηB s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get ηB).block.caseFnType ηB ls ps ms s c)
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind ηB s ls ps is)
    (ihmins : ∀ s c, Real E H (SI hm hi) Ep (canonPf E) Γ (mins' s c)
      ((E.get ηB).block.caseFnType ηB ls ps ms s c))
    (ihmaj : Real E H (SI hm hi) Ep (canonPf E) Γ maj' (.ind ηB s ls ps is)) :
    Real E H (SI hm hi) Ep (canonPf E) Γ (.recr ηB s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE (HS) (canonPf_ok hE) hΓ hd'.left hres hl
  have hp : canonPf E Γ (.recr ηB s ls l ps' ms' mins' is' maj') = false := by
    simpa using ((canonPf_ok hE) Γ _ _ l hΓ hd'.left hres).not.2 hl
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  obtain rfl : s = 0 := Subsingleton.elim _ _
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep (canonPf E) Γ (mins' s c)) =
      erS Ep (canonPf E) Γ (mins' 0 0) :: erS Ep (canonPf E) Γ (mins' 0 1) :: List.nil := by
    simp [List.ofFn_succ]
  rw [erS, boxIf_of_not hp, hL]
  rw [hEpr, substl_case]
  have CA := ihmaj γ σ hσ
  obtain ⟨c, hcw, hval⟩ := maj_real hm hi hE HS hb hHc hΓ hγ (snd hE (HS) hΓ hmaj hγ).2
  have hdet : ∀ w, Ev ρB (substl σ (erS Ep (canonPf E) Γ maj')) w →
      w = .construct iidB c.val List.nil := fun w hw => by
    have h := (CA.2 w hw).2
    rw [(snd hE (HS) hΓ hmaj' hγ).1] at h
    exact hcw w h
  obtain ⟨w0, hw0⟩ := CA.1
  have hw0' := hdet w0 hw0
  subst hw0'
  have hc2 : c.val = 0 ∨ c.val = 1 := by
    have h := c.isLt; simp only [bSig] at h; omega
  have hbl : ((erS Ep (canonPf E) Γ (mins' 0 0) :: erS Ep (canonPf E) Γ (mins' 0 1) ::
      List.nil).map (substl σ))[c.val]? = some (substl σ (erS Ep (canonPf E) Γ (mins' 0 c))) := by
    rcases hc2 with h | h
    · have : c = 0 := Fin.ext h
      subst this; rfl
    · have : c = 1 := Fin.ext h
      subst this; rfl
  have hiff := ev_caseB hc2 hw0 hdet hbl
  have CM := ihmins 0 c γ σ hσ
  -- values and types
  have hiota := snd hE (HS) hΓ (iota_B hb hal hps hms hmins c) hγ
  have hv : den E (MI hm hi) H ν0 Γ (mins' 0 c) γ =
      den E (MI hm hi) H ν0 Γ (.recr ηB 0 ls l ps' ms' mins' is' maj') γ := by
    rw [(snd hE (HS) hΓ (hmins' 0 c) hγ).1, ← hiota.1, (snd hE (HS) hΓ hd' hγ).1,
      den_recr, den_recr, hval]
    congr 1
    funext i; exact i.elim0
  have ht : (MI hm hi).decode (den E (MI hm hi) H ν0 Γ
        ((E.get ηB).block.caseFnType ηB ls ps ms 0 c) γ) =
      (MI hm hi).decode (den E (MI hm hi) H ν0 Γ
        (Inductive.motiveResult (ms 0) is maj) γ) := by
    rw [caseFnType_B hb]
    simp only [Inductive.motiveResult, Expr.apps_zero, den_app, hval]
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨r, hr⟩ := CM.1
    exact ⟨r, (hiff r).2 hr⟩
  · obtain ⟨hvr, hrr⟩ := CM.2 r ((hiff r).1 hr)
    rw [hv, ht] at hrr
    exact ⟨hvr, hrr⟩

end NaturalModel.Struct3.BlockBI
