import NaturalModel.Struct3.SK.NatSKC

/-!
# The recursor of `Nat` realised in the model of `SK/`

The claim along trees (the unfolded λ□ fixpoint `fnN` of `NatK.lean` applied to a realizer of a
tree realises the value of the recursor at the tree) and `real_recrN`, as `rec_claimL` and
`real_recrL` for `List` without the parameter and the head. The typings of the minor premise of
`succ` are those of `NatRecK.lean` (`ΓN1`, `ihN`, `codN`).
-/

namespace NaturalModel.Struct3.SK.NS

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS indN_typed mN_typed mZ_typed mS_typed)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.NatI (iidN recHN fixN)
open NaturalModel.Struct3.NatK (lenvNB fnN ΓN1 ihN ΓN2 codN hΓ1 hΓ2 ihN_typed codN_typed piN_typed
  caseFnType_zeroG caseFnType_succG motiveType_G)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
  {X : GlobalDeclarations}

theorem rnt_val {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρNX X))} {us : Fin 0 → ℕ}
    {pv : Fin 0 → (MR hm hi (ρNX X)).Obj} {x : IdxSet (MR hm hi (ρNX X)) nSig}
    (t : Block.Tree E₀ (MR hm hi (ρNX X)) H₀ nBlock us pv x) {v : LBTerm} (h : RNt hm hi t v) :
    Val (ρNX X) v := by
  cases t with
  | sup x a ch => exact h.1

theorem treeVal_eqN {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρNX X))}
    {W : TreeRelK (MR hm hi (ρNX X)) LBTerm}
    (hsA : ∀ us pv x, (SKN hm hi W).Small 0 (Block.Tree E₀ (MR hm hi (ρNX X)) H₀ nBlock us pv x))
    {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi (ρNX X)).Obj} {x : IdxSet (MR hm hi (ρNX X)) nSig}
    (t : Block.Tree E₀ (MR hm hi (ρNX X)) H₀ nBlock us pv x) :
    Block.treeVal E₀ (MR hm hi (ρNX X)) H₀ nBlock us pv (SKN hm hi W) x t =
      (MR hm hi (ρNX X)).enc ⟨1, (SKN hm hi W).codeK (hsA us pv x)⟩
        (((SKN hm hi W).codeKEquiv (hsA us pv x)).symm t) := by
  unfold Block.treeVal
  rw [level_n]
  dsimp only
  rw [dif_pos (fun y => hsA us pv y)]

/-! ## The claim along trees -/

section Claim

variable {ζ : Sigs} {E : Env ζ} {ηN : Head ζ (.inductive nSig)}
  (hn : (E.get ηN).block = nBlock)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρNX X))}
  {W : TreeRelK (MR hm hi (ρNX X)) LBTerm}
  (hsA : ∀ us pv x, (SKN hm hi W).Small 0 (Block.Tree E₀ (MR hm hi (ρNX X)) H₀ nBlock us pv x))
  (hE₀ : EnvWF E₀) (HS₀ : ∀ us, HeadSound E₀ (MR hm hi (ρNX X)) H₀ us)
  (hWN' : ∀ us pv xi t v, W E₀ H₀ nBlock us pv xi t v ↔ RNt hm hi t v)
  {H : HeadSem ζ (MR hm hi (ρNX X))} (hE : EnvWF E) (HS : HeadSound E (MR hm hi (ρNX X)) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor ηN s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi (ρNX X)) H₀ nBlock us pv (SKN hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηN 0 us pv iv =
    Block.indVal E₀ (MR hm hi (ρNX X)) H₀ nBlock us pv (SKN hm hi W) 0 iv)
  {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {m : Expr ζ 0 n} {l : Level 0}
  (hl0 : l.eval ν0 ≠ 0) (hmt : E[Γ] ⊢ m : .forallE (mN ηN) (.sort l))
  {γ : Fin n → (MR hm hi (ρNX X)).Obj} (hγ : CtxVal E (MR hm hi (ρNX X)) H ν0 Γ γ)
  {minsv : (s : Fin 1) → Fin (nSig.nctors s) → (MR hm hi (ρNX X)).Obj} {zv sv : LBTerm}
  (hzc : closedn 0 zv = true) (hsc : closedn 0 sv = true)
  (hZ : Val (ρNX X) zv ∧ (SR hm hi (ρNX X)).RelO
    ((MR hm hi (ρNX X)).decode (den E (MR hm hi (ρNX X)) H ν0 Γ (.app m (mZ ηN)) γ)) (minsv 0 0) zv)
  (hS : Val (ρNX X) sv ∧ (SR hm hi (ρNX X)).RelO ((MR hm hi (ρNX X)).decode (den E (MR hm hi (ρNX X)) H ν0 Γ
    (.forallE (mN ηN) (.forallE (ihN m) (codN ηN m))) γ)) (minsv 0 1) sv)
include hsA hE₀ HS₀ hWN' hE HS hn hHc hHi hΓ hl0 hmt hγ hzc hsc hZ hS

set_option Elab.async false in
/-- **The recursor of `Nat` along trees.** -/
theorem rec_claimN :
    ∀ {x : IdxSet (MR hm hi (ρNX X)) nSig}
      (t : Block.Tree E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 x) (v : LBTerm),
      RNt hm hi t v →
        CompR (ρNX X) ((SR hm hi (ρNX X)).RelO ((MR hm hi (ρNX X)).decode ((MR hm hi (ρNX X)).app
          (den E (MR hm hi (ρNX X)) H ν0 Γ m γ)
          (Block.treeVal E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 (SKN hm hi W) x t)))
          (Block.recVal E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 (SKN hm hi W)
            (l.eval ν0) minsv x t))
          (.app (fnN zv sv) v) := by
  intro x t
  have hI₀ : InductiveWF E₀ (nBlock (ζ := ζ₀)) := nBlock_wf E₀
  have hS0 : ∀ k, (nBlock (ζ := ζ₀)).level.eval Fin.elim0 = k + 1 → ∀ x,
      (SKN hm hi W).Small k (Block.Tree E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 x) := by
    intro k hk x
    obtain rfl : k = 0 := by rw [level_n] at hk; omega
    exact hsA _ _ x
  induction t with
  | sup x a ch ih =>
    obtain ⟨⟨c, hc⟩, fv, hfv⟩ := a
    obtain ⟨s, iv⟩ := x
    obtain rfl : s = 0 := Subsingleton.elim _ _
    have htv := (Block.ctorVal_recFieldVals (S := SKN hm hi W) hS0
      ⟨0, iv⟩ ⟨⟨c, hc⟩, fv, hfv⟩ ch
      (Block.appChain_recFieldVals hE₀ hI₀ (HS₀ _) hS0 _ _ ch)).symm
    intro v hv
    rcases c with _ | _ | c
    · -- `zero`
      obtain rfl : fv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      have hL := htv.trans (show _ = den E (MR hm hi (ρNX X)) H ν0 Γ (mZ ηN) γ by
        rw [mZ, den_ctor, hHc]
        congr 1
        · funext i; exact i.elim0
        · funext i; exact i.elim0
        · funext i; exact i.elim0
        · funext i; exact i.elim0)
      have hZ2 := hZ.2
      rw [den_app, ← hL] at hZ2
      obtain rfl : v = .construct iidN 0 List.nil := hv.2.1 rfl
      have hev := ev_fnN_zero hzc hsc (sv := sv) hZ.1.1
      refine ⟨⟨zv, hev⟩, fun r hr => ?_⟩
      rw [Test.LBEval.deterministic hr hev]
      exact ⟨hZ.1, hZ2⟩
    · -- `succ`
      obtain rfl : fv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      obtain ⟨vt, rfl, hrt⟩ := hv.2.2 (by simp)
      have hpos : Nonempty (Block.Pos E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩) := by
        refine ⟨⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0, ?_⟩⟩
        have h := hfv.1
        show CtxVal E₀ (MR hm hi (ρNX X)) H₀ Fin.elim0 (Block.fieldCtx nBlock 0 ⟨0 + 1, hc⟩ ++
          (Ctx.nil : Ctx ζ₀ 0 (nSig.nparams + (nSig.ctors 0 ⟨0 + 1, hc⟩).nfields)
            (nSig.nparams + (nSig.ctors 0 ⟨0 + 1, hc⟩).nfields + 0)))
          (Fin.append (Fin.append (Fin.elim0 : Fin 0 → (MR hm hi (ρNX X)).Obj) Fin.elim0)
            (Fin.elim0 : Fin 0 → (MR hm hi (ρNX X)).Obj))
        rw [Fin.append_elim0]
        exact h
      obtain ⟨⟨⟨f, hf⟩, tv, htv'⟩⟩ := hpos
      obtain rfl : f = 0 := by
        have h := hf
        simp at h
        omega
      obtain rfl : tv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
      have happ := Block.appChain_recFieldVals (S := SKN hm hi W) hE₀ hI₀ (HS₀ _) hS0 _ _ ch
      have hT : Block.recFieldVals E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0
          (SKN hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩ ch ⟨0, Nat.zero_lt_one⟩ =
          Block.treeVal E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 (SKN hm hi W) _
            (ch ⟨⟨0, hf⟩, Fin.elim0, htv'⟩) :=
        happ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩
      have hIH : Block.ihVals E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 (l.eval ν0)
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩
          (fun b => Block.recVal E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0
            (SKN hm hi W) (l.eval ν0) minsv _ (ch b)) ⟨0, Nat.zero_lt_one⟩ =
          Block.recVal E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 (SKN hm hi W)
            (l.eval ν0) minsv _ (ch ⟨⟨0, hf⟩, Fin.elim0, htv'⟩) := by
        unfold Block.ihVals
        erw [lamLv_nil]
        exact dif_pos htv'
      set T := Block.recFieldVals E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0
          (SKN hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩ ch ⟨0, Nat.zero_lt_one⟩ with hTdef
      set IH := Block.ihVals E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 (l.eval ν0)
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩
          (fun b => Block.recVal E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0
            (SKN hm hi W) (l.eval ν0) minsv _ (ch b)) ⟨0, Nat.zero_lt_one⟩ with hIHdef
      have hvt := rnt_val hm hi _ (hrt ⟨⟨0, hf⟩, Fin.elim0, htv'⟩)
      have hrT : (SR hm hi (ρNX X)).RelO ((MR hm hi (ρNX X)).decode
          (den E (MR hm hi (ρNX X)) H ν0 Γ (mN ηN) γ)) T vt := by
        rw [decode_N hm hi hsA hHi γ (Block.src E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0
          ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩ ⟨⟨0, hf⟩, Fin.elim0, htv'⟩).2]
        rw [hT, treeVal_eqN hm hi hsA]
        exact (SR hm hi (ρNX X)).relO_enc.2 ((rel_codeKK hm hi _ _ W _ _ _).2
          ((hWN' _ _ _ _ _).2 (by erw [Equiv.apply_symm_apply]; exact hrt _)))
      have hγ1 : CtxVal E (MR hm hi (ρNX X)) H ν0 (ΓN1 ηN Γ)
          (Fin.snoc (α := fun _ => (MR hm hi (ρNX X)).Obj) γ T) :=
        ctxVal_init.2 ⟨hγ, (SR hm hi (ρNX X)).relO_mem hrT⟩
      have hdI : den E (MR hm hi (ρNX X)) H ν0 (ΓN1 ηN Γ) (ihN m)
          (Fin.snoc (α := fun _ => (MR hm hi (ρNX X)).Obj) γ T) =
          (MR hm hi (ρNX X)).app (den E (MR hm hi (ρNX X)) H ν0 Γ m γ) T := by
        simp only [ihN, den_app, den_var, Fin.snoc_last]
        rw [den_wk hE hΓ ⟨_, mN_typed hn⟩ hmt]
      have CI := ih ⟨⟨0, hf⟩, Fin.elim0, htv'⟩ vt (hrt _)
      have CI' := compR_fwd (fun r hr => ev_fixN_app hzc hsc (.atom rfl) hvt.1.1 hr) CI
      have hl2 : (Level.imax l l).eval ν0 ≠ 0 := by
        simp only [Level.eval_imax]; exact ModelCore.imax_ne_zero hl0
      have C1 := comp_app_val (S := SR hm hi (ρNX X)) hE HS hΓ (mN_typed hn) (piN_typed hn hΓ hmt)
        hl2 hγ hS.2 hvt hrT
      have D3 := compR_app (ρNX X) C1.1 CI'.1 (fun wf wI hwf hwI => by
        obtain ⟨-, hrf⟩ := C1.2 wf hwf
        obtain ⟨hvI, hrI⟩ := CI'.2 wI hwI
        exact comp_app_val (S := SR hm hi (ρNX X)) hE HS (hΓ1 hn hΓ) (ihN_typed hn hΓ hmt)
          (codN_typed hn hΓ hmt) hl0 hγ1 (x := IH) hrf hvI (by rw [hdI, hT, hIH]; exact hrI))
      have hdC : den E (MR hm hi (ρNX X)) H ν0 (ΓN2 ηN Γ m) (codN ηN m)
          (Fin.snoc (α := fun _ => (MR hm hi (ρNX X)).Obj)
            (Fin.snoc (α := fun _ => (MR hm hi (ρNX X)).Obj) γ T) IH) =
          (MR hm hi (ρNX X)).app (den E (MR hm hi (ρNX X)) H ν0 Γ m γ)
            (Block.ctorVal E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 (SKN hm hi W) 0
              ⟨0 + 1, hc⟩ Fin.elim0
              (Block.recFieldVals E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0
                (SKN hm hi W) ⟨0, iv⟩ ⟨⟨0 + 1, hc⟩, Fin.elim0, hfv⟩ ch)) := by
        simp only [codN, den_app, den_ctor]
        rw [den_wk hE (hΓ1 hn hΓ) ⟨_, ihN_typed hn hΓ hmt⟩ (hmt.wk (mN ηN)),
          den_wk hE hΓ ⟨_, mN_typed hn⟩ hmt, hHc]
        congr 1
        congr 1
        · funext i; exact i.elim0
        · funext i; exact i.elim0
        · funext i; exact i.elim0
        · funext f
          fin_cases f
          simp [den_var, Fin.snoc, T]
      refine compR_fwd (fun r hr => ev_fnN_succ hzc hsc hvt.1 hvt.2 hr) ?_
      refine compR_mono (ρNX X) (fun w hw => ?_) D3
      rw [hdC] at hw
      rw [htv]
      erw [Block.recVal_sup]
      exact hw
    · exact absurd hc (by simp)

end Claim

/-! ## The recursor node -/

section Recr

variable {ζ : Sigs} {E : Env ζ} {ηN : Head ζ (.inductive nSig)}
  (hn : (E.get ηN).block = nBlock)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρNX X))}
  {W : TreeRelK (MR hm hi (ρNX X)) LBTerm}
  (hsA : ∀ us pv x, (SKN hm hi W).Small 0 (Block.Tree E₀ (MR hm hi (ρNX X)) H₀ nBlock us pv x))
  (hE₀ : EnvWF E₀) (HS₀ : ∀ us, HeadSound E₀ (MR hm hi (ρNX X)) H₀ us)
  (hWN' : ∀ us pv xi t v, W E₀ H₀ nBlock us pv xi t v ↔ RNt hm hi t v)
  {H : HeadSem ζ (MR hm hi (ρNX X))} (hE : EnvWF E) (HS : HeadSound E (MR hm hi (ρNX X)) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor ηN s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi (ρNX X)) H₀ nBlock us pv (SKN hm hi W) s c fv rv)
  (hHi : ∀ us pv iv, H.ind ηN 0 us pv iv =
    Block.indVal E₀ (MR hm hi (ρNX X)) H₀ nBlock us pv (SKN hm hi W) 0 iv)
  (hHr : ∀ us u pv mv mins iv maj, H.recr ηN 0 us u pv mv mins iv maj =
    recrVal (SKN hm hi W) ζ₀ E₀ H₀ nSig nBlock 0 us u pv mv mins iv maj)
  {Ep : ErParams ζ}
  (hEpr : ∀ s ms m, Ep.recr ηN s ms m = mkApps recHN (ms ++ m :: List.nil))

set_option Elab.async false in
include hsA hE₀ HS₀ hWN' hE HS hn hHc hHi hHr hEpr in
/-- **The recursor of `Nat` is realised by the canonical λ□ fixpoint** in the model of `SK/`.
The node may have arguments convertible to typed ones (the right side of `recrDF`). -/
theorem real_recrN {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin nSig.nlevels → Level 0} {l : Level 0}
    {ps : Fin nSig.nparams → Expr ζ 0 n} {ms : Fin nSig.nsorts → Expr ζ 0 n}
    {mins : (s : Fin nSig.nsorts) → Fin (nSig.nctors s) → Expr ζ 0 n}
    {is : Fin (nSig.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get ηN).block.motiveType ηN ls ps l s)
    (hmaj : E[Γ] ⊢ maj : .ind ηN s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr ηN s ls l ps' ms' mins' is' maj' ≡ .recr ηN s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get ηN).block.caseFnType ηN ls ps ms s c)
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind ηN s ls ps is)
    (ihmins : ∀ s c, Real E H (SR hm hi (ρNX X)) Ep (canonPf E) Γ (mins' s c)
      ((E.get ηN).block.caseFnType ηN ls ps ms s c))
    (ihmaj : Real E H (SR hm hi (ρNX X)) Ep (canonPf E) Γ maj' (.ind ηN s ls ps is)) :
    Real E H (SR hm hi (ρNX X)) Ep (canonPf E) Γ (.recr ηN s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl0 : l.eval ν0 = 0
  · exact real_proof hE HS (canonPf_ok hE) hΓ hd'.left hres hl0
  have hp : canonPf E Γ (.recr ηN s ls l ps' ms' mins' is' maj') = false := by
    simpa using ((canonPf_ok hE) Γ _ _ l hΓ hd'.left hres).not.2 hl0
  obtain rfl : s = 0 := Subsingleton.elim _ _
  obtain rfl : ls = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : ps = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : is = Fin.elim0 := funext fun i => i.elim0
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep (canonPf E) Γ (mins' s c)) =
      erS Ep (canonPf E) Γ (mins' 0 0) :: erS Ep (canonPf E) Γ (mins' 0 1) :: List.nil := by
    simp [List.ofFn_succ]
  rw [erS, boxIf_of_not hp, hL, hEpr]
  change Comp (SR hm hi (ρNX X)) _ _ (substl σ (.app (.app (.app recHN (erS Ep (canonPf E) Γ (mins' 0 0)))
    (erS Ep (canonPf E) Γ (mins' 0 1))) (erS Ep (canonPf E) Γ maj')))
  rw [substl_app, substl_app, substl_app, substl_closed _ _ rfl]
  obtain ⟨zv, hzv⟩ := (ihmins 0 0 γ σ hσ).1
  obtain ⟨hZv, hZr⟩ := (ihmins 0 0 γ σ hσ).2 zv hzv
  obtain ⟨sv, hsv⟩ := (ihmins 0 1 γ σ hσ).1
  obtain ⟨hSv, hSr⟩ := (ihmins 0 1 γ σ hσ).2 sv hsv
  obtain ⟨w, hw'⟩ := (ihmaj γ σ hσ).1
  obtain ⟨-, hwr⟩ := (ihmaj γ σ hσ).2 w hw'
  rw [(snd hE HS hΓ hmaj' hγ).1] at hwr
  have hdec : (MR hm hi (ρNX X)).decode (den E (MR hm hi (ρNX X)) H ν0 Γ
      (.ind ηN 0 Fin.elim0 Fin.elim0 Fin.elim0) γ) =
      ⟨1, (SKN hm hi W).codeK (hsA Fin.elim0 Fin.elim0 ⟨0, Fin.elim0⟩)⟩ :=
    decode_N hm hi hsA hHi γ Fin.elim0
  rw [hdec] at hwr
  obtain ⟨y, hy, hry⟩ := hwr
  set t := ((SKN hm hi W).codeKEquiv (hsA Fin.elim0 Fin.elim0 ⟨0, Fin.elim0⟩)) y with ht
  have hyt : (MR hm hi (ρNX X)).enc _ y =
      (MR hm hi (ρNX X)).enc ⟨1, (SKN hm hi W).codeK (hsA Fin.elim0 Fin.elim0 ⟨0, Fin.elim0⟩)⟩
        (((SKN hm hi W).codeKEquiv (hsA Fin.elim0 Fin.elim0 ⟨0, Fin.elim0⟩)).symm t) := by
    rw [ht, Equiv.symm_apply_apply]
  have hwt : RNt hm hi t w := (hWN' _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ y w).1 hry)
  have hmt : E[Γ] ⊢ ms 0 : .forallE (mN ηN) (.sort l) := by
    have h := hms 0; rw [motiveType_G hn] at h; exact h
  have hZ : Val (ρNX X) zv ∧ (SR hm hi (ρNX X)).RelO ((MR hm hi (ρNX X)).decode
      (den E (MR hm hi (ρNX X)) H ν0 Γ (.app (ms 0) (mZ ηN)) γ))
      (den E (MR hm hi (ρNX X)) H ν0 Γ (mins 0 0) γ) zv := by
    refine ⟨hZv, ?_⟩
    have h := hZr
    rw [caseFnType_zeroG hn, (snd hE HS hΓ (hmins' 0 0) hγ).1] at h
    exact h
  have hS : Val (ρNX X) sv ∧ (SR hm hi (ρNX X)).RelO ((MR hm hi (ρNX X)).decode (den E (MR hm hi (ρNX X)) H ν0 Γ
      (.forallE (mN ηN) (.forallE (ihN (ms 0)) (codN ηN (ms 0)))) γ))
      (den E (MR hm hi (ρNX X)) H ν0 Γ (mins 0 1) γ) sv := by
    refine ⟨hSv, ?_⟩
    have h := hSr
    rw [caseFnType_succG hn, (snd hE HS hΓ (hmins' 0 1) hγ).1] at h
    exact h
  have C := rec_claimN hm hi hn hsA hE₀ HS₀ hWN' hE HS hHc hHi hΓ hl0 hmt hγ
    (minsv := fun s c => den E (MR hm hi (ρNX X)) H ν0 Γ (mins s c) γ) hZv.2 hSv.2 hZ hS t w hwt
  have C' := compR_fwd (fun r hr => ev_fixN_app hZv.2 hSv.2 (ev_head hZv.2 hSv.2 hzv hsv)
    hw' hr) C
  have hv : den E (MR hm hi (ρNX X)) H ν0 Γ (.recr ηN 0 Fin.elim0 l ps' ms' mins' is' maj') γ =
      Block.recVal E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 (SKN hm hi W)
        (l.eval ν0) (fun s c => den E (MR hm hi (ρNX X)) H ν0 Γ (mins s c) γ) _ t := by
    rw [(snd hE HS hΓ hd' hγ).1, den_recr, ← hy, hyt, hHr, ← treeVal_eqN hm hi hsA t]
    have e1 : (fun i => ((Fin.elim0 : Fin 0 → Level 0) i).eval ν0) = Fin.elim0 :=
      funext fun i => i.elim0
    have e3 : (fun p => den E (MR hm hi (ρNX X)) H ν0 Γ ((Fin.elim0 : Fin 0 → Expr ζ 0 n) p) γ) =
      Fin.elim0 := funext fun i => i.elim0
    simp only [e1, e3]
    exact Block.recrVal_treeVal (level_n Fin.elim0) (fun x => hsA _ _ x) _ _ _ 0 _ t
  have hT : (MR hm hi (ρNX X)).decode (den E (MR hm hi (ρNX X)) H ν0 Γ
      (Inductive.motiveResult (ms 0) Fin.elim0 maj) γ) =
      (MR hm hi (ρNX X)).decode ((MR hm hi (ρNX X)).app (den E (MR hm hi (ρNX X)) H ν0 Γ (ms 0) γ)
        (Block.treeVal E₀ (MR hm hi (ρNX X)) H₀ nBlock Fin.elim0 Fin.elim0 (SKN hm hi W) _ t)) := by
    simp only [Inductive.motiveResult, Expr.apps_zero, den_app]
    rw [← hy, hyt, ← treeVal_eqN hm hi hsA t]
  unfold Comp
  rw [hv, hT]
  exact C'

end Recr

end NaturalModel.Struct3.SK.NS
