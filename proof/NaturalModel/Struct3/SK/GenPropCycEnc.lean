import NaturalModel.Struct3.SK.GenPropCyc

set_option autoImplicit false

/-!
# Subsingleton eliminators under a recursor erasure given by its runs

`real_recrC_enc`, `headOC_C_enc`, `headOC_C_eq_enc`: `real_recrC`, `headOC_C`, `headOC_C_eq` with
the equation `Ep.recr = RSv` replaced by: `Ep.recr` commutes with closing substitutions (`hsub`)
and, at closed minor premises (as many as constructors) and the major premise `□` (the erasure of
a proof), has every value of `RSv` among its values (`hev`). The major premise of such a recursor
is a proof, so its erasure is `□`.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof CategoryTheory
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.SK (PiRelL RelTeleL relO_piLv_iff piRelL_mono piRelL_app piRelL_lams
  relTeleL_closed)
open NaturalModel.Struct3 (fields_none comp_appBoxes_none rctx_closed rctx_len erS_closed
  ErExtendsP OCAt openCasesX_of_OCAt)

universe u

section recr

variable {M : StructModel.{u}} {ρ : RParams} {S' : AsmStruct M (kleene.{u} ρ)} {Sm : SmallModelK M}
variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ} {pf : ProofOracle ζ}

set_option maxHeartbeats 2000000 in
/-- `real_recrC` under a recursor erasure given by its runs. -/
theorem real_recrC_enc {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat}
    {fl : (s : Fin ns) → Fin (Ns s) → Fin N} {k j : Fin N → Nat}
    {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns}
    {η : Head ζ (.inductive (genSigX nl np ns Ns ni N fl k j ar tg))}
    (law : FlatLaw ns Ns N fl) (hNs : ∀ s, Ns s ≤ 1) (F : Nat) (hF : ns < F)
    (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
    (hOK : BlockOK Sm (recrVal Sm) E H η)
    (hfl : ∀ s c f, (((E.get η).block.ctors s c).ordinary f).level = .zero)
    (hsub : ∀ s xs t (σ : List LBTerm), (∀ u ∈ σ, closedn 0 u = true) →
      substl σ (Ep.recr η s xs t) = Ep.recr η s (xs.map (substl σ)) (substl σ t))
    (hev : ∀ (s : Fin ns) (xs : List LBTerm), xs.length = N → (∀ x ∈ xs, closedn 0 x = true) →
      ∀ r, Ev ρ (RSv Ns fl k j ar tg F s xs) r → Ev ρ (Ep.recr η s xs .box) r)
    (hc : Ep.Closed)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ns}
    {ls : Fin nl → Level 0} {l : Level 0}
    {ps : Fin np → Expr ζ 0 n} {ms : Fin ns → Expr ζ 0 n}
    {mins : (s : Fin ns) → Fin (Ns s) → Expr ζ 0 n}
    {is : Fin (ni s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps l t)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    (h0' : Level.eval (fun i => (ls i).eval ν0) (E.get η).block.level = 0)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr η s ls l ps' ms' mins' is' maj' ≡ .recr η s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get η).block.caseFnType η ls ps ms s c)
    (ihmins : ∀ s c, Real E H S' Ep pf Γ (mins' s c)
      ((E.get η).block.caseFnType η ls ps ms s c))
    (hmajp : pf Γ maj' = true) :
    Real E H S' Ep pf Γ (.recr η s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS hpf hΓ hd'.left hres hl
  have hp : pf Γ (.recr η s ls l ps' ms' mins' is' maj') = false := by
    simpa using (hpf Γ _ _ l hΓ hd'.left hres).not.2 hl
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS₀⟩ := hOK
  have hblk : (E.get (Head.here.map pre.sigs)).block = (I₀.map stepP).map pre.sigs := by
    rw [Env.get_map]; rfl
  have hfl₀ : ∀ s c f, ((I₀.ctors s c).ordinary f).level = .zero := fun s c f => by
    have h := hfl s c f; rw [hblk] at h; exact h
  have h0 : Level.eval (fun i => (ls i).eval ν0) I₀.level = 0 := by rw [hblk] at h0'; exact h0'
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  rw [erS, boxIf_of_not hp, hsub s _ _ σ (rctx_closed hσ),
    NaturalModel.Struct3.erS_of_pf hmajp, substl_closed _ _ rfl]
  have hmem := (snd hE HS hΓ hmaj hγ).2
  rw [den_ind, hX.ind Head.here] at hmem
  change M.Mem _ (M.decode (Block.indVal E₀ M H₀ I₀ _ _ Sm s _)) at hmem
  simp only [Block.indVal, h0] at hmem
  rw [M.decode_tyVal, M.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply] at hmem
  obtain ⟨hnone, hne⟩ := hmem
  have hne : Nonempty (Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E M H ν0 Γ (ps p) γ) ⟨s, fun i => den E M H ν0 Γ (is i) γ⟩) := hne
  have hrec : den E M H ν0 Γ (.recr (Head.here.map pre.sigs) s ls l ps ms mins is maj) γ =
      recrVal Sm ζ₀ E₀ H₀ _ I₀ s (fun i => (ls i).eval ν0) (l.eval ν0)
        (fun p => den E M H ν0 Γ (ps p) γ) (fun t => den E M H ν0 Γ (ms t) γ)
        (fun t c => den E M H ν0 Γ (mins t c) γ) (fun i => den E M H ν0 Γ (is i) γ)
        (den E M H ν0 Γ maj γ) := by
    rw [den_recr, hX.recr Head.here]; rfl
  unfold recrVal at hrec
  simp only [h0, hne, ↓reduceDIte] at hrec
  revert hrec
  generalize Classical.choice hne = t
  intro hrec
  have ihps : ∀ p, Sound E M H ν0 Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) :=
    fun p γ hγ => soundness_env M H ν0 hE HS (hps p) hΓ γ hγ
  have ihms : ∀ t, Sound E M H ν0 Γ (ms t) (ms t)
      ((E.get (Head.here.map pre.sigs)).block.motiveType (Head.here.map pre.sigs) ls ps l t) :=
    fun t γ hγ => soundness_env M H ν0 hE HS (hms t) hΓ γ hγ
  have hmv : (fun s c => den E M H ν0 Γ (mins s c) γ) =
      fun s c => den E M H ν0 Γ (mins' s c) γ := by
    funext s c
    exact (snd hE HS hΓ (hmins' s c) hγ).1.symm
  have hcase := NaturalModel.Struct3.SK.caseRule Sm pre hX hE hE₀ HS₀ ν0 hΓ hps hms
    (fun s c => (hmins' s c).right) ihps ihms
    (fun s c γ hγ => soundness_env M H ν0 hE HS (hmins' s c).right hΓ γ hγ) γ hγ
  rw [hmv] at hcase
  have hvs : ∀ s c, CompR ρ (S'.RelO (M.decode (den E M H ν0 Γ
      ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c) γ))
      (den E M H ν0 Γ (mins' s c) γ))
      ((List.map (substl σ) (List.flatten (List.ofFn fun s => List.ofFn fun c =>
        erS Ep pf Γ (mins' s c)))).getD (fl s c) .box) := by
    intro s c
    rw [law.flatten, List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [Function.comp_apply, Fin.is_lt, ↓reduceDIte, Option.getD_some]
    rw [law.right s c]
    exact ihmins s c γ σ hσ
  have hmsc : ∀ w ∈ List.map (substl σ) (List.flatten (List.ofFn fun s => List.ofFn fun c =>
      erS Ep pf Γ (mins' s c))), closedn 0 w = true := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    obtain ⟨L, hL, hxL⟩ := List.mem_flatten.1 hx
    obtain ⟨s', rfl⟩ := List.mem_ofFn.1 hL
    obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hxL
    refine TargetLift.closedn_substl σ _ 0 (rctx_closed hσ) ?_
    rw [Nat.zero_add, rctx_len hσ]
    exact erS_closed hc Γ _
  have hI₀ := inductiveWF_of_snoc hE₀
  have hE₀' := envWF_of_snoc hE₀
  have C := rec_claimC S' Sm pre hX hE hE₀ HS HS₀ hNs
    (fun s => (reachSet M E₀ H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) s).card)
    hfl₀ hΓ hl h0 hps hms hγ
    (fun _ _ c f tv _ ht hval => card_reach_lt hNs hE₀' hI₀ (HS₀ _) hfl₀ ⟨c, f, tv, rfl, hval⟩ ht)
    (fun s c => den E M H ν0 Γ (mins' s c) γ) _ hmsc hcase hvs _ t F
    (lt_of_le_of_lt (card_reach_le _) hF)
  have hv : den E M H ν0 Γ (.recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj') γ =
      Block.recVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) Sm
        (l.eval ν0) (fun s c => den E M H ν0 Γ (mins' s c) γ) _ t := by
    rw [(snd hE HS hΓ hd' hγ).1, hrec, hmv]
  have hval0 : Block.treeVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E M H ν0 Γ (ps p) γ) Sm _ t = none := by
    unfold Block.treeVal; rw [h0]
  have hres' : den E M H ν0 Γ (Inductive.motiveResult (ms s) is maj) γ =
      M.app (appChain (den E M H ν0 Γ (ms s) γ) (fun i => den E M H ν0 Γ (is i) γ))
        (Block.treeVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
          (fun p => den E M H ν0 Γ (ps p) γ) Sm _ t) := by
    rw [hval0, ← hnone]
    simp only [Inductive.motiveResult, den_app, den_apps]
  show CompR ρ _ _
  have hlen : (List.map (substl σ) (List.flatten (List.ofFn fun s => List.ofFn fun c =>
      erS Ep pf Γ (mins' s c)))).length = N := by
    rw [List.length_map, law.flatten, List.length_ofFn]
  refine NaturalModel.Struct3.compR_fwd (hev s _ hlen hmsc) ?_
  rw [hv, hres']
  exact C

end recr

section certC2

variable {M : StructModel.{u}} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) (Sm : SmallModelK M)

/-- `headOC_C` under a recursor erasure given by its runs. -/
theorem headOC_C_enc {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat}
    {fl : (s : Fin ns) → Fin (Ns s) → Fin N} {k j : Fin N → Nat}
    {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns}
    (law : FlatLaw ns Ns N fl) (hNs : ∀ s, Ns s ≤ 1) (F : Nat) (hF : ns < F)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
    (I : Inductive ζ₀ (genSigX nl np ns Ns ni N fl k j ar tg)) (hlev : I.level = .zero)
    (hfl : ∀ s c f, ((I.ctors s c).ordinary f).level = .zero)
    (hE₀ : EnvWF (E₀.snoc (.inductive I))) (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {Ep : ErParams (ζ₀.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))}
    (hsub : ∀ s xs t (σ : List LBTerm), (∀ u ∈ σ, closedn 0 u = true) →
      substl σ (Ep.recr Head.here s xs t) = Ep.recr Head.here s (xs.map (substl σ)) (substl σ t))
    (hev : ∀ (s : Fin ns) (xs : List LBTerm), xs.length = N → (∀ x ∈ xs, closedn 0 x = true) →
      ∀ r, Ev ρ (RSv Ns fl k j ar tg F s xs) r → Ev ρ (Ep.recr Head.here s xs .box) r) :
    HeadOCc S (E₀.snoc (.inductive I))
      (H₀.snoc (sig := .inductive (genSigX nl np ns Ns ni N fl k j ar tg)) (blockSem Sm (recrVal Sm) E₀ H₀ I))
      Ep Head.here := by
  intro ζ' E' H' Ep' A' pre hX hEp' hc' hE' HS'
  have hOK : BlockOK Sm (recrVal Sm) E' H' (Head.here.map pre.sigs) :=
    ⟨_, E₀, H₀, I, pre, rfl, hX, hE₀, HS₀⟩
  have hlev' : (E'.get (Head.here.map pre.sigs)).block.level = .zero := by
    rw [block_of_pre pre]; exact hlev
  have hfl' : ∀ s c f, (((E'.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).level = .zero :=
    fun s c f => by rw [block_of_pre pre]; exact hfl s c f
  have hsub' : ∀ s xs t (σ : List LBTerm), (∀ u ∈ σ, closedn 0 u = true) →
      substl σ (Ep'.recr (Head.here.map pre.sigs) s xs t) =
        Ep'.recr (Head.here.map pre.sigs) s (xs.map (substl σ)) (substl σ t) :=
    fun s xs t σ hσ => by rw [hEp'.recr, hEp'.recr]; exact hsub s xs t σ hσ
  have hev' : ∀ (s : Fin ns) (xs : List LBTerm), xs.length = N → (∀ x ∈ xs, closedn 0 x = true) →
      ∀ r, Ev ρ (RSv Ns fl k j ar tg F s xs) r → Ev ρ (Ep'.recr (Head.here.map pre.sigs) s xs .box) r :=
    fun s xs hl hc r hr => by rw [hEp'.recr]; exact hev s xs hl hc r hr
  have h0 : ∀ ls : Fin nl → Level 0,
      Level.eval (fun i => (ls i).eval ν0) (E'.get (Head.here.map pre.sigs)).block.level = 0 :=
    fun ls => by rw [hlev']; rfl
  refine ⟨?_, ?_⟩
  · intro n Γ s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ _ _ _ _ _ _ hΓ
    obtain ⟨l, hT⟩ := Defeq.regular hd
    obtain ⟨-, -, -, -, hTs⟩ := Defeq.ind_inv hT
    have hl : l.eval ν0 = 0 := by
      rw [TypeEq.sort_inj hE' hΓ hTs, hlev']; rfl
    exact ⟨fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.left hT hl,
      fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.right hT hl⟩
  · intro n Γ s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj hres
      _ _ ihmins _ _ hΓ
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    obtain ⟨l0, hT0⟩ := Defeq.regular hmaj
    obtain ⟨-, -, -, -, hTs0⟩ := Defeq.ind_inv hT0
    have hl0 : l0.eval ν0 = 0 := by rw [TypeEq.sort_inj hE' hΓ hTs0, hlev']; rfl
    have hp₁ : canonPf E' Γ maj₁ = true := ((canonPf_ok hE') Γ _ _ l0 hΓ hmaj.left hT0).2 hl0
    have hp₂ : canonPf E' Γ maj₂ = true := ((canonPf_ok hE') Γ _ _ l0 hΓ hmaj.symm.left hT0).2 hl0
    refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
      rcases hu with hp | ⟨-, humins, -⟩
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.left hp
    · exact real_recrC_enc law hNs F hF hE' HS' (canonPf_ok hE') hOK hfl' hsub' hev' hc' hΓ
        (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left (h0 ls) hd.left
        (fun s c => (hmins s c).left) (fun s c => (ihmins s c hΓ).1 (humins s c)) hp₁
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.right hp
    · exact real_recrC_enc law hNs F hF hE' HS' (canonPf_ok hE') hOK hfl' hsub' hev' hc' hΓ
        (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left (h0 ls) hd.symm
        (fun s c => (hmins s c).symm) (fun s c => (ihmins s c hΓ).2 (humins s c)) hp₂

/-- `headOC_C_enc` along an equation of signatures. -/
theorem headOC_C_eq_enc {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat}
    {fl : (s : Fin ns) → Fin (Ns s) → Fin N} {k j : Fin N → Nat}
    {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns} {ι : IndSig}
    (e : ι = genSigX nl np ns Ns ni N fl k j ar tg)
    (law : FlatLaw ns Ns N fl) (hNs : ∀ s, Ns s ≤ 1) (F : Nat) (hF : ns < F)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
    (I : Inductive ζ₀ ι) (hlev : I.level = .zero)
    (hfl : ∀ s c f, ((I.ctors s c).ordinary f).level = .zero)
    (hE₀ : EnvWF (E₀.snoc (.inductive I))) (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {Ep : ErParams (ζ₀.snoc (.inductive ι))}
    (hsub : ∀ s xs t (σ : List LBTerm), (∀ u ∈ σ, closedn 0 u = true) →
      substl σ (Ep.recr Head.here s xs t) = Ep.recr Head.here s (xs.map (substl σ)) (substl σ t))
    (hev : ∀ (s : Fin ns) (xs : List LBTerm), xs.length = N → (∀ x ∈ xs, closedn 0 x = true) →
      ∀ r, Ev ρ (RSv Ns fl k j ar tg F s xs) r → Ev ρ (Ep.recr Head.here s xs .box) r) :
    HeadOCc S (E₀.snoc (.inductive I))
      (H₀.snoc (sig := .inductive ι) (blockSem Sm (recrVal Sm) E₀ H₀ I)) Ep Head.here := by
  subst e
  exact headOC_C_enc S Sm law hNs F hF I hlev hfl hE₀ HS₀ hsub hev

end certC2

end NaturalModel.Struct3.SK.GP
