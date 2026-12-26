import NaturalModel.Struct3.SK.GenRecXHead
import NaturalModel.Struct3.SK.GenPropMut
import NaturalModel.Struct3.SK.GenRecX2

set_option autoImplicit false

/-!
# The recursor of a block of `genSigX` under a recursor erasure given by its runs, with the
# substitution condition on runs

`GenRecXEnc.lean` with `hsub` on runs: every value of the erased recursor at the substituted
minor and major premises is a value of the substituted erased recursor (in place of the equation of
the two). The proof composes it with `compR_fwd`. `real_recrGX` realises the recursor of a block of `genSigX` when the erasure sends it to
`recGPI iid` applied to the major premise and the minor premises. `real_recrGX_encE` realises it
for any erasure `Ep.recr` that commutes with closing substitutions (`hsub`) and has every value
of `recGPI`'s application among its values, at closed minor premises with values and a closed
major premise whose value satisfies a property `P` of the realizers of trees (`hev`, `hP`).
Total correctness transfers along `compR_fwd` (λ□ evaluation is deterministic).
`oc_recr_genX_encE`, `headOCc_genX_encE`: the certificate of the block's head.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK (PiRelL RelTeleL relO_piLv_iff piRelL_mono piRelL_app piRelL_lams
  relTeleL_closed)
open NaturalModel.Struct3 (compR_fwd rctx_closed rctx_len erS_closed)

universe u w

section claim

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {nl np N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
variable {ρ : RParams} {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => k c + j c)]
  {ns : Nat} {Ns : Fin ns → Nat} {ni : Fin ns → Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
  {tg : (c : Fin N) → Fin (j c) → Fin ns}
variable (W : TreeRelK (MR hm hi (ρ)) LBTerm)

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρ))}
  {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρ))}
  {I₀ : Inductive ζ₀ (genSigX nl np ns Ns ni N fl k j ar tg)}
  (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive (genSigX nl np ns Ns ni N fl k j ar tg))
    (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I₀)).ExtendsP pre.sigs H)
  (hE : EnvWF E) (hE₀ : EnvWF (E₀.snoc (.inductive I₀)))
  (HS : HeadSound E (MR hm hi (ρ)) H ν0)
  (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi (ρ)) H₀ ν)
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, I₀.level.eval us ≠ 0 → I₀.level.eval us = lev us + 1)
  (hs : ∀ us, I₀.level.eval us ≠ 0 → ∀ pv x, (SKX hm hi W).Small (lev us)
    (Metalean.StructSemantics.Block.Tree E₀ (MR hm hi (ρ)) H₀ I₀ us pv x))
  (hW : ∀ us pv x t v, W E₀ H₀ I₀ us pv x t v ↔ RGtX hm hi t v)
include hX hE hE₀ HS HS₀ hlev hs hW

set_option maxHeartbeats 2000000 in
/-- **The recursor of a block of `genSigX`, under an erasure given by its runs**: as
`real_recrGX`, with `hsub` and `hev` in place of the equation of `Ep.recr` with `recGPI`. -/
theorem real_recrGX_encE (law : FlatLaw ns Ns N fl) {Ep : ErParams ζ} (hc : Ep.Closed)
    (P : LBTerm → Prop)
    (hP : ∀ (us : Fin nl → ℕ) (pv : Fin np → (MR hm hi (ρ)).Obj)
      (x : IdxSet (MR hm hi (ρ)) (genSigX nl np ns Ns ni N fl k j ar tg))
      (t : Block.Tree E₀ (MR hm hi (ρ)) H₀ I₀ us pv x) (v : LBTerm), RGtX hm hi t v → P v)
    (hsub : ∀ s xs m (σ : List LBTerm), (∀ t ∈ σ, closedn 0 t = true) →
      (∀ x ∈ xs, closedn σ.length x = true) → closedn σ.length m = true →
      (∀ x ∈ xs, ∃ v, Ev (ρ) (substl σ x) v ∧ Val (ρ) v) → (∃ w, Ev (ρ) (substl σ m) w ∧ P w) →
      (∃ r₀, Ev (ρ) (mkApps (.app (recGPI iid N k j ar) (substl σ m)) (xs.map (substl σ))) r₀) → ∀ r,
      Ev (ρ) (Ep.recr (Head.here.map pre.sigs) s (xs.map (substl σ)) (substl σ m)) r →
        Ev (ρ) (substl σ (Ep.recr (Head.here.map pre.sigs) s xs m)) r)
    (hev : ∀ s (xs vs : Fin N → LBTerm) (m w : LBTerm), (∀ i, closedn 0 (xs i) = true) →
      closedn 0 m = true → (∀ i, Ev (ρ) (xs i) (vs i)) → (∀ i, Val (ρ) (vs i)) → Ev (ρ) m w → P w →
      ∀ r, Ev (ρ) (mkApps (.app (recGPI iid N k j ar) m) (List.ofFn xs)) r →
        Ev (ρ) (Ep.recr (Head.here.map pre.sigs) s (List.ofFn xs) m) r)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ns}
    {ls : Fin nl → Level 0} {l : Level 0}
    (hpos : I₀.level.eval (fun i => (ls i).eval ν0) ≠ 0)
    {ps : Fin np → Expr ζ 0 n} {ms : Fin ns → Expr ζ 0 n}
    {mins : (s : Fin ns) → Fin (Ns s) → Expr ζ 0 n}
    {is : Fin (ni s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t)
    (hmaj : E[Γ] ⊢ maj : .ind (Head.here.map pre.sigs) s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj' ≡
      .recr (Head.here.map pre.sigs) s ls l ps ms mins is maj : Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c :
      (E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c)
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind (Head.here.map pre.sigs) s ls ps is)
    (ihmins : ∀ s c, Real E H (SR hm hi (ρ)) Ep (canonPf E) Γ (mins' s c)
      ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c))
    (ihmaj : Real E H (SR hm hi (ρ)) Ep (canonPf E) Γ maj'
      (.ind (Head.here.map pre.sigs) s ls ps is)) :
    Real E H (SR hm hi (ρ)) Ep (canonPf E) Γ
      (.recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  have hlev1 := hlev _ hpos
  have hs1 := hs _ hpos
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS (canonPf_ok hE) hΓ hd'.left hres hl
  have hpf : canonPf E Γ (.recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj') = false := by
    simpa using ((canonPf_ok hE) Γ _ _ l hΓ hd'.left hres).not.2 hl
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hσc := rctx_closed hσ
  have hσl := rctx_len hσ
  rw [erS, boxIf_of_not hpf, law.flatten]
  -- the minor premises, in the flat order
  have CM := fun i => ihmins (law.unfl i).1 (law.unfl i).2 γ σ hσ
  choose vs hvs using fun i => (CM i).1
  have hvv := fun i => (CM i).2 (vs i) (hvs i)
  have hvv' : ∀ s c, Val (ρ) (vs (fl s c)) ∧
      (SR hm hi (ρ)).RelO ((MR hm hi (ρ)).decode
        (den E (MR hm hi (ρ)) H ν0 Γ
          ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c) γ))
        (den E (MR hm hi (ρ)) H ν0 Γ (mins' s c) γ) (vs (fl s c)) := by
    intro s c
    have h := hvv (fl s c)
    rw [law.right s c] at h
    exact h
  -- the major premise is the value of a tree
  have hmem := (snd hE HS hΓ hmaj hγ).2
  rw [den_ind, hX.ind Head.here] at hmem
  change (MR hm hi (ρ)).Mem _ ((MR hm hi (ρ)).decode
    (Block.indVal E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W) s
      (fun i => den E (MR hm hi (ρ)) H ν0 Γ (is i) γ))) at hmem
  obtain ⟨t, ho⟩ := mem_treeValX hlev1 (hs1 _) _ _ hmem
  -- the realizer of the major premise
  have CA := ihmaj γ σ hσ
  obtain ⟨w, hw⟩ := CA.1
  obtain ⟨hwv, hrw⟩ := CA.2 w hw
  rw [(snd hE HS hΓ hmaj' hγ).1, den_ind, hX.ind Head.here] at hrw
  change (SR hm hi (ρ)).RelO ((MR hm hi (ρ)).decode
    (Block.indVal E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W) s
      (fun i => den E (MR hm hi (ρ)) H ν0 Γ (is i) γ))) _ w at hrw
  rw [ho, indVal_eqX hlev1 (hs1 _) _, (MR hm hi (ρ)).decode_tyVal,
    treeVal_eqX hlev1 (hs1 _)] at hrw
  have hrw' := (hW _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ _ _).1
    ((SR hm hi (ρ)).relO_enc.1 hrw))
  rw [Equiv.apply_symm_apply] at hrw'
  -- the erased recursor through `recGPI`
  have hcl : ∀ {e : Expr ζ 0 n}, closedn 0 (substl σ (erS Ep (canonPf E) Γ e)) = true := fun {e} =>
    TargetLift.closedn_substl σ _ 0 hσc (by rw [Nat.zero_add, hσl]; exact erS_closed hc Γ e)
  -- the claim along trees
  have hmv : (fun s c => den E (MR hm hi (ρ)) H ν0 Γ (mins s c) γ) =
      fun s c => den E (MR hm hi (ρ)) H ν0 Γ (mins' s c) γ := by
    funext s c
    exact (snd hE HS hΓ (hmins' s c) hγ).1.symm
  have hcase := NaturalModel.Struct3.SK.caseRule (SKX hm hi W) pre hX hE hE₀ HS₀ ν0 hΓ hps hms
    (fun s c => (hmins' s c).right)
    (fun p γ hγ => soundness_env (MR hm hi (ρ)) H ν0 hE HS (hps p) hΓ γ hγ)
    (fun t γ hγ => soundness_env (MR hm hi (ρ)) H ν0 hE HS (hms t) hΓ γ hγ)
    (fun s c γ hγ => soundness_env (MR hm hi (ρ)) H ν0 hE HS
      (hmins' s c).right hΓ γ hγ) γ hγ
  rw [hmv] at hcase
  have C := rec_claimGX hm hi W pre hX hE hE₀ HS HS₀ lev hlev hs hW hΓ hl hpos hps hms hγ
    (fun s c => den E (MR hm hi (ρ)) H ν0 Γ (mins' s c) γ) vs hcase
    (fun i => (hvv i).1) (fun s c => (hvv' s c).2) _ t w hrw' _ _ hw hvs
  -- the values
  have hv : den E (MR hm hi (ρ)) H ν0 Γ
      (.recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj') γ =
      Block.recVal E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W)
        (l.eval ν0) (fun s c => den E (MR hm hi (ρ)) H ν0 Γ (mins' s c) γ) _ t := by
    rw [(snd hE HS hΓ hd' hγ).1, den_recr, hX.recr Head.here]
    rw [hmv, ho]
    exact Block.recrVal_treeVal hlev1 (hs1 _) (l.eval ν0)
      (fun t => den E (MR hm hi (ρ)) H ν0 Γ (ms t) γ) _ s _ t
  have hres' : den E (MR hm hi (ρ)) H ν0 Γ
      (Inductive.motiveResult (ms s) is maj) γ =
      (MR hm hi (ρ)).app
        (appChain (den E (MR hm hi (ρ)) H ν0 Γ (ms s) γ)
          (fun i => den E (MR hm hi (ρ)) H ν0 Γ (is i) γ))
        (Block.treeVal E₀ (MR hm hi (ρ)) H₀ I₀ (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W) _ t) := by
    rw [← ho]
    simp only [Inductive.motiveResult, den_app, den_apps]
  refine compR_fwd (hsub s _ _ σ hσc (fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; rw [hσl]; exact erS_closed hc Γ _)
    (by rw [hσl]; exact erS_closed hc Γ _)
    (fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨vs i, hvs i, (hvv i).1⟩)
    ⟨w, hw, hP _ _ _ t w hrw'⟩ (by rw [List.map_ofFn]; exact C.1)) ?_
  rw [List.map_ofFn]
  show CompR _ _ _
  refine compR_fwd (hev s _ vs _ w (fun i => hcl) hcl hvs (fun i => (hvv i).1) hw (hP _ _ _ t w hrw')) ?_
  rw [hv, hres']
  exact C

end claim

section oc

variable {nl np N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
variable {ρ : RParams} {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => k c + j c)]
  {ns : Nat} {Ns : Fin ns → Nat} {ni : Fin ns → Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
  {tg : (c : Fin N) → Fin (j c) → Fin ns}
variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable (W : TreeRelK (MR hm hi (ρ)) LBTerm)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρ))}
  (I : Inductive ζ₀ (genSigX nl np ns Ns ni N fl k j ar tg))
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, I.level.eval us ≠ 0 → I.level.eval us = lev us + 1)
  (hW : ∀ us pv xi t v, W E₀ H₀ I us pv xi t v ↔ RGtX hm hi t v)
  (hsm : ∀ us, I.level.eval us ≠ 0 → ∀ pv x, (SKX hm hi W).Small (lev us)
    (Metalean.StructSemantics.Block.Tree E₀ (MR hm hi (ρ)) H₀ I us pv x))
variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρ))}
  (hE : EnvWF E) (HS : HeadSound E (MR hm hi (ρ)) H ν0)
  (pre : (E₀.snoc (.inductive I)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive (genSigX nl np ns Ns ni N fl k j ar tg))
    (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I)).ExtendsP pre.sigs H)
  (hE₀ : EnvWF (E₀.snoc (.inductive I)))
  (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi (ρ)) H₀ ν)
  {Ep : ErParams ζ}

omit hlev hW hsm hE HS hX hE₀ HS₀ in
include hlev hW hsm hE HS hX hE₀ HS₀ in
/-- **The recursor case of `OpenCasesX` at the head of a block of `genSigX`, under an erasure
given by its runs** (`oc_recr_genX` with `real_recrGX_encE`). -/
theorem oc_recr_genX_encE
    (hz : ∀ us, I.level.eval us = 0 → ¬ I.Subsingleton)
    (law : FlatLaw ns Ns N fl)
    (hc : Ep.Closed) (P : LBTerm → Prop)
    (hP : ∀ (us : Fin nl → ℕ) (pv : Fin np → (MR hm hi (ρ)).Obj)
      (x : IdxSet (MR hm hi (ρ)) (genSigX nl np ns Ns ni N fl k j ar tg))
      (t : Block.Tree E₀ (MR hm hi (ρ)) H₀ I us pv x) (v : LBTerm), RGtX hm hi t v → P v)
    (hsub : ∀ s xs m (σ : List LBTerm), (∀ t ∈ σ, closedn 0 t = true) →
      (∀ x ∈ xs, closedn σ.length x = true) → closedn σ.length m = true →
      (∀ x ∈ xs, ∃ v, Ev (ρ) (substl σ x) v ∧ Val (ρ) v) → (∃ w, Ev (ρ) (substl σ m) w ∧ P w) →
      (∃ r₀, Ev (ρ) (mkApps (.app (recGPI iid N k j ar) (substl σ m)) (xs.map (substl σ))) r₀) → ∀ r,
      Ev (ρ) (Ep.recr (Head.here.map pre.sigs) s (xs.map (substl σ)) (substl σ m)) r →
        Ev (ρ) (substl σ (Ep.recr (Head.here.map pre.sigs) s xs m)) r)
    (hev : ∀ s (xs vs : Fin N → LBTerm) (m w : LBTerm), (∀ i, closedn 0 (xs i) = true) →
      closedn 0 m = true → (∀ i, Ev (ρ) (xs i) (vs i)) → (∀ i, Val (ρ) (vs i)) → Ev (ρ) m w → P w →
      ∀ r, Ev (ρ) (mkApps (.app (recGPI iid N k j ar) m) (List.ofFn xs)) r →
        Ev (ρ) (Ep.recr (Head.here.map pre.sigs) s (List.ofFn xs) m) r)
    {A : Allow ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} {s : Fin ns} {ls : Fin nl → Level 0} {l : Level 0}
    {ps₁ ps₂ : Fin np → Expr ζ 0 n} {ms₁ ms₂ : Fin ns → Expr ζ 0 n}
    {mins₁ mins₂ : (s : Fin ns) → Fin (Ns s) → Expr ζ 0 n}
    {is₁ is₂ : Fin (ni s) → Expr ζ 0 n} {maj₁ maj₂ : Expr ζ 0 n}
    (hal : (E.get (Head.here.map pre.sigs)).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps₁ p)
    (hms : ∀ s, E[Γ] ⊢ ms₁ s ≡ ms₂ s :
      (E.get (Head.here.map pre.sigs)).block.motiveType (Head.here.map pre.sigs) ls ps₁ l s)
    (hmins : ∀ s c, E[Γ] ⊢ mins₁ s c ≡ mins₂ s c :
      (E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps₁ ms₁ s c)
    (his : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
      (E.get (Head.here.map pre.sigs)).block.indexType ls s ps₁ is₁ i)
    (hmaj : E[Γ] ⊢ maj₁ ≡ maj₂ : .ind (Head.here.map pre.sigs) s ls ps₁ is₁)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡ Inductive.motiveResult (ms₂ s) is₂ maj₂ :
      .sort l)
    (ihmins : ∀ s c, FT E H (SR hm hi (ρ)) Ep (canonPf E) A Γ (mins₁ s c)
      (mins₂ s c)
      ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps₁ ms₁ s c))
    (ihmaj : FT E H (SR hm hi (ρ)) Ep (canonPf E) A Γ maj₁ maj₂
      (.ind (Head.here.map pre.sigs) s ls ps₁ is₁)) :
    FT E H (SR hm hi (ρ)) Ep (canonPf E) A Γ
      (.recr (Head.here.map pre.sigs) s ls l ps₁ ms₁ mins₁ is₁ maj₁)
      (.recr (Head.here.map pre.sigs) s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
  intro hΓ
  by_cases hpos : I.level.eval (fun i => (ls i).eval ν0) = 0
  · have hl0 : l.eval ν0 = 0 := by
      rcases hal with hLE | rfl
      · rcases hLE with hsub | hle
        · rw [block_of_pre pre, Inductive.subsingleton_map, Inductive.subsingleton_map] at hsub
          exact absurd hsub (hz _ hpos)
        · exfalso
          have h1 := hle (fun i => (ls i).eval ν0)
          simp [Level.one] at h1
          rw [block_of_pre pre, show ((I.map stepP).map pre.sigs).level = I.level from rfl] at h1
          omega
      · rfl
    exact ⟨fun _ => real_proof hE HS (canonPf_ok hE) hΓ hd.left hres.left hl0,
      fun _ => real_proof hE HS (canonPf_ok hE) hΓ hd.right hres.left hl0⟩
  refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
    rcases hu with hp | ⟨-, humins, humaj⟩
  · exact real_pf hE HS (canonPf_ok hE) hΓ hd.left hp
  · exact real_recrGX_encE hm hi W pre hX hE hE₀ HS HS₀ lev hlev hsm hW law hc P hP hsub hev hΓ hpos
      (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left hd.left
      (fun s c => (hmins s c).left) hmaj.left (fun s c => (ihmins s c hΓ).1 (humins s c))
      ((ihmaj hΓ).1 humaj)
  · exact real_pf hE HS (canonPf_ok hE) hΓ hd.right hp
  · exact real_recrGX_encE hm hi W pre hX hE hE₀ HS HS₀ lev hlev hsm hW law hc P hP hsub hev hΓ hpos
      (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left hd.symm
      (fun s c => (hmins s c).symm) hmaj.symm (fun s c => (ihmins s c hΓ).2 (humins s c))
      ((ihmaj hΓ).2 humaj)

end oc

section head

variable {nl np N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
variable {ρ : RParams} {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => k c + j c)]
  {ns : Nat} {Ns : Fin ns → Nat} {ni : Fin ns → Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
  {tg : (c : Fin N) → Fin (j c) → Fin ns}
variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable (W : TreeRelK (MR hm hi (ρ)) LBTerm)

/-- **The certificate of the head of a block of `genSigX` under a recursor erasure given by its
runs** (`headOC_genX` with `oc_recr_genX_encE`; closedness of the erasure from `HeadOCc`). -/
theorem headOCc_genX_encE {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρ))}
    (I : Inductive ζ₀ (genSigX nl np ns Ns ni N fl k j ar tg))
    (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, I.level.eval us = lev us + 1)
    (hW : ∀ us pv xi t v, W E₀ H₀ I us pv xi t v ↔ RGtX hm hi t v)
    (hsm : ∀ us pv x, (SKX hm hi W).Small (lev us)
      (Metalean.StructSemantics.Block.Tree E₀ (MR hm hi (ρ)) H₀ I us pv x))
    (hE₀ : EnvWF (E₀.snoc (.inductive I)))
    (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi (ρ)) H₀ ν)
    (law : FlatLaw ns Ns N fl) (flN : Nat → Nat → Nat) (hflN : ∀ s c, flN s.val c.val = (fl s c).val)
    {Ep : ErParams (ζ₀.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg)))}
    (hEpc : ∀ s c args, Ep.ctor Head.here s c args = mkApps (.construct iid (flN s c) List.nil) args)
    (P : LBTerm → Prop)
    (hP : ∀ (us : Fin nl → ℕ) (pv : Fin np → (MR hm hi (ρ)).Obj)
      (x : IdxSet (MR hm hi (ρ)) (genSigX nl np ns Ns ni N fl k j ar tg))
      (t : Block.Tree E₀ (MR hm hi (ρ)) H₀ I us pv x) (v : LBTerm), RGtX hm hi t v → P v)
    (hsub : ∀ s xs m (σ : List LBTerm), (∀ t ∈ σ, closedn 0 t = true) →
      (∀ x ∈ xs, closedn σ.length x = true) → closedn σ.length m = true →
      (∀ x ∈ xs, ∃ v, Ev (ρ) (substl σ x) v ∧ Val (ρ) v) → (∃ w, Ev (ρ) (substl σ m) w ∧ P w) →
      (∃ r₀, Ev (ρ) (mkApps (.app (recGPI iid N k j ar) (substl σ m)) (xs.map (substl σ))) r₀) → ∀ r,
      Ev (ρ) (Ep.recr Head.here s (xs.map (substl σ)) (substl σ m)) r →
        Ev (ρ) (substl σ (Ep.recr Head.here s xs m)) r)
    (hev : ∀ s (xs vs : Fin N → LBTerm) (m w : LBTerm), (∀ i, closedn 0 (xs i) = true) →
      closedn 0 m = true → (∀ i, Ev (ρ) (xs i) (vs i)) → (∀ i, Val (ρ) (vs i)) → Ev (ρ) m w → P w →
      ∀ r, Ev (ρ) (mkApps (.app (recGPI iid N k j ar) m) (List.ofFn xs)) r →
        Ev (ρ) (Ep.recr Head.here s (List.ofFn xs) m) r) :
    HeadOCc (SR hm hi (ρ)) (E₀.snoc (.inductive I))
      (H₀.snoc (sig := .inductive (genSigX nl np ns Ns ni N fl k j ar tg))
        (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I)) Ep Head.here := by
  intro ζ' E' H' Ep' A' pre hX hEp hc' hE' HS'
  have hlevZ : ∀ us, I.level.eval us ≠ 0 → I.level.eval us = lev us + 1 := fun us _ => hlev us
  have hsmZ : ∀ us, I.level.eval us ≠ 0 → ∀ pv x, (SKX hm hi W).Small (lev us)
      (Metalean.StructSemantics.Block.Tree E₀ (MR hm hi (ρ)) H₀ I us pv x) := fun us _ => hsm us
  have hz : ∀ us, I.level.eval us = 0 → ¬ I.Subsingleton :=
    fun us h0 => absurd h0 (by rw [hlev]; omega)
  refine ⟨?_, ?_⟩
  · intro n Γ s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ ihfds ihrec _ _ hpsd hfdsd _
    exact oc_ctor_genX hm hi W I lev hlevZ hW hsmZ hE' HS' pre hX hE₀ HS₀ flN hflN
      (fun s c args => (hEp.ctor _ s c args).trans (hEpc s c args)) hd ihfds ihrec hpsd hfdsd
  · intro n Γ s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj hres
      _ _ ihmins _ ihmaj
    exact oc_recr_genX_encE hm hi W I lev hlevZ hW hsmZ hE' HS' pre hX hE₀ HS₀ hz law hc' P hP
      (fun s xs m σ hσ hx hm h1 h2 h0 r hr => by rw [hEp.recr] at hr ⊢; exact hsub s xs m σ hσ hx hm h1 h2 h0 r hr)
      (fun s xs vs m w h1 h2 h3 h4 h5 h6 r hr => by
        rw [hEp.recr]; exact hev s xs vs m w h1 h2 h3 h4 h5 h6 r hr)
      hal hps hms hmins his hmaj hres ihmins ihmaj

/-- `headOCc_genX_encE` at a block whose signature equals a `genSigX`. -/
theorem headOCc_genX_encE_eq {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρ)} {ι : IndSig}
    (e : ι = genSigX nl np ns Ns ni N fl k j ar tg) (I : Inductive ζ₀ ι)
    (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, (castI e I).level.eval us = lev us + 1)
    (hW : ∀ us pv xi t v, W E₀ H₀ (castI e I) us pv xi t v ↔ RGtX hm hi t v)
    (hsm : ∀ us pv x, (SKX hm hi W).Small (lev us)
      (Block.Tree E₀ (MR hm hi ρ) H₀ (castI e I) us pv x))
    (hE₀ : EnvWF (E₀.snoc (.inductive I)))
    (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi ρ) H₀ ν)
    (law : FlatLaw ns Ns N fl) (flN : Nat → Nat → Nat) (hflN : ∀ s c, flN s.val c.val = (fl s c).val)
    {Ep : ErParams (ζ₀.snoc (.inductive ι))}
    (hEpc : ∀ s c args, Ep.ctor Head.here s c args = mkApps (.construct iid (flN s c) List.nil) args)
    (P : LBTerm → Prop)
    (hP : ∀ (us : Fin nl → ℕ) (pv : Fin np → (MR hm hi (ρ)).Obj)
      (x : IdxSet (MR hm hi (ρ)) (genSigX nl np ns Ns ni N fl k j ar tg))
      (t : Block.Tree E₀ (MR hm hi (ρ)) H₀ (castI e I) us pv x) (v : LBTerm), RGtX hm hi t v → P v)
    (hsub : ∀ s xs m (σ : List LBTerm), (∀ t ∈ σ, closedn 0 t = true) →
      (∀ x ∈ xs, closedn σ.length x = true) → closedn σ.length m = true →
      (∀ x ∈ xs, ∃ v, Ev (ρ) (substl σ x) v ∧ Val (ρ) v) → (∃ w, Ev (ρ) (substl σ m) w ∧ P w) →
      (∃ r₀, Ev (ρ) (mkApps (.app (recGPI iid N k j ar) (substl σ m)) (xs.map (substl σ))) r₀) → ∀ r,
      Ev (ρ) (Ep.recr Head.here s (xs.map (substl σ)) (substl σ m)) r →
        Ev (ρ) (substl σ (Ep.recr Head.here s xs m)) r)
    (hev : ∀ s (xs vs : Fin N → LBTerm) (m w : LBTerm), (∀ i, closedn 0 (xs i) = true) →
      closedn 0 m = true → (∀ i, Ev (ρ) (xs i) (vs i)) → (∀ i, Val (ρ) (vs i)) → Ev (ρ) m w → P w →
      ∀ r, Ev (ρ) (mkApps (.app (recGPI iid N k j ar) m) (List.ofFn xs)) r →
        Ev (ρ) (Ep.recr Head.here s (List.ofFn xs) m) r) :
    HeadOCc (SR hm hi ρ) (E₀.snoc (.inductive I))
      (H₀.snoc (sig := .inductive ι) (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I))
      Ep Head.here := by
  subst e
  exact headOCc_genX_encE hm hi W I lev hlev hW hsm hE₀ HS₀ law flN hflN hEpc P hP hsub hev

end head

end NaturalModel.Struct3.SK.GP
