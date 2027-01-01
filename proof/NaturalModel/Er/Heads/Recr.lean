import NaturalModel.Er.Heads.Defs
import NaturalModel.Struct3.SK.GenRecXOC

/-!
# The recursor case of `HeadCases`

`realP_recrX`: for every block of `genSigX` added to an environment, at an instance where the level
of the block is positive, a recursor node whose minor premises and major premise are realised by
`tm`, `tmaj` is realised by the λ□ fixpoint `recGPI` applied to them. `hcRecr_genX` is the field
`recr` of `HeadCases`, for blocks that are no syntactic subsingleton where their level is `0` (then
the motive is a proposition, so the recursor case does not arise).

It is the port of `real_recrGX` (`Struct3/SK/GenRecXRecr.lean`) and of `oc_recr_genX`: the
judgement is `RealP` at any predicate with `EnvOK`, and the realizers are given.
-/

set_option autoImplicit false

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.E4 (RealP EnvOK realP_typeEq)
open NaturalModel.Struct3.BlockKB (MR SR)

universe u

section recr

variable {nl np N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
variable {ρ : RParams} {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => k c + j c)]
  {ns : Nat} {Ns : Fin ns → Nat} {ni : Fin ns → Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
  {tg : (c : Fin N) → Fin (j c) → Fin ns}
variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable (W : TreeRelK (MR hm hi (ρ)) LBTerm)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρ))}
  (I : Inductive ζ₀ (genSigX nl np ns Ns ni N fl k j ar tg))
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, I.level.eval us ≠ 0 → I.level.eval us = lev us + 1)
  (hsm : ∀ us, I.level.eval us ≠ 0 → ∀ pv x, (SKX hm hi W).Small (lev us)
    (Metalean.StructSemantics.Block.Tree E₀ (MR hm hi (ρ)) H₀ I us pv x))
  (hW : ∀ us pv x t v, W E₀ H₀ I us pv x t v ↔ RGtX hm hi t v)
variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρ))}
  (hE : EnvWF E) (HS : HeadSound E (MR hm hi (ρ)) H ν0)
  (pre : (E₀.snoc (.inductive I)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive (genSigX nl np ns Ns ni N fl k j ar tg))
    (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I)).ExtendsP pre.sigs H)
  (hE₀ : EnvWF (E₀.snoc (.inductive I)))
  (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi (ρ)) H₀ ν)
include hlev hsm hW hE HS hX hE₀ HS₀

/-- **The recursor case**: a recursor node of a block of `genSigX` at a positive level, with minor
premises and major premise realised by `tm` and `tmaj`, is realised by `recGPI` applied to them. -/
theorem realP_recrX (law : FlatLaw ns Ns N fl)
    {n : Nat} {Γ : Ctx ζ 0 0 n} {P : (Fin n → (MR hm hi ρ).Obj) → List LBTerm → Prop}
    (hP : EnvOK E H P Γ) (hΓ : E[Γ] ⊢ ok) {s : Fin ns} {ls : Fin nl → Level 0} {l : Level 0}
    (hpos : I.level.eval (fun i => (ls i).eval ν0) ≠ 0) (hl : l.eval ν0 ≠ 0)
    {ps : Fin np → Expr ζ 0 n} {ms : Fin ns → Expr ζ 0 n}
    {mins : (s : Fin ns) → Fin (Ns s) → Expr ζ 0 n}
    {is : Fin (ni s) → Expr ζ 0 n} {maj : Expr ζ 0 n} {T : Expr ζ 0 n}
    (hty : E[Γ] ⊢ .recr (Head.here.map pre.sigs) s ls l ps ms mins is maj : T)
    (tm : (s : Fin ns) → Fin (Ns s) → LBTerm) (tmaj : LBTerm)
    (ih : ∀ s c T', E[Γ] ⊢ mins s c : T' → RealP E H (SR hm hi ρ) P Γ (mins s c) T' (tm s c))
    (ihmaj : ∀ T', E[Γ] ⊢ maj : T' → RealP E H (SR hm hi ρ) P Γ maj T' tmaj) :
    RealP E H (SR hm hi ρ) P Γ (.recr (Head.here.map pre.sigs) s ls l ps ms mins is maj) T
      (mkApps (.app (recGPI iid N k j ar) tmaj)
        (List.flatten (List.ofFn fun s => List.ofFn fun c => tm s c))) := by
  obtain ⟨ps₁, ms₁, mins₁, is₁, maj₁, hal, hps, hms, hmins, his, hmaj, hres, hT⟩ := hty.recr_inv
  have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
  -- it is enough to realise the node at the type of its typing
  refine realP_typeEq (SR hm hi ρ) hE HS hP hΓ hT.symm ?_
  clear hty hT
  have hps1 := fun p => (hps p).left
  have hms1 := fun t => (hms t).left
  have hmaj1 : E[Γ] ⊢ maj : .ind (Head.here.map pre.sigs) s ls ps₁ is₁ := hmaj.right
  have hres1 : E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ : .sort l := hres.left
  -- the realizers, at the types of the typing of the node
  have CM' := fun s c => ih s c _ (hmins s c).right
  have CA' := ihmaj _ hmaj1
  have hlev1 := hlev _ hpos
  have hs1 := hsm _ hpos
  intro γ σ hσ
  have hγ := hP.val γ σ hσ
  rw [law.flatten, NaturalModel.Asm.substl_mkApps, substl_app, substl_closed _ _ closedn_recGP,
    List.map_ofFn]
  -- the minor premises, in the flat order
  have CM := fun i => CM' (law.unfl i).1 (law.unfl i).2 γ σ hσ
  choose vs hvs using fun i => (CM i).1
  have hvv := fun i => (CM i).2 (vs i) (hvs i)
  have hvv' : ∀ s c, Val (ρ) (vs (fl s c)) ∧
      (SR hm hi (ρ)).RelO ((MR hm hi (ρ)).decode
        (den E (MR hm hi (ρ)) H ν0 Γ
          ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps₁ ms₁ s c)
          γ))
        (den E (MR hm hi (ρ)) H ν0 Γ (mins s c) γ) (vs (fl s c)) := by
    intro s c
    have h := hvv (fl s c)
    rw [law.right s c] at h
    exact h
  -- the major premise is the value of a tree
  have hmem := (snd hE HS hΓ hmaj1 hγ).2
  rw [den_ind, hX.ind Head.here] at hmem
  change (MR hm hi (ρ)).Mem _ ((MR hm hi (ρ)).decode
    (Block.indVal E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps₁ p) γ) (SKX hm hi W) s
      (fun i => den E (MR hm hi (ρ)) H ν0 Γ (is₁ i) γ))) at hmem
  obtain ⟨t, ho⟩ := mem_treeValX hlev1 (hs1 _) _ _ hmem
  -- the realizer of the major premise
  have CA := CA' γ σ hσ
  obtain ⟨w, hw⟩ := CA.1
  obtain ⟨hwv, hrw⟩ := CA.2 w hw
  rw [den_ind, hX.ind Head.here] at hrw
  change (SR hm hi (ρ)).RelO ((MR hm hi (ρ)).decode
    (Block.indVal E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps₁ p) γ) (SKX hm hi W) s
      (fun i => den E (MR hm hi (ρ)) H ν0 Γ (is₁ i) γ))) _ w at hrw
  rw [ho, indVal_eqX hlev1 (hs1 _) _, (MR hm hi (ρ)).decode_tyVal,
    treeVal_eqX hlev1 (hs1 _)] at hrw
  have hrw' := (hW _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ _ _).1
    ((SR hm hi (ρ)).relO_enc.1 hrw))
  rw [Equiv.apply_symm_apply] at hrw'
  -- the claim along trees
  have hcase := NaturalModel.Struct3.SK.caseRule (SKX hm hi W) pre hX hE hE₀ HS₀ ν0 hΓ hps1 hms1
    (fun s c => (hmins s c).right)
    (fun p γ hγ => soundness_env (MR hm hi (ρ)) H ν0 hE HS (hps1 p) hΓ γ hγ)
    (fun t γ hγ => soundness_env (MR hm hi (ρ)) H ν0 hE HS (hms1 t) hΓ γ hγ)
    (fun s c γ hγ => soundness_env (MR hm hi (ρ)) H ν0 hE HS
      (hmins s c).right hΓ γ hγ) γ hγ
  have C := rec_claimGX hm hi W pre hX hE hE₀ HS HS₀ lev hlev hsm hW hΓ hl hpos hps1 hms1 hγ
    (fun s c => den E (MR hm hi (ρ)) H ν0 Γ (mins s c) γ) vs hcase
    (fun i => (hvv i).1) (fun s c => (hvv' s c).2) _ t w hrw' _ _ hw hvs
  -- the values
  have hmv : (fun s c => den E (MR hm hi (ρ)) H ν0 Γ (mins₁ s c) γ) =
      fun s c => den E (MR hm hi (ρ)) H ν0 Γ (mins s c) γ := by
    funext s c
    exact (snd hE HS hΓ (hmins s c) hγ).1
  have hmj : den E (MR hm hi (ρ)) H ν0 Γ maj₁ γ = den E (MR hm hi (ρ)) H ν0 Γ maj γ :=
    (snd hE HS hΓ hmaj hγ).1
  have hv : den E (MR hm hi (ρ)) H ν0 Γ
      (.recr (Head.here.map pre.sigs) s ls l ps ms mins is maj) γ =
      Block.recVal E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps₁ p) γ) (SKX hm hi W)
        (l.eval ν0) (fun s c => den E (MR hm hi (ρ)) H ν0 Γ (mins s c) γ) _ t := by
    rw [← (snd hE HS hΓ hd hγ).1, den_recr, hX.recr Head.here]
    rw [hmv, hmj, ho]
    exact Block.recrVal_treeVal hlev1 (hs1 _) (l.eval ν0)
      (fun t => den E (MR hm hi (ρ)) H ν0 Γ (ms₁ t) γ) _ s _ t
  have hres' : den E (MR hm hi (ρ)) H ν0 Γ
      (Inductive.motiveResult (ms₁ s) is₁ maj₁) γ =
      (MR hm hi (ρ)).app
        (appChain (den E (MR hm hi (ρ)) H ν0 Γ (ms₁ s) γ)
          (fun i => den E (MR hm hi (ρ)) H ν0 Γ (is₁ i) γ))
        (Block.treeVal E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps₁ p) γ) (SKX hm hi W) _ t) := by
    rw [← ho, ← hmj]
    simp only [Inductive.motiveResult, den_app, den_apps]
  show CompR _ _ _
  rw [hv, hres']
  exact C

/-- **The field `recr` of `HeadCases`** at the head of a block of `genSigX` added to an
environment, for every erasure that gives the recursor the fixpoint `recGPI`. Where the level of the
block is `0`, the block is no syntactic subsingleton (`hz`), so the motive is a proposition. -/
theorem hcRecr_genX (hz : ∀ us, I.level.eval us = 0 → ¬ I.Subsingleton)
    (law : FlatLaw ns Ns N fl) {Ep : E4.ErParamsZ ζ}
    (hEp : ∀ s xs m, Ep.recr (Head.here.map pre.sigs) s xs m =
      mkApps (.app (recGPI iid N k j ar) m) xs) :
    E4.HCRecr E H (SR hm hi ρ) Ep (Head.here.map pre.sigs) := by
  intro n Γ P hP hΓ si ls l ps ms mins is maj tm tmaj T hl hty ih ihmaj
  by_cases hpos : I.level.eval (fun i => (ls i).eval ν0) = 0
  · obtain ⟨_, _, _, _, _, hal, -⟩ := hty.recr_inv
    exfalso
    rcases hal with (hsub | hone) | rfl
    · rw [block_of_pre pre, Inductive.subsingleton_map, Inductive.subsingleton_map] at hsub
      exact hz _ hpos hsub
    · have h1 := hone (fun i => (ls i).eval ν0)
      have h2 : ((E.get (Head.here.map pre.sigs)).block.level{ls}).eval ν0 = 0 := by
        rw [level_eq_genX I pre ls]; exact hpos
      rw [Level.eval_inst] at h2
      simp only [Level.one, Level.eval_succ, Level.eval_zero] at h1
      simp only [Function.comp_def] at h2
      omega
    · exact hl rfl
  rw [hEp]
  exact realP_recrX hm hi W I lev hlev hsm hW hE HS pre hX hE₀ HS₀ law hP hΓ hpos hl hty tm tmaj
    ih ihmaj

end recr

end NaturalModel.Struct3.SK.GP
