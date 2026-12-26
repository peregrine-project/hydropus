import NaturalModel.Struct3.SK.GenRecXCtor
import NaturalModel.Struct3.SK.GenRecMOC
import NaturalModel.Struct3.FundThmX
import NaturalModel.Struct3.SK.GenRecPOC

/-!
# The `OpenCasesX` cases at a head of `genSigX` (several sorts, indices)

For a block of `genSigX` added to an environment, the constructor case (`oc_ctor_genX`, which uses
the conversions of the ordinary fields passed by `OpenCasesX`) and the recursor case
(`oc_recr_genX`) at its head for every sort, and adequacy at every sort and index (`adequacy_genX`,
from `real_fundamentalX`).
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)

universe u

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
include hlev hW hsm hE HS hX hE₀ HS₀

omit hlev hW hsm hE HS hX hE₀ HS₀ in
theorem level_eq_genX (ls : Fin nl → Level 0) :
    ((E.get (Head.here.map pre.sigs)).block.level{ls}).eval ν0 =
      I.level.eval (fun i => (ls i).eval ν0) := by
  rw [block_of_pre pre, show ((I.map stepP).map pre.sigs).level = I.level from rfl,
    Level.eval_inst]
  rfl

/-- **The constructor case of `OpenCases` at a head of `genSigX`.** -/
theorem oc_ctor_genX
    (flN : Nat → Nat → Nat) (hflN : ∀ s c, flN s.val c.val = (fl s c).val)
    (hEpc : ∀ s c args, Ep.ctor (Head.here.map pre.sigs) s c args =
      mkApps (.construct iid (flN s c) List.nil) args)
    {A : Allow ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} {s : Fin ns} {c : Fin (Ns s)} {ls : Fin nl → Level 0}
    {ps₁ ps₂ : Fin np → Expr ζ 0 n} {fds₁ fds₂ : Fin (k (fl s c)) → Expr ζ 0 n}
    {recFds₁ recFds₂ : Fin (j (fl s c)) → Expr ζ 0 n}
    (hd : E[Γ] ⊢ .ctor (Head.here.map pre.sigs) s c ls ps₁ fds₁ recFds₁ ≡
      .ctor (Head.here.map pre.sigs) s c ls ps₂ fds₂ recFds₂ :
      .ind (Head.here.map pre.sigs) s ls ps₁
        (((E.get (Head.here.map pre.sigs)).block.ctors s c).targetIndex ls ps₁ fds₁))
    (ihfds : ∀ f, FT E H (SR hm hi (ρ)) Ep (canonPf E) A Γ (fds₁ f) (fds₂ f)
      ((((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))))
    (ihrec : ∀ f, FT E H (SR hm hi (ρ)) Ep (canonPf E) A Γ (recFds₁ f)
      (recFds₂ f) ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedType
        (Head.here.map pre.sigs) ls ps₁ (Fin.append ps₁ fds₁)))
    (hpsd : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p :
      (E.get (Head.here.map pre.sigs)).block.paramType ls ps₁ p)
    (hfdsd : ∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      ((((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)))) :
    FT E H (SR hm hi (ρ)) Ep (canonPf E) A Γ
      (.ctor (Head.here.map pre.sigs) s c ls ps₁ fds₁ recFds₁)
      (.ctor (Head.here.map pre.sigs) s c ls ps₂ fds₂ recFds₂)
      (.ind (Head.here.map pre.sigs) s ls ps₁
        (((E.get (Head.here.map pre.sigs)).block.ctors s c).targetIndex ls ps₁ fds₁)) := by
  intro hΓ
  obtain ⟨l, hT⟩ := Defeq.regular hd
  obtain ⟨-, -, -, -, hTs⟩ := Defeq.ind_inv hT
  have hle : l.eval ν0 = I.level.eval (fun i => (ls i).eval ν0) := by
    rw [TypeEq.sort_inj hE hΓ hTs]; exact level_eq_genX I pre ls
  by_cases hpos : I.level.eval (fun i => (ls i).eval ν0) = 0
  · have hl0 : l.eval ν0 = 0 := hle.trans hpos
    exact ⟨fun _ => real_proof hE HS (canonPf_ok hE) hΓ hd.left hT hl0,
      fun _ => real_proof hE HS (canonPf_ok hE) hΓ hd.right hT hl0⟩
  have hl : l.eval ν0 ≠ 0 := by rw [hle]; exact hpos
  refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
    rcases hu with hp | ⟨-, hufds, hurec⟩
  · exact real_pf hE HS (canonPf_ok hE) hΓ hd.left hp
  · exact real_ctorGX'' hm hi W I lev hlev hsm hW hE HS flN hflN hEpc pre hX hE₀ HS₀ rfl hΓ hpos hd.left hT hl
      (fun f => (ihfds f hΓ).1 (hufds f)) (fun f => (ihrec f hΓ).1 (hurec f))
  · exact real_pf hE HS (canonPf_ok hE) hΓ hd.right hp
  · exact real_ctorGX_right hm hi W I lev hlev hsm hW hE HS flN hflN hEpc pre hX hE₀ HS₀ rfl hΓ hpos hd hT hl
      hpsd hfdsd (fun f => (ihfds f hΓ).2 (hufds f)) (fun f => (ihrec f hΓ).2 (hurec f))

omit hsm in
include hsm in
/-- **The recursor case of `OpenCases` at a head of `genSigX`.** At an assignment where the level
of the block is `0`, the block is not a syntactic subsingleton (`hz`), so the motive is a
proposition (`RecAllowed`) and the node is a proof. -/
theorem oc_recr_genX
    (hz : ∀ us, I.level.eval us = 0 → ¬ I.Subsingleton)
    (law : FlatLaw ns Ns N fl)
    (hEp : ∀ s xs m, Ep.recr (Head.here.map pre.sigs) s xs m = mkApps (.app (recGPI iid N k j ar) m) xs)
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
      rcases hal with (hsub | hone) | rfl
      · rw [block_of_pre pre, Inductive.subsingleton_map, Inductive.subsingleton_map] at hsub
        exact absurd hsub (hz _ hpos)
      · exfalso
        have h1 := hone (fun i => (ls i).eval ν0)
        have h2 : ((E.get (Head.here.map pre.sigs)).block.level{ls}).eval ν0 = 0 := by
          rw [level_eq_genX I pre ls]; exact hpos
        rw [Level.eval_inst] at h2
        simp only [Level.one, Level.eval_succ, Level.eval_zero] at h1
        simp only [Function.comp_def] at h2
        omega
      · rfl
    exact ⟨fun _ => real_proof hE HS (canonPf_ok hE) hΓ hd.left hres.left hl0,
      fun _ => real_proof hE HS (canonPf_ok hE) hΓ hd.right hres.left hl0⟩
  refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
    rcases hu with hp | ⟨-, humins, humaj⟩
  · exact real_pf hE HS (canonPf_ok hE) hΓ hd.left hp
  · exact real_recrGX hm hi W pre hX hE hE₀ HS HS₀ lev hlev hsm hW law hEp hΓ hpos
      (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left hd.left
      (fun s c => (hmins s c).left) hmaj.left (fun s c => (ihmins s c hΓ).1 (humins s c))
      ((ihmaj hΓ).1 humaj)
  · exact real_pf hE HS (canonPf_ok hE) hΓ hd.right hp
  · exact real_recrGX hm hi W pre hX hE hE₀ HS HS₀ lev hlev hsm hW law hEp hΓ hpos
      (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left hd.symm
      (fun s c => (hmins s c).symm) hmaj.symm (fun s c => (ihmins s c hΓ).2 (humins s c))
      ((ihmaj hΓ).2 humaj)

omit hsm hE₀ HS₀ in
include hsm in
/-- **Adequacy for a block of `genSigX`**: given `OpenCasesX` for the environment, a closed term of
the type of the block whose kept nodes are allowed has an erasure that evaluates, and every result
is a λ□ value related by `RGtX` to a tree whose value is the term's value. -/
theorem adequacy_genX (hc : Ep.Closed) {A : Allow ζ}
    (OC : OpenCasesX E H (SR hm hi (ρ)) Ep (canonPf E) A)
    {s : Fin ns} {ls : Fin nl → Level 0} {ps : Fin np → Expr ζ 0 0} {is : Fin (ni s) → Expr ζ 0 0} {t : Expr ζ 0 0}
    (hpos : I.level.eval (fun i => (ls i).eval ν0) ≠ 0)
    (hty : E[.nil] ⊢ t : .ind (Head.here.map pre.sigs) s ls ps is)
    (hu : Uses (canonPf E) A Ctx.nil t) :
    (∃ w, Ev (ρ) (erS Ep (canonPf E) Ctx.nil t) w) ∧
      ∀ w, Ev (ρ) (erS Ep (canonPf E) Ctx.nil t) w →
        ∃ tr : Block.Tree E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
            (fun p => den E (MR hm hi (ρ)) H ν0 Ctx.nil (ps p) Fin.elim0)
            ⟨s, fun i => den E (MR hm hi (ρ)) H ν0 Ctx.nil (is i) Fin.elim0⟩,
          RGtX hm hi tr w ∧ den E (MR hm hi (ρ)) H ν0 Ctx.nil t Fin.elim0 =
            Block.treeVal E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
              (fun p => den E (MR hm hi (ρ)) H ν0 Ctx.nil (ps p) Fin.elim0)
              (SKX hm hi W) _ tr := by
  have hlev1 := hlev _ hpos
  have hsm1 := hsm _ hpos
  have C := ((real_fundamentalX hE HS (canonPf_ok hE) hc OC hty) .nil).1 hu Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨-, hr⟩ := C.2 w hw
  have hmem := (SR hm hi (ρ)).relO_mem hr
  rw [den_ind, hX.ind Head.here] at hr hmem
  change (SR hm hi (ρ)).RelO ((MR hm hi (ρ)).decode
    (Block.indVal E₀ (MR hm hi (ρ)) H₀ I _ _ (SKX hm hi W) s _)) _ w at hr
  change (MR hm hi (ρ)).Mem _ ((MR hm hi (ρ)).decode
    (Block.indVal E₀ (MR hm hi (ρ)) H₀ I _ _ (SKX hm hi W) s _)) at hmem
  obtain ⟨tr, htr⟩ := mem_treeValX hlev1 (hsm1 _) _ _ hmem
  rw [htr, indVal_eqX hlev1 (hsm1 _) _, (MR hm hi (ρ)).decode_tyVal,
    treeVal_eqX hlev1 (hsm1 _)] at hr
  have hrw := (hW _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ _ _).1
    ((SR hm hi (ρ)).relO_enc.1 hr))
  erw [Equiv.apply_symm_apply] at hrw
  exact ⟨tr, hrw, htr⟩

end NaturalModel.Struct3.SK.GP
