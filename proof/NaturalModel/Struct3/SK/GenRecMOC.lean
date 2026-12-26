import NaturalModel.Struct3.SK.GenRecMCtor
import NaturalModel.Struct3.SK.GenRecPOC

/-!
# The `OpenCases` cases at a head of `genSigM` (several sorts)

The analogue of `GenRecPOC.lean`: for a block of `genSigM` added to an environment, the
constructor case (`oc_ctor_genM`) and the recursor case (`oc_recr_genM`) of `OpenCases` at its head
for every sort, and adequacy at every sort (`adequacy_genM`).
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)

universe u

variable {nl np N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
variable {ρ : RParams} {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => k c + j c)]
  {ns : Nat} {Ns : Fin ns → Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
  {tg : (c : Fin N) → Fin (j c) → Fin ns}
variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable (W : TreeRelK (MR hm hi (ρ)) LBTerm)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρ))}
  (I : Inductive ζ₀ (genSigM nl np ns Ns N fl k j ar tg))
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, I.level.eval us = lev us + 1)
  (hW : ∀ us pv xi t v, W E₀ H₀ I us pv xi t v ↔ RGtM hm hi t v)
  (hsm : ∀ us pv x, (SKX hm hi W).Small (lev us)
    (Metalean.StructSemantics.Block.Tree E₀ (MR hm hi (ρ)) H₀ I us pv x))
variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρ))}
  (hE : EnvWF E) (HS : HeadSound E (MR hm hi (ρ)) H ν0)
  (pre : (E₀.snoc (.inductive I)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive (genSigM nl np ns Ns N fl k j ar tg))
    (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I)).ExtendsP pre.sigs H)
  (hE₀ : EnvWF (E₀.snoc (.inductive I)))
  (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi (ρ)) H₀ ν)
  {Ep : ErParams ζ}
include hlev hW hsm hE HS hX hE₀ HS₀

omit hW hsm hE HS hX hE₀ HS₀ in
theorem level_ne_genM (ls : Fin nl → Level 0) :
    ((E.get (Head.here.map pre.sigs)).block.level{ls}).eval ν0 ≠ 0 := by
  rw [block_of_pre pre, show ((I.map stepP).map pre.sigs).level = I.level from rfl,
    Level.eval_inst, hlev]
  omega

/-- **The constructor case of `OpenCases` at a head of `genSigP`.** -/
theorem oc_ctor_genM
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
      (E.get (Head.here.map pre.sigs)).block.paramType ls ps₁ p) :
    FT E H (SR hm hi (ρ)) Ep (canonPf E) A Γ
      (.ctor (Head.here.map pre.sigs) s c ls ps₁ fds₁ recFds₁)
      (.ctor (Head.here.map pre.sigs) s c ls ps₂ fds₂ recFds₂)
      (.ind (Head.here.map pre.sigs) s ls ps₁
        (((E.get (Head.here.map pre.sigs)).block.ctors s c).targetIndex ls ps₁ fds₁)) := by
  intro hΓ
  obtain ⟨l, hT⟩ := Defeq.regular hd
  obtain ⟨-, -, -, -, hTs⟩ := Defeq.ind_inv hT
  have hl : l.eval ν0 ≠ 0 := by
    rw [TypeEq.sort_inj hE hΓ hTs]; exact level_ne_genM I lev hlev pre ls
  refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
    rcases hu with hp | ⟨-, hufds, hurec⟩
  · exact real_pf hE HS (canonPf_ok hE) hΓ hd.left hp
  · exact real_ctorGM'' hm hi W I lev hlev hsm hW hE HS flN hflN hEpc pre hX hE₀ HS₀ rfl hΓ hd.left hT hl
      (fun f => (ihfds f hΓ).1 (hufds f)) (fun f => (ihrec f hΓ).1 (hurec f))
  · exact real_pf hE HS (canonPf_ok hE) hΓ hd.right hp
  · exact real_ctorGM_right hm hi W I lev hlev hsm hW hE HS flN hflN hEpc pre hX hE₀ HS₀ rfl hΓ hd hT hl
      hpsd (fun f => (ihfds f hΓ).2 (hufds f)) (fun f => (ihrec f hΓ).2 (hurec f))

omit hsm in
include hsm in
/-- **The recursor case of `OpenCases` at a head of `genSigP`.** -/
theorem oc_recr_genM
    (law : FlatLaw ns Ns N fl)
    (hEp : ∀ s xs m, Ep.recr (Head.here.map pre.sigs) s xs m = mkApps (.app (recGPI iid N k j ar) m) xs)
    {A : Allow ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} {s : Fin ns} {ls : Fin nl → Level 0} {l : Level 0}
    {ps₁ ps₂ : Fin np → Expr ζ 0 n} {ms₁ ms₂ : Fin ns → Expr ζ 0 n}
    {mins₁ mins₂ : (s : Fin ns) → Fin (Ns s) → Expr ζ 0 n}
    {is₁ is₂ : Fin 0 → Expr ζ 0 n} {maj₁ maj₂ : Expr ζ 0 n}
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
  refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
    rcases hu with hp | ⟨-, humins, humaj⟩
  · exact real_pf hE HS (canonPf_ok hE) hΓ hd.left hp
  · exact real_recrGM hm hi W pre hX hE hE₀ HS HS₀ lev hlev hsm hW law hEp hΓ
      (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left hd.left
      (fun s c => (hmins s c).left) hmaj.left (fun s c => (ihmins s c hΓ).1 (humins s c))
      ((ihmaj hΓ).1 humaj)
  · exact real_pf hE HS (canonPf_ok hE) hΓ hd.right hp
  · exact real_recrGM hm hi W pre hX hE hE₀ HS HS₀ lev hlev hsm hW law hEp hΓ
      (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left hd.symm
      (fun s c => (hmins s c).symm) hmaj.symm (fun s c => (ihmins s c hΓ).2 (humins s c))
      ((ihmaj hΓ).2 humaj)

omit hsm in
include hsm in
/-- **Adequacy for a block of `genSigP`**: given `OpenCases` for the environment, a closed term of
the type of the block whose kept nodes are allowed has an erasure that evaluates, and every result
is a λ□ value related by `RGtM` to a tree whose value is the term's value. -/
theorem adequacy_genM (hc : Ep.Closed) {A : Allow ζ}
    (OC : OpenCases E H (SR hm hi (ρ)) Ep (canonPf E) A)
    {s : Fin ns} {ls : Fin nl → Level 0} {ps : Fin np → Expr ζ 0 0} {is : Fin 0 → Expr ζ 0 0} {t : Expr ζ 0 0}
    (hty : E[.nil] ⊢ t : .ind (Head.here.map pre.sigs) s ls ps is)
    (hu : Uses (canonPf E) A Ctx.nil t) :
    (∃ w, Ev (ρ) (erS Ep (canonPf E) Ctx.nil t) w) ∧
      ∀ w, Ev (ρ) (erS Ep (canonPf E) Ctx.nil t) w →
        ∃ tr : Block.Tree E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
            (fun p => den E (MR hm hi (ρ)) H ν0 Ctx.nil (ps p) Fin.elim0)
            ⟨s, Fin.elim0⟩,
          RGtM hm hi tr w ∧ den E (MR hm hi (ρ)) H ν0 Ctx.nil t Fin.elim0 =
            Block.treeVal E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
              (fun p => den E (MR hm hi (ρ)) H ν0 Ctx.nil (ps p) Fin.elim0)
              (SKX hm hi W) _ tr := by
  have C := ((real_fundamental hE HS (canonPf_ok hE) hc OC hty) .nil).1 hu Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨-, hr⟩ := C.2 w hw
  have hmem := (SR hm hi (ρ)).relO_mem hr
  rw [den_ind, hX.ind Head.here] at hr hmem
  change (SR hm hi (ρ)).RelO ((MR hm hi (ρ)).decode
    (Block.indVal E₀ (MR hm hi (ρ)) H₀ I _ _ (SKX hm hi W) s _)) _ w at hr
  change (MR hm hi (ρ)).Mem _ ((MR hm hi (ρ)).decode
    (Block.indVal E₀ (MR hm hi (ρ)) H₀ I _ _ (SKX hm hi W) s _)) at hmem
  have e0 : (fun i => den E (MR hm hi (ρ)) H ν0 Ctx.nil (is i) Fin.elim0) =
      Fin.elim0 := funext fun i => i.elim0
  rw [e0] at hr hmem
  obtain ⟨tr, htr⟩ := mem_treeValM (hlev _) (hsm _ _) _ _ hmem
  rw [htr, indVal_eqM (hlev _) (hsm _ _) _, (MR hm hi (ρ)).decode_tyVal,
    treeVal_eqM (hlev _) (hsm _ _)] at hr
  have hrw := (hW _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ _ _).1
    ((SR hm hi (ρ)).relO_enc.1 hr))
  erw [Equiv.apply_symm_apply] at hrw
  exact ⟨tr, hrw, htr⟩

end NaturalModel.Struct3.SK.GP
