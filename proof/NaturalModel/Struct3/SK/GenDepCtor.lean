import NaturalModel.Struct3.SK.GenDepRecr
import MetaleanExt.Compat.Typing.Inversion

/-!
# The constructors of every block with one sort, no indices and no recursive fields

`real_ctorGenD`: every constructor of a block of `genSig` (any field types, possibly dependent) is
realised by the λ□ constructor applied to realizers of its fields, related by `RGtD`. The proof of
`real_ctorGenND` with the values of the field types in the field telescope of the block.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.VDecideB (ty_eq_of_enc)

universe u

variable {nl np N : Nat} {k : Fin N → Nat}
variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
/-! ## Constructor values -/

variable (W : TreeRelK (MR hm hi (ρG N k)) LBTerm)

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρG N k))}
  (I : Inductive ζ₀ (genSig nl np N k))
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, I.level.eval us = lev us + 1)
  (hWG' : ∀ us pv xi t v, W E₀ H₀ I us pv xi t v ↔ RGtD hm hi t v)

omit hWG' in
include hlev in
/-- **A defined constructor value of the block is the code of a tree** whose relation is the
λ□ constructor `c` applied to realizers of `fv`. -/
theorem ctorVal_specD (us : Fin nl → ℕ) (pv : Fin np → (MR hm hi (ρG N k)).Obj) (c : Fin N)
    (fv : Fin (k c) → (MR hm hi (ρG N k)).Obj) (rv : Fin 0 → (MR hm hi (ρG N k)).Obj)
    (h : Block.ctorVal E₀ (MR hm hi (ρG N k)) H₀ I us pv (SKG hm hi W) 0 c fv rv ≠ none) :
    ∃ (xi : IdxSet (MR hm hi (ρG N k)) (genSig nl np N k))
      (hs : (SKG hm hi W).Small (lev us) (Block.Tree E₀ (MR hm hi (ρG N k)) H₀ I us pv xi))
      (t : Block.Tree E₀ (MR hm hi (ρG N k)) H₀ I us pv xi),
      Block.ctorVal E₀ (MR hm hi (ρG N k)) H₀ I us pv (SKG hm hi W) 0 c fv rv =
        (MR hm hi (ρG N k)).enc ⟨lev us + 1, (SKG hm hi W).codeK hs⟩
          (((SKG hm hi W).codeKEquiv hs).symm t) ∧
      ∀ v, RGtD hm hi t v ↔ (Val (ρG N k) v ∧ ∃ ws : Fin (k c) → LBTerm,
        v = mkApps (.construct iidG c.val List.nil) (List.ofFn ws) ∧
        ∀ f, Val (ρG N k) (ws f) ∧
          (SR hm hi (ρG N k)).RelO ((MR hm hi (ρG N k)).decode
            (den E₀ (MR hm hi (ρG N k)) H₀ us
              (I.params ++ (I.ctors 0 c).ordinaryTeleAux f.val f.isLt.le) ((I.ctors 0 c).ordinary f).type
              (Fin.append pv (fun i : Fin f.val => fv (i.castLE f.isLt.le))))) (fv f) (ws f)) := by
  unfold Block.ctorVal at h ⊢
  rw [hlev] at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ⟨_, h1 _, _, rfl, fun v => Iff.rfl⟩
  all_goals exact absurd rfl h

/-! ## Constructors with arbitrary field types are realised -/


variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive (genSig nl np N k))}
  {H : HeadSem ζ (MR hm hi (ρG N k))}
  (hE : EnvWF E) (HS : HeadSound E (MR hm hi (ρG N k)) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor η s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi (ρG N k)) H₀ I us pv (SKG hm hi W) s c fv rv)
  {Ep : ErParams ζ}
  (hEpc : ∀ s c args, Ep.ctor η s c args = mkApps (.construct iidG c List.nil) args)
include hlev hWG' hE HS hHc hEpc

/-- **Every constructor of a block of `genSig` is realised by its erasure**: the λ□ constructor
applied to realizers of the fields, whose relations are read from the values of their types in
the field telescope of the block at the parameter values and the earlier fields (`hA` relates
them to the field types `A` of the node). -/
theorem real_ctorGenD {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {c : Fin N}
    {ls : Fin nl → Level 0} {ps : Fin np → Expr ζ 0 n} {fds : Fin (k c) → Expr ζ 0 n}
    {recFds : Fin 0 → Expr ζ 0 n} {T : Expr ζ 0 n} {A : Fin (k c) → Expr ζ 0 n} {l : Level 0}
    (hty : E[Γ] ⊢ .ctor η 0 c ls ps fds recFds : T) (hT : E[Γ] ⊢ T : .sort l)
    (hl : l.eval ν0 ≠ 0)
    (ih : ∀ f, Real E H (SR hm hi (ρG N k)) Ep (canonPf E) Γ (fds f) (A f))
    (hA : ∀ f γ, CtxVal E (MR hm hi (ρG N k)) H ν0 Γ γ →
      den E (MR hm hi (ρG N k)) H ν0 Γ (A f) γ =
        den E₀ (MR hm hi (ρG N k)) H₀ (fun i => (ls i).eval ν0)
          (I.params ++ (I.ctors 0 c).ordinaryTeleAux f.val f.isLt.le) ((I.ctors 0 c).ordinary f).type
          (Fin.append (fun p => den E (MR hm hi (ρG N k)) H ν0 Γ (ps p) γ)
            (fun i : Fin f.val => den E (MR hm hi (ρG N k)) H ν0 Γ (fds (i.castLE f.isLt.le)) γ))) :
    Real E H (SR hm hi (ρG N k)) Ep (canonPf E) Γ (.ctor η 0 c ls ps fds recFds) T := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hpf : canonPf E Γ (.ctor η 0 c ls ps fds recFds) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 hl
  have her : erS Ep (canonPf E) Γ (.ctor η 0 c ls ps fds recFds) =
      mkApps (.construct iidG c.val List.nil) (List.ofFn fun f => erS Ep (canonPf E) Γ (fds f)) := by
    rw [erS, boxIf_of_not hpf, hEpc]
    simp
  have hsub : substl σ (mkApps (.construct iidG c.val List.nil)
      (List.ofFn fun f => erS Ep (canonPf E) Γ (fds f))) =
      mkApps (.construct iidG c.val List.nil)
        (List.ofFn fun f => substl σ (erS Ep (canonPf E) Γ (fds f))) := by
    rw [NaturalModel.Asm.substl_mkApps, substl_closed _ _ rfl, List.map_ofFn]
    rfl
  rw [her, hsub]
  have CA := fun f => ih f γ σ hσ
  choose ws hws using fun f => (CA f).1
  have hvr := fun f => (CA f).2 (ws f) (hws f)
  have hat : lbAtom (ρG N k).fl (ρG N k).lenv (.construct iidG c.val List.nil) = true := by
    simp [lbAtom, lookup_G c, ρG]; rfl
  have hev := ev_mkApps_ctor c (forall2_ofFn _ ws hws) (f := .construct iidG c.val List.nil)
    (args0 := List.nil) (.atom hat) (by simp)
  simp only [List.nil_append] at hev
  have hv : Val (ρG N k) (mkApps (.construct iidG c.val List.nil) (List.ofFn ws)) := by
    refine ⟨final_mkApps_ctor c (fun w hw => ?_) (by simp), closedn_mkApps_ctor c (fun w hw => ?_)⟩
    · obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hw; exact (hvr f).1.1
    · obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hw; exact (hvr f).1.2
  refine ⟨⟨_, hev⟩, fun r hr => ?_⟩
  obtain rfl := Test.LBEval.deterministic hr hev
  refine ⟨hv, ?_⟩
  have hdec := decode_of_typ hE HS hΓ hT hγ
  have e : den E (MR hm hi (ρG N k)) H ν0 Γ (.ctor η 0 c ls ps fds recFds) γ =
      Block.ctorVal E₀ (MR hm hi (ρG N k)) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρG N k)) H ν0 Γ (ps p) γ) (SKG hm hi W) 0 c
        (fun f => den E (MR hm hi (ρG N k)) H ν0 Γ (fds f) γ)
        (fun f => den E (MR hm hi (ρG N k)) H ν0 Γ (recFds f) γ) := by
    rw [den_ctor, hHc]
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have h1 : ((MR hm hi (ρG N k)).decode (den E (MR hm hi (ρG N k)) H ν0 Γ T γ)).1 ≠ 0 := by
    rw [hdec]; exact hl
  have hne : Block.ctorVal E₀ (MR hm hi (ρG N k)) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi (ρG N k)) H ν0 Γ (ps p) γ) (SKG hm hi W) 0 c
      (fun f => den E (MR hm hi (ρG N k)) H ν0 Γ (fds f) γ)
      (fun f => den E (MR hm hi (ρG N k)) H ν0 Γ (recFds f) γ) ≠ none := by
    rw [← e, ← hy, (MR hm hi (ρG N k)).enc_ne_zero h1]; simp
  obtain ⟨xi, hs, t, ht, hiff⟩ := ctorVal_specD hm hi W I lev hlev _ _ c _ _ hne
  have hA' := ty_eq_of_enc h1 (hy.trans (e.trans ht))
  rw [e, ht, hA']
  refine (SR hm hi (ρG N k)).relO_enc.2 ((rel_codeKK hm hi _ _ W hs _ _).2 ((hWG' _ _ _ _ _).2 ?_))
  rw [Equiv.apply_symm_apply]
  refine (hiff _).2 ⟨hv, ws, rfl, fun f => ⟨(hvr f).1, ?_⟩⟩
  have := (hvr f).2
  rw [hA f γ hγ] at this
  exact this

omit hHc in
/-- **Every constructor of a block of `genSig` added to an environment is realised by its
erasure**, field types arbitrary: `real_ctorGenD` with the values of the field types given by
`den_fieldType` and `fieldsSubst` from the typing of the fields. -/
theorem real_ctorGenD' (pre : (E₀.snoc (.inductive I)).as ⟶ E.as)
    (hX : (H₀.snoc (sig := .inductive (genSig nl np N k))
      (blockSem (SKG hm hi W) (recrVal (SKG hm hi W)) E₀ H₀ I)).ExtendsP pre.sigs H)
    (hE₀ : EnvWF (E₀.snoc (.inductive I))) (hη : η = Head.here.map pre.sigs)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {c : Fin N}
    {ls : Fin nl → Level 0} {ps : Fin np → Expr ζ 0 n} {fds : Fin (k c) → Expr ζ 0 n}
    {recFds : Fin 0 → Expr ζ 0 n} {T : Expr ζ 0 n} {l : Level 0}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (hty : E[Γ] ⊢ .ctor η 0 c ls ps fds recFds : T) (hT : E[Γ] ⊢ T : .sort l)
    (hl : l.eval ν0 ≠ 0)
    (hfds : ∀ f, E[Γ] ⊢ fds f :
      (((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ordinary f).type{ls}.subst
        (Fin.append ps fun i : Fin f.val => fds (i.castLE f.isLt.le)))
    (ih : ∀ f, Real E H (SR hm hi (ρG N k)) Ep (canonPf E) Γ (fds f)
      ((((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ordinary f).type{ls}.subst
        (Fin.append ps fun i : Fin f.val => fds (i.castLE f.isLt.le)))) :
    Real E H (SR hm hi (ρG N k)) Ep (canonPf E) Γ (.ctor η 0 c ls ps fds recFds) T := by
  subst hη
  refine real_ctorGenD hm hi W I lev hlev hWG' hE HS
    (fun s c us pv fv rv => by rw [hX.ctor Head.here]; rfl) hEpc hΓ hty hT hl ih
    (fun f γ _ => ?_)
  exact NaturalModel.Struct3.SK.den_fieldType pre hX hE hE₀ hΓ f (fun i => fds (i.castLE f.isLt.le))
    (NaturalModel.Struct3.SK.fieldsSubst pre hps f.val f.isLt.le (fun i => fds (i.castLE f.isLt.le))
      (fun i => hfds (i.castLE f.isLt.le))) γ

omit hHc in
/-- **Every constructor of a block of `genSig` added to an environment is realised by its
erasure**, from the typing of the node alone: the typing of the fields at the node's own
arguments is obtained from `Defeq.ctor_inv`, `fieldsSubst2` and `SubstEq.toRight`. -/
theorem real_ctorGenD'' (pre : (E₀.snoc (.inductive I)).as ⟶ E.as)
    (hX : (H₀.snoc (sig := .inductive (genSig nl np N k))
      (blockSem (SKG hm hi W) (recrVal (SKG hm hi W)) E₀ H₀ I)).ExtendsP pre.sigs H)
    (hE₀ : EnvWF (E₀.snoc (.inductive I))) (hη : η = Head.here.map pre.sigs)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {c : Fin N}
    {ls : Fin nl → Level 0} {ps : Fin np → Expr ζ 0 n} {fds : Fin (k c) → Expr ζ 0 n}
    {recFds : Fin 0 → Expr ζ 0 n} {T : Expr ζ 0 n} {l : Level 0}
    (hty : E[Γ] ⊢ .ctor η 0 c ls ps fds recFds : T) (hT : E[Γ] ⊢ T : .sort l)
    (hl : l.eval ν0 ≠ 0)
    (ih : ∀ f, Real E H (SR hm hi (ρG N k)) Ep (canonPf E) Γ (fds f)
      ((((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ordinary f).type{ls}.subst
        (Fin.append ps fun i : Fin f.val => fds (i.castLE f.isLt.le)))) :
    Real E H (SR hm hi (ρG N k)) Ep (canonPf E) Γ (.ctor η 0 c ls ps fds recFds) T := by
  subst hη
  obtain ⟨ps', fds', -, hps', hfds', -⟩ := Defeq.ctor_inv hty
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hpar : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hB.params .nil
  refine real_ctorGenD hm hi W I lev hlev hWG' hE HS
    (fun s c us pv fv rv => by rw [hX.ctor Head.here]; rfl) hEpc hΓ hty hT hl ih
    (fun f γ _ => ?_)
  have hΘ : E[(E.get (Head.here.map pre.sigs)).block.params ++
      ((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ordinaryTeleAux f.val f.isLt.le] ⊢ ok :=
    TeleWF.appendCtxWF ((hB.ctors 0 c).ordinaryTeleAux _ _) hpar
  have hσ := NaturalModel.Struct3.SK.SubstEq.toRight (CtxWF.instLevel ls hΘ)
    (NaturalModel.Struct3.SK.fieldsSubst2 pre hps' f.val f.isLt.le
      (fun i => fds' (i.castLE f.isLt.le)) (fun i => fds (i.castLE f.isLt.le))
      (fun i => hfds' (i.castLE f.isLt.le)))
  exact NaturalModel.Struct3.SK.den_fieldType pre hX hE hE₀ hΓ f
    (fun i => fds (i.castLE f.isLt.le)) hσ γ

omit hHc in
/-- **The right node of a constructor conversion** `ctor ps₁ fds₁ ≡ ctor ps₂ fds₂`: realised
when its fields are realised at the field types instantiated at the left node's arguments (the
premises of the conversion rule). The values of the fields of the two nodes agree because the
value of a constructor determines its fields (`ctorVal_fields_injG'`). -/
theorem real_ctorGenD_right (pre : (E₀.snoc (.inductive I)).as ⟶ E.as)
    (hX : (H₀.snoc (sig := .inductive (genSig nl np N k))
      (blockSem (SKG hm hi W) (recrVal (SKG hm hi W)) E₀ H₀ I)).ExtendsP pre.sigs H)
    (hE₀ : EnvWF (E₀.snoc (.inductive I))) (hη : η = Head.here.map pre.sigs)
    (hsm : ∀ us pv x, (SKG hm hi W).Small (lev us)
      (Metalean.StructSemantics.Block.Tree E₀ (MR hm hi (ρG N k)) H₀ I us pv x))
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {c : Fin N}
    {ls : Fin nl → Level 0} {ps₁ ps₂ : Fin np → Expr ζ 0 n} {fds₁ fds₂ : Fin (k c) → Expr ζ 0 n}
    {recFds₁ recFds₂ : Fin 0 → Expr ζ 0 n} {T : Expr ζ 0 n} {l : Level 0}
    (hd : E[Γ] ⊢ .ctor η 0 c ls ps₁ fds₁ recFds₁ ≡ .ctor η 0 c ls ps₂ fds₂ recFds₂ : T)
    (hT : E[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0)
    (hpsd : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (ih : ∀ f, Real E H (SR hm hi (ρG N k)) Ep (canonPf E) Γ (fds₂ f)
      ((((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun i : Fin f.val => fds₁ (i.castLE f.isLt.le)))) :
    Real E H (SR hm hi (ρG N k)) Ep (canonPf E) Γ (.ctor η 0 c ls ps₂ fds₂ recFds₂) T := by
  subst hη
  obtain ⟨ps', fds', -, hps', hfds', -⟩ := Defeq.ctor_inv hd.left
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hpar : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hB.params .nil
  have hHc' : ∀ s c us pv fv rv, H.ctor (Head.here.map pre.sigs) s c us pv fv rv =
      Block.ctorVal E₀ (MR hm hi (ρG N k)) H₀ I us pv (SKG hm hi W) s c fv rv :=
    fun s c us pv fv rv => by rw [hX.ctor Head.here]; rfl
  refine real_ctorGenD hm hi W I lev hlev hWG' hE HS hHc' hEpc hΓ hd.right hT hl ih
    (fun f γ hγ => ?_)
  have hΘ : E[(E.get (Head.here.map pre.sigs)).block.params ++
      ((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ordinaryTeleAux f.val f.isLt.le] ⊢ ok :=
    TeleWF.appendCtxWF ((hB.ctors 0 c).ordinaryTeleAux _ _) hpar
  have hσ := NaturalModel.Struct3.SK.SubstEq.toRight (CtxWF.instLevel ls hΘ)
    (NaturalModel.Struct3.SK.fieldsSubst2 pre hps' f.val f.isLt.le
      (fun i => fds' (i.castLE f.isLt.le)) (fun i => fds₁ (i.castLE f.isLt.le))
      (fun i => hfds' (i.castLE f.isLt.le)))
  rw [NaturalModel.Struct3.SK.den_fieldType pre hX hE hE₀ hΓ f
    (fun i => fds₁ (i.castLE f.isLt.le)) hσ γ]
  have hps_eq : (fun p => den E (MR hm hi (ρG N k)) H ν0 Γ (ps₁ p) γ) =
      (fun p => den E (MR hm hi (ρG N k)) H ν0 Γ (ps₂ p) γ) :=
    funext fun p => (snd hE HS hΓ (hpsd p) hγ).1
  have hrec : ∀ rf : Fin 0 → Expr ζ 0 n,
      (fun f => den E (MR hm hi (ρG N k)) H ν0 Γ (rf f) γ) = Fin.elim0 :=
    fun _ => funext fun i => i.elim0
  have e : ∀ (ps : Fin np → Expr ζ 0 n) (fds : Fin (k c) → Expr ζ 0 n) (rf : Fin 0 → Expr ζ 0 n),
      den E (MR hm hi (ρG N k)) H ν0 Γ (.ctor (Head.here.map pre.sigs) 0 c ls ps fds rf) γ =
      Block.ctorVal E₀ (MR hm hi (ρG N k)) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρG N k)) H ν0 Γ (ps p) γ) (SKG hm hi W) 0 c
        (fun f => den E (MR hm hi (ρG N k)) H ν0 Γ (fds f) γ) Fin.elim0 := by
    intro ps fds rf
    rw [den_ctor, hHc', hrec]
  have hdec := decode_of_typ hE HS hΓ hT hγ
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hd.left hγ).2
  have h1 : ((MR hm hi (ρG N k)).decode (den E (MR hm hi (ρG N k)) H ν0 Γ T γ)).1 ≠ 0 := by
    rw [hdec]; exact hl
  have hne : Block.ctorVal E₀ (MR hm hi (ρG N k)) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi (ρG N k)) H ν0 Γ (ps₁ p) γ) (SKG hm hi W) 0 c
      (fun f => den E (MR hm hi (ρG N k)) H ν0 Γ (fds₁ f) γ) Fin.elim0 ≠ none := by
    rw [← e, ← hy, (MR hm hi (ρG N k)).enc_ne_zero h1]; simp
  have heq := (snd hE HS hΓ hd hγ).1
  rw [e, e, ← hps_eq] at heq
  have hfds_eq := ctorVal_fields_injG' (hlev _) (hsm _ _) c hne heq
  rw [hps_eq]
  congr 2
  funext i
  exact congrFun hfds_eq _

end NaturalModel.Struct3.SK.GP
