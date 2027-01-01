import NaturalModel.Struct3.SK.GenRecMRecr
import MetaleanExt.Compat.Typing.Inversion
import NaturalModel.Struct3.SK.GenRecPCtor

/-!
# The constructors of every block with several sorts, no indices and recursive fields of any arity

The analogue of `GenRecPCtor.lean` for `genSigM`: the constructor `c` of sort `s` is erased to the
λ□ constructor with the flat number `fl s c` (`hflN`). `ctorVal_specM`, `ctorVal_fields_injM`,
`decode_recArgM`, `real_ctorGM`, `real_ctorGM''`, `real_ctorGM_right`.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.VDecideB (ty_eq_of_enc)

universe u w

/-! ## Constructor values -/

section values

variable {nl np N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
variable {ρ : RParams} {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => k c + j c)]
  {ns : Nat} {Ns : Fin ns → Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
  {tg : (c : Fin N) → Fin (j c) → Fin ns}
variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M}
  {I : Inductive ζ (genSigM nl np ns Ns N fl k j ar tg)} {us : Fin nl → Nat} {pv : Fin np → M.Obj}
  {S : SmallModelK M}
variable {lev : Nat} (hL : I.level.eval us = lev + 1)
  (hs : ∀ x, S.Small lev (Metalean.StructSemantics.Block.Tree E M H I us pv x))
include hL hs

/-- **A defined constructor value is the value of a tree** with the same fields, whose children
have the values of the recursive arguments. -/
theorem ctorVal_specM (s : Fin ns) (c : Fin (Ns s)) (fv : Fin (k (fl s c)) → M.Obj) (rv : Fin (j (fl s c)) → M.Obj)
    (hne : Block.ctorVal E M H I us pv S s c fv rv ≠ none) (iv : Fin 0 → M.Obj) :
    ∃ (hF : Metalean.StructSemantics.Block.FieldsOK E M H I us pv s c fv)
      (ch : (b : Metalean.StructSemantics.Block.Pos E M H I us pv ⟨s, iv⟩
        ⟨c, fv, hF, Subsingleton.elim _ _⟩) → Metalean.StructSemantics.Block.Tree E M H I us pv
          (Metalean.StructSemantics.Block.src E M H I us pv _ _ b)),
      Block.ctorVal E M H I us pv S s c fv rv =
        Block.treeVal E M H I us pv S ⟨s, iv⟩ (.sup _ ⟨c, fv, hF, Subsingleton.elim _ _⟩ ch) ∧
      ∀ b, Block.treeVal E M H I us pv S _ (ch b) = appChain (rv b.1) b.2.1 := by
  obtain rfl : iv = Metalean.StructSemantics.Block.tgt E M H I us pv s c fv := Subsingleton.elim _ _
  unfold Block.ctorVal at hne ⊢
  rw [hL] at hne ⊢
  dsimp only at hne ⊢
  split_ifs at hne ⊢ with h1
  · refine ⟨h1.1, fun b => (S.codeKEquiv _) (M.toElt (h1.2 b.1 b.2.1 b.2.2)), ?_, fun b => ?_⟩
    · rw [treeVal_eqM hL hs]
    · rw [treeVal_eqM hL hs]
      dsimp only
      erw [Equiv.symm_apply_apply, M.enc_toElt]
  all_goals exact absurd rfl hne

/-- **A defined constructor value determines its fields.** -/
theorem ctorVal_fields_injM (s : Fin ns) (c : Fin (Ns s)) {fv₁ fv₂ : Fin (k (fl s c)) → M.Obj} {rv₁ rv₂ : Fin (j (fl s c)) → M.Obj}
    (hne : Block.ctorVal E M H I us pv S s c fv₁ rv₁ ≠ none)
    (h : Block.ctorVal E M H I us pv S s c fv₁ rv₁ = Block.ctorVal E M H I us pv S s c fv₂ rv₂) :
    fv₁ = fv₂ := by
  obtain ⟨hF₁, ch₁, e₁, -⟩ := ctorVal_specM hL hs s c fv₁ rv₁ hne Fin.elim0
  obtain ⟨hF₂, ch₂, e₂, -⟩ := ctorVal_specM hL hs s c fv₂ rv₂ (h ▸ hne) Fin.elim0
  rw [e₁, e₂, treeVal_eqM hL hs, treeVal_eqM hL hs] at h
  have h' := (S.codeKEquiv (hs ⟨s, Fin.elim0⟩)).symm.injective (M.enc_inj _ h)
  have h'' := (IW.sup.inj h').1
  have h3 := eq_of_heq (Sigma.mk.inj_iff.1 h'').2
  exact congrArg Subtype.val h3

end values

/-! ## Constructors are realised -/

section ctor

variable {nl np N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
variable {ρ : RParams} {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => k c + j c)]
  {ns : Nat} {Ns : Fin ns → Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
  {tg : (c : Fin N) → Fin (j c) → Fin ns}
variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable (W : TreeRelK (MR hm hi (ρ)) LBTerm)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρ))}
  (I : Inductive ζ₀ (genSigM nl np ns Ns N fl k j ar tg))
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, I.level.eval us = lev us + 1)
  (hsm : ∀ us pv x, (SKX hm hi W).Small (lev us)
    (Metalean.StructSemantics.Block.Tree E₀ (MR hm hi (ρ)) H₀ I us pv x))
  (hW : ∀ us pv x t v, W E₀ H₀ I us pv x t v ↔ RGtM hm hi t v)
variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive (genSigM nl np ns Ns N fl k j ar tg))}
  {H : HeadSem ζ (MR hm hi (ρ))}
  (hE : EnvWF E) (HS : HeadSound E (MR hm hi (ρ)) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor η s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi (ρ)) H₀ I us pv (SKX hm hi W) s c fv rv)
  {Ep : ErParams ζ}
  (flN : Nat → Nat → Nat) (hflN : ∀ s c, flN s.val c.val = (fl s c).val)
  (hEpc : ∀ s c args, Ep.ctor η s c args = mkApps (.construct iid (flN s c) List.nil) args)
include hlev hsm hW hE HS hHc hflN hEpc

set_option maxHeartbeats 1000000 in
/-- **Every constructor of a block of `genSigP` is realised by its erasure**: the λ□ constructor
applied to realizers of the ordinary fields (at the values of their types in the field telescope
of the block, `hA`) and of the recursive arguments (at the type of the block, `hB`). -/
theorem real_ctorGM (hE₀ : EnvWF (E₀.snoc (.inductive I)))
    (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi (ρ)) H₀ ν)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ns} {c : Fin (Ns s)}
    {ls : Fin nl → Level 0} {ps : Fin np → Expr ζ 0 n} {fds : Fin (k (fl s c)) → Expr ζ 0 n}
    {recFds : Fin (j (fl s c)) → Expr ζ 0 n} {T : Expr ζ 0 n} {A : Fin (k (fl s c)) → Expr ζ 0 n}
    {B : Fin (j (fl s c)) → Expr ζ 0 n} {l : Level 0}
    (hty : E[Γ] ⊢ .ctor η s c ls ps fds recFds : T) (hT : E[Γ] ⊢ T : .sort l)
    (hl : l.eval ν0 ≠ 0)
    (ih : ∀ f, Real E H (SR hm hi (ρ)) Ep (canonPf E) Γ (fds f) (A f))
    (ihr : ∀ f, Real E H (SR hm hi (ρ)) Ep (canonPf E) Γ (recFds f) (B f))
    (hA : ∀ f γ, CtxVal E (MR hm hi (ρ)) H ν0 Γ γ →
      den E (MR hm hi (ρ)) H ν0 Γ (A f) γ =
        den E₀ (MR hm hi (ρ)) H₀ (fun i => (ls i).eval ν0)
          (I.params ++ (I.ctors s c).ordinaryTeleAux f.val f.isLt.le) ((I.ctors s c).ordinary f).type
          (Fin.append (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ)
            (fun i : Fin f.val => den E (MR hm hi (ρ)) H ν0 Γ
              (fds (i.castLE f.isLt.le)) γ)))
    (hB : ∀ f γ, CtxVal E (MR hm hi (ρ)) H ν0 Γ γ →
      (MR hm hi (ρ)).decode
        (den E (MR hm hi (ρ)) H ν0 Γ (B f) γ) =
      piLv E₀ (MR hm hi (ρ)) H₀ (fun i => (ls i).eval ν0)
        (Metalean.StructSemantics.Block.fieldCtx I s c) ((I.ctors s c).recursive f).tele
        (I.level.eval fun i => (ls i).eval ν0)
        (Fin.append (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ)
          (fun f => den E (MR hm hi (ρ)) H ν0 Γ (fds f) γ))
        fun tv => Block.treeTy E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W)
          (Block.srcIdx E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
            (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) s c
            (fun f => den E (MR hm hi (ρ)) H ν0 Γ (fds f) γ) f tv)) :
    Real E H (SR hm hi (ρ)) Ep (canonPf E) Γ (.ctor η s c ls ps fds recFds) T := by
  have hI₀ : InductiveWF E₀ I := inductiveWF_of_snoc hE₀
  have hE₀' : EnvWF E₀ := envWF_of_snoc hE₀
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hpf : canonPf E Γ (.ctor η s c ls ps fds recFds) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 hl
  have her : erS Ep (canonPf E) Γ (.ctor η s c ls ps fds recFds) =
      mkApps (.construct iid (fl s c).val List.nil) (List.ofFn (fun f => erS Ep (canonPf E) Γ (fds f)) ++
        List.ofFn (fun f => erS Ep (canonPf E) Γ (recFds f))) := by
    rw [erS, boxIf_of_not hpf, hEpc, hflN]
  have hsub : substl σ (mkApps (.construct iid (fl s c).val List.nil)
      (List.ofFn (fun f => erS Ep (canonPf E) Γ (fds f)) ++
        List.ofFn (fun f => erS Ep (canonPf E) Γ (recFds f)))) =
      mkApps (.construct iid (fl s c).val List.nil)
        (List.ofFn (fun f => substl σ (erS Ep (canonPf E) Γ (fds f))) ++
          List.ofFn (fun f => substl σ (erS Ep (canonPf E) Γ (recFds f)))) := by
    rw [NaturalModel.Asm.substl_mkApps, substl_closed _ _ rfl, List.map_append, List.map_ofFn,
      List.map_ofFn]
    rfl
  rw [her, hsub]
  have CA := fun f => ih f γ σ hσ
  choose ws hws using fun f => (CA f).1
  have hvr := fun f => (CA f).2 (ws f) (hws f)
  have CR := fun f => ihr f γ σ hσ
  choose rs hrs using fun f => (CR f).1
  have hrr := fun f => (CR f).2 (rs f) (hrs f)
  have hat : lbAtom (ρ).fl (ρ).lenv
      (.construct iid (fl s c).val List.nil) = true := by
    exact lbAtom_ctorX (k := fun c => k c + j c) (fl s c)
  have hev := ev_mkApps_ctorX (k := fun c => k c + j c) (fl s c)
    (List.rel_append (forall2_ofFn _ ws hws) (forall2_ofFn _ rs hrs))
    (f := .construct iid (fl s c).val List.nil) (args0 := List.nil) (.atom hat) (by simp)
  simp only [List.nil_append] at hev
  have hv : Val (ρ)
      (mkApps (.construct iid (fl s c).val List.nil) (List.ofFn ws ++ List.ofFn rs)) := by
    refine ⟨final_mkApps_ctorX (k := fun c => k c + j c) (fl s c) (fun w hw => ?_) (by simp),
      closedn_mkApps_ctorX (fl s c) (fun w hw => ?_)⟩
    · rcases List.mem_append.1 hw with hw | hw <;> obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hw
      · exact (hvr f).1.1
      · exact (hrr f).1.1
    · rcases List.mem_append.1 hw with hw | hw <;> obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hw
      · exact (hvr f).1.2
      · exact (hrr f).1.2
  refine ⟨⟨_, hev⟩, fun r hr => ?_⟩
  obtain rfl := NaturalModel.SetModel.Real.Ev.det hr hev
  refine ⟨hv, ?_⟩
  have hdec := decode_of_typ hE HS hΓ hT hγ
  have e : den E (MR hm hi (ρ)) H ν0 Γ (.ctor η s c ls ps fds recFds) γ =
      Block.ctorVal E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W) s c
        (fun f => den E (MR hm hi (ρ)) H ν0 Γ (fds f) γ)
        (fun f => den E (MR hm hi (ρ)) H ν0 Γ (recFds f) γ) := by
    rw [den_ctor, hHc]
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have h1 : ((MR hm hi (ρ)).decode
      (den E (MR hm hi (ρ)) H ν0 Γ T γ)).1 ≠ 0 := by
    rw [hdec]; exact hl
  have hne : Block.ctorVal E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W) s c
      (fun f => den E (MR hm hi (ρ)) H ν0 Γ (fds f) γ)
      (fun f => den E (MR hm hi (ρ)) H ν0 Γ (recFds f) γ) ≠ none := by
    rw [← e, ← hy, (MR hm hi (ρ)).enc_ne_zero h1]; simp
  obtain ⟨hF, ch, ht, hch⟩ := ctorVal_specM (hlev _) (hsm _ _) s c _ _ hne Fin.elim0
  rw [treeVal_eqM (hlev _) (hsm _ _)] at ht
  have hA' := ty_eq_of_enc h1 (hy.trans (e.trans ht))
  rw [e, ht, hA']
  refine (SR hm hi (ρ)).relO_enc.2
    ((rel_codeKK hm hi _ _ W (hsm _ _ _) _ _).2 ((hW _ _ _ _ _).2 ?_))
  erw [Equiv.apply_symm_apply]
  refine ⟨hv, ws, rs, rfl, fun f => ⟨(hvr f).1, ?_⟩, fun f => ⟨(hrr f).1, ?_⟩⟩
  · have := (hvr f).2
    rw [hA f γ hγ] at this
    exact this
  · have h1 := (hrr f).2
    rw [hB f γ hγ] at h1
    have hu0 : I.level.eval (fun i => (ls i).eval ν0) ≠ 0 := by rw [hlev]; omega
    have h2 := (NaturalModel.Struct3.SK.relO_piLv_iff hE₀' _ (Block.fieldTele_ok hI₀ s c f)
      (Block.fieldTele_sem hE₀' hI₀ (HS₀ _) s c f) hu0 hF _
      ((SR hm hi (ρ)).relO_mem h1) _).1 h1
    refine NaturalModel.Struct3.SK.piRelL_mono hF h2 fun tv w htv hw h' => ?_
    have e1 := hch ⟨f, tv, h'⟩
    rw [← e1, treeVal_eqM (hlev _) (hsm _ _)] at hw
    have hT := treeTy_eqM (S := SKX hm hi W)
      (pv := fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ)
      (hlev (fun i => (ls i).eval ν0)) (hsm _ _)
      (Block.srcIdx E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) s c
        (fun f => den E (MR hm hi (ρ)) H ν0 Γ (fds f) γ) f tv).1
      (Block.srcIdx E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) s c
        (fun f => den E (MR hm hi (ρ)) H ν0 Γ (fds f) γ) f tv).2
    erw [hT] at hw
    have h3 := (hW _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ _ _).1
      ((SR hm hi (ρ)).relO_enc.1 hw))
    erw [Equiv.apply_symm_apply] at h3
    exact h3


omit hlev hsm hW hHc hflN hEpc in
/-- **The type of a recursive argument of a typed constructor node** is the semantic `Π` over the
block's telescope of the field, with the tree types at the end. -/
theorem decode_recArgM (pre : (E₀.snoc (.inductive I)).as ⟶ E.as)
    (hX : (H₀.snoc (sig := .inductive (genSigM nl np ns Ns N fl k j ar tg))
      (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I)).ExtendsP pre.sigs H)
    (hE₀ : EnvWF (E₀.snoc (.inductive I)))
    (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi (ρ)) H₀ ν)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ns} {c : Fin (Ns s)}
    {ls : Fin nl → Level 0} {ps : Fin np → Expr ζ 0 n} {fds : Fin (k (fl s c)) → Expr ζ 0 n}
    {recFds : Fin (j (fl s c)) → Expr ζ 0 n} {T : Expr ζ 0 n}
    (hty : E[Γ] ⊢ .ctor (Head.here.map pre.sigs) s c ls ps fds recFds : T) (f : Fin (j (fl s c)))
    {γ : Fin n → (MR hm hi (ρ)).Obj}
    (hγ : CtxVal E (MR hm hi (ρ)) H ν0 Γ γ) :
    (MR hm hi (ρ)).decode
      (den E (MR hm hi (ρ)) H ν0 Γ
        ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedType
          (Head.here.map pre.sigs) ls ps (Fin.append ps fds)) γ) =
      piLv E₀ (MR hm hi (ρ)) H₀ (fun i => (ls i).eval ν0)
        (Metalean.StructSemantics.Block.fieldCtx I s c) ((I.ctors s c).recursive f).tele
        (I.level.eval fun i => (ls i).eval ν0)
        (Fin.append (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ)
          (fun f => den E (MR hm hi (ρ)) H ν0 Γ (fds f) γ))
        fun tv => Block.treeTy E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W)
          (Block.srcIdx E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
            (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) s c
            (fun f => den E (MR hm hi (ρ)) H ν0 Γ (fds f) γ) f tv) := by
  obtain ⟨ps', fds', -, hps', hfds', -, -⟩ := Defeq.ctor_inv hty
  have hBk := (hE.entryWF (Head.here.map pre.sigs)).block
  obtain ⟨u, hcong⟩ := (hBk.ctors s c).recursiveFieldExpr_congr hBk.params rfl f hps' hfds'
  have e := (snd hE HS hΓ hcong hγ).1
  unfold Ctor.recursiveFieldExpr at e
  rw [← e]
  have hpar : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hBk.params .nil
  have hΘ : E[(E.get (Head.here.map pre.sigs)).block.params ++
      ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTeleAux (k (fl s c)) le_rfl] ⊢ ok :=
    TeleWF.appendCtxWF ((hBk.ctors s c).ordinaryTeleAux _ _) hpar
  have hσ := NaturalModel.Struct3.SK.fieldsSubst pre (fun p => (hps' p).left) (k (fl s c)) le_rfl fds'
    (fun i => (hfds' i).left)
  have hσval : ∀ γ', CtxVal E (MR hm hi (ρ)) H ν0 Γ γ' →
      CtxVal E (MR hm hi (ρ)) H ν0
        (((E.get (Head.here.map pre.sigs)).block.params ++
          ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTeleAux (k (fl s c)) le_rfl){ls})
        (fun v => den E (MR hm hi (ρ)) H ν0 Γ
          ((Fin.append ps' fds' : Subst ζ 0 (np + k (fl s c)) n) v) γ') :=
    fun γ' hγ' => ctxVal_subst hE hΓ γ' _ (CtxWF.instLevel ls hΘ) hσ
      (fun v => (snd hE HS hΓ (hσ v) hγ').2)
  have hty' := (hBk.ctors s c).recursiveFieldExpr (η := Head.here.map pre.sigs) rfl f hΓ
    (fun p => (hps' p).left) (fun f => (hfds' f).left)
  have hpv : ∀ p, den E (MR hm hi (ρ)) H ν0 Γ (ps' p) γ =
      den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ :=
    fun p => (snd hE HS hΓ (hps' p) hγ).1
  have hσγ : (fun v => den E (MR hm hi (ρ)) H ν0 Γ
      ((Fin.append ps' fds' : Subst ζ 0 (np + k (fl s c)) n) v) γ) =
      Fin.append (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ)
        (fun f => den E (MR hm hi (ρ)) H ν0 Γ (fds f) γ) := by
    funext v
    cases v using Fin.addCases with
    | left v => simp only [Fin.append_left]; exact hpv v
    | right i => simp only [Fin.append_right]; exact (snd hE HS hΓ (hfds' i) hγ).1
  exact NaturalModel.Struct3.SK.decode_instantiatedType pre hX hE hE₀ hΓ (fun p => (hps' p).left)
    hσ hσval f hty' HS₀ hγ _ _ hpv hσγ

omit hHc in
/-- **Every constructor of a block of `genSigP` added to an environment is realised by its
erasure**, from the typing of the node alone. -/
theorem real_ctorGM'' (pre : (E₀.snoc (.inductive I)).as ⟶ E.as)
    (hX : (H₀.snoc (sig := .inductive (genSigM nl np ns Ns N fl k j ar tg))
      (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I)).ExtendsP pre.sigs H)
    (hE₀ : EnvWF (E₀.snoc (.inductive I)))
    (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi (ρ)) H₀ ν)
    (hη : η = Head.here.map pre.sigs)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ns} {c : Fin (Ns s)}
    {ls : Fin nl → Level 0} {ps : Fin np → Expr ζ 0 n} {fds : Fin (k (fl s c)) → Expr ζ 0 n}
    {recFds : Fin (j (fl s c)) → Expr ζ 0 n} {T : Expr ζ 0 n} {l : Level 0}
    (hty : E[Γ] ⊢ .ctor η s c ls ps fds recFds : T) (hT : E[Γ] ⊢ T : .sort l)
    (hl : l.eval ν0 ≠ 0)
    (ih : ∀ f, Real E H (SR hm hi (ρ)) Ep (canonPf E) Γ (fds f)
      ((((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun i : Fin f.val => fds (i.castLE f.isLt.le))))
    (ihr : ∀ f, Real E H (SR hm hi (ρ)) Ep (canonPf E) Γ (recFds f)
      ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedType
        (Head.here.map pre.sigs) ls ps (Fin.append ps fds))) :
    Real E H (SR hm hi (ρ)) Ep (canonPf E) Γ (.ctor η s c ls ps fds recFds) T := by
  subst hη
  obtain ⟨ps', fds', -, hps', hfds', -⟩ := Defeq.ctor_inv hty
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hpar : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hB.params .nil
  refine real_ctorGM hm hi W I lev hlev hsm hW hE HS
    (fun s c us pv fv rv => by rw [hX.ctor Head.here]; rfl) flN hflN hEpc hE₀ HS₀ hΓ hty hT hl ih ihr
    (fun f γ _ => ?_) (fun f γ hγ => decode_recArgM hm hi W I hE HS pre hX hE₀ HS₀ hΓ hty f hγ)
  have hΘ : E[(E.get (Head.here.map pre.sigs)).block.params ++
      ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTeleAux f.val f.isLt.le] ⊢ ok :=
    TeleWF.appendCtxWF ((hB.ctors s c).ordinaryTeleAux _ _) hpar
  have hσ := NaturalModel.Struct3.SK.SubstEq.toRight (CtxWF.instLevel ls hΘ)
    (NaturalModel.Struct3.SK.fieldsSubst2 pre hps' f.val f.isLt.le
      (fun i => fds' (i.castLE f.isLt.le)) (fun i => fds (i.castLE f.isLt.le))
      (fun i => hfds' (i.castLE f.isLt.le)))
  exact NaturalModel.Struct3.SK.den_fieldType pre hX hE hE₀ hΓ f
    (fun i => fds (i.castLE f.isLt.le)) hσ γ

omit hHc in
/-- **The right node of a constructor conversion** `ctor ps₁ fds₁ rs₁ ≡ ctor ps₂ fds₂ rs₂`: realised
when its arguments are realised at the types instantiated at the left node's arguments. The values
of the ordinary fields of the two nodes agree (`ctorVal_fields_injM`). -/
theorem real_ctorGM_right (pre : (E₀.snoc (.inductive I)).as ⟶ E.as)
    (hX : (H₀.snoc (sig := .inductive (genSigM nl np ns Ns N fl k j ar tg))
      (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I)).ExtendsP pre.sigs H)
    (hE₀ : EnvWF (E₀.snoc (.inductive I)))
    (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi (ρ)) H₀ ν)
    (hη : η = Head.here.map pre.sigs)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ns} {c : Fin (Ns s)}
    {ls : Fin nl → Level 0} {ps₁ ps₂ : Fin np → Expr ζ 0 n} {fds₁ fds₂ : Fin (k (fl s c)) → Expr ζ 0 n}
    {recFds₁ recFds₂ : Fin (j (fl s c)) → Expr ζ 0 n} {T : Expr ζ 0 n} {l : Level 0}
    (hd : E[Γ] ⊢ .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ : T)
    (hT : E[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0)
    (hpsd : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (ih : ∀ f, Real E H (SR hm hi (ρ)) Ep (canonPf E) Γ (fds₂ f)
      ((((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun i : Fin f.val => fds₁ (i.castLE f.isLt.le))))
    (ihr : ∀ f, Real E H (SR hm hi (ρ)) Ep (canonPf E) Γ (recFds₂ f)
      ((((E.get (Head.here.map pre.sigs)).block.ctors s c).recursive f).instantiatedType
        (Head.here.map pre.sigs) ls ps₁ (Fin.append ps₁ fds₁))) :
    Real E H (SR hm hi (ρ)) Ep (canonPf E) Γ (.ctor η s c ls ps₂ fds₂ recFds₂) T := by
  subst hη
  obtain ⟨ps', fds', -, hps', hfds', -⟩ := Defeq.ctor_inv hd.left
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hpar : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hB.params .nil
  have hHc' : ∀ s c us pv fv rv, H.ctor (Head.here.map pre.sigs) s c us pv fv rv =
      Block.ctorVal E₀ (MR hm hi (ρ)) H₀ I us pv (SKX hm hi W) s c fv rv :=
    fun s c us pv fv rv => by rw [hX.ctor Head.here]; rfl
  have hps_eq : ∀ γ, CtxVal E (MR hm hi (ρ)) H ν0 Γ γ →
      (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps₁ p) γ) =
      (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps₂ p) γ) :=
    fun γ hγ => funext fun p => (snd hE HS hΓ (hpsd p) hγ).1
  have e : ∀ γ (ps : Fin np → Expr ζ 0 n) (fds : Fin (k (fl s c)) → Expr ζ 0 n) (rf : Fin (j (fl s c)) → Expr ζ 0 n),
      den E (MR hm hi (ρ)) H ν0 Γ
        (.ctor (Head.here.map pre.sigs) s c ls ps fds rf) γ =
      Block.ctorVal E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W) s c
        (fun f => den E (MR hm hi (ρ)) H ν0 Γ (fds f) γ)
        (fun f => den E (MR hm hi (ρ)) H ν0 Γ (rf f) γ) := by
    intro γ ps fds rf
    rw [den_ctor, hHc']
  have hfds_eq : ∀ γ, CtxVal E (MR hm hi (ρ)) H ν0 Γ γ →
      (fun f => den E (MR hm hi (ρ)) H ν0 Γ (fds₁ f) γ) =
      (fun f => den E (MR hm hi (ρ)) H ν0 Γ (fds₂ f) γ) := by
    intro γ hγ
    have hdec := decode_of_typ hE HS hΓ hT hγ
    obtain ⟨y, hy⟩ := (snd hE HS hΓ hd.left hγ).2
    have h1 : ((MR hm hi (ρ)).decode
        (den E (MR hm hi (ρ)) H ν0 Γ T γ)).1 ≠ 0 := by
      rw [hdec]; exact hl
    have hne := e γ ps₁ fds₁ recFds₁ ▸ (show den E (MR hm hi (ρ)) H ν0 Γ
        (.ctor (Head.here.map pre.sigs) s c ls ps₁ fds₁ recFds₁) γ ≠ none by
      rw [← hy, (MR hm hi (ρ)).enc_ne_zero h1]; simp)
    have heq := (snd hE HS hΓ hd hγ).1
    rw [e, e, ← hps_eq γ hγ] at heq
    exact ctorVal_fields_injM (hlev _) (hsm _ _) s c hne heq
  refine real_ctorGM hm hi W I lev hlev hsm hW hE HS hHc' flN hflN hEpc hE₀ HS₀ hΓ hd.right hT hl ih ihr
    (fun f γ hγ => ?_) (fun f γ hγ => ?_)
  · have hΘ : E[(E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTeleAux f.val f.isLt.le] ⊢ ok :=
      TeleWF.appendCtxWF ((hB.ctors s c).ordinaryTeleAux _ _) hpar
    have hσ := NaturalModel.Struct3.SK.SubstEq.toRight (CtxWF.instLevel ls hΘ)
      (NaturalModel.Struct3.SK.fieldsSubst2 pre hps' f.val f.isLt.le
        (fun i => fds' (i.castLE f.isLt.le)) (fun i => fds₁ (i.castLE f.isLt.le))
        (fun i => hfds' (i.castLE f.isLt.le)))
    rw [NaturalModel.Struct3.SK.den_fieldType pre hX hE hE₀ hΓ f
      (fun i => fds₁ (i.castLE f.isLt.le)) hσ γ, hps_eq γ hγ]
    congr 2
    funext i
    exact congrFun (hfds_eq γ hγ) _
  · rw [decode_recArgM hm hi W I hE HS pre hX hE₀ HS₀ hΓ hd.left f hγ, hps_eq γ hγ, hfds_eq γ hγ]

end ctor

end NaturalModel.Struct3.SK.GP
