import NaturalModel.Struct3.SK.GenRecRecr
import MetaleanExt.Compat.Typing.Inversion
import NaturalModel.Struct3.SK.GenDepCtor

/-!
# The constructors of every block with one sort, no indices and recursive fields of arity `0`

* `ctorVal_specR`: a defined constructor value of a block of `genSigR` is the value of a tree with
  the same fields whose children have the values of the recursive arguments;
  `ctorVal_fields_injR`: it determines its fields.
* `real_ctorGenR`: the constructor node is realised by the λ□ constructor applied to realizers of
  the ordinary fields and of the recursive arguments (related by `RGtR`); `real_ctorGenR''` from
  the typing of the node alone; `real_ctorGenR_right`: the right node of a constructor conversion.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.VDecideB (ty_eq_of_enc)

universe u w

/-! ## Constructor values -/

section values

variable {nl np N : Nat} {k j : Fin N → Nat}
variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M}
  {I : Inductive ζ (genSigR nl np N k j)} {us : Fin nl → Nat} {pv : Fin np → M.Obj}
  {S : SmallModelK M}
variable {lev : Nat} (hL : I.level.eval us = lev + 1)
  (hs : ∀ x, S.Small lev (Metalean.StructSemantics.Block.Tree E M H I us pv x))
include hL hs

/-- **A defined constructor value is the value of a tree** with the same fields, whose children
have the values of the recursive arguments. -/
theorem ctorVal_specR (c : Fin N) (fv : Fin (k c) → M.Obj) (rv : Fin (j c) → M.Obj)
    (hne : Block.ctorVal E M H I us pv S 0 c fv rv ≠ none) (iv : Fin 0 → M.Obj) :
    ∃ (hF : Metalean.StructSemantics.Block.FieldsOK E M H I us pv 0 c fv)
      (ch : (b : Metalean.StructSemantics.Block.Pos E M H I us pv ⟨0, iv⟩
        ⟨c, fv, hF, Subsingleton.elim _ _⟩) → Metalean.StructSemantics.Block.Tree E M H I us pv
          (Metalean.StructSemantics.Block.src E M H I us pv _ _ b)),
      Block.ctorVal E M H I us pv S 0 c fv rv =
        Block.treeVal E M H I us pv S ⟨0, iv⟩ (.sup _ ⟨c, fv, hF, Subsingleton.elim _ _⟩ ch) ∧
      ∀ f, Block.treeVal E M H I us pv S _ (ch (posR ⟨c, fv, hF, Subsingleton.elim _ _⟩ f)) = rv f := by
  obtain rfl : iv = Metalean.StructSemantics.Block.tgt E M H I us pv 0 c fv := Subsingleton.elim _ _
  unfold Block.ctorVal at hne ⊢
  rw [hL] at hne ⊢
  dsimp only at hne ⊢
  split_ifs at hne ⊢ with h1
  · refine ⟨h1.1, fun b => (S.codeKEquiv _) (M.toElt (h1.2 b.1 b.2.1 b.2.2)), ?_, fun f => ?_⟩
    · rw [treeVal_eqR hL hs]
    · rw [treeVal_eqR hL hs]
      dsimp only
      erw [Equiv.symm_apply_apply, M.enc_toElt]
      rfl
  all_goals exact absurd rfl hne

/-- **A defined constructor value determines its fields.** -/
theorem ctorVal_fields_injR (c : Fin N) {fv₁ fv₂ : Fin (k c) → M.Obj} {rv₁ rv₂ : Fin (j c) → M.Obj}
    (hne : Block.ctorVal E M H I us pv S 0 c fv₁ rv₁ ≠ none)
    (h : Block.ctorVal E M H I us pv S 0 c fv₁ rv₁ = Block.ctorVal E M H I us pv S 0 c fv₂ rv₂) :
    fv₁ = fv₂ := by
  obtain ⟨hF₁, ch₁, e₁, -⟩ := ctorVal_specR hL hs c fv₁ rv₁ hne Fin.elim0
  obtain ⟨hF₂, ch₂, e₂, -⟩ := ctorVal_specR hL hs c fv₂ rv₂ (h ▸ hne) Fin.elim0
  rw [e₁, e₂, treeVal_eqR hL hs, treeVal_eqR hL hs] at h
  have h' := (S.codeKEquiv (hs ⟨0, Fin.elim0⟩)).symm.injective (M.enc_inj _ h)
  have h'' := (IW.sup.inj h').1
  have h3 := eq_of_heq (Sigma.mk.inj_iff.1 h'').2
  exact congrArg Subtype.val h3

end values

/-- The value of the type of a recursive argument of arity `0` at any substitution. -/
theorem den_recInst {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {nl np N : Nat} {k j : Fin N → Nat} (W : TreeRelK (MR hm hi (ρG N (fun c => k c + j c))) LBTerm)
    {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρG N (fun c => k c + j c)))}
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρG N (fun c => k c + j c)))}
    {I₀ : Inductive ζ₀ (genSigR nl np N k j)}
    (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
    (hX : (H₀.snoc (sig := .inductive (genSigR nl np N k j))
      (blockSem (SKG hm hi W) (recrVal (SKG hm hi W)) E₀ H₀ I₀)).ExtendsP pre.sigs H)
    {n : Nat} (Γ : Ctx ζ 0 0 n) {c : Fin N} (ls : Fin nl → Level 0) (ps : Fin np → Expr ζ 0 n)
    (σ : Subst ζ 0 (np + k c) n) (f : Fin (j c))
    (γ : Fin n → (MR hm hi (ρG N (fun c => k c + j c))).Obj)
    (iv : Fin 0 → (MR hm hi (ρG N (fun c => k c + j c))).Obj) :
    den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ
      ((((E.get (Head.here.map pre.sigs)).block.ctors 0 c).recursive f).instantiatedType
        (Head.here.map pre.sigs) ls ps σ) γ =
    Block.indVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ) (SKG hm hi W) 0 iv := by
  unfold RecField.instantiatedType
  rw [ctx_zero (RecField.instantiatedTelescope _ _ _)]
  show den _ _ _ _ _ (Expr.ind (Head.here.map pre.sigs) 0 ls (fun p => (ps p).wkN 0) _) _ = _
  rw [den_ind, hX.ind Head.here]
  change Block.indVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I₀ (fun i => (ls i).eval ν0) _
    (SKG hm hi W) 0 _ = _
  congr 1
  funext i
  exact i.elim0

/-! ## Constructors are realised -/

section ctor

variable {nl np N : Nat} {k j : Fin N → Nat}
variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable (W : TreeRelK (MR hm hi (ρG N (fun c => k c + j c))) LBTerm)
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi (ρG N (fun c => k c + j c)))}
  (I : Inductive ζ₀ (genSigR nl np N k j))
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, I.level.eval us = lev us + 1)
  (hsm : ∀ us pv x, (SKG hm hi W).Small (lev us)
    (Metalean.StructSemantics.Block.Tree E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I us pv x))
  (hW : ∀ us pv x t v, W E₀ H₀ I us pv x t v ↔ RGtR hm hi t v)
variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive (genSigR nl np N k j))}
  {H : HeadSem ζ (MR hm hi (ρG N (fun c => k c + j c)))}
  (hE : EnvWF E) (HS : HeadSound E (MR hm hi (ρG N (fun c => k c + j c))) H ν0)
  (hHc : ∀ s c us pv fv rv, H.ctor η s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I us pv (SKG hm hi W) s c fv rv)
  {Ep : ErParams ζ}
  (hEpc : ∀ s c args, Ep.ctor η s c args = mkApps (.construct iidG c List.nil) args)
include hlev hsm hW hE HS hHc hEpc

set_option maxHeartbeats 1000000 in
/-- **Every constructor of a block of `genSigR` is realised by its erasure**: the λ□ constructor
applied to realizers of the ordinary fields (at the values of their types in the field telescope
of the block, `hA`) and of the recursive arguments (at the type of the block, `hB`). -/
theorem real_ctorGenR {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {c : Fin N}
    {ls : Fin nl → Level 0} {ps : Fin np → Expr ζ 0 n} {fds : Fin (k c) → Expr ζ 0 n}
    {recFds : Fin (j c) → Expr ζ 0 n} {T : Expr ζ 0 n} {A : Fin (k c) → Expr ζ 0 n}
    {B : Fin (j c) → Expr ζ 0 n} {l : Level 0}
    (hty : E[Γ] ⊢ .ctor η 0 c ls ps fds recFds : T) (hT : E[Γ] ⊢ T : .sort l)
    (hl : l.eval ν0 ≠ 0)
    (ih : ∀ f, Real E H (SR hm hi (ρG N (fun c => k c + j c))) Ep (canonPf E) Γ (fds f) (A f))
    (ihr : ∀ f, Real E H (SR hm hi (ρG N (fun c => k c + j c))) Ep (canonPf E) Γ (recFds f) (B f))
    (hA : ∀ f γ, CtxVal E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ γ →
      den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (A f) γ =
        den E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ (fun i => (ls i).eval ν0)
          (I.params ++ (I.ctors 0 c).ordinaryTeleAux f.val f.isLt.le) ((I.ctors 0 c).ordinary f).type
          (Fin.append (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ)
            (fun i : Fin f.val => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ
              (fds (i.castLE f.isLt.le)) γ)))
    (hB : ∀ f γ, CtxVal E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ γ → ∀ iv,
      den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (B f) γ =
        Block.indVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ) (SKG hm hi W) 0 iv) :
    Real E H (SR hm hi (ρG N (fun c => k c + j c))) Ep (canonPf E) Γ (.ctor η 0 c ls ps fds recFds) T := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hpf : canonPf E Γ (.ctor η 0 c ls ps fds recFds) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 hl
  have her : erS Ep (canonPf E) Γ (.ctor η 0 c ls ps fds recFds) =
      mkApps (.construct iidG c.val List.nil) (List.ofFn (fun f => erS Ep (canonPf E) Γ (fds f)) ++
        List.ofFn (fun f => erS Ep (canonPf E) Γ (recFds f))) := by
    rw [erS, boxIf_of_not hpf, hEpc]
  have hsub : substl σ (mkApps (.construct iidG c.val List.nil)
      (List.ofFn (fun f => erS Ep (canonPf E) Γ (fds f)) ++
        List.ofFn (fun f => erS Ep (canonPf E) Γ (recFds f)))) =
      mkApps (.construct iidG c.val List.nil)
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
  have hat : lbAtom (ρG N (fun c => k c + j c)).fl (ρG N (fun c => k c + j c)).lenv
      (.construct iidG c.val List.nil) = true := by
    simp [lbAtom, lookup_G (k := fun c => k c + j c) c, ρG]; rfl
  have hev := ev_mkApps_ctor (k := fun c => k c + j c) c
    (List.rel_append (forall2_ofFn _ ws hws) (forall2_ofFn _ rs hrs))
    (f := .construct iidG c.val List.nil) (args0 := List.nil) (.atom hat) (by simp)
  simp only [List.nil_append] at hev
  have hv : Val (ρG N (fun c => k c + j c))
      (mkApps (.construct iidG c.val List.nil) (List.ofFn ws ++ List.ofFn rs)) := by
    refine ⟨final_mkApps_ctor (k := fun c => k c + j c) c (fun w hw => ?_) (by simp),
      closedn_mkApps_ctor c (fun w hw => ?_)⟩
    · rcases List.mem_append.1 hw with hw | hw <;> obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hw
      · exact (hvr f).1.1
      · exact (hrr f).1.1
    · rcases List.mem_append.1 hw with hw | hw <;> obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hw
      · exact (hvr f).1.2
      · exact (hrr f).1.2
  refine ⟨⟨_, hev⟩, fun r hr => ?_⟩
  obtain rfl := Test.LBEval.deterministic hr hev
  refine ⟨hv, ?_⟩
  have hdec := decode_of_typ hE HS hΓ hT hγ
  have e : den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (.ctor η 0 c ls ps fds recFds) γ =
      Block.ctorVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ) (SKG hm hi W) 0 c
        (fun f => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (fds f) γ)
        (fun f => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (recFds f) γ) := by
    rw [den_ctor, hHc]
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have h1 : ((MR hm hi (ρG N (fun c => k c + j c))).decode
      (den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ T γ)).1 ≠ 0 := by
    rw [hdec]; exact hl
  have hne : Block.ctorVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ) (SKG hm hi W) 0 c
      (fun f => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (fds f) γ)
      (fun f => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (recFds f) γ) ≠ none := by
    rw [← e, ← hy, (MR hm hi (ρG N (fun c => k c + j c))).enc_ne_zero h1]; simp
  obtain ⟨hF, ch, ht, hch⟩ := ctorVal_specR (hlev _) (hsm _ _) c _ _ hne Fin.elim0
  rw [treeVal_eqR (hlev _) (hsm _ _)] at ht
  have hA' := ty_eq_of_enc h1 (hy.trans (e.trans ht))
  rw [e, ht, hA']
  refine (SR hm hi (ρG N (fun c => k c + j c))).relO_enc.2
    ((rel_codeKK hm hi _ _ W (hsm _ _ _) _ _).2 ((hW _ _ _ _ _).2 ?_))
  erw [Equiv.apply_symm_apply]
  refine ⟨hv, ws, rs, rfl, fun f => ⟨(hvr f).1, ?_⟩, fun b => ?_⟩
  · have := (hvr f).2
    rw [hA f γ hγ] at this
    exact this
  · obtain ⟨f, tv, htv⟩ := b
    obtain rfl : tv = Fin.elim0 := funext fun i => (Fin.cast (by rfl) i : Fin 0).elim0
    have := (hrr f).2
    rw [hB f γ hγ (Metalean.StructSemantics.Block.src E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I
        (fun i => (ls i).eval ν0) (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ)
        _ _ ⟨f, Fin.elim0, htv⟩).2,
      indVal_eqR (hlev _) (hsm _ _), (MR hm hi (ρG N (fun c => k c + j c))).decode_tyVal,
      ← hch f, treeVal_eqR (hlev _) (hsm _ _)] at this
    have h2 := (hW _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ _ _).1
      ((SR hm hi (ρG N (fun c => k c + j c))).relO_enc.1 this))
    erw [Equiv.apply_symm_apply] at h2
    exact h2

omit hHc in
/-- **Every constructor of a block of `genSigR` added to an environment is realised by its
erasure**, from the typing of the node alone. -/
theorem real_ctorGenR'' (pre : (E₀.snoc (.inductive I)).as ⟶ E.as)
    (hX : (H₀.snoc (sig := .inductive (genSigR nl np N k j))
      (blockSem (SKG hm hi W) (recrVal (SKG hm hi W)) E₀ H₀ I)).ExtendsP pre.sigs H)
    (hE₀ : EnvWF (E₀.snoc (.inductive I))) (hη : η = Head.here.map pre.sigs)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {c : Fin N}
    {ls : Fin nl → Level 0} {ps : Fin np → Expr ζ 0 n} {fds : Fin (k c) → Expr ζ 0 n}
    {recFds : Fin (j c) → Expr ζ 0 n} {T : Expr ζ 0 n} {l : Level 0}
    (hty : E[Γ] ⊢ .ctor η 0 c ls ps fds recFds : T) (hT : E[Γ] ⊢ T : .sort l)
    (hl : l.eval ν0 ≠ 0)
    (ih : ∀ f, Real E H (SR hm hi (ρG N (fun c => k c + j c))) Ep (canonPf E) Γ (fds f)
      ((((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ordinary f).type{ls}.subst
        (Fin.append ps fun i : Fin f.val => fds (i.castLE f.isLt.le))))
    (ihr : ∀ f, Real E H (SR hm hi (ρG N (fun c => k c + j c))) Ep (canonPf E) Γ (recFds f)
      ((((E.get (Head.here.map pre.sigs)).block.ctors 0 c).recursive f).instantiatedType
        (Head.here.map pre.sigs) ls ps (Fin.append ps fds))) :
    Real E H (SR hm hi (ρG N (fun c => k c + j c))) Ep (canonPf E) Γ (.ctor η 0 c ls ps fds recFds) T := by
  subst hη
  obtain ⟨ps', fds', -, hps', hfds', -⟩ := Defeq.ctor_inv hty
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hpar : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hB.params .nil
  refine real_ctorGenR hm hi W I lev hlev hsm hW hE HS
    (fun s c us pv fv rv => by rw [hX.ctor Head.here]; rfl) hEpc hΓ hty hT hl ih ihr
    (fun f γ _ => ?_) (fun f γ _ iv => den_recInst hm hi W pre hX Γ ls ps _ f γ iv)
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
/-- **The right node of a constructor conversion** `ctor ps₁ fds₁ rs₁ ≡ ctor ps₂ fds₂ rs₂`: realised
when its arguments are realised at the types instantiated at the left node's arguments. The values
of the ordinary fields of the two nodes agree because a defined constructor value determines its
fields (`ctorVal_fields_injR`). -/
theorem real_ctorGenR_right (pre : (E₀.snoc (.inductive I)).as ⟶ E.as)
    (hX : (H₀.snoc (sig := .inductive (genSigR nl np N k j))
      (blockSem (SKG hm hi W) (recrVal (SKG hm hi W)) E₀ H₀ I)).ExtendsP pre.sigs H)
    (hE₀ : EnvWF (E₀.snoc (.inductive I))) (hη : η = Head.here.map pre.sigs)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {c : Fin N}
    {ls : Fin nl → Level 0} {ps₁ ps₂ : Fin np → Expr ζ 0 n} {fds₁ fds₂ : Fin (k c) → Expr ζ 0 n}
    {recFds₁ recFds₂ : Fin (j c) → Expr ζ 0 n} {T : Expr ζ 0 n} {l : Level 0}
    (hd : E[Γ] ⊢ .ctor η 0 c ls ps₁ fds₁ recFds₁ ≡ .ctor η 0 c ls ps₂ fds₂ recFds₂ : T)
    (hT : E[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0)
    (hpsd : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (ih : ∀ f, Real E H (SR hm hi (ρG N (fun c => k c + j c))) Ep (canonPf E) Γ (fds₂ f)
      ((((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun i : Fin f.val => fds₁ (i.castLE f.isLt.le))))
    (ihr : ∀ f, Real E H (SR hm hi (ρG N (fun c => k c + j c))) Ep (canonPf E) Γ (recFds₂ f)
      ((((E.get (Head.here.map pre.sigs)).block.ctors 0 c).recursive f).instantiatedType
        (Head.here.map pre.sigs) ls ps₁ (Fin.append ps₁ fds₁))) :
    Real E H (SR hm hi (ρG N (fun c => k c + j c))) Ep (canonPf E) Γ (.ctor η 0 c ls ps₂ fds₂ recFds₂) T := by
  subst hη
  obtain ⟨ps', fds', -, hps', hfds', -⟩ := Defeq.ctor_inv hd.left
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hpar : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hB.params .nil
  have hHc' : ∀ s c us pv fv rv, H.ctor (Head.here.map pre.sigs) s c us pv fv rv =
      Block.ctorVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I us pv (SKG hm hi W) s c fv rv :=
    fun s c us pv fv rv => by rw [hX.ctor Head.here]; rfl
  have hps_eq : ∀ γ, CtxVal E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ γ →
      (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps₁ p) γ) =
      (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps₂ p) γ) :=
    fun γ hγ => funext fun p => (snd hE HS hΓ (hpsd p) hγ).1
  refine real_ctorGenR hm hi W I lev hlev hsm hW hE HS hHc' hEpc hΓ hd.right hT hl ih ihr
    (fun f γ hγ => ?_) (fun f γ hγ iv => ?_)
  · have hΘ : E[(E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors 0 c).ordinaryTeleAux f.val f.isLt.le] ⊢ ok :=
      TeleWF.appendCtxWF ((hB.ctors 0 c).ordinaryTeleAux _ _) hpar
    have hσ := NaturalModel.Struct3.SK.SubstEq.toRight (CtxWF.instLevel ls hΘ)
      (NaturalModel.Struct3.SK.fieldsSubst2 pre hps' f.val f.isLt.le
        (fun i => fds' (i.castLE f.isLt.le)) (fun i => fds₁ (i.castLE f.isLt.le))
        (fun i => hfds' (i.castLE f.isLt.le)))
    rw [NaturalModel.Struct3.SK.den_fieldType pre hX hE hE₀ hΓ f
      (fun i => fds₁ (i.castLE f.isLt.le)) hσ γ]
    have e : ∀ (ps : Fin np → Expr ζ 0 n) (fds : Fin (k c) → Expr ζ 0 n) (rf : Fin (j c) → Expr ζ 0 n),
        den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ
          (.ctor (Head.here.map pre.sigs) 0 c ls ps fds rf) γ =
        Block.ctorVal E₀ (MR hm hi (ρG N (fun c => k c + j c))) H₀ I (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (ps p) γ) (SKG hm hi W) 0 c
          (fun f => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (fds f) γ)
          (fun f => den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ (rf f) γ) := by
      intro ps fds rf
      rw [den_ctor, hHc']
    have hdec := decode_of_typ hE HS hΓ hT hγ
    obtain ⟨y, hy⟩ := (snd hE HS hΓ hd.left hγ).2
    have h1 : ((MR hm hi (ρG N (fun c => k c + j c))).decode
        (den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ T γ)).1 ≠ 0 := by
      rw [hdec]; exact hl
    have hne := e ps₁ fds₁ recFds₁ ▸ (show den E (MR hm hi (ρG N (fun c => k c + j c))) H ν0 Γ
        (.ctor (Head.here.map pre.sigs) 0 c ls ps₁ fds₁ recFds₁) γ ≠ none by
      rw [← hy, (MR hm hi (ρG N (fun c => k c + j c))).enc_ne_zero h1]; simp)
    have heq := (snd hE HS hΓ hd hγ).1
    rw [e, e, ← hps_eq γ hγ] at heq
    have hfds_eq := ctorVal_fields_injR (hlev _) (hsm _ _) c hne heq
    rw [hps_eq γ hγ]
    congr 2
    funext i
    exact congrFun hfds_eq _
  · rw [den_recInst hm hi W pre hX Γ ls ps₁ _ f γ iv, hps_eq γ hγ]

end ctor

end NaturalModel.Struct3.SK.GP
