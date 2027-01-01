import NaturalModel.Er.Heads.Defs
import NaturalModel.Struct3.SK.GenRecXOC

/-!
# The constructor case of `HeadCases`

`realP_ctorX`: for every block of `genSigX` (every signature is one, `genSigX_complete`) added to an
environment, a constructor node whose fields are realised by `tf`, `tr` is realised by the λ□
constructor with the flat number, applied to `tf` and `tr`. It holds at every level of the block:
where the level is `0` the node is a proof and only has to halt (`realP_unboxed`); where it is
positive the value of the node is the tree with these fields.

It is the port of `real_ctorGX` and `real_ctorGX''` (`Struct3/SK/GenRecXCtor.lean`): the judgement
is `RealP` at any predicate with `EnvOK`, and the realizers of the fields are given.
-/

set_option autoImplicit false

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.E4 (RealP EnvOK realP_typeEq realP_unboxed)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.VDecideB (ty_eq_of_enc)

universe u

/-! ## A constructor applied to realizers halts -/

/-- A declared constructor applied to closed terms that halt with closed final values halts with a
closed final value. -/
theorem ctor_halts {ρ : RParams} {iid : InductiveId} {N : Nat} {k : Fin N → Nat}
    [GEnvC ρ iid N k] (c : Fin N) {as ws : List LBTerm}
    (h : List.Forall₂ (fun a w => Ev ρ a w) as ws) (hws : ∀ w ∈ ws, Val ρ w)
    (hlen : ws.length = k c) :
    Ev ρ (mkApps (.construct iid c.val List.nil) as) (mkApps (.construct iid c.val List.nil) ws) ∧
      Val ρ (mkApps (.construct iid c.val List.nil) ws) := by
  have hat : lbAtom ρ.fl ρ.lenv (.construct iid c.val List.nil) = true :=
    lbAtom_ctorX (ρ := ρ) (iid := iid) (k := k) c
  have hev := ev_mkApps_ctorX (k := k) c h
    (f := .construct iid c.val List.nil) (args0 := List.nil) (.atom hat)
    (by simp [h.length_eq, hlen])
  rw [List.nil_append] at hev
  refine ⟨hev, final_mkApps_ctorX (k := k) c (fun w hw => (hws w hw).1) (by rw [hlen]),
    closedn_mkApps_ctorX c (fun w hw => (hws w hw).2)⟩

/-! ## The case -/

section ctor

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

/-- **The constructor case**: a node of a constructor of a block of `genSigX`, with fields realised
by `tf` and `tr`, is realised by the λ□ constructor with the flat number applied to them. -/
theorem realP_ctorX
    {n : Nat} {Γ : Ctx ζ 0 0 n} {P : (Fin n → (MR hm hi ρ).Obj) → List LBTerm → Prop}
    (hP : EnvOK E H P Γ) (hΓ : E[Γ] ⊢ ok) {s : Fin ns} {c : Fin (Ns s)}
    {ls : Fin nl → Level 0} {ps : Fin np → Expr ζ 0 n} {fds : Fin (k (fl s c)) → Expr ζ 0 n}
    {recFds : Fin (j (fl s c)) → Expr ζ 0 n} {T : Expr ζ 0 n}
    (hty : E[Γ] ⊢ .ctor (Head.here.map pre.sigs) s c ls ps fds recFds : T)
    (tf : Fin (k (fl s c)) → LBTerm) (tr : Fin (j (fl s c)) → LBTerm)
    (ih : ∀ f T', E[Γ] ⊢ fds f : T' → RealP E H (SR hm hi ρ) P Γ (fds f) T' (tf f))
    (ihr : ∀ f T', E[Γ] ⊢ recFds f : T' → RealP E H (SR hm hi ρ) P Γ (recFds f) T' (tr f)) :
    RealP E H (SR hm hi ρ) P Γ (.ctor (Head.here.map pre.sigs) s c ls ps fds recFds) T
      (mkApps (.construct iid (fl s c).val List.nil) (List.ofFn tf ++ List.ofFn tr)) := by
  obtain ⟨ps', fds', recFds', hps', hfds', hrec', hind, hTi⟩ := Defeq.ctor_inv hty
  -- it is enough to realise the node at the type of its typing
  obtain ⟨T₀, l, hty₀, hT, hle, hTe⟩ : ∃ T₀ : Expr ζ 0 n, ∃ l : Level 0,
      E[Γ] ⊢ .ctor (Head.here.map pre.sigs) s c ls ps fds recFds : T₀ ∧
      E[Γ] ⊢ T₀ : .sort l ∧ l.eval ν0 = I.level.eval (fun i => (ls i).eval ν0) ∧
      E[Γ] ⊢ T₀ ≡ T typ :=
    ⟨_, _, hTi.conv hty, hind.left, level_eq_genX I pre ls, hTi.symm⟩
  refine realP_typeEq (SR hm hi ρ) hE HS hP hΓ hTe ?_
  clear hty hTe hTi hind
  -- the realizers of the arguments at the types of the typing of the node
  have CA := fun f => ih f _ (hfds' f).right
  have CR := fun f => ihr f _ (hrec' f).right
  -- the node and its realizer halt
  have hrun : ∀ γ σ, P γ σ → ∃ ws : Fin (k (fl s c)) → LBTerm,
      ∃ rs : Fin (j (fl s c)) → LBTerm,
      (∀ f, Ev ρ (substl σ (tf f)) (ws f)) ∧ (∀ f, Ev ρ (substl σ (tr f)) (rs f)) ∧
      Ev ρ (substl σ (mkApps (.construct iid (fl s c).val List.nil) (List.ofFn tf ++ List.ofFn tr)))
        (mkApps (.construct iid (fl s c).val List.nil) (List.ofFn ws ++ List.ofFn rs)) ∧
      Val ρ (mkApps (.construct iid (fl s c).val List.nil) (List.ofFn ws ++ List.ofFn rs)) := by
    intro γ σ hσ
    choose ws hws using fun f => (CA f γ σ hσ).1
    choose rs hrs using fun f => (CR f γ σ hσ).1
    have hvals : ∀ w ∈ List.ofFn ws ++ List.ofFn rs, Val ρ w := fun w hw => by
      rcases List.mem_append.1 hw with hw | hw <;> obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hw
      · exact ((CA f γ σ hσ).2 _ (hws f)).1
      · exact ((CR f γ σ hσ).2 _ (hrs f)).1
    have h := ctor_halts (ρ := ρ) (iid := iid) (k := fun c => k c + j c) (fl s c)
      (List.rel_append
        (forall2_ofFn (R := Ev ρ) (fun f => substl σ (tf f)) ws hws)
        (forall2_ofFn (R := Ev ρ) (fun f => substl σ (tr f)) rs hrs))
      hvals (by simp)
    have hsub : substl σ (mkApps (.construct iid (fl s c).val List.nil)
        (List.ofFn tf ++ List.ofFn tr)) =
        mkApps (.construct iid (fl s c).val List.nil)
          (List.ofFn (fun f => substl σ (tf f)) ++ List.ofFn (fun f => substl σ (tr f))) := by
      rw [NaturalModel.Asm.substl_mkApps, substl_closed _ _ rfl, List.map_append, List.map_ofFn,
        List.map_ofFn]
      rfl
    exact ⟨ws, rs, hws, hrs, hsub ▸ h.1, h.2⟩
  -- the level of the type of the node
  have hBk := (hE.entryWF (Head.here.map pre.sigs)).block
  by_cases hpos : I.level.eval (fun i => (ls i).eval ν0) = 0
  · refine realP_unboxed (S := SR hm hi ρ) hE HS hP hΓ hty₀ hT (hle.trans hpos) fun γ σ hσ => ?_
    obtain ⟨ws, rs, -, -, hev, hv⟩ := hrun γ σ hσ
    exact ⟨⟨_, hev⟩, fun w hw => by rw [Ev.det hw hev]; exact hv⟩
  have hl : l.eval ν0 ≠ 0 := by rw [hle]; exact hpos
  have hlev1 := hlev _ hpos
  have hsm1 := hsm _ hpos
  have hI₀ : InductiveWF E₀ I := NaturalModel.Struct3.SK.inductiveWF_of_snoc hE₀
  have hE₀' : EnvWF E₀ := envWF_of_snoc hE₀
  have hpar : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hBk.params .nil
  intro γ σ hσ
  have hγ := hP.val γ σ hσ
  obtain ⟨ws, rs, hws, hrs, hev, hv⟩ := hrun γ σ hσ
  have hvr := fun f => (CA f γ σ hσ).2 (ws f) (hws f)
  have hrr := fun f => (CR f γ σ hσ).2 (rs f) (hrs f)
  -- the values of the parameters and fields of the typing of the node
  have hpv : ∀ p, den E (MR hm hi (ρ)) H ν0 Γ (ps' p) γ =
      den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ :=
    fun p => (snd hE HS hΓ (hps' p) hγ).1
  have hfv : ∀ f, den E (MR hm hi (ρ)) H ν0 Γ (fds' f) γ =
      den E (MR hm hi (ρ)) H ν0 Γ (fds f) γ :=
    fun f => (snd hE HS hΓ (hfds' f) hγ).1
  have hA : ∀ f : Fin (k (fl s c)), den E (MR hm hi (ρ)) H ν0 Γ
      ((((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps' fun i : Fin f.val => fds' (i.castLE f.isLt.le))) γ =
      den E₀ (MR hm hi (ρ)) H₀ (fun i => (ls i).eval ν0)
        (I.params ++ (I.ctors s c).ordinaryTeleAux f.val f.isLt.le) ((I.ctors s c).ordinary f).type
        (Fin.append (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ)
          (fun i : Fin f.val => den E (MR hm hi (ρ)) H ν0 Γ (fds (i.castLE f.isLt.le)) γ)) := by
    intro f
    have hΘ : E[(E.get (Head.here.map pre.sigs)).block.params ++
        ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryTeleAux f.val f.isLt.le] ⊢ ok :=
      TeleWF.appendCtxWF ((hBk.ctors s c).ordinaryTeleAux _ _) hpar
    have hσ' := NaturalModel.Struct3.SK.fieldsSubst pre (fun p => (hps' p).left) f.val f.isLt.le
      (fun i => fds' (i.castLE f.isLt.le)) (fun i => (hfds' (i.castLE f.isLt.le)).left)
    rw [NaturalModel.Struct3.SK.den_fieldType pre hX hE hE₀ hΓ f
      (fun i => fds' (i.castLE f.isLt.le)) hσ' γ, funext hpv]
    congr 2
    funext i
    exact hfv _
  have hdec := decode_of_typ hE HS hΓ hT hγ
  have e : den E (MR hm hi (ρ)) H ν0 Γ
        (.ctor (Head.here.map pre.sigs) s c ls ps fds recFds) γ =
      Block.ctorVal E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W) s c
        (fun f => den E (MR hm hi (ρ)) H ν0 Γ (fds f) γ)
        (fun f => den E (MR hm hi (ρ)) H ν0 Γ (recFds f) γ) := by
    rw [den_ctor, hX.ctor Head.here]
    rfl
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty₀ hγ).2
  have h1 : ((MR hm hi (ρ)).decode
      (den E (MR hm hi (ρ)) H ν0 Γ T₀ γ)).1 ≠ 0 := by
    rw [hdec]; exact hl
  have hne : Block.ctorVal E₀ (MR hm hi (ρ)) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ) (SKX hm hi W) s c
      (fun f => den E (MR hm hi (ρ)) H ν0 Γ (fds f) γ)
      (fun f => den E (MR hm hi (ρ)) H ν0 Γ (recFds f) γ) ≠ none := by
    rw [← e, ← hy, (MR hm hi (ρ)).enc_ne_zero h1]; simp
  refine ⟨⟨_, hev⟩, fun r hr => ?_⟩
  obtain rfl := NaturalModel.SetModel.Real.Ev.det hr hev
  refine ⟨hv, ?_⟩
  obtain ⟨hF, ch, ht, hch⟩ := ctorVal_specX hlev1 (hsm1 _) s c _ _ hne
  rw [treeVal_eqX hlev1 (hsm1 _)] at ht
  have hA' := ty_eq_of_enc h1 (hy.trans (e.trans ht))
  rw [e, ht, hA']
  refine (SR hm hi (ρ)).relO_enc.2
    ((rel_codeKK hm hi _ _ W (hsm1 _ _) _ _).2 ((hW _ _ _ _ _).2 ?_))
  erw [Equiv.apply_symm_apply]
  refine ⟨hv, ws, rs, rfl, fun f => ⟨(hvr f).1, ?_⟩, fun f => ⟨(hrr f).1, ?_⟩⟩
  · have := (hvr f).2
    rw [hA f] at this
    exact this
  · have h1 := (hrr f).2
    -- the type of the recursive argument has the value of the instantiated type at `ps`, `fds`
    obtain ⟨u, hcong⟩ := (hBk.ctors s c).recursiveFieldExpr_congr hBk.params rfl f hps' hfds'
    have eB := (snd hE HS hΓ hcong hγ).1
    unfold Ctor.recursiveFieldExpr at eB
    rw [eB, decode_recArgX hm hi W I hE HS pre hX hE₀ HS₀ hΓ hty₀ f hγ] at h1
    have hu0 : I.level.eval (fun i => (ls i).eval ν0) ≠ 0 := hpos
    have h2 := (NaturalModel.Struct3.SK.relO_piLv_iff hE₀' _ (NaturalModel.Struct3.SK.Block.fieldTele_ok hI₀ s c f)
      (NaturalModel.Struct3.SK.Block.fieldTele_sem hE₀' hI₀ (HS₀ _) s c f) hu0 hF _
      ((SR hm hi (ρ)).relO_mem h1) _).1 h1
    refine NaturalModel.Struct3.SK.piRelL_mono hF h2 fun tv w htv hw h' => ?_
    have e1 := hch ⟨f, tv, h'⟩
    rw [← e1, treeVal_eqX hlev1 (hsm1 _)] at hw
    have hT := treeTy_eqX (S := SKX hm hi W)
      (pv := fun p => den E (MR hm hi (ρ)) H ν0 Γ (ps p) γ)
      hlev1 (hsm1 _)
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

/-- **The field `ctor` of `HeadCases`** at the head of a block of `genSigX` added to an
environment, for every erasure that gives the constructor the flat number. -/
theorem hcCtor_genX (flN : Nat → Nat → Nat) (hflN : ∀ s c, flN s.val c.val = (fl s c).val)
    {Ep : E4.ErParamsZ ζ}
    (hEp : ∀ s c args, Ep.ctor (Head.here.map pre.sigs) s c args =
      mkApps (.construct iid (flN s c) List.nil) args) :
    E4.HCCtor E H (SR hm hi ρ) Ep (Head.here.map pre.sigs) := by
  intro n Γ P hP hΓ si c ls ps fds recFds tf tr T hty ih ihr
  rw [hEp, hflN]
  exact realP_ctorX hm hi W I lev hlev hsm hW hE HS pre hX hE₀ HS₀ hP hΓ hty tf tr ih ihr

end ctor

end NaturalModel.Struct3.SK.GP
