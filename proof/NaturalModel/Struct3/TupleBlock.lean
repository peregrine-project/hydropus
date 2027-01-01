import NaturalModel.Struct3.TupleEv
import NaturalModel.Struct3.SK.GenRecXHead
import NaturalModel.Struct3.SK.GenPropU

set_option autoImplicit false

/-!
# Subsingletons that are propositions at some universe levels and data at others

`Box.{u} (α : Sort u) : Sort u | mk (a : α)` is a syntactic subsingleton with large elimination at
every level. At `u = 0` its values are proofs and are erased to `□`; at `u > 0` they carry `a`. The
erasure of a constructor and of a recursor does not depend on the universe arguments, so one term
has to serve both. A λ□ `case` cannot: it is stuck at `□` for an inductive that is not declared
propositional (`case_box_stuck`). Here the constructor is erased to a tuple `λ sel. sel a₁ … a_k`
(`tupF`) and the recursor to its minor premise applied to the components `m (projT k f)` of the
major premise `m`:

* where the level is positive, `m` evaluates to a term whose components realise the fields (`RTup`):
  `real_ctorTup`, `real_recrTup`;
* where the level is `0`, `m` is `□`, its components are `□`, and the fields are proofs
  (`Subsingleton.ordinary`): `real_recrTup0`.

`headOC_tup`: the certificate, for blocks with one constructor per sort and no recursive field
(`propSigN`), any ordinary fields, any level, any λ□ environment.
-/

namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams substl_app substl_closed Ev final_box)
open NaturalModel.Struct3 (propSigN comp_appBoxes_none appBoxes comp_appTele appWs)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP

universe u

/-- **Ordinary fields at an assignment where their levels are `0`** have the value `none`
(`fields_none` with the levels read at the assignment). -/
theorem fields_none0 {M : StructModel.{u}} {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M} {ι : IndSig}
    {I₀ : Inductive ζ₀ ι} {us : Fin ι.nlevels → Nat} {pv : Fin ι.nparams → M.Obj}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fv : Fin (ι.ctors s c).nfields → M.Obj}
    (hE₀ : EnvWF E₀) (hI₀ : InductiveWF E₀ I₀) (HS₀ : HeadSound E₀ M H₀ us)
    (hlev : ∀ f, ((I₀.ctors s c).ordinary f).level.eval us = 0)
    (h : Block.FieldsOK E₀ M H₀ I₀ us pv s c fv) (f : Fin (ι.ctors s c).nfields) : fv f = none := by
  have hpar₀ : E₀[I₀.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI₀.params .nil
  have hctx : E₀[I₀.params ++ (I₀.ctors s c).ordinaryTele] ⊢ ok :=
    TeleWF.appendCtxWF ((hI₀.ctors s c).ordinaryTeleAux _ _) hpar₀
  have hm := ctxVal_get (substFacts hE₀) hctx h (Fin.natAdd _ f)
  have ht := (hI₀.ctors s c).ordinaryTele_get f
  have hs := (soundness_env M H₀ us hE₀ HS₀ ht hctx _ h).2
  rw [den_sort] at hs
  rw [decode_of_mem_sortVal hs, Fin.append_right] at hm
  revert hm
  rw [show Level.eval us ((I₀.ctors s c).ordinary f).level = 0 from hlev f]
  exact fun hm => (M.mem_zero.1 hm).1

theorem appBoxes_eq_appWs (w : LBTerm) : ∀ k, appBoxes k w = appWs k (fun _ => .box) w
  | 0 => rfl
  | k + 1 => congrArg (LBTerm.app · .box) (appBoxes_eq_appWs w k)

/-! ## The relation -/

section rel

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams}

/-- **The relation of a tree erased to a tuple**: a value whose components compute realizers of the
ordinary fields. -/
def RTup {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {ι : IndSig} {I : Inductive ζ ι}
    {us : Fin ι.nlevels → ℕ} {pv : Fin ι.nparams → (MR hm hi ρ).Obj} {x : IdxSet (MR hm hi ρ) ι}
    (t : Block.Tree E (MR hm hi ρ) H I us pv x) : LBTerm → Prop :=
  IW.rec (motive := fun _ _ => LBTerm → Prop)
    (fun x a _ _ v => Val ρ v ∧ ∀ f : Fin (ι.ctors x.1 a.1).nfields,
      CompR ρ ((SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H us
          (I.params ++ (I.ctors x.1 a.1).ordinaryTeleAux f.val f.isLt.le)
          ((I.ctors x.1 a.1).ordinary f).type
          (Fin.append pv (fun i : Fin f.val => a.2.1 (i.castLE f.isLt.le))))) (a.2.1 f))
        (.app v (projT (ι.ctors x.1 a.1).nfields f)))
    t

end rel

section block

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams}
variable (W : TreeRelK (MR hm hi ρ) LBTerm)
variable {nl np m : Nat} {k nidx : Fin m → Nat}
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρ)}
  (I : Inductive ζ₀ (propSigN nl np m k nidx))
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, I.level.eval us ≠ 0 → I.level.eval us = lev us + 1)
  (hW : ∀ us pv x t v, W E₀ H₀ I us pv x t v ↔ RTup hm hi t v)
  (hsm : ∀ us, I.level.eval us ≠ 0 → ∀ pv x, (SKX hm hi W).Small (lev us)
    (Block.Tree E₀ (MR hm hi ρ) H₀ I us pv x))
variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)}
  (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρ) H ν0)
  (pre : (E₀.snoc (.inductive I)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive (propSigN nl np m k nidx))
    (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I)).ExtendsP pre.sigs H)
  (hE₀ : EnvWF (E₀.snoc (.inductive I)))
  (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi ρ) H₀ ν)
  {Ep : ErParams ζ}

include hlev hW hsm hE HS hX hE₀ HS₀

omit hE₀ HS₀ in
/-- **A constructor of the block at a positive level is realised by the tuple of its fields**, given
realizers of the fields at types with the values of the field types of the block. -/
theorem real_ctorTup
    (hEpc : ∀ (s : Fin m) c args, Ep.ctor (Head.here.map pre.sigs) s c args = mkApps (tupF (k s)) args)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin m} {c : Fin 1}
    {ls : Fin nl → Level 0} {ps : Fin np → Expr ζ 0 n} {fds : Fin (k s) → Expr ζ 0 n}
    (hpos : I.level.eval (fun i => (ls i).eval ν0) ≠ 0)
    {recFds : Fin 0 → Expr ζ 0 n} {T : Expr ζ 0 n} {l : Level 0} {A : Fin (k s) → Expr ζ 0 n}
    (hty : E[Γ] ⊢ .ctor (Head.here.map pre.sigs) s c ls ps fds recFds : T)
    (hT : E[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0)
    (ih : ∀ f, Real E H (SR hm hi ρ) Ep (canonPf E) Γ (fds f) (A f))
    (hA : ∀ f γ, CtxVal E (MR hm hi ρ) H ν0 Γ γ →
      den E (MR hm hi ρ) H ν0 Γ (A f) γ =
        den E₀ (MR hm hi ρ) H₀ (fun i => (ls i).eval ν0)
          (I.params ++ (I.ctors s c).ordinaryTeleAux f.val f.isLt.le) ((I.ctors s c).ordinary f).type
          (Fin.append (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ)
            (fun i : Fin f.val => den E (MR hm hi ρ) H ν0 Γ (fds (i.castLE f.isLt.le)) γ))) :
    Real E H (SR hm hi ρ) Ep (canonPf E) Γ (.ctor (Head.here.map pre.sigs) s c ls ps fds recFds) T := by
  have hlev1 := hlev _ hpos
  have hsm1 := hsm _ hpos
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hpf : canonPf E Γ (.ctor (Head.here.map pre.sigs) s c ls ps fds recFds) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty hT).not.2 hl
  have her : substl σ (erS Ep (canonPf E) Γ (.ctor (Head.here.map pre.sigs) s c ls ps fds recFds)) =
      mkApps (tupF (k s)) (List.ofFn fun f => substl σ (erS Ep (canonPf E) Γ (fds f))) := by
    rw [erS, boxIf_of_not hpf, hEpc, NaturalModel.Asm.substl_mkApps,
      substl_closed _ _ (closedn_tupF _), List.ofFn_zero, List.append_nil, List.map_ofFn]
    rfl
  rw [her]
  have CA := fun f => ih f γ σ hσ
  choose ws hws using fun f => (CA f).1
  have hvr := fun f => (CA f).2 (ws f) (hws f)
  have hev := ev_tupF (ρ := ρ) hws fun f => (hvr f).1
  have hv : Val ρ (tupV ws) := val_tupV fun f => (hvr f).1.2
  refine ⟨⟨_, hev⟩, fun r hr => ?_⟩
  obtain rfl := NaturalModel.SetModel.Real.Ev.det hr hev
  refine ⟨hv, ?_⟩
  have hdec := decode_of_typ hE HS hΓ hT hγ
  have e : den E (MR hm hi ρ) H ν0 Γ (.ctor (Head.here.map pre.sigs) s c ls ps fds recFds) γ =
      Block.ctorVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi W) s c
        (fun f => den E (MR hm hi ρ) H ν0 Γ (fds f) γ)
        (fun f => den E (MR hm hi ρ) H ν0 Γ (recFds f) γ) := by
    rw [den_ctor, hX.ctor Head.here]; rfl
  obtain ⟨y, hy⟩ := (snd hE HS hΓ hty hγ).2
  have h1 : ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ T γ)).1 ≠ 0 := by
    rw [hdec]; exact hl
  have hne : Block.ctorVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi W) s c
      (fun f => den E (MR hm hi ρ) H ν0 Γ (fds f) γ)
      (fun f => den E (MR hm hi ρ) H ν0 Γ (recFds f) γ) ≠ none := by
    rw [← e, ← hy, (MR hm hi ρ).enc_ne_zero h1]; simp
  obtain ⟨hF, ch, ht, -⟩ := ctorVal_specX (I := I) hlev1 (hsm1 _) s c _ _ hne
  rw [treeVal_eqX (I := I) hlev1 (hsm1 _)] at ht
  have hA' := NaturalModel.Struct3.VDecideB.ty_eq_of_enc h1 (hy.trans (e.trans ht))
  rw [e, ht, hA']
  refine (SR hm hi ρ).relO_enc.2
    ((rel_codeKK hm hi _ _ W (hsm1 _ _) _ _).2 ((hW _ _ _ _ _).2 ?_))
  erw [Equiv.apply_symm_apply]
  refine ⟨hv, fun f => ?_⟩
  have hrel := (hvr f).2
  rw [hA f γ hγ] at hrel
  refine compR_fwd (fun r hr => ?_) (compR_val ρ (hvr f).1 hrel)
  obtain rfl := (hvr f).1.1.2 r hr
  exact ev_tupV_proj (fun i => (hvr i).1) f

omit hlev hW hsm HS₀ in
/-- **The minor premise applied to terms that compute the fields** computes the case body. -/
theorem comp_minorTup {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin m}
    {ls : Fin nl → Level 0} {l : Level 0} (hl : l.eval ν0 ≠ 0)
    {ps : Fin np → Expr ζ 0 n} {ms : Fin m → Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t)
    {γ : Fin n → (MR hm hi ρ).Obj} (hγ : CtxVal E (MR hm hi ρ) H ν0 Γ γ)
    {fv : Fin (k s) → (MR hm hi ρ).Obj}
    (hfv : Block.FieldsOK E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) s (0 : Fin 1) fv)
    {as : Fin (k s) → LBTerm}
    (has : ∀ f : Fin (k s), CompR ρ ((SR hm hi ρ).RelO ((MR hm hi ρ).decode
        (den E₀ (MR hm hi ρ) H₀ (fun i => (ls i).eval ν0)
          (I.params ++ (I.ctors s (0 : Fin 1)).ordinaryTeleAux f.val f.isLt.le)
          ((I.ctors s (0 : Fin 1)).ordinary f).type
          (Fin.append (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ)
            (fun i : Fin f.val => fv (i.castLE f.isLt.le))))) (fv f)) (as f))
    {minv : (MR hm hi ρ).Obj} {w : LBTerm}
    (CM : CompR ρ ((SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ
      ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s
        (0 : Fin 1)) γ)) minv) w) :
    CompR ρ ((SR hm hi ρ).RelO ((MR hm hi ρ).decode ((MR hm hi ρ).app
        (appChain (den E (MR hm hi ρ) H ν0 Γ (ms s) γ)
          (Block.tgt E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
            (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) s (0 : Fin 1) fv))
        (Block.ctorVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi W) s (0 : Fin 1) fv Fin.elim0)))
      (appChain minv fv)) (mkApps w (List.ofFn as)) := by
  choose ws hws using fun f => (has f).1
  have hvr := fun f => (has f).2 (ws f) (hws f)
  have ihps : ∀ p, Sound E (MR hm hi ρ) H ν0 Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) :=
    fun p γ hγ => soundness_env (MR hm hi ρ) H ν0 hE HS (hps p) hΓ γ hγ
  have hγf := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ fv).2 hfv
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓcase := (hB.caseTele (s := s) (c := (0 : Fin 1)) hΓ hps hms).appendCtxWF hΓ
  have hct := caseType_typed pre hX hE hE₀ hΓ (s := s) (c := (0 : Fin 1)) hps hms
  have hR := relTele_fields (S' := SR hm hi ρ) pre hX hE hE₀ hΓ hps γ fv
    ws (fun f => (hvr f).1) (fun f => (hvr f).2) (k s) le_rfl
  have C := comp_appTele (S := SR hm hi ρ) hE HS
    (Δ := (E.get (Head.here.map pre.sigs)).block.caseTele (Head.here.map pre.sigs) ls ps ms s
      (0 : Fin 1)) (tv := fv) (ws := ws) (by exact hR) hΓcase hct hl (by exact hγf) (by exact CM)
  have hcty := den_caseType pre hX hE hE₀ hΓ (ν := ν0) (s := s) (c := (0 : Fin 1)) hps hms γ fv
    Fin.elim0 Fin.elim0
  simp only [append_nil_right] at hcty
  have C' : CompR ρ _ (appWs (k s) ws w) := C
  rw [appWs_eq_mkApps] at C'
  refine compR_fwd (fun r hr => ev_mkApps_args hws (fun f => (hvr f).1) hr) ?_
  rw [← hcty]
  exact C'

omit hlev hW hsm HS₀ in
/-- **The minor premise applied to the components of `□`**, where the fields are proofs. -/
theorem comp_minorBox {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin m}
    {ls : Fin nl → Level 0} {l : Level 0} (hl : l.eval ν0 ≠ 0)
    {ps : Fin np → Expr ζ 0 n} {ms : Fin m → Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l t)
    {γ : Fin n → (MR hm hi ρ).Obj} (hγ : CtxVal E (MR hm hi ρ) H ν0 Γ γ)
    {fv : Fin (k s) → (MR hm hi ρ).Obj}
    (hfv : Block.FieldsOK E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) s (0 : Fin 1) fv)
    (hn : ∀ f, fv f = none)
    {minv : (MR hm hi ρ).Obj} {w : LBTerm}
    (CM : CompR ρ ((SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ
      ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s
        (0 : Fin 1)) γ)) minv) w) :
    CompR ρ ((SR hm hi ρ).RelO ((MR hm hi ρ).decode ((MR hm hi ρ).app
        (appChain (den E (MR hm hi ρ) H ν0 Γ (ms s) γ)
          (Block.tgt E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
            (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) s (0 : Fin 1) fv))
        (Block.ctorVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi W) s (0 : Fin 1) fv Fin.elim0)))
      (appChain minv fv)) (mkApps w (List.ofFn fun f : Fin (k s) => .app .box (projT (k s) f))) := by
  have ihps : ∀ p, Sound E (MR hm hi ρ) H ν0 Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) :=
    fun p γ hγ => soundness_env (MR hm hi ρ) H ν0 hE HS (hps p) hΓ γ hγ
  have hγf := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ fv).2 hfv
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓcase := (hB.caseTele (s := s) (c := (0 : Fin 1)) hΓ hps hms).appendCtxWF hΓ
  have hct := caseType_typed pre hX hE hE₀ hΓ (s := s) (c := (0 : Fin 1)) hps hms
  have C := comp_appBoxes_none (S := SR hm hi ρ) hE HS
    (Δ := (E.get (Head.here.map pre.sigs)).block.caseTele (Head.here.map pre.sigs) ls ps ms s
      (0 : Fin 1)) hΓcase hct hl hn (by exact hγf) (by exact CM)
  have hcty := den_caseType pre hX hE hE₀ hΓ (ν := ν0) (s := s) (c := (0 : Fin 1)) hps hms γ fv
    Fin.elim0 Fin.elim0
  simp only [append_nil_right] at hcty
  have C' : CompR ρ _ (appBoxes (k s) w) := C
  rw [appBoxes_eq_appWs, appWs_eq_mkApps] at C'
  refine compR_fwd (fun r hr => ev_mkApps_args (fun f => ev_box_proj f) (fun _ => val_box ρ) hr) ?_
  rw [← hcty]
  exact C'

omit hE₀ HS₀ in
/-- **The fields of the major premise at a positive level**: it is the value of a tree, whose fields
are computed by its components. -/
theorem recrData_pos {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin m}
    {ls : Fin nl → Level 0} {l : Level 0}
    (hpos : I.level.eval (fun i => (ls i).eval ν0) ≠ 0)
    {ps : Fin np → Expr ζ 0 n} {ms : Fin m → Expr ζ 0 n}
    {mins : (s : Fin m) → Fin 1 → Expr ζ 0 n}
    {is : Fin (nidx s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hmaj : E[Γ] ⊢ maj : .ind (Head.here.map pre.sigs) s ls ps is)
    {maj' : Expr ζ 0 n}
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind (Head.here.map pre.sigs) s ls ps is)
    (ihmaj : Real E H (SR hm hi ρ) Ep (canonPf E) Γ maj' (.ind (Head.here.map pre.sigs) s ls ps is))
    {γ : Fin n → (MR hm hi ρ).Obj} {σ : List LBTerm} (hσ : RCtx E H (SR hm hi ρ) Γ γ σ) :
    ∃ fv : Fin (k s) → (MR hm hi ρ).Obj,
      Block.FieldsOK E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) s (0 : Fin 1) fv ∧
      den E (MR hm hi ρ) H ν0 Γ (.recr (Head.here.map pre.sigs) s ls l ps ms mins is maj) γ =
        appChain (den E (MR hm hi ρ) H ν0 Γ (mins s 0) γ) fv ∧
      Block.tgt E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) s (0 : Fin 1) fv =
          (fun i => den E (MR hm hi ρ) H ν0 Γ (is i) γ) ∧
      Block.ctorVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi W) s (0 : Fin 1) fv Fin.elim0 =
          den E (MR hm hi ρ) H ν0 Γ maj γ ∧
      ∀ f : Fin (k s), CompR ρ ((SR hm hi ρ).RelO ((MR hm hi ρ).decode
        (den E₀ (MR hm hi ρ) H₀ (fun i => (ls i).eval ν0)
          (I.params ++ (I.ctors s (0 : Fin 1)).ordinaryTeleAux f.val f.isLt.le)
          ((I.ctors s (0 : Fin 1)).ordinary f).type
          (Fin.append (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ)
            (fun i : Fin f.val => fv (i.castLE f.isLt.le))))) (fv f))
        (.app (substl σ (erS Ep (canonPf E) Γ maj')) (projT (k s) f)) := by
  have hlev1 := hlev _ hpos
  have hsm1 := hsm _ hpos
  have hγ := rctx_ctxVal hσ
  have hmem := (snd hE HS hΓ hmaj hγ).2
  rw [den_ind, hX.ind Head.here] at hmem
  change (MR hm hi ρ).Mem _ ((MR hm hi ρ).decode
    (Block.indVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi W) s
      (fun i => den E (MR hm hi ρ) H ν0 Γ (is i) γ))) at hmem
  obtain ⟨t, ho⟩ := mem_treeValX (I := I) hlev1 (hsm1 _) _ _ hmem
  have hv0 : den E (MR hm hi ρ) H ν0 Γ
      (.recr (Head.here.map pre.sigs) s ls l ps ms mins is maj) γ =
      Block.recVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi W)
        (l.eval ν0) (fun s c => den E (MR hm hi ρ) H ν0 Γ (mins s c) γ) _ t := by
    rw [den_recr, hX.recr Head.here, ho]
    exact Block.recrVal_treeVal hlev1 (hsm1 _) (l.eval ν0)
      (fun t => den E (MR hm hi ρ) H ν0 Γ (ms t) γ) _ s _ t
  -- the relation of the tree to the values of the erased major premise
  have CJ := ihmaj γ σ hσ
  have hrel : CompR ρ (RTup hm hi t) (substl σ (erS Ep (canonPf E) Γ maj')) := by
    refine compR_mono ρ (fun w hw => ?_) CJ
    rw [(snd hE HS hΓ hmaj' hγ).1, den_ind, hX.ind Head.here, ho] at hw
    change (SR hm hi ρ).RelO ((MR hm hi ρ).decode
      (Block.indVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0) _ (SKX hm hi W) s _)) _ w at hw
    rw [indVal_eqX (I := I) hlev1 (hsm1 _) _, (MR hm hi ρ).decode_tyVal,
      treeVal_eqX (I := I) hlev1 (hsm1 _)] at hw
    have hrw := (hW _ _ _ _ _).1 ((rel_codeKK hm hi _ _ W _ _ _).1
      ((SR hm hi ρ).relO_enc.1 hw))
    erw [Equiv.apply_symm_apply] at hrw
    exact hrw
  cases t with
  | sup x a ch =>
  obtain ⟨c, fv, hfv, htgt⟩ := a
  obtain rfl : c = 0 := Subsingleton.elim _ _
  erw [Block.recVal_sup] at hv0
  simp only [append_nil_right] at hv0
  refine ⟨fv, hfv, hv0, htgt, ?_, fun f => ?_⟩
  · rw [ho]
    exact (treeVal_eq_ctorValU (S := SKX hm hi W) hlev1 (hsm1 _) s 0 fv hfv _ htgt ch).symm
  · obtain ⟨w, hw⟩ := hrel.1
    obtain ⟨hvw, hRw⟩ := hrel.2 w hw
    have hf := hRw.2 f
    refine compR_fwd (fun r hr => ?_) hf
    have HH := NaturalModel.SetModel.Real.evalHyps_holds (ρ := ρ)
    obtain ⟨wf, wa, h1, h2, h3⟩ := (HH.appSplit _ _ _).1 hr
    obtain rfl := hvw.1.2 _ h1
    exact (HH.appSplit _ _ _).2 ⟨_, wa, hw, h2, h3⟩

omit hlev hW hsm in
/-- **The fields of the major premise at the level `0`**: some tree exists; its fields are proofs. -/
theorem recrData_zero {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin m}
    {ls : Fin nl → Level 0} {l : Level 0}
    (h0 : I.level.eval (fun i => (ls i).eval ν0) = 0)
    (hfl0 : ∀ f, ((I.ctors s (0 : Fin 1)).ordinary f).level.eval (fun i => (ls i).eval ν0) = 0)
    {ps : Fin np → Expr ζ 0 n} {ms : Fin m → Expr ζ 0 n}
    {mins : (s : Fin m) → Fin 1 → Expr ζ 0 n}
    {is : Fin (nidx s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hmaj : E[Γ] ⊢ maj : .ind (Head.here.map pre.sigs) s ls ps is)
    {γ : Fin n → (MR hm hi ρ).Obj} (hγ : CtxVal E (MR hm hi ρ) H ν0 Γ γ) :
    ∃ fv : Fin (k s) → (MR hm hi ρ).Obj,
      Block.FieldsOK E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) s (0 : Fin 1) fv ∧
      den E (MR hm hi ρ) H ν0 Γ (.recr (Head.here.map pre.sigs) s ls l ps ms mins is maj) γ =
        appChain (den E (MR hm hi ρ) H ν0 Γ (mins s 0) γ) fv ∧
      Block.tgt E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) s (0 : Fin 1) fv =
          (fun i => den E (MR hm hi ρ) H ν0 Γ (is i) γ) ∧
      Block.ctorVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi W) s (0 : Fin 1) fv Fin.elim0 =
          den E (MR hm hi ρ) H ν0 Γ maj γ ∧
      ∀ f : Fin (k s), fv f = none := by
  have hmem := (snd hE HS hΓ hmaj hγ).2
  rw [den_ind, hX.ind Head.here] at hmem
  change (MR hm hi ρ).Mem _ ((MR hm hi ρ).decode
    (Block.indVal E₀ (MR hm hi ρ) H₀ I _ _ (SKX hm hi W) s _)) at hmem
  simp only [Block.indVal, h0] at hmem
  rw [(MR hm hi ρ).decode_tyVal, (MR hm hi ρ).mem_zero, (MR hm hi ρ).prop_nonempty_iff,
    Equiv.apply_symm_apply] at hmem
  obtain ⟨hnone, hne⟩ := hmem
  have hne : Nonempty (Block.Tree E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
      (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ)
      ⟨s, fun i => den E (MR hm hi ρ) H ν0 Γ (is i) γ⟩) := hne
  have hrec : den E (MR hm hi ρ) H ν0 Γ
      (.recr (Head.here.map pre.sigs) s ls l ps ms mins is maj) γ =
      recrVal (SKX hm hi W) ζ₀ E₀ H₀ _ I s (fun i => (ls i).eval ν0) (l.eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (fun t => den E (MR hm hi ρ) H ν0 Γ (ms t) γ)
        (fun t c => den E (MR hm hi ρ) H ν0 Γ (mins t c) γ)
        (fun i => den E (MR hm hi ρ) H ν0 Γ (is i) γ) (den E (MR hm hi ρ) H ν0 Γ maj γ) := by
    rw [den_recr, hX.recr Head.here]; rfl
  unfold recrVal at hrec
  simp only [h0, hne, ↓reduceDIte] at hrec
  revert hrec
  generalize Classical.choice hne = t
  intro hrec
  cases t with
  | sup x a ch =>
  obtain ⟨c, fv, hfv, htgt⟩ := a
  obtain rfl : c = 0 := Subsingleton.elim _ _
  erw [Block.recVal_sup] at hrec
  simp only [append_nil_right] at hrec
  refine ⟨fv, hfv, hrec, htgt, ?_, fields_none0 (envWF_of_snoc hE₀) (inductiveWF_of_snoc hE₀)
    (HS₀ _) hfl0 hfv⟩
  rw [hnone]
  simp only [Block.ctorVal, h0]

/-- **The recursor of the block at every level**: the minor premise applied to the components of
the major premise. -/
theorem real_recrTup
    (hEpr : ∀ (s : Fin m) (xs : List LBTerm) (t : LBTerm),
      Ep.recr (Head.here.map pre.sigs) s xs t =
        mkApps (xs.getD s .box) (List.ofFn fun f : Fin (k s) => .app t (projT (k s) f)))
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin m}
    {ls : Fin nl → Level 0} {l : Level 0}
    (hfl0 : I.level.eval (fun i => (ls i).eval ν0) = 0 →
      ∀ f, ((I.ctors s (0 : Fin 1)).ordinary f).level.eval (fun i => (ls i).eval ν0) = 0)
    (hpf0 : I.level.eval (fun i => (ls i).eval ν0) = 0 →
      ∀ {e : Expr ζ 0 n} {ps : Fin np → Expr ζ 0 n} {is : Fin (nidx s) → Expr ζ 0 n},
        E[Γ] ⊢ e : .ind (Head.here.map pre.sigs) s ls ps is → canonPf E Γ e = true)
    {ps : Fin np → Expr ζ 0 n} {ms : Fin m → Expr ζ 0 n}
    {mins : (s : Fin m) → Fin 1 → Expr ζ 0 n}
    {is : Fin (nidx s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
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
    (ihmins : ∀ s c, Real E H (SR hm hi ρ) Ep (canonPf E) Γ (mins' s c)
      ((E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c))
    (ihmaj : Real E H (SR hm hi ρ) Ep (canonPf E) Γ maj' (.ind (Head.here.map pre.sigs) s ls ps is)) :
    Real E H (SR hm hi ρ) Ep (canonPf E) Γ (.recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS (canonPf_ok hE) hΓ hd'.left hres hl
  have hp : canonPf E Γ (.recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj') = false := by
    simpa using ((canonPf_ok hE) Γ _ _ l hΓ hd'.left hres).not.2 hl
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have flat : ∀ {j : Nat} (f : Fin j → LBTerm), (List.ofFn fun s => [f s]).flatten = List.ofFn f := by
    intro j f
    induction j with
    | zero => rfl
    | succ j ih => simp [List.ofFn_succ, ih (fun i => f i.succ)]
  have hL : (List.flatten (List.ofFn fun s => List.ofFn fun c =>
      erS Ep (canonPf E) Γ (mins' s c))).getD s .box = erS Ep (canonPf E) Γ (mins' s 0) := by
    have e : List.flatten (List.ofFn fun s : Fin m => List.ofFn fun c : Fin 1 =>
        erS Ep (canonPf E) Γ (mins' s c)) = List.ofFn fun s : Fin m => erS Ep (canonPf E) Γ (mins' s 0) :=
      flat _
    rw [e]
    simp [List.getD_eq_getElem?_getD]
  have her : substl σ (erS Ep (canonPf E) Γ
      (.recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj')) =
      mkApps (substl σ (erS Ep (canonPf E) Γ (mins' s 0))) (List.ofFn fun f : Fin (k s) =>
        .app (substl σ (erS Ep (canonPf E) Γ maj')) (projT (k s) f)) := by
    rw [erS, boxIf_of_not hp, hEpr, hL, NaturalModel.Asm.substl_mkApps, List.map_ofFn]
    congr 2
    funext f
    exact (substl_app _ _ _).trans (congrArg _ (substl_closed _ _ (closedn_projT f)))
  have CM := ihmins s 0 γ σ hσ
  rw [her]
  have fin : ∀ {fv : Fin (k s) → (MR hm hi ρ).Obj},
      Block.tgt E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) s (0 : Fin 1) fv =
          (fun i => den E (MR hm hi ρ) H ν0 Γ (is i) γ) →
      Block.ctorVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi W) s (0 : Fin 1) fv Fin.elim0 =
          den E (MR hm hi ρ) H ν0 Γ maj γ →
      den E (MR hm hi ρ) H ν0 Γ (Inductive.motiveResult (ms s) is maj) γ =
        (MR hm hi ρ).app (appChain (den E (MR hm hi ρ) H ν0 Γ (ms s) γ)
          (Block.tgt E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
            (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) s (0 : Fin 1) fv))
        (Block.ctorVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
          (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKX hm hi W) s (0 : Fin 1) fv Fin.elim0) := by
    intro fv h1 h2
    rw [h1, h2]
    simp only [Inductive.motiveResult, den_app, den_apps]
  show CompR ρ _ _
  by_cases hpos : I.level.eval (fun i => (ls i).eval ν0) = 0
  · obtain ⟨fv, hfv, hv, ht, hc, hn⟩ := recrData_zero hm hi W I hE HS pre hX hE₀ HS₀ hΓ
      (l := l) (ms := ms) (mins := mins) hpos (hfl0 hpos) hmaj hγ
    rw [(snd hE HS hΓ hd' hγ).1, hv, fin ht hc, ← (snd hE HS hΓ (hmins' s 0) hγ).1,
      erS_of_pf (hpf0 hpos hmaj'.left), NaturalModel.SetModel.Real.substl_box]
    exact comp_minorBox hm hi W I hE HS pre hX hE₀ hΓ hl hps hms hγ hfv hn CM
  · obtain ⟨fv, hfv, hv, ht, hc, hr⟩ := recrData_pos hm hi W I lev hlev hW hsm hE HS pre hX hΓ
      (l := l) (ms := ms) (mins := mins) hpos hmaj hmaj' ihmaj hσ
    rw [(snd hE HS hΓ hd' hγ).1, hv, fin ht hc, ← (snd hE HS hΓ (hmins' s 0) hγ).1]
    exact comp_minorTup hm hi W I hE HS pre hX hE₀ hΓ hl hps hms hγ hfv hr CM

end block

/-! ## The certificate -/

section cert

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams}

/-- **The certificate of a block with one constructor per sort and no recursive field, erased to
tuples**, at every level. The hypothesis on the fields (`hfl`): where the level of the block is `0`,
the fields are proofs; it follows from `Subsingleton.ordinary`. No λ□ declaration is used. -/
theorem headOC_tup (W : TreeRelK (MR hm hi ρ) LBTerm) {nl np m : Nat} {k nidx : Fin m → Nat}
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ (MR hm hi ρ)}
    (I : Inductive ζ₀ (propSigN nl np m k nidx))
    (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, I.level.eval us ≠ 0 → I.level.eval us = lev us + 1)
    (hW : ∀ us pv x t v, W E₀ H₀ I us pv x t v ↔ RTup hm hi t v)
    (hsm : ∀ us, I.level.eval us ≠ 0 → ∀ pv x, (SKX hm hi W).Small (lev us)
      (Block.Tree E₀ (MR hm hi ρ) H₀ I us pv x))
    (hfl : ∀ us, I.level.eval us = 0 → ∀ (s : Fin m) (f : Fin (k s)),
      ((I.ctors s (0 : Fin 1)).ordinary f).level.eval us = 0)
    (hE₀ : EnvWF (E₀.snoc (.inductive I)))
    (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ (MR hm hi ρ) H₀ ν)
    {Ep : ErParams (ζ₀.snoc (.inductive (propSigN nl np m k nidx)))}
    (hEpc : ∀ (s : Fin m) c args, Ep.ctor Head.here s c args = mkApps (tupF (k s)) args)
    (hEp : ∀ (s : Fin m) (xs : List LBTerm) (t : LBTerm), Ep.recr Head.here s xs t =
      mkApps (xs.getD s .box) (List.ofFn fun f : Fin (k s) => .app t (projT (k s) f))) :
    NaturalModel.Struct3.HeadOC (SR hm hi ρ) (E₀.snoc (.inductive I))
      (H₀.snoc (sig := .inductive (propSigN nl np m k nidx))
        (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) E₀ H₀ I)) Ep Head.here := by
  intro ζ' E' H' Ep' A' pre hX hEp' hE' HS'
  have hEpc' : ∀ (s : Fin m) c args,
      Ep'.ctor (Head.here.map pre.sigs) s c args = mkApps (tupF (k s)) args :=
    fun s c args => (hEp'.ctor _ s c args).trans (hEpc s c args)
  have hEpr : ∀ (s : Fin m) (xs : List LBTerm) (t : LBTerm),
      Ep'.recr (Head.here.map pre.sigs) s xs t =
        mkApps (xs.getD s .box) (List.ofFn fun f : Fin (k s) => .app t (projT (k s) f)) :=
    fun s xs t => (hEp'.recr _ s xs t).trans (hEp s xs t)
  have hlevE : ∀ ls : Fin nl → Level 0,
      Level.eval (fun i => (ls i).eval ν0) (E'.get (Head.here.map pre.sigs)).block.level =
        I.level.eval (fun i => (ls i).eval ν0) := fun ls => by
    rw [block_of_pre pre]; rfl
  have hle : ∀ {n : Nat} {Γ : Ctx ζ' 0 0 n} (_ : E'[Γ] ⊢ ok) {s : Fin m} {ls : Fin nl → Level 0}
      {ps : Fin np → Expr ζ' 0 n} {is : Fin (nidx s) → Expr ζ' 0 n} {l : Level 0},
      E'[Γ] ⊢ .ind (Head.here.map pre.sigs) s ls ps is : .sort l →
        l.eval ν0 = I.level.eval (fun i => (ls i).eval ν0) := by
    intro n Γ hΓ s ls ps is l hT
    obtain ⟨-, -, -, -, hTs⟩ := Defeq.ind_inv hT
    rw [TypeEq.sort_inj hE' hΓ hTs, Level.eval_inst, ← hlevE ls]; rfl
  have hpf0 : ∀ {n : Nat} {Γ : Ctx ζ' 0 0 n} (_ : E'[Γ] ⊢ ok) {s : Fin m} {ls : Fin nl → Level 0},
      I.level.eval (fun i => (ls i).eval ν0) = 0 →
      ∀ {e : Expr ζ' 0 n} {ps : Fin np → Expr ζ' 0 n} {is : Fin (nidx s) → Expr ζ' 0 n},
        E'[Γ] ⊢ e : .ind (Head.here.map pre.sigs) s ls ps is → canonPf E' Γ e = true := by
    intro n Γ hΓ s ls h0 e ps is he
    obtain ⟨l, hT⟩ := Defeq.regular he
    exact ((canonPf_ok hE') Γ _ _ l hΓ he hT).2 ((hle hΓ hT).trans h0)
  refine ⟨?_, ?_⟩
  · intro n Γ s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ ihfds _ _ _ hpsd hfdsd _ hΓ
    obtain ⟨l, hT⟩ := Defeq.regular hd
    by_cases hpos : I.level.eval (fun i => (ls i).eval ν0) = 0
    · have hl : l.eval ν0 = 0 := (hle hΓ hT).trans hpos
      exact ⟨fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.left hT hl,
        fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.right hT hl⟩
    have hl : l.eval ν0 ≠ 0 := by rw [hle hΓ hT]; exact hpos
    have hpar : E'[(E'.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
      simpa using TeleWF.appendCtxWF (Γ := .nil) (hE'.entryWF (Head.here.map pre.sigs)).block.params .nil
    -- the value of the type of a field, at the parameters and fields of the left node
    have hA := fun (f : Fin (k s)) (γ : Fin n → (MR hm hi ρ).Obj) =>
      den_fieldType pre hX hE' hE₀ hΓ (s := s) (c := c) (ls := ls) (ps := ps₁) f
        (fun i : Fin f.val => fds₁ (i.castLE f.isLt.le))
        (fieldsSubst pre (fun p => (hpsd p).left) f.val f.isLt.le
          (fun i => fds₁ (i.castLE f.isLt.le)) (fun i => (hfdsd (i.castLE f.isLt.le)).left)) γ
    refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
      rcases hu with hp | ⟨-, hufds, -⟩
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.left hp
    · exact real_ctorTup hm hi W I lev hlev hW hsm hE' HS' pre hX hEpc' hΓ hpos hd.left hT hl
        (fun f => (ihfds f hΓ).1 (hufds f)) (fun f γ _ => hA f γ)
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.right hp
    · refine real_ctorTup hm hi W I lev hlev hW hsm hE' HS' pre hX hEpc' hΓ hpos hd.right hT hl
        (fun f => (ihfds f hΓ).2 (hufds f)) (fun f γ hγ => (hA f γ).trans ?_)
      rw [show (fun p => den E' (MR hm hi ρ) H' ν0 Γ (ps₁ p) γ) =
          fun p => den E' (MR hm hi ρ) H' ν0 Γ (ps₂ p) γ from
          funext fun p => (snd hE' HS' hΓ (hpsd p) hγ).1,
        show (fun i : Fin f.val => den E' (MR hm hi ρ) H' ν0 Γ (fds₁ (i.castLE f.isLt.le)) γ) =
          fun i => den E' (MR hm hi ρ) H' ν0 Γ (fds₂ (i.castLE f.isLt.le)) γ from
          funext fun i => (snd hE' HS' hΓ (hfdsd (i.castLE f.isLt.le)) hγ).1]
      rfl
  · intro n Γ s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj hres
      _ _ ihmins _ ihmaj hΓ
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
      rcases hu with hp | ⟨-, humins, humaj⟩
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.left hp
    · exact real_recrTup hm hi W I lev hlev hW hsm hE' HS' pre hX hE₀ HS₀ hEpr hΓ
        (fun h0 => hfl _ h0 s) (hpf0 hΓ)
        (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left hd.left
        (fun s c => (hmins s c).left) hmaj.left (fun s c => (ihmins s c hΓ).1 (humins s c))
        ((ihmaj hΓ).1 humaj)
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.right hp
    · exact real_recrTup hm hi W I lev hlev hW hsm hE' HS' pre hX hE₀ HS₀ hEpr hΓ
        (fun h0 => hfl _ h0 s) (hpf0 hΓ)
        (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left hd.symm
        (fun s c => (hmins s c).symm) hmaj.symm (fun s c => (ihmins s c hΓ).2 (humins s c))
        ((ihmaj hΓ).2 humaj)

end cert

end NaturalModel.Struct3.SK
