import NaturalModel.Struct3.SK.GenRecPOC
import NaturalModel.Struct3.SK.GenRecEnv

/-!
# A block of `genSigP` declared first: `OpenCases` and adequacy from the generic theorems

The analogue of `GenRecEnv.lean` for recursive fields of any arity: for every valid block `I` of
`genSigP` of positive level, the environment `ERP I`, the relation family `WGP I` (`RGtP` on the
trees of `I`), the erasure `EpP iid` (the recursor to `recGPI iid`): `OpenCases` (`OCP`) and adequacy
(`adequacy_P`). No lemma specific to a block is used.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)

universe u

variable {nl np N : Nat} {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat}
variable {ρ : RParams} {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => k c + j c)]
variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable (I : ∀ {ζ : Sigs}, Inductive ζ (genSigP nl np N k j ar))

/-- **The relation family**: `RGtP` on the trees of the block `I`, every closed final value
elsewhere. -/
def WGP [GEnvC ρ iid N (fun c => k c + j c)] : TreeRelK (MR hm hi (ρ)) LBTerm :=
  fun {ζ} E H {ι} I' us pv x t v => Val (ρ) v ∧
    ∀ (us' : Fin nl → ℕ) (pv' : Fin np → (MR hm hi (ρ)).Obj)
      (x' : IdxSet (MR hm hi (ρ)) (genSigP nl np N k j ar))
      (t' : Block.Tree E (MR hm hi (ρ)) H (I (ζ := ζ)) us' pv' x'),
      (⟨ι, I', us, pv, x, t⟩ : PackX hm hi E H) = ⟨genSigP nl np N k j ar, I, us', pv', x', t'⟩ →
        RGtP hm hi t' v

theorem wGP_iff {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρ))}
    {us : Fin nl → ℕ} {pv : Fin np → (MR hm hi (ρ)).Obj}
    {x : IdxSet (MR hm hi (ρ)) (genSigP nl np N k j ar)}
    (t : Block.Tree E (MR hm hi (ρ)) H I us pv x) (v : LBTerm) :
    WGP hm hi I E H I us pv x t v ↔ RGtP hm hi t v := by
  constructor
  · intro h; exact h.2 us pv x t rfl
  · intro h
    refine ⟨rgtP_val hm hi t h, fun us' pv' x' t' e => ?_⟩
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
    obtain rfl := eq_of_heq e
    exact h

/-! ## The environment and the model -/

abbrev ζP (nl np N : Nat) (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) : Sigs :=
  Sigs.nil.snoc (.inductive (genSigP nl np N k j ar))

def ERP : Env (ζP nl np N k j ar) := Env.nil.snoc (.inductive I)

noncomputable abbrev IndP [GEnvC ρ iid N (fun c => k c + j c)] : IndInterp (MR hm hi (ρ)) :=
  structInterpK (SKX hm hi (WGP hm hi I))

/-- The head values of `ER I`. -/
noncomputable def HRP [GEnvC ρ iid N (fun c => k c + j c)] : HeadSem (ζP nl np N k j ar) (MR hm hi (ρ)) :=
  (HeadSem.trivial .nil (MR hm hi (ρ))).snoc
    (sig := .inductive (genSigP nl np N k j ar))
    ((IndP hm hi I).sem Env.nil (HeadSem.trivial .nil (MR hm hi (ρ))) I)

theorem mRP : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
    (kleene.{u} (ρ))) (IndP hm hi I) (ERP I) (HRP hm hi I) := by
  unfold ERP
  exact Models.nil.ind

variable (hI : InductiveWF Env.nil (I (ζ := Sigs.nil)))
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, (I (ζ := Sigs.nil)).level.eval us = lev us + 1)

include hI in
theorem wfRP : EnvWF (ERP I) := .snoc .nil (.inductive hI)

include hI in
theorem HSRP : HeadSound (ERP I) (MR hm hi (ρ)) (HRP hm hi I) ν0 :=
  headSound_of_ok (wfRP I hI) ((mRP hm hi I).ok (wfRP I hI)) ν0

include hI hlev in
theorem hsRP : ∀ us pv x, (SKX hm hi (WGP hm hi (ρ := ρ) I)).Small (lev us)
    (Block.Tree Env.nil (MR hm hi (ρ))
      (HeadSem.trivial .nil (MR hm hi (ρ))) I us pv x) :=
  fun us pv x => small_tree_of_wf (SKX hm hi (WGP hm hi I)) .nil hI
    (headSound_of_ok .nil ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
      (kleene.{u} (ρ))) (Ind := IndP hm hi I)).ok .nil) us) (hlev us) pv x

theorem HS0P : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound Env.nil
    (MR hm hi (ρ)) (HeadSem.trivial .nil (MR hm hi (ρ))) ν :=
  fun ν => headSound_of_ok .nil ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
    (kleene.{u} (ρ)))
    (Ind := structInterpK (SKX hm hi (fun {_} _ _ {_} _ _ _ _ _ _ => True)))).ok .nil) ν

/-! ## The erasure -/

/-- Constructors to `construct iid c`, the recursor to the fixpoint `recGR`. -/
def EpP (iid : InductiveId) : ErParams (ζP nl np N k j ar) where
  cst _ := .box
  ctor _ _ c args := mkApps (.construct iid c List.nil) args
  recr _ _ ms m := mkApps (.app (recGPI iid N k j ar) m) ms

theorem hcRP : (EpP iid (nl := nl) (np := np) (N := N) (k := k) (j := j) (ar := ar)).Closed where
  cst _ := rfl
  ctor _ _ _ _ _ h := NatI.closedn_mkApps' rfl h
  recr _ _ _ _ _ hms hm := by
    refine NatI.closedn_mkApps' ?_ hms
    simp only [closedn, Bool.and_eq_true]
    exact ⟨TargetLift.closedn_mono _ _ _ closedn_recGP (Nat.zero_le _), hm⟩

/-- Constructors and recursors of the block outside proofs. -/
def ARP : Allow (ζP nl np N k j ar) := ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

/-! ## `OpenCases` and adequacy -/

include hI hlev in
/-- **`OpenCases` for a block of `genSigP` declared first**, from the generic cases. -/
theorem OCP : OpenCases (ERP I) (HRP hm hi I) (SR hm hi (ρ)) (EpP iid)
    (canonPf (ERP I)) ARP where
  const ht _ := oc_const_none (wfRP I hI) (HSRP hm hi I hI) (canonPf_ok (wfRP I hI)) (fun _ h => h) ht
  delta ht ihv := oc_delta_none (wfRP I hI) (HSRP hm hi I hI) (canonPf_ok (wfRP I hI)) (fun _ h => h)
    ht ihv
  quotMk hα hr ha _ _ := oc_quotMk_none (wfRP I hI) (HSRP hm hi I hI) (canonPf_ok (wfRP I hI))
    (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ := oc_quotLift_none (wfRP I hI) (HSRP hm hi I hI)
    (canonPf_ok (wfRP I hI)) (fun _ h => h) (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor := by
    intro n Γ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ ihfds ihrec _ _ hpsd
    cases η with
    | here =>
      exact oc_ctor_genP hm hi (WGP hm hi I) I lev hlev (fun _ _ _ t v => wGP_iff hm hi I t v)
        (hsRP hm hi I hI lev hlev) (wfRP I hI) (HSRP hm hi I hI) Env.Prefix.refl
        (HeadSem.ExtendsP.refl _) (wfRP I hI) (HS0P hm hi) (fun _ _ _ => rfl) hd ihfds ihrec hpsd
    | there η => exact nomatch η
  recr := by
    intro n Γ ι η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj
      hres _ _ ihmins _ ihmaj
    cases η with
    | here =>
      exact oc_recr_genP hm hi (WGP hm hi I) I lev hlev (fun _ _ _ t v => wGP_iff hm hi I t v)
        (hsRP hm hi I hI lev hlev) (wfRP I hI) (HSRP hm hi I hI) Env.Prefix.refl
        (HeadSem.ExtendsP.refl _) (wfRP I hI) (HS0P hm hi) (fun _ _ => rfl) hal hps hms hmins his hmaj
        hres
        ihmins ihmaj
    | there η => exact nomatch η

include hI hlev in
/-- **Adequacy for a block of `genSigP` declared first**: a closed term of the type of the block
whose kept nodes are its constructors and recursors has an erasure that evaluates, and every result
is a λ□ value related by `RGtP` to a tree whose value is the term's value. -/
theorem adequacy_P {ls : Fin nl → Level 0} {ps : Fin np → Expr (ζP nl np N k j ar) 0 0}
    {is : Fin 0 → Expr (ζP nl np N k j ar) 0 0} {t : Expr (ζP nl np N k j ar) 0 0}
    (hty : (ERP I)[.nil] ⊢ t : .ind Head.here 0 ls ps is)
    (hu : Uses (canonPf (ERP I)) ARP Ctx.nil t) :
    (∃ w, Ev (ρ) (erS (EpP iid) (canonPf (ERP I)) Ctx.nil t) w) ∧
      ∀ w, Ev (ρ) (erS (EpP iid) (canonPf (ERP I)) Ctx.nil t) w →
        ∃ tr : Block.Tree Env.nil (MR hm hi (ρ))
            (HeadSem.trivial .nil (MR hm hi (ρ))) I (fun i => (ls i).eval ν0)
            (fun p => den (ERP I) (MR hm hi (ρ)) (HRP hm hi I) ν0 Ctx.nil (ps p)
              Fin.elim0) ⟨0, Fin.elim0⟩,
          RGtP hm hi tr w ∧
          den (ERP I) (MR hm hi (ρ)) (HRP hm hi I) ν0 Ctx.nil t Fin.elim0 =
            Block.treeVal Env.nil (MR hm hi (ρ))
              (HeadSem.trivial .nil (MR hm hi (ρ))) I (fun i => (ls i).eval ν0)
              (fun p => den (ERP I) (MR hm hi (ρ)) (HRP hm hi I) ν0 Ctx.nil (ps p)
                Fin.elim0) (SKX hm hi (WGP hm hi I)) _ tr :=
  adequacy_genP hm hi (WGP hm hi I) I lev hlev (fun _ _ _ t v => wGP_iff hm hi I t v)
    (hsRP hm hi I hI lev hlev) (wfRP I hI) (HSRP hm hi I hI) Env.Prefix.refl (HeadSem.ExtendsP.refl _)
    (wfRP I hI) (HS0P hm hi) hcRP (OCP hm hi I hI lev hlev) hty hu

end NaturalModel.Struct3.SK.GP
