import NaturalModel.Struct3.SK.GenRecMOC
import NaturalModel.Struct3.SK.GenRecPEnv

/-!
# A block of `genSigM` (several sorts) declared first: `OpenCases` and adequacy

The analogue of `GenRecPEnv.lean` for blocks with several sorts: for every valid block `I` of
`genSigM` of positive level with a flat numbering of its constructors (`FlatLaw`, `flN`), the
environment `ERM I`, the relation family `WGM I`, the erasure `EpM iid flN` (the constructor `c` of
sort `s` to `construct iid (flN s c)`, the recursor of every sort to `recGPI iid`): `OpenCases`
(`OCM'`) and adequacy at every sort (`adequacy_M`).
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
variable (I : ∀ {ζ : Sigs}, Inductive ζ (genSigM nl np ns Ns N fl k j ar tg))

/-- **The relation family**: `RGtM` on the trees of the block `I`, every closed final value
elsewhere. -/
def WGM [GEnvC ρ iid N (fun c => k c + j c)] : TreeRelK (MR hm hi (ρ)) LBTerm :=
  fun {ζ} E H {ι} I' us pv x t v => Val (ρ) v ∧
    ∀ (us' : Fin nl → ℕ) (pv' : Fin np → (MR hm hi (ρ)).Obj)
      (x' : IdxSet (MR hm hi (ρ)) (genSigM nl np ns Ns N fl k j ar tg))
      (t' : Block.Tree E (MR hm hi (ρ)) H (I (ζ := ζ)) us' pv' x'),
      (⟨ι, I', us, pv, x, t⟩ : PackX hm hi E H) = ⟨genSigM nl np ns Ns N fl k j ar tg, I, us', pv', x', t'⟩ →
        RGtM hm hi t' v

theorem wGM_iff {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρ))}
    {us : Fin nl → ℕ} {pv : Fin np → (MR hm hi (ρ)).Obj}
    {x : IdxSet (MR hm hi (ρ)) (genSigM nl np ns Ns N fl k j ar tg)}
    (t : Block.Tree E (MR hm hi (ρ)) H I us pv x) (v : LBTerm) :
    WGM hm hi I E H I us pv x t v ↔ RGtM hm hi t v := by
  constructor
  · intro h; exact h.2 us pv x t rfl
  · intro h
    refine ⟨rgtM_val hm hi t h, fun us' pv' x' t' e => ?_⟩
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
    obtain rfl := eq_of_heq e
    exact h

/-! ## The environment and the model -/

abbrev ζM (nl np ns : Nat) (Ns : Fin ns → Nat) (N : Nat) (fl : (s : Fin ns) → Fin (Ns s) → Fin N)
    (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) (tg : (c : Fin N) → Fin (j c) → Fin ns) : Sigs :=
  Sigs.nil.snoc (.inductive (genSigM nl np ns Ns N fl k j ar tg))

def ERM : Env (ζM nl np ns Ns N fl k j ar tg) := Env.nil.snoc (.inductive I)

noncomputable abbrev IndM [GEnvC ρ iid N (fun c => k c + j c)] : IndInterp (MR hm hi (ρ)) :=
  structInterpK (SKX hm hi (WGM hm hi (ρ := ρ) I))

/-- The head values of `ER I`. -/
noncomputable def HRM [GEnvC ρ iid N (fun c => k c + j c)] : HeadSem (ζM nl np ns Ns N fl k j ar tg) (MR hm hi (ρ)) :=
  (HeadSem.trivial .nil (MR hm hi (ρ))).snoc
    (sig := .inductive (genSigM nl np ns Ns N fl k j ar tg))
    ((IndM hm hi I).sem Env.nil (HeadSem.trivial .nil (MR hm hi (ρ))) I)

theorem mRM : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
    (kleene.{u} (ρ))) (IndM hm hi I) (ERM I) (HRM hm hi I) := by
  unfold ERM
  exact Models.nil.ind

variable (hI : InductiveWF Env.nil (I (ζ := Sigs.nil)))
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, (I (ζ := Sigs.nil)).level.eval us = lev us + 1)
  (law : FlatLaw ns Ns N fl) (flN : Nat → Nat → Nat) (hflN : ∀ s c, flN s.val c.val = (fl s c).val)

include hI in
theorem wfRM : EnvWF (ERM I) := .snoc .nil (.inductive hI)

include hI in
theorem HSRM : HeadSound (ERM I) (MR hm hi (ρ)) (HRM hm hi I) ν0 :=
  headSound_of_ok (wfRM I hI) ((mRM hm hi I).ok (wfRM I hI)) ν0

include hI hlev in
theorem hsRM : ∀ us pv x, (SKX hm hi (WGM hm hi (ρ := ρ) I)).Small (lev us)
    (Block.Tree Env.nil (MR hm hi (ρ))
      (HeadSem.trivial .nil (MR hm hi (ρ))) I us pv x) :=
  fun us pv x => small_tree_of_wf (SKX hm hi (WGM hm hi (ρ := ρ) I)) .nil hI
    (headSound_of_ok .nil ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
      (kleene.{u} (ρ))) (Ind := IndM hm hi I)).ok .nil) us) (hlev us) pv x

theorem HS0M : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound Env.nil
    (MR hm hi (ρ)) (HeadSem.trivial .nil (MR hm hi (ρ))) ν :=
  fun ν => headSound_of_ok .nil ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
    (kleene.{u} (ρ)))
    (Ind := structInterpK (SKX hm hi (fun {_} _ _ {_} _ _ _ _ _ _ => True)))).ok .nil) ν

/-! ## The erasure -/

/-- Constructors to `construct iid c`, the recursor to the fixpoint `recGR`. -/
def EpM (iid : InductiveId) (flN : Nat → Nat → Nat) : ErParams (ζM nl np ns Ns N fl k j ar tg) where
  cst _ := .box
  ctor _ s c args := mkApps (.construct iid (flN s c) List.nil) args
  recr _ _ ms m := mkApps (.app (recGPI iid N k j ar) m) ms

theorem hcRM (flN : Nat → Nat → Nat) :
    (EpM iid (nl := nl) (np := np) (N := N) (k := k) (j := j) (ar := ar) (fl := fl) (tg := tg) flN).Closed where
  cst _ := rfl
  ctor _ _ _ _ _ h := NatI.closedn_mkApps' rfl h
  recr _ _ _ _ _ hms hm := by
    refine NatI.closedn_mkApps' ?_ hms
    simp only [closedn, Bool.and_eq_true]
    exact ⟨TargetLift.closedn_mono _ _ _ closedn_recGP (Nat.zero_le _), hm⟩

/-- Constructors and recursors of the block outside proofs. -/
def ARM : Allow (ζM nl np ns Ns N fl k j ar tg) := ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

/-! ## `OpenCases` and adequacy -/

include hI hlev law hflN in
/-- **`OpenCases` for a block of `genSigM` declared first**, from the generic cases. -/
theorem OCM' : OpenCases (ERM I) (HRM hm hi I) (SR hm hi (ρ)) (EpM iid flN)
    (canonPf (ERM I)) ARM where
  const ht _ := oc_const_none (wfRM I hI) (HSRM hm hi I hI) (canonPf_ok (wfRM I hI)) (fun _ h => h) ht
  delta ht ihv := oc_delta_none (wfRM I hI) (HSRM hm hi I hI) (canonPf_ok (wfRM I hI)) (fun _ h => h)
    ht ihv
  quotMk hα hr ha _ _ := oc_quotMk_none (wfRM I hI) (HSRM hm hi I hI) (canonPf_ok (wfRM I hI))
    (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ := oc_quotLift_none (wfRM I hI) (HSRM hm hi I hI)
    (canonPf_ok (wfRM I hI)) (fun _ h => h) (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor := by
    intro n Γ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ ihfds ihrec _ _ hpsd
    cases η with
    | here =>
      exact oc_ctor_genM hm hi (WGM hm hi I) I lev hlev (fun _ _ _ t v => wGM_iff hm hi I t v)
        (hsRM hm hi I hI lev hlev) (wfRM I hI) (HSRM hm hi I hI) Env.Prefix.refl
        (HeadSem.ExtendsP.refl _) (wfRM I hI) (HS0M hm hi) flN hflN (fun _ _ _ => rfl) hd ihfds ihrec hpsd
    | there η => exact nomatch η
  recr := by
    intro n Γ ι η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj
      hres _ _ ihmins _ ihmaj
    cases η with
    | here =>
      exact oc_recr_genM hm hi (WGM hm hi I) I lev hlev (fun _ _ _ t v => wGM_iff hm hi I t v)
        (hsRM hm hi I hI lev hlev) (wfRM I hI) (HSRM hm hi I hI) Env.Prefix.refl
        (HeadSem.ExtendsP.refl _) (wfRM I hI) (HS0M hm hi) law (fun _ _ _ => rfl) hal hps hms hmins his hmaj
        hres
        ihmins ihmaj
    | there η => exact nomatch η

include hI hlev law hflN in
/-- **Adequacy for a block of `genSigP` declared first**: a closed term of the type of the block
whose kept nodes are its constructors and recursors has an erasure that evaluates, and every result
is a λ□ value related by `RGtM` to a tree whose value is the term's value. -/
theorem adequacy_M {s : Fin ns} {ls : Fin nl → Level 0} {ps : Fin np → Expr (ζM nl np ns Ns N fl k j ar tg) 0 0}
    {is : Fin 0 → Expr (ζM nl np ns Ns N fl k j ar tg) 0 0} {t : Expr (ζM nl np ns Ns N fl k j ar tg) 0 0}
    (hty : (ERM I)[.nil] ⊢ t : .ind Head.here s ls ps is)
    (hu : Uses (canonPf (ERM I)) ARM Ctx.nil t) :
    (∃ w, Ev (ρ) (erS (EpM iid flN) (canonPf (ERM I)) Ctx.nil t) w) ∧
      ∀ w, Ev (ρ) (erS (EpM iid flN) (canonPf (ERM I)) Ctx.nil t) w →
        ∃ tr : Block.Tree Env.nil (MR hm hi (ρ))
            (HeadSem.trivial .nil (MR hm hi (ρ))) I (fun i => (ls i).eval ν0)
            (fun p => den (ERM I) (MR hm hi (ρ)) (HRM hm hi I) ν0 Ctx.nil (ps p)
              Fin.elim0) ⟨s, Fin.elim0⟩,
          RGtM hm hi tr w ∧
          den (ERM I) (MR hm hi (ρ)) (HRM hm hi I) ν0 Ctx.nil t Fin.elim0 =
            Block.treeVal Env.nil (MR hm hi (ρ))
              (HeadSem.trivial .nil (MR hm hi (ρ))) I (fun i => (ls i).eval ν0)
              (fun p => den (ERM I) (MR hm hi (ρ)) (HRM hm hi I) ν0 Ctx.nil (ps p)
                Fin.elim0) (SKX hm hi (WGM hm hi (ρ := ρ) I)) _ tr :=
  adequacy_genM hm hi (WGM hm hi I) I lev hlev (fun _ _ _ t v => wGM_iff hm hi I t v)
    (hsRM hm hi I hI lev hlev) (wfRM I hI) (HSRM hm hi I hI) Env.Prefix.refl (HeadSem.ExtendsP.refl _)
    (wfRM I hI) (HS0M hm hi) (hcRM flN) (OCM' hm hi I hI lev hlev law flN hflN) hty hu

end NaturalModel.Struct3.SK.GP
