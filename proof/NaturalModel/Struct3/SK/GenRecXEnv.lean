import NaturalModel.Struct3.SK.GenRecXOC
import NaturalModel.Struct3.SK.GenRecMEnv

/-!
# A block of `genSigX` (several sorts, indices) declared first: `OpenCasesX` and adequacy

The analogue of `GenRecMEnv.lean` for blocks with indices: for every valid block `I` of
`genSigX` of positive level with a flat numbering of its constructors (`FlatLaw`, `flN`), the
environment `ERX I`, the relation family `WGX I`, the erasure `EpX iid flN` (the constructor `c` of
sort `s` to `construct iid (flN s c)`, the recursor of every sort to `recGPI iid`): `OpenCasesX`
(`OCX`) and adequacy at every sort and index (`adequacy_X`).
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
variable (I : ∀ {ζ : Sigs}, Inductive ζ (genSigX nl np ns Ns ni N fl k j ar tg))

/-- **The relation family**: `RGtX` on the trees of the block `I`, every closed final value
elsewhere. -/
def WGX [GEnvC ρ iid N (fun c => k c + j c)] : TreeRelK (MR hm hi (ρ)) LBTerm :=
  fun {ζ} E H {ι} I' us pv x t v => Val (ρ) v ∧
    ∀ (us' : Fin nl → ℕ) (pv' : Fin np → (MR hm hi (ρ)).Obj)
      (x' : IdxSet (MR hm hi (ρ)) (genSigX nl np ns Ns ni N fl k j ar tg))
      (t' : Block.Tree E (MR hm hi (ρ)) H (I (ζ := ζ)) us' pv' x'),
      (⟨ι, I', us, pv, x, t⟩ : PackX hm hi E H) = ⟨genSigX nl np ns Ns ni N fl k j ar tg, I, us', pv', x', t'⟩ →
        RGtX hm hi t' v

theorem wGX_iff {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρ))}
    {us : Fin nl → ℕ} {pv : Fin np → (MR hm hi (ρ)).Obj}
    {x : IdxSet (MR hm hi (ρ)) (genSigX nl np ns Ns ni N fl k j ar tg)}
    (t : Block.Tree E (MR hm hi (ρ)) H I us pv x) (v : LBTerm) :
    WGX hm hi I E H I us pv x t v ↔ RGtX hm hi t v := by
  constructor
  · intro h; exact h.2 us pv x t rfl
  · intro h
    refine ⟨rgtX_val hm hi t h, fun us' pv' x' t' e => ?_⟩
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
    obtain rfl := eq_of_heq e
    exact h

/-! ## The environment and the model -/

abbrev ζX (nl np ns : Nat) (Ns : Fin ns → Nat) (ni : Fin ns → Nat) (N : Nat) (fl : (s : Fin ns) → Fin (Ns s) → Fin N)
    (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) (tg : (c : Fin N) → Fin (j c) → Fin ns) : Sigs :=
  Sigs.nil.snoc (.inductive (genSigX nl np ns Ns ni N fl k j ar tg))

def ERX : Env (ζX nl np ns Ns ni N fl k j ar tg) := Env.nil.snoc (.inductive I)

noncomputable abbrev IndX [GEnvC ρ iid N (fun c => k c + j c)] : IndInterp (MR hm hi (ρ)) :=
  structInterpK (SKX hm hi (WGX hm hi (ρ := ρ) I))

/-- The head values of `ER I`. -/
noncomputable def HRX [GEnvC ρ iid N (fun c => k c + j c)] : HeadSem (ζX nl np ns Ns ni N fl k j ar tg) (MR hm hi (ρ)) :=
  (HeadSem.trivial .nil (MR hm hi (ρ))).snoc
    (sig := .inductive (genSigX nl np ns Ns ni N fl k j ar tg))
    ((IndX hm hi I).sem Env.nil (HeadSem.trivial .nil (MR hm hi (ρ))) I)

theorem mRX : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
    (kleene.{u} (ρ))) (IndX hm hi I) (ERX I) (HRX hm hi I) := by
  unfold ERX
  exact Models.nil.ind

variable (hI : InductiveWF Env.nil (I (ζ := Sigs.nil)))
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, (I (ζ := Sigs.nil)).level.eval us = lev us + 1)
  (law : FlatLaw ns Ns N fl) (flN : Nat → Nat → Nat) (hflN : ∀ s c, flN s.val c.val = (fl s c).val)

include hI in
theorem wfRX : EnvWF (ERX I) := .snoc .nil (.inductive hI)

include hI in
theorem HSRX : HeadSound (ERX I) (MR hm hi (ρ)) (HRX hm hi I) ν0 :=
  headSound_of_ok (wfRX I hI) ((mRX hm hi I).ok (wfRX I hI)) ν0

include hI hlev in
theorem hsRX : ∀ us pv x, (SKX hm hi (WGX hm hi (ρ := ρ) I)).Small (lev us)
    (Block.Tree Env.nil (MR hm hi (ρ))
      (HeadSem.trivial .nil (MR hm hi (ρ))) I us pv x) :=
  fun us pv x => small_tree_of_wf (SKX hm hi (WGX hm hi (ρ := ρ) I)) .nil hI
    (headSound_of_ok .nil ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
      (kleene.{u} (ρ))) (Ind := IndX hm hi I)).ok .nil) us) (hlev us) pv x

theorem HS0X : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound Env.nil
    (MR hm hi (ρ)) (HeadSem.trivial .nil (MR hm hi (ρ))) ν :=
  fun ν => headSound_of_ok .nil ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
    (kleene.{u} (ρ)))
    (Ind := structInterpK (SKX hm hi (fun {_} _ _ {_} _ _ _ _ _ _ => True)))).ok .nil) ν

/-! ## The erasure -/

/-- Constructors to `construct iid c`, the recursor to the fixpoint `recGR`. -/
def EpX (iid : InductiveId) (flN : Nat → Nat → Nat) : ErParams (ζX nl np ns Ns ni N fl k j ar tg) where
  cst _ := .box
  ctor _ s c args := mkApps (.construct iid (flN s c) List.nil) args
  recr _ _ ms m := mkApps (.app (recGPI iid N k j ar) m) ms

theorem hcRX (flN : Nat → Nat → Nat) :
    (EpX iid (nl := nl) (np := np) (N := N) (k := k) (j := j) (ar := ar) (ni := ni) (fl := fl) (tg := tg) flN).Closed where
  cst _ := rfl
  ctor _ _ _ _ _ h := NatI.closedn_mkApps' rfl h
  recr _ _ _ _ _ hms hm := by
    refine NatI.closedn_mkApps' ?_ hms
    simp only [closedn, Bool.and_eq_true]
    exact ⟨TargetLift.closedn_mono _ _ _ closedn_recGP (Nat.zero_le _), hm⟩

omit hlev in
include hI in
theorem hsRXZ (hlevZ : ∀ us, (I (ζ := Sigs.nil)).level.eval us ≠ 0 →
      (I (ζ := Sigs.nil)).level.eval us = lev us + 1) :
    ∀ us, (I (ζ := Sigs.nil)).level.eval us ≠ 0 → ∀ pv x,
      (SKX hm hi (WGX hm hi (ρ := ρ) I)).Small (lev us)
        (Block.Tree Env.nil (MR hm hi (ρ)) (HeadSem.trivial .nil (MR hm hi (ρ))) I us pv x) :=
  fun us h pv x => small_tree_of_wf (SKX hm hi (WGX hm hi (ρ := ρ) I)) .nil hI
    (headSound_of_ok .nil ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
      (kleene.{u} (ρ))) (Ind := IndX hm hi I)).ok .nil) us) (hlevZ us h) pv x

/-- Constructors and recursors of the block outside proofs. -/
def ARX : Allow (ζX nl np ns Ns ni N fl k j ar tg) := ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

/-! ## `OpenCasesX` and adequacy -/

omit hlev in
include hI law hflN in
/-- **`OpenCasesX` for a block of `genSigX` declared first, with the hypotheses on the level only
where it is positive**; where it is `0`, the block is no syntactic subsingleton (`hz`). -/
theorem OCXZ (hlevZ : ∀ us, (I (ζ := Sigs.nil)).level.eval us ≠ 0 →
      (I (ζ := Sigs.nil)).level.eval us = lev us + 1)
    (hz : ∀ us, (I (ζ := Sigs.nil)).level.eval us = 0 → ¬ (I (ζ := Sigs.nil)).Subsingleton) : OpenCasesX (ERX I) (HRX hm hi I) (SR hm hi (ρ)) (EpX iid flN)
    (canonPf (ERX I)) ARX where
  const ht _ := oc_const_none (wfRX I hI) (HSRX hm hi I hI) (canonPf_ok (wfRX I hI)) (fun _ h => h) ht
  delta ht ihv := oc_delta_none (wfRX I hI) (HSRX hm hi I hI) (canonPf_ok (wfRX I hI)) (fun _ h => h)
    ht ihv
  quotMk hα hr ha _ _ := oc_quotMk_none (wfRX I hI) (HSRX hm hi I hI) (canonPf_ok (wfRX I hI))
    (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ := oc_quotLift_none (wfRX I hI) (HSRX hm hi I hI)
    (canonPf_ok (wfRX I hI)) (fun _ h => h) (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor := by
    intro n Γ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ ihfds ihrec _ _ hpsd hfdsd _
    cases η with
    | here =>
      exact oc_ctor_genX hm hi (WGX hm hi I) I lev hlevZ (fun _ _ _ t v => wGX_iff hm hi I t v)
        (hsRXZ hm hi I hI lev hlevZ) (wfRX I hI) (HSRX hm hi I hI) Env.Prefix.refl
        (HeadSem.ExtendsP.refl _) (wfRX I hI) (HS0X hm hi) flN hflN (fun _ _ _ => rfl) hd ihfds ihrec hpsd hfdsd
    | there η => exact nomatch η
  recr := by
    intro n Γ ι η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj
      hres _ _ ihmins _ ihmaj
    cases η with
    | here =>
      exact oc_recr_genX hm hi (WGX hm hi I) I lev hlevZ (fun _ _ _ t v => wGX_iff hm hi I t v)
        (hsRXZ hm hi I hI lev hlevZ) (wfRX I hI) (HSRX hm hi I hI) Env.Prefix.refl
        (HeadSem.ExtendsP.refl _) (wfRX I hI) (HS0X hm hi) hz law (fun _ _ _ => rfl) hal hps hms hmins his hmaj
        hres
        ihmins ihmaj
    | there η => exact nomatch η

include hI hlev law hflN in
/-- **`OpenCasesX` for a block of `genSigX` declared first**, from the generic cases. -/
theorem OCX : OpenCasesX (ERX I) (HRX hm hi I) (SR hm hi (ρ)) (EpX iid flN)
    (canonPf (ERX I)) ARX :=
  OCXZ hm hi I hI lev law flN hflN (fun us _ => hlev us) (fun us h0 => absurd h0 (by rw [hlev]; omega))

include hI hlev law hflN in
/-- **Adequacy for a block of `genSigX` declared first**: a closed term of the type of the block
whose kept nodes are its constructors and recursors has an erasure that evaluates, and every result
is a λ□ value related by `RGtX` to a tree whose value is the term's value. -/
theorem adequacy_X {s : Fin ns} {ls : Fin nl → Level 0} {ps : Fin np → Expr (ζX nl np ns Ns ni N fl k j ar tg) 0 0}
    {is : Fin (ni s) → Expr (ζX nl np ns Ns ni N fl k j ar tg) 0 0} {t : Expr (ζX nl np ns Ns ni N fl k j ar tg) 0 0}
    (hty : (ERX I)[.nil] ⊢ t : .ind Head.here s ls ps is)
    (hu : Uses (canonPf (ERX I)) ARX Ctx.nil t) :
    (∃ w, Ev (ρ) (erS (EpX iid flN) (canonPf (ERX I)) Ctx.nil t) w) ∧
      ∀ w, Ev (ρ) (erS (EpX iid flN) (canonPf (ERX I)) Ctx.nil t) w →
        ∃ tr : Block.Tree Env.nil (MR hm hi (ρ))
            (HeadSem.trivial .nil (MR hm hi (ρ))) I (fun i => (ls i).eval ν0)
            (fun p => den (ERX I) (MR hm hi (ρ)) (HRX hm hi I) ν0 Ctx.nil (ps p)
              Fin.elim0)
            ⟨s, fun i => den (ERX I) (MR hm hi (ρ)) (HRX hm hi I) ν0 Ctx.nil (is i)
              Fin.elim0⟩,
          RGtX hm hi tr w ∧
          den (ERX I) (MR hm hi (ρ)) (HRX hm hi I) ν0 Ctx.nil t Fin.elim0 =
            Block.treeVal Env.nil (MR hm hi (ρ))
              (HeadSem.trivial .nil (MR hm hi (ρ))) I (fun i => (ls i).eval ν0)
              (fun p => den (ERX I) (MR hm hi (ρ)) (HRX hm hi I) ν0 Ctx.nil (ps p)
                Fin.elim0) (SKX hm hi (WGX hm hi (ρ := ρ) I)) _ tr :=
  adequacy_genX hm hi (WGX hm hi I) I lev (fun us _ => hlev us) (fun _ _ _ t v => wGX_iff hm hi I t v)
    (fun us _ => hsRX hm hi I hI lev hlev us) (wfRX I hI) (HSRX hm hi I hI) Env.Prefix.refl
    (HeadSem.ExtendsP.refl _) (hcRX flN) (OCX hm hi I hI lev hlev law flN hflN)
    (by rw [hlev]; omega) hty hu

end NaturalModel.Struct3.SK.GP
