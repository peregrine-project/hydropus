import NaturalModel.Struct3.SK.GenRecOC

/-!
# A block of `genSigR` declared first: `OpenCases` and adequacy from the generic theorems

For every block `I` of `genSigR` (one sort, no indices, ordinary fields of any types, recursive
fields of arity `0`) that is valid and of positive level, the environment `ER I` declaring it, the
assembly tower over `ρG N (k + j)` with the relation family `WGR I` (`RGtR` on the trees of `I`),
the erasure `EpR` (constructors to `construct iidG c`, the recursor to the fixpoint `recGR`):
`OpenCases` with the constructors and the recursor of `I` allowed outside proofs (`OCR`), and
adequacy (`adequacy_R`). No lemma specific to a block is used; `Nat` and `List` are instances
(`GenRecInst.lean`).
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.BlockKB (MR SR)

universe u

variable {nl np N : Nat} {k j : Fin N → Nat}
variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable (I : ∀ {ζ : Sigs}, Inductive ζ (genSigR nl np N k j))

/-- **The relation family**: `RGtR` on the trees of the block `I`, every closed final value
elsewhere. -/
def WGR : TreeRelK (MR hm hi (ρG N (fun c => k c + j c))) LBTerm :=
  fun {ζ} E H {ι} I' us pv x t v => Val (ρG N (fun c => k c + j c)) v ∧
    ∀ (us' : Fin nl → ℕ) (pv' : Fin np → (MR hm hi (ρG N (fun c => k c + j c))).Obj)
      (x' : IdxSet (MR hm hi (ρG N (fun c => k c + j c))) (genSigR nl np N k j))
      (t' : Block.Tree E (MR hm hi (ρG N (fun c => k c + j c))) H (I (ζ := ζ)) us' pv' x'),
      (⟨ι, I', us, pv, x, t⟩ : PackG hm hi E H) = ⟨genSigR nl np N k j, I, us', pv', x', t'⟩ →
        RGtR hm hi t' v

theorem wGR_iff {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi (ρG N (fun c => k c + j c)))}
    {us : Fin nl → ℕ} {pv : Fin np → (MR hm hi (ρG N (fun c => k c + j c))).Obj}
    {x : IdxSet (MR hm hi (ρG N (fun c => k c + j c))) (genSigR nl np N k j)}
    (t : Block.Tree E (MR hm hi (ρG N (fun c => k c + j c))) H I us pv x) (v : LBTerm) :
    WGR hm hi I E H I us pv x t v ↔ RGtR hm hi t v := by
  constructor
  · intro h; exact h.2 us pv x t rfl
  · intro h
    refine ⟨rgtR_val hm hi t h, fun us' pv' x' t' e => ?_⟩
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
    obtain rfl := eq_of_heq e
    exact h

/-! ## The environment and the model -/

abbrev ζR (nl np N : Nat) (k j : Fin N → Nat) : Sigs :=
  Sigs.nil.snoc (.inductive (genSigR nl np N k j))

def ER : Env (ζR nl np N k j) := Env.nil.snoc (.inductive I)

noncomputable abbrev IndR : IndInterp (MR hm hi (ρG N (fun c => k c + j c))) :=
  structInterpK (SKG hm hi (WGR hm hi I))

/-- The head values of `ER I`. -/
noncomputable def HR : HeadSem (ζR nl np N k j) (MR hm hi (ρG N (fun c => k c + j c))) :=
  (HeadSem.trivial .nil (MR hm hi (ρG N (fun c => k c + j c)))).snoc
    (sig := .inductive (genSigR nl np N k j))
    ((IndR hm hi I).sem Env.nil (HeadSem.trivial .nil (MR hm hi (ρG N (fun c => k c + j c)))) I)

theorem mR : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
    (kleene.{u} (ρG N (fun c => k c + j c)))) (IndR hm hi I) (ER I) (HR hm hi I) := by
  unfold ER
  exact Models.nil.ind

variable (hI : InductiveWF Env.nil (I (ζ := Sigs.nil)))
  (lev : (Fin nl → ℕ) → ℕ) (hlev : ∀ us, (I (ζ := Sigs.nil)).level.eval us = lev us + 1)

include hI in
theorem wfR : EnvWF (ER I) := .snoc .nil (.inductive hI)

include hI in
theorem HSR : HeadSound (ER I) (MR hm hi (ρG N (fun c => k c + j c))) (HR hm hi I) ν0 :=
  headSound_of_ok (wfR I hI) ((mR hm hi I).ok (wfR I hI)) ν0

include hI hlev in
theorem hsR : ∀ us pv x, (SKG hm hi (WGR hm hi I)).Small (lev us)
    (Block.Tree Env.nil (MR hm hi (ρG N (fun c => k c + j c)))
      (HeadSem.trivial .nil (MR hm hi (ρG N (fun c => k c + j c)))) I us pv x) :=
  fun us pv x => small_tree_of_wf (SKG hm hi (WGR hm hi I)) .nil hI
    (headSound_of_ok .nil ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
      (kleene.{u} (ρG N (fun c => k c + j c)))) (Ind := IndR hm hi I)).ok .nil) us) (hlev us) pv x

/-! ## The erasure -/

/-- Constructors to `construct iidG c`, the recursor to the fixpoint `recGR`. -/
def EpR : ErParams (ζR nl np N k j) where
  cst _ := .box
  ctor _ _ c args := mkApps (.construct iidG c List.nil) args
  recr _ _ ms m := mkApps (.app (recGR N k j) m) ms

theorem hcR : (EpR (nl := nl) (np := np) (N := N) (k := k) (j := j)).Closed where
  cst _ := rfl
  ctor _ _ _ _ _ h := NatI.closedn_mkApps' rfl h
  recr _ _ _ _ _ hms hm := by
    refine NatI.closedn_mkApps' ?_ hms
    simp only [closedn, Bool.and_eq_true]
    exact ⟨TargetLift.closedn_mono _ _ _ closedn_recGR (Nat.zero_le _), hm⟩

/-- Constructors and recursors of the block outside proofs. -/
def AR : Allow (ζR nl np N k j) := ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

/-! ## `OpenCases` and adequacy -/

include hI hlev in
/-- **`OpenCases` for a block of `genSigR` declared first**, from the generic cases. -/
theorem OCR : OpenCases (ER I) (HR hm hi I) (SR hm hi (ρG N (fun c => k c + j c))) EpR
    (canonPf (ER I)) AR where
  const ht _ := oc_const_none (wfR I hI) (HSR hm hi I hI) (canonPf_ok (wfR I hI)) (fun _ h => h) ht
  delta ht ihv := oc_delta_none (wfR I hI) (HSR hm hi I hI) (canonPf_ok (wfR I hI)) (fun _ h => h)
    ht ihv
  quotMk hα hr ha _ _ := oc_quotMk_none (wfR I hI) (HSR hm hi I hI) (canonPf_ok (wfR I hI))
    (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ := oc_quotLift_none (wfR I hI) (HSR hm hi I hI)
    (canonPf_ok (wfR I hI)) (fun _ h => h) (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor := by
    intro n Γ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ ihfds ihrec _ _ hpsd
    cases η with
    | here =>
      exact oc_ctor_genR hm hi (WGR hm hi I) I lev hlev (fun _ _ _ t v => wGR_iff hm hi I t v)
        (hsR hm hi I hI lev hlev) (wfR I hI) (HSR hm hi I hI) Env.Prefix.refl
        (HeadSem.ExtendsP.refl _) (wfR I hI) (fun _ _ _ => rfl) hd ihfds ihrec hpsd
    | there η => exact nomatch η
  recr := by
    intro n Γ ι η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj
      hres _ _ ihmins _ ihmaj
    cases η with
    | here =>
      exact oc_recr_genR hm hi (WGR hm hi I) I lev hlev (fun _ _ _ t v => wGR_iff hm hi I t v)
        (hsR hm hi I hI lev hlev) (wfR I hI) (HSR hm hi I hI) Env.Prefix.refl
        (HeadSem.ExtendsP.refl _) (wfR I hI) (fun _ _ => rfl) hal hps hms hmins his hmaj hres
        ihmins ihmaj
    | there η => exact nomatch η

include hI hlev in
/-- **Adequacy for a block of `genSigR` declared first**: a closed term of the type of the block
whose kept nodes are its constructors and recursors has an erasure that evaluates, and every result
is a λ□ value related by `RGtR` to a tree whose value is the term's value. -/
theorem adequacy_R {ls : Fin nl → Level 0} {ps : Fin np → Expr (ζR nl np N k j) 0 0}
    {is : Fin 0 → Expr (ζR nl np N k j) 0 0} {t : Expr (ζR nl np N k j) 0 0}
    (hty : (ER I)[.nil] ⊢ t : .ind Head.here 0 ls ps is)
    (hu : Uses (canonPf (ER I)) AR Ctx.nil t) :
    (∃ w, Ev (ρG N (fun c => k c + j c)) (erS EpR (canonPf (ER I)) Ctx.nil t) w) ∧
      ∀ w, Ev (ρG N (fun c => k c + j c)) (erS EpR (canonPf (ER I)) Ctx.nil t) w →
        ∃ tr : Block.Tree Env.nil (MR hm hi (ρG N (fun c => k c + j c)))
            (HeadSem.trivial .nil (MR hm hi (ρG N (fun c => k c + j c)))) I (fun i => (ls i).eval ν0)
            (fun p => den (ER I) (MR hm hi (ρG N (fun c => k c + j c))) (HR hm hi I) ν0 Ctx.nil (ps p)
              Fin.elim0) ⟨0, Fin.elim0⟩,
          RGtR hm hi tr w ∧
          den (ER I) (MR hm hi (ρG N (fun c => k c + j c))) (HR hm hi I) ν0 Ctx.nil t Fin.elim0 =
            Block.treeVal Env.nil (MR hm hi (ρG N (fun c => k c + j c)))
              (HeadSem.trivial .nil (MR hm hi (ρG N (fun c => k c + j c)))) I (fun i => (ls i).eval ν0)
              (fun p => den (ER I) (MR hm hi (ρG N (fun c => k c + j c))) (HR hm hi I) ν0 Ctx.nil (ps p)
                Fin.elim0) (SKG hm hi (WGR hm hi I)) _ tr :=
  adequacy_genR hm hi (WGR hm hi I) I lev hlev (fun _ _ _ t v => wGR_iff hm hi I t v)
    (hsR hm hi I hI lev hlev) (wfR I hI) (HSR hm hi I hI) Env.Prefix.refl (HeadSem.ExtendsP.refl _)
    (wfR I hI) hcR (OCR hm hi I hI lev hlev) hty hu

end NaturalModel.Struct3.SK.GP
