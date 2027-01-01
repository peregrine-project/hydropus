import NaturalModel.Struct3.SK.GenRecX2Inst
import NaturalModel.Struct3.SK.ListBProg
import NaturalModel.Struct3.SK.WBProg
import NaturalModel.Struct3.SK.VBProg
import NaturalModel.Struct3.SK.NatSKProg

/-!
# `B`, then one block: the environments `EBN`, `EBL`, `EBW`, `EBV`

`OCB_gen`: for every block `I` declared after NV-1's `B` (`EB.snoc (.inductive I)`) whose
signature equals a `genSigX` other than `bSig`, valid and of positive level, `OpenCasesX` of
`EB.snoc (.inductive I)` with any `A`, in the model over `ρG N r` whose relation family is the
enumeration relation on the trees of `B` and `RGtX` on those of `I` (`WB1`); the constructors of
`I` are erased to `G`, its recursor to `recGP`, `B` to NV-0's `B`. The proof assembles the two
head certificates (`headOC_genX_eq`, `headOC_BX`).

Instances, with the blocks and environments: `EBN` (`Nat`), `EBL` (`List`), `EBW`
(`W | leaf | node (B → W)`), `EBV` (`V : B → Type`): `OCBNg`, `OCBLg`, `OCBWg`, `OCBVg`.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)
open NaturalModel.Struct3.VDecideB (brs0)
open NaturalModel.Struct3 (HeadOC ErExtendsP headOC_there openCasesX_of_headOC)
open NaturalModel.Struct3.SK.IB (EB ζB wfB hbB)
open NaturalModel.Struct3.SK.GRI (fl1 law1)

universe u

section bthen

variable {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
  {k j : Fin N → Nat} {ar : (c : Fin N) → Fin (j c) → Nat} {tg : (c : Fin N) → Fin (j c) → Fin ns}
variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ι : IndSig} (e : ι = genSigX nl np ns Ns ni N fl k j ar tg) (I : Inductive ζB ι)

/-- **The relation family of `B` and a block `I` declared after it**: `RGtX` on the trees of
`castI e I` (in `ζB`), the enumeration relation on the trees of `B`. -/
def WB1 : TreeRelK (MR hm hi (ρG N (fun c => k c + j c))) LBTerm :=
  fun {ζ} E H {ι'} I' us pv x t v => Val (ρG N (fun c => k c + j c)) v ∧
    (∀ (J : Inductive ζ (genSigX nl np ns Ns ni N fl k j ar tg))
      (_ : ∃ h : ζ = ζB, cast (congrArg (fun ζ => Inductive ζ (genSigX nl np ns Ns ni N fl k j ar tg)) h) J
        = castI e I)
      (us' : Fin nl → ℕ) (pv' : Fin np → (MR hm hi (ρG N (fun c => k c + j c))).Obj)
      (x' : IdxSet (MR hm hi (ρG N (fun c => k c + j c))) (genSigX nl np ns Ns ni N fl k j ar tg))
      (t' : Block.Tree E (MR hm hi (ρG N (fun c => k c + j c))) H J us' pv' x'),
      (⟨ι', I', us, pv, x, t⟩ : PackX hm hi E H) =
        ⟨genSigX nl np ns Ns ni N fl k j ar tg, J, us', pv', x', t'⟩ →
        RGtX hm hi t' v) ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi (ρG N (fun c => k c + j c))).Obj)
      (x' : IdxSet (MR hm hi (ρG N (fun c => k c + j c))) bSig)
      (t' : Block.Tree E (MR hm hi (ρG N (fun c => k c + j c))) H bBlock us' pv' x'),
      (⟨ι', I', us, pv, x, t⟩ : PackX hm hi E H) = ⟨bSig, bBlock, us', pv', x', t'⟩ →
        v = .construct iidB (ctorIdxK (D := ⟨_, E, H, bSig, bBlock⟩) t') List.nil)

variable (hne : genSigX nl np ns Ns ni N fl k j ar tg ≠ bSig)

include hne in
theorem hWB1I {E : Env ζB} {H : HeadSem ζB (MR hm hi (ρG N (fun c => k c + j c)))}
    {us : Fin nl → ℕ} {pv : Fin np → (MR hm hi (ρG N (fun c => k c + j c))).Obj}
    {x : IdxSet (MR hm hi (ρG N (fun c => k c + j c))) (genSigX nl np ns Ns ni N fl k j ar tg)}
    (t : Block.Tree E (MR hm hi (ρG N (fun c => k c + j c))) H (castI e I) us pv x) (v : LBTerm) :
    WB1 hm hi e I E H (castI e I) us pv x t v ↔ RGtX hm hi t v := by
  constructor
  · intro h; exact h.2.1 _ ⟨rfl, rfl⟩ us pv x t rfl
  · intro h
    refine ⟨rgtX_val hm hi t h, fun J _ us' pv' x' t' e => ?_, fun _ _ _ _ e => ?_⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      repeat (first | (obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)) |
        (obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e) | (obtain rfl := eq_of_heq e) | (obtain rfl := e))
      exact h
    · exact absurd (congrArg (fun p : PackX hm hi E H => p.1) e) hne

include hne in
theorem hWB1B {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi (ρG N (fun c => k c + j c)))) :
    ∀ us pv xi t v, WB1 hm hi e I E₀ H₀ bBlock us pv xi t v ↔
      WEnum (ρG N (fun c => k c + j c)) iidB (DB hm hi (ρG N (fun c => k c + j c)) E₀ H₀) us pv xi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact ⟨h.1, h.2.2 us pv xi t rfl⟩
  · intro h
    refine ⟨h.1, fun _ _ _ _ _ _ e => ?_, fun us' pv' x' t' e => ?_⟩
    · exact absurd (congrArg (fun p : PackX hm hi E₀ H₀ => p.1) e).symm hne
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      repeat (first | (obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)) |
        (obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e) | (obtain rfl := eq_of_heq e) | (obtain rfl := e))
      exact h.2

/-- The small types of the model. -/
noncomputable abbrev SmB1 := SKX hm hi (WB1 hm hi e I)

noncomputable abbrev HB1 : HeadSem ζB (MR hm hi (ρG N (fun c => k c + j c))) :=
  (HeadSem.trivial .nil (MR hm hi (ρG N (fun c => k c + j c)))).snoc (sig := .inductive bSig)
    ((structInterpK (SmB1 hm hi e I)).sem Env.nil
      (HeadSem.trivial .nil (MR hm hi (ρG N (fun c => k c + j c)))) bBlock)

/-- The head values of `EB.snoc (.inductive I)`. -/
noncomputable abbrev HB1I : HeadSem (ζB.snoc (.inductive ι)) (MR hm hi (ρG N (fun c => k c + j c))) :=
  (HB1 hm hi e I).snoc (sig := .inductive ι) ((structInterpK (SmB1 hm hi e I)).sem EB (HB1 hm hi e I) I)

/-- The erasure: the constructor `c` of sort `s` of `I` to `construct iidG (flN s c)`, its recursor
to `recGP`, `B` to NV-0's `B`. -/
def EpB1 (N : Nat) (k j : Fin N → Nat) (ar : (c : Fin N) → Fin (j c) → Nat) (flN : Nat → Nat → Nat) :
    ErParams (ζB.snoc (.inductive ι)) where
  cst _ := .box
  ctor η s c args := match η with
    | .here => mkApps (.construct iidG (flN s c) List.nil) args
    | .there η => EpB0.ctor η s c args
  recr η s ms m := match η with
    | .here => mkApps (.app (recGPI iidG N k j ar) m) ms
    | .there η => EpB0.recr η s ms m

theorem HSB1 (ℓ : Nat) (ν : Param ℓ → Nat) :
    HeadSound EB (MR hm hi (ρG N (fun c => k c + j c))) (HB1 hm hi e I) ν :=
  headSound_of_ok wfB ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
    (kleene.{u} (ρG N (fun c => k c + j c)))) (Ind := structInterpK (SmB1 hm hi e I))).ind.ok wfB) ν

variable (hI : InductiveWF EB I) (lev : (Fin nl → ℕ) → ℕ)
  (hlev : ∀ us, (castI e I).level.eval us = lev us + 1)

include hI in
theorem wfB1I : EnvWF (EB.snoc (.inductive I)) := .snoc wfB (.inductive hI)

include hI in
theorem HSB1I : HeadSound (EB.snoc (.inductive I)) (MR hm hi (ρG N (fun c => k c + j c)))
    (HB1I hm hi e I) ν0 :=
  headSound_of_ok (wfB1I I hI) ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
    (kleene.{u} (ρG N (fun c => k c + j c)))) (Ind := structInterpK (SmB1 hm hi e I))).ind.ind.ok
    (wfB1I I hI)) ν0

include hne hI hlev in
/-- **`OpenCasesX` for `B` followed by a block of `genSigX`** (by an equation of signatures, other
than `bSig`), valid and of positive level, for every `A`, from the two head certificates. -/
theorem OCB_gen (law : FlatLaw ns Ns N fl) (flN : Nat → Nat → Nat)
    (hflN : ∀ s c, flN s.val c.val = (fl s c).val) (A : Allow (ζB.snoc (.inductive ι))) :
    OpenCasesX (EB.snoc (.inductive I)) (HB1I hm hi e I) (SR hm hi (ρG N (fun c => k c + j c)))
      (EpB1 N k j ar flN) (canonPf (EB.snoc (.inductive I))) A := by
  refine openCasesX_of_headOC _ (wfB1I I hI) (HSB1I hm hi e I hI) (fun θ => ?_) A
  cases θ with
  | here =>
    exact headOC_genX_eq hm hi (WB1 hm hi e I) e I lev hlev
      (fun _ _ _ t v => hWB1I hm hi e I hne t v)
      (fun us pv x => small_tree_of_wf (SmB1 hm hi e I) wfB (castI_wf e hI) (HSB1 hm hi e I _ us)
        (hlev us) pv x)
      (wfB1I I hI) (fun ν => HSB1 hm hi e I _ ν) law flN hflN (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  | there θ =>
    refine headOC_there _ (HeadSem.extends_snoc _ _) (Ep := EpB0)
      ⟨(fun η => nomatch η), fun η _ _ _ => rfl, fun η _ _ _ => rfl⟩ ?_
    cases θ with
    | here =>
      exact headOC_BX hm hi ⟨rfl, rfl, by exact rfl⟩ (WB1 hm hi e I) (E₀ := Env.nil) (H₀ := HeadSem.trivial .nil _)
        (hWB1B hm hi e I hne _ _) (fun _ _ => rfl) (fun _ _ _ => rfl)
    | there θ => exact nomatch θ

end bthen

/-! ## Instances: `EBN`, `EBL`, `EBW`, `EBV` -/

open EraseProof.Test.NVL (nSig nBlock nBlock_wf)
open NaturalModel.Struct3.SK.NS (EBN)
open NaturalModel.Struct3.SK.LB (EBL listBlock_wf)
open NaturalModel.Struct3.SK.WB (EBW wSig wBlock wBlock_wf)
open NaturalModel.Struct3.SK.VB (EBV vSig vBlock vBlock_wf)
open CaseTrees.Rec (listSig listBlock)

abbrev listSigX : IndSig :=
  genSigX 0 1 1 (fun _ => 2) (fun _ => 0) 2 (fl1 2) (fun c => c.val) (fun c => c.val) (fun _ _ => 0)
    (fun _ _ => 0)

abbrev wSigX : IndSig :=
  genSigX 0 0 1 (fun _ => 2) (fun _ => 0) 2 (fl1 2) (fun _ => 0) (fun c => c.val) (fun _ _ => 1)
    (fun _ _ => 0)

abbrev vSigX : IndSig :=
  genSigX 0 0 1 (fun _ => 2) (fun _ => 1) 2 (fl1 2) (fun _ => 0) (fun c => c.val) (fun _ _ => 0)
    (fun _ _ => 0)

theorem eL : listSig = listSigX := by
  simp only [listSig, genSigX, IndSig.mk.injEq, true_and]
  refine ⟨HEq.rfl, HEq.rfl, heq_of_eq ?_⟩
  funext s c
  fin_cases s; fin_cases c
  · exact ctorSig_ext rfl rfl (fun i => i.elim0) (fun i => i.elim0)
  · exact ctorSig_ext rfl rfl (fun i => by fin_cases i; rfl) (fun i => by fin_cases i; rfl)

theorem eW : wSig = wSigX := by
  simp only [wSig, genSigX, IndSig.mk.injEq, true_and]
  refine ⟨HEq.rfl, HEq.rfl, heq_of_eq ?_⟩
  funext s c
  fin_cases s; fin_cases c
  · exact ctorSig_ext rfl rfl (fun i => i.elim0) (fun i => i.elim0)
  · exact ctorSig_ext rfl rfl (fun i => by fin_cases i; rfl) (fun i => by fin_cases i; rfl)

theorem eVB : vSig = vSigX := by
  simp only [vSig, genSigX, IndSig.mk.injEq, true_and]
  refine ⟨HEq.rfl, HEq.rfl, heq_of_eq ?_⟩
  funext s c
  fin_cases s; fin_cases c
  · exact ctorSig_ext rfl rfl (fun i => i.elim0) (fun i => i.elim0)
  · exact ctorSig_ext rfl rfl (fun i => by fin_cases i; rfl) (fun i => by fin_cases i; rfl)

theorem listSigX_ne : listSigX ≠ bSig := fun h => by have := congrArg IndSig.nparams h; simp at this
theorem wSigX_ne : wSigX ≠ bSig := fun h => by have := congrArg recShape h; simp [recShape, fl1] at this
theorem vSigX_ne : vSigX ≠ bSig := fun h => by
  have := congrArg recShape h; simp [recShape, fl1] at this

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **`EBN` (`B`, then `Nat`)** from `OCB_gen`. -/
theorem OCBNg (A : Allow (ζB.snoc (.inductive nSig))) :
    OpenCasesX EBN (HB1I hm hi eN nBlock) (SR hm hi (ρG 2 (fun c => (fun _ => 0) c + c.val)))
      (EpB1 2 (fun _ => 0) (fun c => c.val) (fun _ _ => 0) (fun _ c => c)) (canonPf EBN) A :=
  OCB_gen hm hi eN nBlock nSigX_ne_bSig (nBlock_wf _) (fun _ => 0)
    (castI_level eN nBlock (fun _ => rfl)) (law1 2) (fun _ c => c) (fun _ _ => rfl) A

/-- **`EBL` (`B`, then `List`)** from `OCB_gen`. -/
theorem OCBLg (A : Allow (ζB.snoc (.inductive listSig))) :
    OpenCasesX EBL (HB1I hm hi eL listBlock) (SR hm hi (ρG 2 (fun c => c.val + c.val)))
      (EpB1 2 (fun c => c.val) (fun c => c.val) (fun _ _ => 0) (fun _ c => c)) (canonPf EBL) A :=
  OCB_gen hm hi eL listBlock listSigX_ne (listBlock_wf _) (fun _ => 0)
    (castI_level eL listBlock (fun _ => rfl)) (law1 2) (fun _ c => c) (fun _ _ => rfl) A

/-- **`EBW` (`B`, then `W | leaf | node (B → W)`)** from `OCB_gen`. -/
theorem OCBWg (A : Allow (ζB.snoc (.inductive wSig))) :
    OpenCasesX EBW (HB1I hm hi eW (wBlock Head.here)) (SR hm hi (ρG 2 (fun c => (fun _ => 0) c + c.val)))
      (EpB1 2 (fun _ => 0) (fun c => c.val) (fun _ _ => 1) (fun _ c => c)) (canonPf EBW) A :=
  OCB_gen hm hi eW (wBlock Head.here) wSigX_ne (wBlock_wf hbB) (fun _ => 0)
    (castI_level eW (wBlock Head.here) (fun _ => rfl)) (law1 2) (fun _ c => c) (fun _ _ => rfl) A

/-- **`EBV` (`B`, then `V : B → Type`)** from `OCB_gen`. -/
theorem OCBVg (A : Allow (ζB.snoc (.inductive vSig))) :
    OpenCasesX EBV (HB1I hm hi eVB (vBlock IB.ηB1)) (SR hm hi (ρG 2 (fun c => (fun _ => 0) c + c.val)))
      (EpB1 2 (fun _ => 0) (fun c => c.val) (fun _ _ => 0) (fun _ c => c)) (canonPf EBV) A :=
  OCB_gen hm hi eVB (vBlock IB.ηB1) vSigX_ne (vBlock_wf hbB) (fun _ => 0)
    (castI_level eVB (vBlock IB.ηB1) (fun _ => rfl)) (law1 2) (fun _ c => c) (fun _ _ => rfl) A

end NaturalModel.Struct3.SK.GP
