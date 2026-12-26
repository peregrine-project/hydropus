import NaturalModel.Struct3.SK.GenRecX2
import NaturalModel.Struct3.SK.VNProg

/-!
# The environment `EBNV` (`B`, `Nat`, `Vec` over `Nat`) from block certificates

`EBNV` consists of the inductive `B`, `Nat` (`nBlock` of the `NVL` test), and `Vec (α : Type) : Nat →
Type` over the head of `Nat` (`vnBlock`). Its λ□ environment `ρNV = ρG2 …` declares one inductive
per block: `G` for `Nat`, `G2` for `Vec`, and `B`. The signatures of `Nat` and `Vec` are
`genSigX`s by equations (`eN`, `eV`), not by definition; the certificates are `headOC_genX_eq`
(`Nat`, `Vec`) and `headOC_BX` (`B`); `OCBNVX` assembles `OpenCasesX` from them, with no case
analysis on the environment.
-/

namespace NaturalModel.Struct3.SK.GP

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open EraseProof.Test.NVL (nSig nBlock nBlock_wf)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)
open NaturalModel.Struct3.VDecideB (brs0)
open NaturalModel.Struct3 (HeadOC ErExtendsP headOC_there openCasesX_of_headOC)
open NaturalModel.Struct3.SK.IB (EB ζB wfB)
open NaturalModel.Struct3.SK.VN (vnSig vnBlock vnBlock_wf ζBN0 EBN0 ζBNV EBNV hn1 wfBN0 wfBNV)
open NaturalModel.Struct3.SK.GRI (fl1 law1)

universe u

/-! ## The signatures as `genSigX`s -/

abbrev nSigX : IndSig :=
  genSigX 0 0 1 (fun _ => 2) (fun _ => 0) 2 (fl1 2) (fun _ => 0) (fun c => c.val) (fun _ _ => 0)
    (fun _ _ => 0)

abbrev vnSigX : IndSig :=
  genSigX 0 1 1 (fun _ => 2) (fun _ => 1) 2 (fl1 2) (fun c => 2 * c.val) (fun c => c.val)
    (fun _ _ => 0) (fun _ _ => 0)

theorem ctorSig_ext {n : Nat} {a b : CtorSig n} (h1 : a.nfields = b.nfields)
    (h2 : a.nrecFields = b.nrecFields) (h3 : ∀ i, HEq (a.recursiveArity i) (b.recursiveArity (h2 ▸ i)))
    (h4 : ∀ i, HEq (a.recursiveTarget i) (b.recursiveTarget (h2 ▸ i))) : a = b := by
  cases a; cases b
  simp only at h1 h2
  subst h1 h2
  simp only [CtorSig.mk.injEq, true_and]
  exact ⟨heq_of_eq (funext fun i => eq_of_heq (h3 i)), heq_of_eq (funext fun i => eq_of_heq (h4 i))⟩

theorem eN : nSig = nSigX := by
  simp only [nSig, natSig, genSigX, IndSig.mk.injEq, true_and]
  refine ⟨HEq.rfl, HEq.rfl, heq_of_eq ?_⟩
  funext s c
  fin_cases s; fin_cases c
  · exact ctorSig_ext rfl rfl (fun i => i.elim0) (fun i => i.elim0)
  · exact ctorSig_ext rfl rfl (fun i => by fin_cases i; rfl) (fun i => by fin_cases i; rfl)

theorem eV : vnSig = vnSigX := by
  simp only [vnSig, genSigX, IndSig.mk.injEq, true_and]
  refine ⟨HEq.rfl, HEq.rfl, heq_of_eq ?_⟩
  funext s c
  fin_cases s; fin_cases c
  · exact ctorSig_ext rfl rfl (fun i => i.elim0) (fun i => i.elim0)
  · exact ctorSig_ext rfl rfl (fun i => by fin_cases i; rfl) (fun i => by fin_cases i; rfl)

/-! ## The λ□ environment and the relation family -/

/-- `G` for `Nat` (arities `0`, `1`), `G2` for `Vec` (arities `0`, `3`), and `B`. -/
abbrev ρNV : RParams := ρG2 2 (fun c => (fun _ => 0) c + c.val) 2 (fun c => 2 * c.val + c.val)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **The relation family of `EBNV`**: `RGtX` on the trees of `Nat` (at the block `castI eN nBlock`)
and of every block `castI eV (vnBlock ηN)`, the enumeration relation on the trees of `B`. -/
def WNV : TreeRelK (MR hm hi ρNV) LBTerm :=
  fun {ζ} E H {ι} I us pv x t v => Val ρNV v ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρNV).Obj) (x' : IdxSet (MR hm hi ρNV) nSigX)
      (t' : Block.Tree E (MR hm hi ρNV) H (castI eN (nBlock (ζ := ζ))) us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackX hm hi E H) = ⟨nSigX, castI eN nBlock, us', pv', x', t'⟩ →
        RGtX hm hi t' v) ∧
    (∀ (J : Inductive ζ vnSigX) (_ : ∃ ηN, J = castI eV (vnBlock ηN))
      (us' : Fin 0 → ℕ) (pv' : Fin 1 → (MR hm hi ρNV).Obj) (x' : IdxSet (MR hm hi ρNV) vnSigX)
      (t' : Block.Tree E (MR hm hi ρNV) H J us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackX hm hi E H) = ⟨vnSigX, J, us', pv', x', t'⟩ →
        RGtX hm hi t' v) ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρNV).Obj) (x' : IdxSet (MR hm hi ρNV) bSig)
      (t' : Block.Tree E (MR hm hi ρNV) H bBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackX hm hi E H) = ⟨bSig, bBlock, us', pv', x', t'⟩ →
        v = .construct iidB (ctorIdxK (D := ⟨_, E, H, bSig, bBlock⟩) t') List.nil)

/-- The shapes of the recursive fields, which tell the three signatures apart. -/
def recShape (ι : IndSig) : List (List Nat) :=
  List.ofFn fun s : Fin ι.nsorts => List.ofFn fun c : Fin (ι.nctors s) => (ι.ctors s c).nrecFields

theorem nSigX_ne_bSig : nSigX ≠ bSig := fun h => by
  have := congrArg recShape h; simp [recShape, fl1] at this

theorem vnSigX_ne : vnSigX ≠ nSigX ∧ vnSigX ≠ bSig :=
  ⟨fun h => by have := congrArg IndSig.nparams h; simp at this,
   fun h => by have := congrArg IndSig.nparams h; simp at this⟩

theorem hWN {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρNV)} {us : Fin 0 → ℕ}
    {pv : Fin 0 → (MR hm hi ρNV).Obj} {x : IdxSet (MR hm hi ρNV) nSigX}
    (t : Block.Tree E (MR hm hi ρNV) H (castI eN nBlock) us pv x) (v : LBTerm) :
    WNV hm hi E H (castI eN nBlock) us pv x t v ↔ RGtX hm hi t v := by
  constructor
  · intro h; exact h.2.1 us pv x t rfl
  · intro h
    refine ⟨rgtX_val hm hi t h, fun us' pv' x' t' e => ?_, fun _ _ _ _ _ _ e => ?_, fun _ _ _ _ e => ?_⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      repeat (first | (obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)) |
        (obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e) | (obtain rfl := eq_of_heq e) | (obtain rfl := e))
      exact h
    · exact absurd (congrArg (fun p : PackX hm hi E H => p.1) e).symm vnSigX_ne.1
    · exact absurd (congrArg (fun p : PackX hm hi E H => p.1) e) nSigX_ne_bSig

theorem hWV' {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρNV)}
    (ηN : Head ζ (.inductive nSig)) {us : Fin 0 → ℕ}
    {pv : Fin 1 → (MR hm hi ρNV).Obj} {x : IdxSet (MR hm hi ρNV) vnSigX}
    (t : Block.Tree E (MR hm hi ρNV) H (castI eV (vnBlock ηN)) us pv x) (v : LBTerm) :
    WNV hm hi E H (castI eV (vnBlock ηN)) us pv x t v ↔ RGtX hm hi t v := by
  constructor
  · intro h; exact h.2.2.1 _ ⟨ηN, rfl⟩ us pv x t rfl
  · intro h
    refine ⟨rgtX_val hm hi t h, fun _ _ _ _ e => ?_, fun J _ us' pv' x' t' e => ?_, fun _ _ _ _ e => ?_⟩
    · exact absurd (congrArg (fun p : PackX hm hi E H => p.1) e) vnSigX_ne.1
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      repeat (first | (obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)) |
        (obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e) | (obtain rfl := eq_of_heq e) | (obtain rfl := e))
      exact h
    · exact absurd (congrArg (fun p : PackX hm hi E H => p.1) e) vnSigX_ne.2

theorem hWBNV {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρNV)) :
    ∀ us pv xi t v, WNV hm hi E₀ H₀ bBlock us pv xi t v ↔
      WEnum ρNV iidB (DB hm hi ρNV E₀ H₀) us pv xi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact ⟨h.1, h.2.2.2 us pv xi t rfl⟩
  · intro h
    refine ⟨h.1, fun _ _ _ _ e => ?_, fun _ _ _ _ _ _ e => ?_, fun us' pv' x' t' e => ?_⟩
    · exact absurd (congrArg (fun p : PackX hm hi E₀ H₀ => p.1) e).symm nSigX_ne_bSig
    · exact absurd (congrArg (fun p : PackX hm hi E₀ H₀ => p.1) e).symm vnSigX_ne.2
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      repeat (first | (obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)) |
        (obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e) | (obtain rfl := eq_of_heq e) | (obtain rfl := e))
      exact h.2

/-! ## Heads, erasure, `OpenCasesX` -/

noncomputable abbrev SmNV := SKX hm hi (WNV hm hi)

noncomputable abbrev HBx : HeadSem ζB (MR hm hi ρNV) :=
  (HeadSem.trivial .nil (MR hm hi ρNV)).snoc (sig := .inductive bSig)
    ((structInterpK (SmNV hm hi)).sem Env.nil (HeadSem.trivial .nil (MR hm hi ρNV)) bBlock)

noncomputable abbrev HBNx : HeadSem ζBN0 (MR hm hi ρNV) :=
  (HBx hm hi).snoc (sig := .inductive nSig) ((structInterpK (SmNV hm hi)).sem EB (HBx hm hi) nBlock)

noncomputable abbrev HBNVx : HeadSem ζBNV (MR hm hi ρNV) :=
  (HBNx hm hi).snoc (sig := .inductive vnSig)
    ((structInterpK (SmNV hm hi)).sem EBN0 (HBNx hm hi) (vnBlock .here))

/-- The erasure of `B` and `Nat`. -/
def EpBN0x : ErParams ζBN0 where
  cst _ := .box
  ctor η s c args := match η with
    | .here => mkApps (.construct iidG c List.nil) args
    | .there η => EpB0.ctor η s c args
  recr η s ms m := match η with
    | .here => mkApps (.app (recGPI iidG 2 (fun _ => 0) (fun c => c.val) (fun _ _ => 0)) m) ms
    | .there η => EpB0.recr η s ms m

/-- **The erasure of `EBNV`**: `Vec` to `G2`, `Nat` to `G`, `B` to the λ□ inductive `B`. -/
def EpNVx : ErParams ζBNV where
  cst _ := .box
  ctor η s c args := match η with
    | .here => mkApps (.construct iidG2 c List.nil) args
    | .there η => EpBN0x.ctor η s c args
  recr η s ms m := match η with
    | .here => mkApps (.app (recGPI iidG2 2 (fun c => 2 * c.val) (fun c => c.val) (fun _ _ => 0)) m) ms
    | .there η => EpBN0x.recr η s ms m

theorem HSBx (ℓ : Nat) (ν : Param ℓ → Nat) : HeadSound EB (MR hm hi ρNV) (HBx hm hi) ν :=
  headSound_of_ok wfB ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
    (kleene.{u} ρNV)) (Ind := structInterpK (SmNV hm hi))).ind.ok wfB) ν

theorem HSBNx (ℓ : Nat) (ν : Param ℓ → Nat) : HeadSound EBN0 (MR hm hi ρNV) (HBNx hm hi) ν :=
  headSound_of_ok wfBN0 ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
    (kleene.{u} ρNV)) (Ind := structInterpK (SmNV hm hi))).ind.ind.ok wfBN0) ν

theorem HSBNVx : HeadSound EBNV (MR hm hi ρNV) (HBNVx hm hi) ν0 :=
  headSound_of_ok wfBNV ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))
    (kleene.{u} ρNV)) (Ind := structInterpK (SmNV hm hi))).ind.ind.ind.ok wfBNV) ν0

/-- The certificate of `Nat` in `EBN0`. -/
theorem headOC_Nx : HeadOC (SR hm hi ρNV) EBN0 (HBNx hm hi) EpBN0x Head.here :=
  headOC_genX_eq hm hi (WNV hm hi) eN nBlock (fun _ => 0)
    (castI_level eN nBlock (fun _ => rfl)) (fun _ _ _ t v => hWN hm hi t v)
    (fun us pv x => small_tree_of_wf (SmNV hm hi) wfB (castI_wf eN (nBlock_wf _)) (HSBx hm hi _ us)
      (castI_level eN nBlock (fun _ => rfl) us) pv x)
    wfBN0 (fun ν => HSBx hm hi _ ν) (law1 2) (fun _ c => c) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- The certificate of `Vec` in `EBNV`. -/
theorem headOC_Vx : HeadOC (SR hm hi ρNV) EBNV (HBNVx hm hi) EpNVx Head.here :=
  headOC_genX_eq hm hi (WNV hm hi) eV (vnBlock .here) (fun _ => 0)
    (castI_level eV (vnBlock .here) (fun _ => rfl)) (fun _ _ _ t v => hWV' hm hi .here t v)
    (fun us pv x => small_tree_of_wf (SmNV hm hi) wfBN0 (castI_wf eV (vnBlock_wf hn1))
      (HSBNx hm hi _ us) (castI_level eV (vnBlock .here) (fun _ => rfl) us) pv x)
    wfBNV (fun ν => HSBNx hm hi _ ν) (law1 2) (fun _ c => c) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- The certificate of `B` in `EB`. -/
theorem headOC_Bx : HeadOC (SR hm hi ρNV) EB (HBx hm hi) EpB0 Head.here :=
  headOC_BX hm hi bEnv_ρG2 (WNV hm hi) (E₀ := Env.nil) (H₀ := HeadSem.trivial .nil _)
    (hWBNV hm hi _ _) (fun _ _ => rfl) (fun _ _ _ => rfl)

/-- **`OpenCasesX` for `EBNV`** (`B`, `Nat`, `Vec` over `Nat`), for every `A`: two
blocks of `genSigX` (by equations of signatures) and `B` in one model whose λ□ environment has one
inductive per block, assembled from the three head certificates. -/
theorem OCBNVX (A : Allow ζBNV) :
    OpenCasesX EBNV (HBNVx hm hi) (SR hm hi ρNV) EpNVx (canonPf EBNV) A := by
  refine openCasesX_of_headOC _ wfBNV (HSBNVx hm hi) (fun θ => ?_) A
  cases θ with
  | here => exact headOC_Vx hm hi
  | there θ =>
    refine headOC_there _ (HeadSem.extends_snoc _ _) (Ep := EpBN0x)
      ⟨(fun η => nomatch η), fun η _ _ _ => rfl, fun η _ _ _ => rfl⟩ ?_
    cases θ with
    | here => exact headOC_Nx hm hi
    | there θ =>
      refine headOC_there _ (HeadSem.extends_snoc _ _) (Ep := EpB0)
        ⟨(fun η => nomatch η), fun η _ _ _ => rfl, fun η _ _ _ => rfl⟩ ?_
      cases θ with
      | here => exact headOC_Bx hm hi
      | there θ => exact nomatch θ

end NaturalModel.Struct3.SK.GP
