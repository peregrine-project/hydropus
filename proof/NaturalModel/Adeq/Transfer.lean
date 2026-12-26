import Metalean.Injectivity.Inversion
import NaturalModel.Adeq.Erased
import MetaleanExt.Compat.Typing.Inversion
import NaturalModel.CanFOT

set_option autoImplicit false

/-!
# From the structural tower to Metalean's set models, by canonicity

`NatGlue` (file `Erased`) relates the realizers of a closed term of `Nat` in the structural tower
to its reading in every set model. For environments without axioms in the class `DEQT`
(definitions, `Eq`, quotients, enumerations and blocks with recursive fields of arity `0`),
canonicity holds: a closed term of `Nat` is convertible to a numeral (`can_numeral_deqt`).
Soundness then gives the same numeral in every model. The remaining step, inside the structural
tower, is that a realizer of the numeral `m` is the λ□ numeral `numL natIndP' m`
(`NatRealizers`).

* `typeEq_ind_head`: two convertible inductive types have the same head (no confusion of
  inductive heads), from Metalean's raw interpretation, as Metalean's `Defeq.ind_model_inv`.
* `hcanon_numeral`: a term in hereditary constructor form at a type convertible to
  `Nat` is convertible to a numeral.
* `natGlue_of_deqt`: `NatGlue` for `DEQT` environments whose `Nat` lies above `Prop`, given
  `NatRealizers`.
-/

namespace NaturalModel.Adeq

universe w

open Lean Erasure EraseProof Metalean Metalean.StructSemantics
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS pfL InFrag Uses Allow Val ν0)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.Multi
open NaturalModel.Can (HCanon rel_hcanon foCode_of_foTypeT FOTypeT FOTy can_closed_deqt DEQT)
open LM.Init (numL natTyM NatReading NatAbove IsNumeral)
open LM (soundness_tagged)

/-! ## No confusion of inductive heads -/

section Head

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n}

/-- **Convertible inductive types have the same head.** -/
theorem typeEq_ind_head (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok) {ι ι' : IndSig}
    {η : Head ζ (.inductive ι)} {η' : Head ζ (.inductive ι')} {s : Fin ι.nsorts}
    {s' : Fin ι'.nsorts} {ls : Fin ι.nlevels → Level ℓ} {ls' : Fin ι'.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ps' : Fin ι'.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {is' : Fin (ι'.nindices s') → Expr ζ ℓ n}
    (h : E[Δ] ⊢ .ind η s ls ps is ≡ .ind η' s' ls' ps' is' typ) :
    (⟨ι, η⟩ : Σ ι, Head ζ (.inductive ι)) = ⟨ι', η'⟩ := by
  have e := congrArg unpack (typeValue_eq hE hΔ h)
  simp [value, eval_eq E Δ (.ind ..), evaluate, inductiveCode] at e
  obtain ⟨rfl, hη, -⟩ := e
  cases hη
  rfl

end Head

/-! ## Numerals from canonical forms -/

section Numeral

variable {ζ : Sigs} {E : Env ζ}

theorem ctx_pi_zero (b : Expr ζ 0 0) (tel : Ctx ζ 0 0 (0 + 0)) : Ctx.pi b tel = b := by
  cases tel
  rfl

/-- The recursive field of `Nat.succ`'s shape has the type `Nat`. -/
theorem recursiveFieldExpr_nat (ηN : Head ζ (.inductive natSig)) {s : Fin natSig.nsorts}
    {c : Fin (natSig.nctors s)} (ls : Fin natSig.nlevels → Level 0)
    (ps : Fin natSig.nparams → Expr ζ 0 0) (fds : Fin (natSig.ctors s c).nfields → Expr ζ 0 0)
    (f : Fin (natSig.ctors s c).nrecFields) :
    ((E.get ηN).block.ctors s c).recursiveFieldExpr ηN ls ps fds f = natTyM ηN := by
  obtain rfl : s = 0 := Subsingleton.elim (α := Fin 1) _ _
  rcases LM.Init.fin_two_cases c with rfl | rfl
  · exact f.elim0
  · obtain rfl : f = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
    simp only [Ctor.recursiveFieldExpr, RecField.instantiatedType, natTyM]
    refine (ctx_pi_zero _ _).trans ?_
    congr 1 <;> funext i <;> exact i.elim0

/-- **A canonical form at `Nat` is convertible to a numeral.** -/
theorem hcanon_numeral (hE : EnvWF E) {ηN : Head ζ (.inductive natSig)} {T t : Expr ζ 0 0}
    (h : HCanon E T t) : E[.nil] ⊢ T ≡ natTyM ηN typ →
    ∃ m v, IsNumeral ηN m v ∧ E[.nil] ⊢ t ≡ v : T := by
  induction h with
  | mk η s c ls P₀ fds₀ rfds₀ T t hT' ht _ _ _ ihr =>
    intro hT
    have e := typeEq_ind_head hE .nil (hT.symm.trans hT')
    obtain ⟨rfl, e2⟩ := Sigma.mk.inj_iff.mp e
    obtain rfl := eq_of_heq e2
    have hB := (hE.entryWF ηN).block
    obtain ⟨psc, _, _, hpsc, -, -, -, -⟩ := Defeq.ctor_inv ht.right
    have hps : ∀ p, E[.nil] ⊢ P₀ p ≡ P₀ p : (E.get ηN).block.paramType ls P₀ p := fun p =>
      Inductive.paramType_conv hB p hpsc
    have hnf : ∀ f : Fin (natSig.ctors s c).nfields, False := fun f => by
      have h0 := LM.Init.nfields_natSig s c
      have := f.isLt
      omega
    have hdv : ∀ f, E[.nil] ⊢ fds₀ f ≡ fds₀ f :
        ((E.get ηN).block.ctors s c).ordinaryFieldExpr ls P₀ fds₀ f := fun f => (hnf f).elim
    have hTN : E[.nil] ⊢ natTyM ηN ≡ natTyM ηN typ := hT.symm.trans hT
    choose m w hw hdw using fun f => ihr f (by rw [recursiveFieldExpr_nat]; exact hTN)
    have hft := fun f => (hB.ctors s c).ordinaryFieldExpr_congr hB.params f hps (fun g _ => hdv g)
    have hrt := fun f => (hB.ctors s c).recursiveFieldExpr_congr hB.params rfl f hps hdv
    choose lr hrt using hrt
    have htype := Defeq.indDF hps fun i => (hB.ctors s c).targetIndex_congr hB.params i hps hdv
    have D := Defeq.ctorDF hps hdv hdw hft hrt htype
    have hD := ht.trans (TypeEq.conv hT'.symm D)
    obtain rfl : s = 0 := Subsingleton.elim (α := Fin 1) _ _
    rcases LM.Init.fin_two_cases c with rfl | rfl
    · exact ⟨0, _, .zero, hD⟩
    · exact ⟨m ⟨0, by decide⟩ + 1, _, .succ (hw ⟨0, by decide⟩), hD⟩

end Numeral

/-! ## Canonicity at `Nat` and the readings in every model -/

section Reading

variable {ζ : Sigs} {E : Env ζ}

theorem natSig_ne_eqSig : natSig ≠ Metalean.Eq.sig := by
  intro h
  have := congrArg IndSig.nparams h
  simp at this

theorem foTypeT_nat (ηN : Head ζ (.inductive natSig)) : FOTypeT E (natTyM ηN) :=
  .base ηN natSig_ne_eqSig (fun s c => LM.Init.nfields_natSig s c) 0 ![] ![] ![]

/-- **Canonicity at `Nat` in `DEQT` environments**: a closed term of `Nat` is convertible to a
numeral (the glued model, `can_closed_deqt`, `rel_hcanon`). -/
theorem can_numeral_deqt (hD : DEQT E) (hE : EnvWF E) {ηN : Head ζ (.inductive natSig)}
    {t : Expr ζ 0 0} (ht : E[.nil] ⊢ t : natTyM ηN) :
    ∃ m v, IsNumeral ηN m v ∧ E[.nil] ⊢ t ≡ v : natTyM ηN := by
  obtain ⟨ε, -, -, hG, hcl⟩ := can_closed_deqt.{0} hD hE
  have hc := rel_hcanon (foCode_of_foTypeT hG (foTypeT_nat ηN)) (hcl ht)
  have hN : E[.nil] ⊢ natTyM ηN : .sort ((E.get ηN).block.level{(![] : Fin 0 → Level 0)}) :=
    .indDF (fun p => p.elim0) (fun i => i.elim0)
  exact hcanon_numeral hE hc (TypeEq.ofDefEq hN)

/-- The denotation of a numeral term in any model is that of the numeral. -/
theorem den_isNumeral {M : StructModel.{w}} (H : HeadSem ζ M) (ν : Param 0 → Nat)
    {ηN : Head ζ (.inductive natSig)} {m : Nat} {v : Expr ζ 0 0} (h : IsNumeral ηN m v) :
    den E M H ν Ctx.nil v Fin.elim0 = den E M H ν Ctx.nil (natLitM ηN m) Fin.elim0 := by
  induction h with
  | zero =>
    rw [natLitM, den_ctor, den_ctor]
    congr 1 <;> funext i <;> exact i.elim0
  | @succ n ls ps fds rfs _ ih =>
    rw [natLitM, den_ctor, den_ctor]
    congr 1
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext f
      obtain rfl : f = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
      exact ih

/-- **The reading in every `LeanModel`** of a term convertible to a numeral. -/
theorem natReading_of_numeral (M : LM.LeanModel.{w}) {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) (hE : EnvWF E) {ηN : Head ζ (.inductive natSig)}
    (hlev : NatAbove E ηN) {t v T : Expr ζ 0 0} {m : Nat} (hd : E[.nil] ⊢ t ≡ v : T)
    (hv : IsNumeral ηN m v) : NatReading M E H ηN (LM.denC M E H t) m :=
  LM.Init.natReading_of_eq M hM hE hlev
    ((soundness_tagged M M.blocksT hM hE (fun _ => 0) hd .nil Fin.elim0 trivial).1.trans
      (den_isNumeral H (fun _ => 0) hv))

end Reading

/-! ## `NatGlue` for `DEQT` environments -/

/-- **The realizers of numerals in STRUCT's tower** (inside the tower; the open step of
`natGlue_of_deqt`): a λ□ value realising the denotation of the numeral `m` at `Nat` is the λ□
numeral `numL natIndP' m`. -/
def NatRealizers {p : AdeqProg} (c : AdeqCert p) : Prop :=
  ∀ m w, Val c.ρ w →
    (SR c.hm c.hi c.ρ).RelO
      ((MR c.hm c.hi c.ρ).decode
        (den p.E (MR c.hm c.hi c.ρ) c.H ν0 Ctx.nil (natTyM p.ηN) Fin.elim0))
      (den p.E (MR c.hm c.hi c.ρ) c.H ν0 Ctx.nil (natLitM p.ηN m) Fin.elim0) w →
    w = numL natIndP' m

/-- **`NatGlue` for `DEQT` environments**, given the realizers of numerals in STRUCT's tower. -/
theorem natGlue_of_deqt.{u} {p : AdeqProg} (c : AdeqCert p) (hD : DEQT p.E)
    (hR : NatRealizers c) : NatGlue.{u} c := by
  intro hty hlev w hval hrel
  have h := c.hA.inv c.hm c.hi c.hL c.hB
  obtain ⟨m, v, hv, hd⟩ := can_numeral_deqt hD h.1 hty
  have HS := headSound_of_ok h.1 (h.2.1.ok h.1) ν0
  have e1 := (soundness_env (MR c.hm c.hi c.ρ) c.H ν0 h.1 HS hd .nil Fin.elim0 trivial).1
  have e2 := den_isNumeral (E := p.E) c.H ν0 hv
  refine ⟨m, hR m w hval ?_, fun C H hM => natReading_of_numeral _ hM h.1 hlev hd hv⟩
  unfold AdeqCert.RelNat at hrel
  rwa [e1, e2] at hrel

/-- **`ErasedAdequacy` for `DEQT` environments of the fragment**, given `NatRealizers`. -/
theorem erasedAdequacy_deqt.{u} :
    ErasedAdequacyS.{u} (fun p => NatAbove p.E p.ηN ∧ DEQT p.E ∧
      ∃ c : AdeqCert p, NatRealizers c) :=
  fun p ⟨hlev, hD, c, hR⟩ => erasedAdequacy_glue.{u} p ⟨hlev, c, natGlue_of_deqt c hD hR⟩

end NaturalModel.Adeq
