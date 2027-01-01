import NaturalModel.Struct3.OracleLvl

/-!
# Agreement of correct oracles on every typed term

`erS_agree` and `uses_agree` (`OracleLvl.lean`) ask that the term has no `let` and no quotient node
(`InFrag`). Here the same without that condition:

* `quotArgs_typed`: the arguments of a typed `Quot.mk`, `Quot.lift` or `Quot.ind` node that the
  erasure visits are typed (Metalean's inversion lemmas give the type of the node only);
* `erS_agree_all`, `uses_agree_all`: two correct oracles give the same erasure and the same `Uses`
  on every typed term. A `let` is erased through its contractum, so the induction is that of `erS`.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Ev)

variable {ζ : Sigs}

/-- The arguments of a quotient node that the erasure visits are typed. -/
def QuotArgs (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) : Expr ζ 0 n → Prop
  | .quotMk _ _ _ _ a => ∃ A, E[Γ] ⊢ a : A
  | .quotLift _ _ _ _ _ _ f _ a => (∃ A, E[Γ] ⊢ f : A) ∧ ∃ A, E[Γ] ⊢ a : A
  | .quotInd _ _ _ _ _ f a => (∃ A, E[Γ] ⊢ f : A) ∧ ∃ A, E[Γ] ⊢ a : A
  | _ => True

/-- **Both sides of a derivation have typed quotient arguments.** -/
theorem quotArgs_of_defeq {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) : QuotArgs E Γ e₁ ∧ QuotArgs E Γ e₂ := by
  induction h with
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | defeqDF _ _ _ ihe => exact ihe
  | beta _ _ _ _ _ _ _ _ _ _ _ ihb => exact ⟨trivial, ihb.1⟩
  | eta _ _ _ _ _ _ _ _ _ ihe => exact ⟨trivial, ihe.1⟩
  | zeta _ _ _ _ _ _ _ ihb => exact ⟨trivial, ihb.1⟩
  | proofIrrel _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.1⟩
  | etaStruct _ _ _ _ _ ihmaj ihreb => exact ⟨ihreb.1, ihmaj.1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihr => exact ⟨ihl.1, ihr.1⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihap => exact ⟨ihl.1, ihap.1⟩
  | delta _ _ _ ihv => exact ⟨trivial, ihv.1⟩
  | quotMkDF _ _ ha => exact ⟨⟨_, ha.left⟩, ⟨_, ha.right⟩⟩
  | quotLiftDF _ _ _ hf _ ha => exact ⟨⟨⟨_, hf.left⟩, ⟨_, ha.left⟩⟩, ⟨⟨_, hf.right⟩, ⟨_, ha.right⟩⟩⟩
  | quotIndDF _ _ _ hf ha => exact ⟨⟨⟨_, hf.left⟩, ⟨_, ha.left⟩⟩, ⟨⟨_, hf.right⟩, ⟨_, ha.right⟩⟩⟩
  | _ => exact ⟨trivial, trivial⟩

theorem quotArgs_typed {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} {e t : Expr ζ 0 n}
    (h : E[Γ] ⊢ e : t) : QuotArgs E Γ e := (quotArgs_of_defeq h).1

section agree

variable {E : Env ζ} (hE : EnvWF E) {pf pf' : ProofOracle ζ} (hpf : OracleOK E pf)
  (hpf' : OracleOK E pf') (Ep : ErParams ζ) (A : Allow ζ)
include hE hpf hpf'

/-- **Two correct oracles give the same erasure** on every typed term. -/
theorem erS_agree_all {n : Nat} (Γ : Ctx ζ 0 0 n) (e : Expr ζ 0 n) : ∀ {T : Expr ζ 0 n},
    E[Γ] ⊢ ok → E[Γ] ⊢ e : T → erS Ep pf Γ e = erS Ep pf' Γ e := by
  induction n, Γ, e using erS.induct with
  | case5 n _ η s c _ Γ _ fds recFds ihf ihr =>
    intro T hΓ he
    obtain ⟨_, _, _, _, hf, hr, _⟩ := Defeq.ctor_inv he
    rw [erS, erS, boxIf, boxIf, pf_agree hE hpf hpf' hΓ he]
    simp only [fun f => ihf f hΓ (hf f).right, fun f => ihr f hΓ (hr f).right]
  | case6 n _ η s _ _ Γ _ _ mins _ maj ihm ihmaj =>
    intro T hΓ he
    obtain ⟨_, _, _, _, _, _, _, _, hmins, _, hmaj, _⟩ := Defeq.recr_inv he
    rw [erS, erS, boxIf, boxIf, pf_agree hE hpf hpf' hΓ he]
    simp only [fun s c => ihm s c hΓ (hmins s c).right, ihmaj hΓ hmaj.right]
  | case8 _ _ _ _ _ _ _ iha =>
    intro T hΓ he
    obtain ⟨_, ha⟩ := quotArgs_typed he
    rw [erS, erS, boxIf, boxIf, pf_agree hE hpf hpf' hΓ he, iha hΓ ha]
  | case9 _ _ _ _ _ _ _ _ _ _ _ ihf iha =>
    intro T hΓ he
    obtain ⟨⟨_, hf⟩, _, ha⟩ := quotArgs_typed he
    rw [erS, erS, boxIf, boxIf, pf_agree hE hpf hpf' hΓ he, ihf hΓ hf, iha hΓ ha]
  | case10 _ _ _ _ _ _ _ _ _ ihf iha =>
    intro T hΓ he
    obtain ⟨⟨_, hf⟩, _, ha⟩ := quotArgs_typed he
    rw [erS, erS, boxIf, boxIf, pf_agree hE hpf hpf' hΓ he, ihf hΓ hf, iha hΓ ha]
  | case11 _ _ _ _ ihf iha =>
    intro T hΓ he
    obtain ⟨_, _, hf, ha, _⟩ := Defeq.app_inv he
    rw [erS_app, erS_app, boxIf, boxIf, pf_agree hE hpf hpf' hΓ he, ihf hΓ hf, iha hΓ ha]
  | case12 _ _ _ _ ihb =>
    intro T hΓ he
    obtain ⟨T', hΓ', hb⟩ := ctx_ok_of_lam hE hΓ he
    rw [erS_lam, erS_lam, boxIf, boxIf, pf_agree hE hpf hpf' hΓ he, ihb hΓ' hb]
  | case14 _ _ _ _ _ ih =>
    intro T hΓ he
    obtain ⟨_, _, _, hb, _⟩ := Defeq.letE_inv he
    rw [erS_letE, erS_letE, boxIf, boxIf, pf_agree hE hpf hpf' hΓ he, ih hΓ hb]
  | _ =>
    intro T hΓ he
    first
      | rw [erS, erS, boxIf, boxIf, pf_agree hE hpf hpf' hΓ he]
      | rw [erS, erS]

/-- **Two correct oracles give the same `Uses`** on every typed term. -/
theorem uses_agree_all {n : Nat} (Γ : Ctx ζ 0 0 n) (e : Expr ζ 0 n) : ∀ {T : Expr ζ 0 n},
    E[Γ] ⊢ ok → E[Γ] ⊢ e : T → (Uses pf A Γ e ↔ Uses pf' A Γ e) := by
  induction n, Γ, e using erS.induct with
  | case5 n _ η s c _ Γ _ fds recFds ihf ihr =>
    intro T hΓ he
    obtain ⟨_, _, _, _, hf, hr, _⟩ := Defeq.ctor_inv he
    rw [Uses, Uses, pf_agree hE hpf hpf' hΓ he]
    exact or_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun f => ihf f hΓ (hf f).right) (forall_congr' fun f => ihr f hΓ (hr f).right)))
  | case6 n _ η s _ _ Γ _ _ mins _ maj ihm ihmaj =>
    intro T hΓ he
    obtain ⟨_, _, _, _, _, _, _, _, hmins, _, hmaj, _⟩ := Defeq.recr_inv he
    rw [Uses, Uses, pf_agree hE hpf hpf' hΓ he]
    exact or_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun s => forall_congr' fun c => ihm s c hΓ (hmins s c).right)
      (ihmaj hΓ hmaj.right)))
  | case8 _ _ _ _ _ _ _ iha =>
    intro T hΓ he
    obtain ⟨_, ha⟩ := quotArgs_typed he
    rw [Uses, Uses, pf_agree hE hpf hpf' hΓ he, iha hΓ ha]
  | case9 _ _ _ _ _ _ _ _ _ _ _ ihf iha =>
    intro T hΓ he
    obtain ⟨⟨_, hf⟩, _, ha⟩ := quotArgs_typed he
    rw [Uses, Uses, pf_agree hE hpf hpf' hΓ he, ihf hΓ hf, iha hΓ ha]
  | case10 _ _ _ _ _ _ _ _ _ ihf iha =>
    intro T hΓ he
    obtain ⟨⟨_, hf⟩, _, ha⟩ := quotArgs_typed he
    rw [Uses, Uses, pf_agree hE hpf hpf' hΓ he, ihf hΓ hf, iha hΓ ha]
  | case11 _ _ _ _ ihf iha =>
    intro T hΓ he
    obtain ⟨_, _, hf, ha, _⟩ := Defeq.app_inv he
    rw [Uses, Uses, pf_agree hE hpf hpf' hΓ he, ihf hΓ hf, iha hΓ ha]
  | case12 _ _ _ _ ihb =>
    intro T hΓ he
    obtain ⟨T', hΓ', hb⟩ := ctx_ok_of_lam hE hΓ he
    rw [Uses, Uses, pf_agree hE hpf hpf' hΓ he, ihb hΓ' hb]
  | case14 _ _ _ _ _ ih =>
    intro T hΓ he
    obtain ⟨_, _, _, hb, _⟩ := Defeq.letE_inv he
    rw [Uses, Uses, pf_agree hE hpf hpf' hΓ he, ih hΓ hb]
  | _ =>
    intro T hΓ he
    first
      | rw [Uses, Uses, pf_agree hE hpf hpf' hΓ he]
      | rw [Uses, Uses]

end agree

end NaturalModel.Struct3
