import EraseProof.Machine.NV.CasesShape
import Pipeline.Spec.OpTypes

/-!
# A check for the types of `Nat.beq` and `Nat.sub`

`OpTypes E B` (`Pipeline/Spec/OpTypes.lean`) fixes the types of the constants bound to `Nat.beq`
and `Nat.sub` as `Nat → Nat → Bool` and `Nat → Nat → Nat`.

* `opTypesB k E hE B`: `B` binds `Nat` and `Bool` to inductives of Metalean's signatures at sort
  `0`, and the types of the constants bound to `Nat.beq`, `Nat.sub`, inferred by the type checker
  `SlowW.recSel k`, have those shapes.
* `opTypes_of_B`: if the check answers `true`, `OpTypes E B` holds.
* `opTypesR`: the check on a generated front program.

Counterpart: none (MetaRocq assumes `wf_ext Σ` of the environment and does not check it per program).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open Middle.FrontProg.Closed Middle.FrontProg.Inst
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx Sigs Env)
open EraseProof.ProgModel.SlowF (ctxWF_nil)

namespace EraseProof.Machine.Iface2

variable {ζ : Sigs}

/-- `F` is `Nat → Nat → Nat` (`resNat`) or `Nat → Nat → Bool` over `ηN`, `ηB`. -/
def isArrow2B {ιN ιB : Metalean.IndSig} (ηN : Head ζ (.inductive ιN))
    (ηB : Head ζ (.inductive ιB)) (resNat : Bool) : Metalean.Expr ζ 0 0 → Bool
  | .forallE A (.forallE A' C) =>
    isIndB ηN A && isIndB ηN A' && (if resNat then isIndB ηN C else isIndB ηB C)
  | _ => false

theorem eq_of_isArrow2B_bool {ηN : Head ζ (.inductive Metalean.Nat.sig)}
    {ηB : Head ζ (.inductive Metalean.Bool.sig)} {F : Metalean.Expr ζ 0 0}
    (h : isArrow2B ηN ηB false F = true) : F = natArrow2 ηN (Metalean.Expr.bool ηB) := by
  match F, h with
  | .forallE A (.forallE A' C), h =>
    simp only [isArrow2B, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [nat_of_isIndB h1, nat_of_isIndB h2, bool_of_isIndB h3]
    rfl

theorem eq_of_isArrow2B_nat {ηN : Head ζ (.inductive Metalean.Nat.sig)}
    {ηB : Head ζ (.inductive Metalean.Bool.sig)} {F : Metalean.Expr ζ 0 0}
    (h : isArrow2B ηN ηB true F = true) : F = natArrow2 ηN (Metalean.Expr.nat ηN) := by
  match F, h with
  | .forallE A (.forallE A' C), h =>
    simp only [isArrow2B, Bool.and_eq_true, ↓reduceIte] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [nat_of_isIndB h1, nat_of_isIndB h2, nat_of_isIndB h3]
    rfl

/-- The type of the constant bound to a name, inferred, has the shape `isArrow2B`. -/
def constTyB (k : Nat) (E : Env ζ) (hE : EnvWF E) {ιN ιB : Metalean.IndSig}
    (ηN : Head ζ (.inductive ιN)) (ηB : Head ζ (.inductive ιB)) (resNat : Bool) :
    Option (MBinding ζ) → Bool
  | some (.const (nl := nl) η) =>
    if h : nl = 0 then
      match (EraseProof.ProgModel.SlowW.recSel k).infer hE ctxWF_nil
          (Metalean.Expr.const η (noLevels h) : Metalean.Expr ζ 0 0) with
      | .ok ⟨F, _⟩ => isArrow2B ηN ηB resNat F
      | .error _ => false
    else false
  | _ => false

theorem constOfType_of_B {k : Nat} {E : Env ζ} {hE : EnvWF E} {B : Binds ζ}
    {ηN : Head ζ (.inductive Metalean.Nat.sig)} {ηB : Head ζ (.inductive Metalean.Bool.sig)}
    {resNat : Bool} {c : Name} {F₀ : Metalean.Expr ζ 0 0}
    (hF : ∀ F, isArrow2B ηN ηB resNat F = true → F = F₀)
    (h : constTyB k E hE ηN ηB resNat (B c) = true) : ConstOfType E B c F₀ := by
  unfold constTyB at h
  split at h
  · rename_i kind nl η hb
    split at h
    · rename_i hnl
      subst hnl
      split at h
      · rename_i F hty _
        have hl : noLevels (rfl : 0 = 0) = ![] := funext fun i => i.elim0
        rw [hl] at hty
        exact ⟨kind, η, hb, hF F h ▸ hty⟩
      · cases h
    · cases h
  · cases h

/-- **The check of `OpTypes`.** -/
def opTypesB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  match B ``Nat, B ``Bool with
  | some (.ind (ι := ι) ηN s), some (.ind (ι := ι₂) ηB s₂) =>
    (natSig? ι).isSome && (boolSig? ι₂).isSome && s.val == 0 && s₂.val == 0 &&
      constTyB k E hE ηN ηB false (B ``Nat.beq) && constTyB k E hE ηN ηB true (B ``Nat.sub)
  | _, _ => false

/-- **Soundness of `opTypesB`.** -/
theorem opTypes_of_B {k : Nat} {E : Env ζ} {hE : EnvWF E} {B : Binds ζ}
    (h : opTypesB k E hE B = true) : OpTypes E B := by
  unfold opTypesB at h
  split at h
  · rename_i ι ηN s ι₂ ηB s₂ hN hB
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, hs⟩, hs₂⟩, hbeq⟩, hsub⟩ := h
    have e1 := sig_of_isSome h1
    have e2 := sig_of_isSome h2
    subst e1 e2
    have e : s = 0 := Fin.ext hs
    have e' : s₂ = 0 := Fin.ext hs₂
    subst e e'
    exact ⟨ηN, ηB, hN, hB, constOfType_of_B (fun _ hF => eq_of_isArrow2B_bool hF) hbeq,
      constOfType_of_B (fun _ hF => eq_of_isArrow2B_nat hF) hsub⟩
  · cases h

/-- The check of `OpTypes` on a generated front program. -/
def opTypesR (k : Nat) {s : FrontSrc} (r : FrontOK s) : Bool :=
  opTypesB k r.1.E r.2.2.2.2.2.2.hwf r.1.B

/-- **`K1Pre` and `OpTypes` from one run of the checks.** -/
theorem k1PreOp_of_checks {s : FrontSrc} (h : k1EnvCheck 300 300 300 s = true)
    (hc : collectMHypB s.P s.view s.cfg = true) (hcfg : s.cfg = cfgK)
    (ho : k1EnvRun (fun r => opTypesR 300 r) 300 300 s = true) :
    ∃ p : FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.e = s.e ∧ K1Pre p ∧
      OpTypes p.E p.B := by
  unfold k1EnvCheck at h
  unfold k1EnvRun at ho
  split at h
  · rename_i r hr
    rw [hr] at ho
    obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r
    have hS := machineSrc_of_checks ⟨p, hP, hv, hcf, hl, he, hH⟩ h
    refine ⟨p, hP, hv, hcf, he, ⟨hH, by rw [hcf, hcfg]; rfl, hS, ?_⟩, opTypes_of_B ho⟩
    rw [hP, hv, hcf]
    exact collectMHyp_iff.1 hc
  · cases h

set_option maxHeartbeats 0 in
/-- The check of `OpTypes` on the program of `k1nvCases 3` (kernel). -/
theorem casesOpRun : k1EnvRun (fun r => opTypesR 300 r) 300 300 casesS = true := by
  decide +kernel

/-- **`OpTypes` at a program that binds `Nat.beq` and `Nat.sub`** (decision 8): the program
of `k1nvCases 3` has K1-NV's precondition, the `casesOn` shape, the types of decision 8, and a
successful compilation by the pinned `frontM` with `WfLB`. -/
theorem k1nvOp_cases :
    ∃ p q, K1Pre p ∧ PreDefsOKC p.E p.B p.view p.cfg p.P ∧ OpTypes p.E p.B ∧ p.e = eCases ∧
      frontM p = .ok q ∧ WfLB q := by
  obtain ⟨p, hP, hv, hc, he, hpre, hop⟩ :=
    k1PreOp_of_checks casesEnvB casesCollectB rfl casesOpRun
  obtain ⟨q, hq, hwq⟩ := wfRun_of_B casesWfDB
  exact ⟨p, q, hpre, ⟨hpre.1.hpre, hP ▸ casesShapeOK_of_B casesShapeB'⟩, hop, he,
    by rw [frontM_eq, hv, hc, he]; exact hq, hwq⟩

end EraseProof.Machine.Iface2
