import Asm.Nat.RecRun
import Asm.Nat.NatEnvInst

/-!
# The eraser's results at Metalean's `Nat`

The code-level realisation `CompR ρ RNat anat (natEl n) t` and the realisation
at Metalean's `Nat`, `CompFR ρ RNat natZ (nm n) t` (the denotation of `Nat` in `EN`,
`adenR_ind_N`), are the same statement (`compR_iff_compFR`). So the programs the eraser emits for
`MExp` and `Nat.casesOn` realise their values at Metalean's `Nat` (`erasePure_mexp_realisesZ`,
`erasePure_casesV_realisesZ`).
-/

namespace AsmNat

open Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem NaturalModel.Asm
open NaturalModel.SetModel.Real
open LcnfProof.Sim (Realizer)
open Erasure (EnvView ErasureConfig)

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

theorem nm_inj {m n : Nat} (h : nm.{u} m = nm n) : m = n := by
  have := congrArg natOf h
  simpa only [nm, natOf_numeral] using this

theorem relZ_natZ_nm (n : Nat) (w : LBTerm) : RelZ natZ.{u} (nm n) w ↔ w = enc n := by
  rw [relZ_natZ]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [nm_inj hm]
  · rintro rfl
    exact ⟨n, rfl, rfl⟩

/-- **The code-level and the Metalean-level realisation of a numeral agree.** -/
theorem compR_iff_compFR (ρ : RParams) (n : Nat) (t : LBTerm) :
    CompR.{u} ρ RNat anat (natEl n) t ↔ CompFR.{u} ρ RNat natZ (nm n) t := by
  unfold CompR CompFR
  simp only [anat_rel, relZ_natZ_nm]

/-- **`MExp` at Metalean's `Nat`.** -/
theorem erasePure_mexp_realisesZ {view : EnvView} {cfg : ErasureConfig} {decls : List Lean.ConstantInfo}
    (hD : OracleDecls decls) (hN : NatCtorDecls ⟨decls, view⟩) (hcfg : cfg.nat = .machine)
    (hAdd : OpEmit ⟨decls, view⟩ cfg ``Nat.add ∧ view.inlineAttr? ``Nat.add = none)
    (e : MExp) (hf : e.toN.Frag) (hax : e.OpsAx decls) (hem : e.Emit ⟨decls, view⟩ cfg)
    (hfuel : e.need ≤ Erasure.travFuel) :
    ∃ lenv inl, Erasure.erasePure view cfg decls e.toExpr = .ok (.untyped lenv (some e.toN.toLB), inl) ∧
      ∀ ρ : RParams, ρ.lenv = lenv → CompFR.{u} ρ RNat natZ (nm e.toN.den) e.toN.toLB := by
  obtain ⟨lenv, inl, h, _, hr⟩ := erasePure_mexp_realises.{u} hD hN hcfg hAdd e hf hax hem hfuel
  exact ⟨lenv, inl, h, fun ρ hρ => (compR_iff_compFR ρ _ _).mp (hr ρ hρ)⟩

/-- **`Nat.casesOn` at Metalean's `Nat`.** -/
theorem erasePure_casesV_realisesZ {view : EnvView} {cfg : ErasureConfig} {decls : List Lean.ConstantInfo}
    (hD : OracleDecls decls) (hN : NatCtorDecls ⟨decls, view⟩) (hC : NatCasesDecls decls)
    (hBo : BoolCtorDecls ⟨decls, view⟩) (hcfg : cfg.nat = .machine)
    (hAdd : OpEmit ⟨decls, view⟩ cfg ``Nat.add ∧ view.inlineAttr? ``Nat.add = none)
    (hSub : OpEmit ⟨decls, view⟩ cfg ``Nat.sub ∧ view.inlineAttr? ``Nat.sub = none)
    (hSubT : OpTy decls ``Nat.sub nat2Ty)
    (hBeq : OpEmit ⟨decls, view⟩ cfg ``Nat.beq ∧ view.inlineAttr? ``Nat.beq = none)
    (hBeqT : OpTy decls ``Nat.beq cmpTy)
    (d z : MExp) (B : VExp) (hf : d.toN.Frag ∧ z.toN.Frag ∧ B.Frag)
    (hax : d.OpsAx decls ∧ z.OpsAx decls ∧ B.OpsAx decls)
    (hem : d.Emit ⟨decls, view⟩ cfg ∧ z.Emit ⟨decls, view⟩ cfg ∧ B.Emit ⟨decls, view⟩ cfg)
    (hfuel : d.need + 4 ≤ Erasure.travFuel ∧ z.need + 5 ≤ Erasure.travFuel ∧ B.need + 9 ≤ Erasure.travFuel) :
    ∃ lenv inl, Erasure.erasePure view cfg decls (casesE d.toExpr z.toExpr (lamM B.toExprB)) =
        .ok (.untyped lenv (some (casesTV d.toN.toLB z.toN.toLB B)), inl) ∧
      ∀ ρ : RParams, ρ.lenv = lenv → ρ.fl.with_constructor_as_block = false →
        CompFR.{u} ρ RNat natZ (nm (casesDenV d.toN.den z.toN.den B)) (casesTV d.toN.toLB z.toN.toLB B) := by
  obtain ⟨lenv, inl, h, _, hr⟩ := erasePure_casesV_realises.{u} hD hN hC hBo hcfg hAdd hSub hSubT hBeq
    hBeqT d z B hf hax hem hfuel
  exact ⟨lenv, inl, h, fun ρ hρ hb => (compR_iff_compFR ρ _ _).mp (hr ρ hρ hb)⟩

end AsmNat
