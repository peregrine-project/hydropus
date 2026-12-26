import LcnfProof.PassBN.Prog3
import LcnfProof.PassBN.SimNat
import Asm.Instances

/-!
# The λ□env value of an encoded number

A number `n` is encoded in λ□ by the term `enc n`: a primitive integer when `n` is small, and
otherwise a λ whose body applies its variable to the limbs of `n`. `encV n` is the corresponding
λ□env value. This file proves that `encV n` denotes `enc n` (`reprG_encV`), in the sense of the
relation `ReprG` of `PassB5/GuardedRepr0.lean`.
-/

open Lean EraseProof LcnfProof.LBEnv LcnfProof.Impure LcnfProof.PassB AsmNat

namespace LcnfProof.PassB.N

/-- λ□env with realised `Nat` axioms, under `PassB.N.ApplyV`. -/
abbrev envStrN (lenv : GlobalDeclarations) : AppStr.{0} where
  V := EVal
  app := ApplyV lenv

/-- Every application of λ□env is simulated (the hypotheses as `passB_correct3` derives them). -/
theorem appOut_of_passB {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) (hin : inputCheck lenv t = true) :
    ∀ {vf va v : EVal}, ApplyV lenv vf va v →
      AppOut lenv (progOfDecls out.decls) (originOf out) vf va v := by
  have HP := progHyp_of_passB hout hin
  obtain ⟨s, hs, rfl⟩ := passBOut_inv hout
  obtain ⟨-, H, HK, -⟩ := progCheck_codeHyp hs HP.check HP.wrap
  intro vf va v h
  exact sim_applyV' H HK HP.lamCode HP.fixCode h

/-- **Morphism (b) with `Nat` primitives.** -/
def morBN {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) (hin : inputCheck lenv t = true) :
    AppMor (envStrN lenv) (AsmF.pureStr (progOfDecls out.decls)) where
  γ := W lenv (originOf out)
  compat {_ f' _ a' _} hf ha h :=
    let ⟨n, w, hw, hW⟩ := appOut_of_passB hout hin h f' a' hf ha
    ⟨w, ⟨n, hw⟩, hW⟩

/-- **`Dom` contains the encodings**: `encV n` is represented by `num n`. -/
theorem morBN_dom_encV {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) (hin : inputCheck lenv t = true) (n : Nat) :
    (morBN hout hin).Dom (encV n) :=
  ⟨.num n, W.num (decV_encV n)⟩

/-- On an encoding, `γ` is the number. -/
theorem morBN_γ_encV {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    {hout : passBOut lenv t = .ok out} {hin : inputCheck lenv t = true} {n : Nat} {w : IVal} :
    (morBN hout hin).γ (encV n) w ↔ w = .num n :=
  ⟨fun h => W_decV h (decV_encV n), fun h => h ▸ W.num (decV_encV n)⟩

/-- The results of the operations are in `Dom` when their constructors are declared. -/
theorem morBN_dom_resV {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) (hin : inputCheck lenv t = true) {r : NatRes}
    (h : ResOK lenv r) : (morBN hout hin).Dom (resV r) :=
  ⟨natResI r, W_resV h⟩

/-! ## `encV` represents `enc` -/

theorem closedn_mkApps_prims (k : Nat) (h : LBTerm) (ds : List Nat) (hh : closedn k h = true) :
    closedn k (mkApps h (ds.map primN)) = true := by
  induction ds generalizing h with
  | nil => simpa [mkApps] using hh
  | cons d ds ih =>
    simp only [List.map_cons, mkApps]
    exact ih _ (by simp [closedn, hh, primN])

theorem wfix_mkApps_prims (h : LBTerm) (ds : List Nat) (hh : G0.wfix h = true) :
    G0.wfix (mkApps h (ds.map primN)) = true := by
  induction ds generalizing h with
  | nil => simpa [mkApps] using hh
  | cons d ds ih =>
    simp only [List.map_cons, mkApps]
    exact ih _ (by simp [G0.wfix, hh, primN])

/-- **`encV n` represents `enc n`** (`G0.ReprG`). -/
theorem reprG_encV (n : Nat) : G0.ReprG (encV n) (enc n) := by
  unfold encV enc
  split
  · exact .prim _
  · have := G0.ReprG.clos (ρ := []) (ts := []) (na := limbBinder)
      (b := mkApps (.bvar 0) ((limbs n).map primN)) .nil
      (closedn_mkApps_prims 1 _ _ (by simp [closedn]))
      (wfix_mkApps_prims _ _ (by simp [G0.wfix]))
    simpa [limbVal, NaturalModel.LBEvalFuel.substlAt] using this

end LcnfProof.PassB.N
