import Middle.ComposeK.Iface15.Runs
import Middle.Feat.TypOnce.RunFront
import Middle.Feat.TypOnce.RunBack
import NaturalModel.Norm.Norm2WhnfX

/-!
# The compilation of a program in separate kernel evaluations

`runKE n₀ s` evaluates K1, the expansion of the operations, the λ□ passes, the guards, pass B and the
λpure passes in one kernel evaluation. `runKE_of_parts` cuts it at two λ□ programs `L₁` (after K1 and the
expansion) and `L₂` (after the λ□ passes); `runBack_of` cuts the checks after pass B in three, and the name
condition is checked on number codes (`NamesCode.lean`). So the parts are separate modules. The literals
`L₁`, `L₂`, the names and the codes are computed by `val_lit`. The parts are defined in `RunFront.lean` and
`RunBack.lean`, which do not import the composed compiler.

Counterpart: none.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine EraseProof.Machine.NV
open Middle.ComposeK Middle.ComposeK.Iface15 Middle.EtaOps
open Middle.FrontProg.Closed
open Middle.M4 Middle.Known.Wf Middle.Uncurry.Wf Middle.Dead.Wf Middle.Glob.Wf

namespace Middle.Feat.TypOnce

/-- **`runKE` succeeds when its parts do**: K1 with the expansion, the λ□ passes, the guard of pass B,
pass B with the chain guard. -/
theorem runKE_of_parts {n₀ : Nat} {s : FrontSrc} {L₁ L₂ : LProg} (h₁ : runFront s = some L₁)
    (h₂ : Middle.Unrec.boxProg n₀ L₁ = some L₂) (hg : LcnfProof.PassB.N.WfB.wfE3B L₂ = true)
    (hb : runBack L₂ = true) : (runKE n₀ s).isSome = true := by
  unfold runFront at h₁
  unfold runBack runB1 at hb
  rcases hL : frontMDOf s.view s.cfg s.e with e | L
  · rw [hL] at h₁; cases h₁
  · rw [hL] at h₁
    cases h₁
    rcases hp : passBCompile L₂ with e | ds
    · rw [hp] at hb; cases hb
    · rw [hp] at hb
      have ht : (tailK4 n₀).compile (etaOps L) = .ok (Middle.M4.m4Ds ds) := by
        refine PassI.comp_compile_ok.mpr ⟨ds, PassI.comp_compile_ok.mpr ⟨ds,
          PassI.comp_compile_ok.mpr ⟨L₂, PassI.comp_compile_ok.mpr ⟨L₂, ?_, ?_⟩, hp⟩, ?_⟩, rfl⟩
        · exact (Middle.Red.boxCompile_off _ _).trans (Middle.Unrec.boxCompile_of h₂)
        · show LcnfProof.PassB.N.WfB.guardCompile L₂ = .ok L₂
          simp [LcnfProof.PassB.N.WfB.guardCompile, hg]
        · show chainGuardCompile ds = .ok ds
          have hb' : chainChecksB ds = true := hb
          simp [chainGuardCompile, hb']
      unfold runKE
      rw [hL]
      simp only [ht, Option.isSome_some]

end Middle.Feat.TypOnce
