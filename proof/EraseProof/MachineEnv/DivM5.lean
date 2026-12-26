import EraseProof.Machine.Iface2.OpTypes
import EraseProof.Machine.NV.Split
import EraseProof.MachineEnv.Assembly

/-!
# Environment checks from a generated environment

`GenOn s E hE B`: `frontGen` succeeds on the source `s`, and the checks of its environment have
their values on `E`, `B`. From `GenOn`, `k1EnvCheck_of_gen` gives `k1EnvCheck`,
`k1EnvRun_of_gen` a check `k1EnvRun`, and `opTypes_of_gen` the check of the operations' types. The
lemmas are stated for an arbitrary source, so that the kernel does not evaluate the program again.

Counterpart: none.
-/

open Lean Erasure EraseProof EraseProof.ProgModel.Gen
open Middle.FrontProg.Closed EraseProof.Machine.NV
open Metalean (EnvWF Env Sigs)

namespace EraseProof.MachineEnv.DivM

/-! ## Compositions -/

/-- `frontGen` succeeds at `s`, and the checks of its environment have their values on `E`, `B`. -/
def GenOn (s : FrontSrc) {ζ : Sigs} (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Prop :=
  ∃ r : FrontOK s, frontGen 300 300 s = .ok r ∧
    ∀ F : (ζ : Sigs) → (E : Env ζ) → EnvWF E → Binds ζ → Bool,
      F r.1.ζ r.1.E r.2.2.2.2.2.2.hwf r.1.B = F ζ E hE B

variable {s : FrontSrc} {ζ : Sigs} {E : Env ζ} {hE : EnvWF E} {B : Binds ζ}

theorem k1EnvCheck_of_gen (hg : GenOn s E hE B)
    (h₁ : (machineSigmaB s.view s.cfg s.P && natBindsB B && boolBindsB B && boolNPB E B) = true)
    (h₂ : kernelOpsB 300 E hE B = true) (h₃ : foChecksB 300 E hE B = true) :
    k1EnvCheck 300 300 300 s = true := by
  obtain ⟨r, hr, hF⟩ := hg
  unfold k1EnvCheck
  rw [hr]
  show k1EnvB 300 r = true
  obtain ⟨hP, hv, hc, -⟩ := r.2
  have h := hF fun _ E hE B => machineSigmaB s.view s.cfg s.P && natBindsB B && boolBindsB B &&
    boolNPB E B && kernelOpsB 300 E hE B && foChecksB 300 E hE B
  unfold k1EnvB
  rw [hP, hv, hc]
  refine h.trans ?_
  simp only [h₁, h₂, h₃, Bool.and_self]

/-- A check `f` of the generated environment, from its value `F` on `E`, `B`. -/
theorem k1EnvRun_of_gen (hg : GenOn s E hE B) (f : ∀ {s : FrontSrc}, FrontOK s → Bool)
    (F : (ζ : Sigs) → (E : Env ζ) → EnvWF E → Binds ζ → Bool)
    (hf : ∀ r : FrontOK s, f r = F r.1.ζ r.1.E r.2.2.2.2.2.2.hwf r.1.B) (h : F ζ E hE B = true) :
    k1EnvRun f 300 300 s = true := by
  obtain ⟨r, hr, hF⟩ := hg
  unfold k1EnvRun
  rw [hr]
  exact (hf r).trans ((hF F).trans h)

theorem opTypes_of_gen (hg : GenOn s E hE B)
    (h : EraseProof.Machine.Iface2.opTypesB 300 E hE B = true) :
    k1EnvRun (fun r => EraseProof.Machine.Iface2.opTypesR 300 r) 300 300 s = true :=
  k1EnvRun_of_gen hg _ (fun _ E hE B => EraseProof.Machine.Iface2.opTypesB 300 E hE B)
    (fun _ => rfl) h

end EraseProof.MachineEnv.DivM
