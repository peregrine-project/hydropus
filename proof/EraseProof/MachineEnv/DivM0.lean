import Middle.FrontProg.Closed.FrontCheck
import Middle.FrontProg.EnvLit.Checkpoint

/-!
# `frontGen` from a checkpoint literal

`mainB`: the check of `frontGen` on the main term. `frontGen_of_cLit`: when `buildEnv` on a program
matched a literal `L` and the other checks of `frontGen` hold on `L`, then `frontGen` succeeds, and
every check of the generated environment and name table has its value on `L`.

Counterpart: none.
-/

open Lean Elab Command
open Erasure EraseProof Middle.FrontProg.Closed Middle.FrontProg.EnvLit
open EraseProof.ProgModel.Gen
open Metalean (EnvWF Env Expr Sigs)

namespace EraseProof.MachineEnv.DivM

/-! ## `frontGen` from a checkpoint literal -/

/-- The checks of `frontGen` on the main term. -/
def mainB (k tk : Nat) {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (hE : EnvWF E) (e : Lean.Expr) : Bool :=
  match trAny E B hE k tk List.nil e with
  | none => false
  | some ⟨t, _⟩ => (EraseProof.ProgModel.SlowF.inferClosed
      (EraseProof.ProgModel.SlowW.recSel (k + 5 * litBound e)) hE t).toBool

/-- **`frontGen` from a checkpoint literal**: when `buildEnv` on the program matched the literal `L`, and
the other checks of `frontGen` hold on `L`, then `frontGen` succeeds, and every check of the generated
environment and name table has its value on `L`. Counterpart: none. -/
theorem frontGen_of_cLit {k tk : Nat} {s : FrontSrc} {L : CLit} {g : GEnv s.P}
    (hA : buildEnv k tk s.P.length s.P = .ok g) (hm : cMatch g L = true)
    (h : ProgEnv s.P L.ζ L.E L.B ∧ EnvWF L.E) (hv : viewNamesB s.view s.names = true)
    (hp : (preDefsCheck k tk L.E L.B h.2 s.view s.cfg s.P).toBool = true)
    (ht : mainB k tk L.E L.B h.2 s.e = true) :
    ∃ r : FrontOK s, frontGen k tk s = .ok r ∧
      ∀ F : (ζ : Sigs) → (E : Env ζ) → EnvWF E → Binds ζ → Bool,
        F r.1.ζ r.1.E r.2.2.2.2.2.2.hwf r.1.B = F L.ζ L.E h.2 L.B := by
  obtain rfl := GEnv.eq_cLit hm h
  unfold mainB at ht
  rcases hp' : preDefsCheck k tk L.E L.B h.2 s.view s.cfg s.P with e | ⟨⟨hpre⟩⟩
  · rw [hp'] at hp; cases hp
  rcases ht' : trAny L.E L.B h.2 k tk List.nil s.e with _ | ⟨t, htr⟩
  · rw [ht'] at ht; cases ht
  rw [ht'] at ht
  simp only at ht
  rcases hi : EraseProof.ProgModel.SlowF.inferClosed
    (EraseProof.ProgModel.SlowW.recSel (k + 5 * litBound s.e)) h.2 t with e | ⟨⟨hty⟩⟩
  · rw [hi] at ht; cases ht
  have key : frontGen k tk s = .ok ⟨⟨s.P, L.ζ, L.E, L.B, s.view, s.cfg, List.nil, s.e, t⟩,
      rfl, rfl, rfl, rfl, rfl, ⟨h.1, h.2, viewAgrees_of_B hv,
        PreDefsOK.toB ⟨hpre.1, fun P₁ ci P₀ pre h hp => hpre.2 P₁ ci P₀ pre h hp⟩ h.1, htr, hty⟩⟩ := by
    unfold frontGen
    rw [hA]
    simp only [CLit.genv, hv, hp', ht', hi, dite_true]
  exact ⟨_, key, fun _ => rfl⟩

end EraseProof.MachineEnv.DivM
