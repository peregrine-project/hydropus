import Middle.Inline.Hyd.SinkSim
import Middle.Inline.Pass.Basic

/-!
# The pass `sink`

A value is computed only on the paths that use it (`Hyd/SinkDefs.lean`). The pass has a simulation of its own (`Sink.sk_all`). It comes **after** the optimiser: before it, a value that
has moved into the branches makes them larger, and small join points and functions are then no longer copied. It does not keep divergence (`Hyd/SinkCex.lean`).
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure
open Middle.M4 (progP natPrimsB_num PB)

namespace Middle.Inline.Passes

/-- Values computed only on the paths that use them, one step: `Sink.sk_all` relates the values of `main`, and the calls of related closures. -/
theorem keeps_sink1 (K : Keep) (ds : Ds) : Keeps ds (Hyd.Sink.sink1 K ds) := by
  refine SimBy.keeps (R := Hyd.Sink.W (progP PB (Hyd.Sink.sink1 K ds)))
    ⟨fun k v h => ?_, fun k _ _ _ _ _ hf hx h => ?_, .num, fun _ _ h => by cases h; rfl⟩
  · unfold evalDecl at h
    split at h
    · rename_i d hd
      have hd' : (progP PB (Hyd.Sink.sink1 K ds)).decl? LcnfProof.PassB.mainName = some (Hyd.Sink.skDecl K d) := by
        rw [Hyd.Sink.decl?_sk, hd]; rfl
      split at h
      · rename_i b hb
        have hb' : (Hyd.Sink.skDecl K d).value = .code (Hyd.Sink.skC (!K.contains d.name) List.nil b) := by
          simp [Hyd.Sink.skDecl, hb]
        split at h
        · rename_i hp
          have hp' : (Hyd.Sink.skDecl K d).params.isEmpty = true := hp
          obtain ⟨v', ⟨m, h1⟩, h2⟩ := (Hyd.Sink.sk_all natPrimsB_num k).1 List.nil b _ _ _ h Hyd.Sink.ER.nil
          exact ⟨m, v', by simp only [evalDecl, hd', hb', hp', ite_true]; exact h1, h2⟩
        · rename_i hp
          have hp' : ¬ (Hyd.Sink.skDecl K d).params.isEmpty = true := hp
          cases h
          exact ⟨1, _, by simp only [evalDecl, hd', hb']; rw [ite_eq_right hp'], .pap .nil⟩
      · cases h
    · cases h
  · obtain ⟨v', ⟨m, h1⟩, h2⟩ := (Hyd.Sink.sk_all natPrimsB_num k).2.2.2 _ _ _ _ _ h hf (.cons hx .nil)
    exact ⟨m, v', h1, h2⟩

theorem keeps_sinkDs (K : Keep) : ∀ (r : Nat) (ds : Ds), Keeps ds (Hyd.Sink.sinkDs K r ds)
  | 0, ds => .refl ds
  | r + 1, ds => by
    unfold Hyd.Sink.sinkDs
    split
    · exact (keeps_sink1 K ds).trans (keeps_sinkDs K r _)
    · exact .refl ds

theorem sinkDs_size (K : Keep) : ∀ (r : Nat) (ds : Ds), (Hyd.Sink.sinkDs K r ds).size = ds.size
  | 0, _ => rfl
  | r + 1, ds => by
    unfold Hyd.Sink.sinkDs
    split
    · exact (sinkDs_size K r _).trans (by simp [Hyd.Sink.sink1])
    · rfl

/-- **The pass `sink`.** -/
def sink : Pass :=
  .pure "sink" "A value is computed only on the paths that use it." (fun K => Hyd.Sink.sinkDs K 8) (fun K => keeps_sinkDs K 8)
    (size := fun K ds => by simp [sinkDs_size, Grow.at])

end Middle.Inline.Passes
