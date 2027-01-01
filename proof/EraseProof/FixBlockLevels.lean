import EraseProof.FixBlock
import EraseProof.Bridge.Levels

/-!
# Blocks of functions under level instantiation

`FixBlockC.instLC`, `FixBlock.instL`: a block at the instantiated levels; the λ□ fixpoint is the same (`fixDefs_instL`).
-/

open Lean Erasure

namespace EraseProof

section
variable {ζ : Metalean.Sigs} {ℓ ℓ' : Nat}

/-- A member at instantiated levels: its translation changes. -/
def FixMember.instL (ls : Fin ℓ → Metalean.Level ℓ') (m : FixMember ζ ℓ) : FixMember ζ ℓ' :=
  ⟨m.name, m.x, m.pre, m.t{ls}, m.b⟩

theorem fixCtx_instL (ls : Fin ℓ → Metalean.Level ℓ') (ms : List (FixMember ζ ℓ)) :
    fixCtx (ms.map (·.instL ls)) = (fixCtx ms).instL ls := by
  simp [fixCtx, MLCtx.instL, FixMember.instL, MLDecl.instL, Function.comp_def]

theorem fixDefs_instL (ls : Fin ℓ → Metalean.Level ℓ') (ms : List (FixMember ζ ℓ)) :
    fixDefs (ms.map (·.instL ls)) = fixDefs ms := by
  simp [fixDefs, FixMember.instL, Function.comp_def]

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps lvls : List Name} {σ : EvalEnv} {us : List Level}

/-- The members of a block at instantiated levels. -/
theorem FixBlockC.instLC {lps' : List Name} {ms : List (FixMember ζ lps'.length)} {vs : List Level}
    {ls : Fin lps'.length → Metalean.Level lps.length} (h : FixBlockC E B lps' σ lvls us ms)
    (hvs : TrLevels lps vs lps'.length = some ls) :
    FixBlockC E B lps σ lvls (us.map (Pure.instLevel lps' vs)) (ms.map (·.instL ls)) where
  names := by simpa [FixMember.instL, Function.comp_def] using h.names
  vars := by simpa [FixMember.instL, Function.comp_def] using h.vars
  decl _ hm := by obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.1 hm; exact h.decl m₀ hm₀
  at_ _ hm _ hm' := by
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.1 hm
    obtain ⟨m₁, hm₁, rfl⟩ := List.mem_map.1 hm'
    exact h.at_ m₀ hm₀ m₁ hm₁
  tr _ hm := by obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.1 hm; exact h.tr m₀ hm₀
  trC _ hm := by
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.1 hm
    simpa [MLCtx.instL, Pure.instLevels, FixMember.instL] using (h.trC m₀ hm₀).instL hvs
  multi := by
    refine h.multi.imp (by simp) fun h' _ hm => ?_
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.1 hm
    exact h' m₀ hm₀

/-- The members of a block at instantiated levels. -/
theorem FixBlock.instL {lps' : List Name} {ms : List (FixMember ζ lps'.length)} {vs : List Level}
    {ls : Fin lps'.length → Metalean.Level lps.length} (h : FixBlock E B lps' σ lvls us ms)
    (hvs : TrLevels lps vs lps'.length = some ls) :
    FixBlock E B lps σ lvls (us.map (Pure.instLevel lps' vs)) (ms.map (·.instL ls)) :=
  ⟨h.toFixBlockC.instLC hvs, by
    refine h.noSplit.imp (by simp) fun h' _ hm => ?_
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.1 hm
    exact h' m₀ hm₀⟩

end

end EraseProof
