import PureVeir.Proof.Used.End

/-!
# The memories from which the end theorems start a run

* `FromStart M μ`: `μ` is VeIR's own start memory of the module `M` at some heap limit (`MemoryState.ofModule`), or any memory with three properties:
  `HeapInv` (the objects lie below `2^64`, none with a positive size at address 0, and each symbol has an object), `GlobalsOK` (the object of a symbol is no stack object, and no two
  symbols have one address), and `NLA` (no stack object of a frame that has ended is alive).
* `FromStartIn K M μ`: the same for a module that is a part with the names `K`: in the second case the memory has only symbols of `K`.

The first case is stated apart because VeIR's own start has the three properties only if the module lies below `2^64` (`FromStart.facts`), which the conclusions do not say. The second
case covers a start with other addresses, other objects or other names of the symbols, and the memory after an earlier call.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Used

namespace Middle.Inline

variable {ctx : WfIRContext OpCode}

/-- **A memory to start from**: VeIR's own for this module, or any memory with the three invariants. -/
def FromStart (M : ModuleEnv ctx) (μ : MemoryState) : Prop :=
  (∃ l, μ = MemoryState.ofModule M l) ∨ (HeapInv μ ∧ GlobalsOK μ ∧ NLA μ)

/-- `FromStart` for a module that is a part with the names `K`. -/
def FromStartIn (K : List ByteArray) (M : ModuleEnv ctx) (μ : MemoryState) : Prop :=
  (∃ l, μ = MemoryState.ofModule M l) ∨ (HeapInv μ ∧ GlobalsOK μ ∧ NLA μ ∧ GIn K μ)

theorem FromStart.own (M : ModuleEnv ctx) (l : Nat) : FromStart M (MemoryState.ofModule M l) := .inl ⟨l, rfl⟩

theorem FromStartIn.own (K : List ByteArray) (M : ModuleEnv ctx) (l : Nat) : FromStartIn K M (MemoryState.ofModule M l) := .inl ⟨l, rfl⟩

theorem FromStart.facts {M : ModuleEnv ctx} {μ : MemoryState} (h : FromStart M μ) (hb : ∀ l, (MemoryState.ofModule M l).nextBase < 2 ^ 64) :
    HeapInv μ ∧ GlobalsOK μ ∧ NLA μ := by
  rcases h with ⟨l, rfl⟩ | h
  · exact ⟨(ofModule_ok M l (hb l)).1, (ofModule_ok M l (hb l)).2, nla_ofModule M l⟩
  · exact h

theorem FromStartIn.facts {K : List ByteArray} {M : ModuleEnv ctx} {μ : MemoryState} (h : FromStartIn K M μ) (hb : ∀ l, (MemoryState.ofModule M l).nextBase < 2 ^ 64)
    (hK : onlyB K M = true) : HeapInv μ ∧ GlobalsOK μ ∧ NLA μ ∧ GIn K μ := by
  rcases h with ⟨l, rfl⟩ | h
  · exact ⟨(ofModule_ok M l (hb l)).1, (ofModule_ok M l (hb l)).2, nla_ofModule M l, gin_ofModule hK l⟩
  · exact h

end Middle.Inline
