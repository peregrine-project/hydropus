import Middle.ComposeK.Iface7.ClosureRoots
import EraseProof.Machine.Iface6.EnvFacts

/-!
# The premise `hax` from the closure and `MachineSrc`

`hax_of_src`: the premise `hax` of the bundles (the axioms `Nat.add`, `Nat.shiftLeft`,
`Nat.beq`, `Nat.sub` are declarations of the closure that erase to λ□ axioms): they are roots of
`collectDepsMachine` (`collectDepsMachine_natMachineDeps`), operations of the kernel table, which
`MachineSrc.table` (`TablePlain`) makes axiomatized in the program, hence in the closure (the
closure's declarations are the program's, `SubEnv`; `axiomatized` does not read the declaration
list); an axiomatized declaration erases to an axiom (`ErasesDeclM`'s first disjunct).

Counterpart: none.
-/

open Lean Erasure EraseProof Pipeline.Spec

namespace Middle.ComposeK.Iface7

/-- **`hax` from the closure and the kernel table.** Counterpart: none. -/
theorem hax_of_src {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {P decls : List ConstantInfo} {e : Lean.Expr}
    (hsub : SubEnv decls P) (htab : TablePlain (evalEnvOf view cfg P))
    (hcd : collectDepsMachine view cfg e = .ok decls) :
    ∀ n ∈ EraseProof.Machine.natAxNames, ∃ ci, findDecl (evalEnvOf view cfg decls).decls n = some ci ∧
      ErasesDeclM E B (evalEnvOf view cfg decls) ci ⟨none⟩ := by
  intro n hn
  have hin : n ∈ natMachineDeps := by
    simp only [EraseProof.Machine.natAxNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    simp only [natMachineDeps, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have hs := collectDepsMachine_natMachineDeps hcd n hin
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hs
  refine ⟨ci, hci, ?_⟩
  have hop : ∃ op, kernelOp? n = some op := by
    simp only [EraseProof.Machine.natAxNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨op, hop⟩ := hop
  have hP : findDecl P n = some ci := by
    rw [← Extend.findDecl_agree hsub hs]; exact hci
  have hax : axiomatized view cfg ci = true := (htab n op hop).ax ci hP
  unfold ErasesDeclM
  split
  · rfl
  · exact .inl ⟨hax, rfl⟩

end Middle.ComposeK.Iface7
