import EraseProof.Machine.Iface7.DecOp

/-!
# Facts about `Bool`, `Nat.beq` and `Nat.sub` in the closure

The erasure theorem asks some facts of the closure that follow from facts about the whole program
(`MachineSrc`) and from the closure being a sub-environment of the program.

* `boolDecl_of_sub`: `BoolDecl` of the closure from `BoolDecl` of the program, when `Bool`,
  `Bool.false` and `Bool.true` are in the closure.
* `natCasesOps_of`: `Nat.beq` and `Nat.sub` are plain constants of the closure (no `casesOn`,
  constructor, quotient constant or recursor).

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

/-- **`BoolDecl` of the closure from `BoolDecl` of the program**: the closure is a
sub-environment of the program that holds `Bool`, `Bool.false` and `Bool.true`, and `BoolDecl`
reads only these three declarations. Counterpart: none. -/
theorem boolDecl_of_sub {view : EnvView} {cfg : ErasureConfig} {P decls : List ConstantInfo}
    (hsub : SubEnv decls P)
    (hin : ∀ n ∈ [``Bool, ``Bool.false, ``Bool.true], (findDecl decls n).isSome)
    (h : BoolDecl (evalEnvOf view cfg P)) : BoolDecl (evalEnvOf view cfg decls) := by
  have h1 := Extend.findDecl_agree hsub (hin ``Bool (by simp))
  have h2 := Extend.findDecl_agree hsub (hin ``Bool.false (by simp))
  have h3 := Extend.findDecl_agree hsub (hin ``Bool.true (by simp))
  obtain ⟨hid, hf, ht⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · unfold IndIdOf at hid ⊢
    simp only [evalEnvOf] at hid ⊢
    rw [h1]
    exact hid
  · simp only [evalEnvOf] at hf ⊢
    rw [h2]
    exact hf
  · simp only [evalEnvOf] at ht ⊢
    rw [h3]
    exact ht

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}

/-- **The operations `Nat.beq` and `Nat.sub` are plain constants of the closure** (the field
`ops` of `NatCasesEnvM`): their names are no `casesOn`, and a constructor, quotient or
recursor declaration would bind them to a special Metalean head (`ProgEnv.lookup_ctor`,
`lookup_quot`, `lookup_recr`), which the kernel table's constants do not have (`MachineSrc.tableNS`).
Counterpart: none. -/
theorem natCasesOps_of {P decls : List ConstantInfo} (henv : ProgEnv P ζ E B)
    (hsub : SubEnv decls P)
    (hNS : ∀ c op (bb : MBinding ζ), kernelOp? c = some op → B c = some bb → bb.isSpecial = false) :
    ∀ k ∈ [``Nat.beq, ``Nat.sub], casesInfo? decls k = none ∧ ctorArity? decls k = none ∧
      (∀ q, findConst decls k ≠ some (.quotInfo q)) ∧
      (∀ rv, findConst decls k ≠ some (.recInfo rv)) := by
  intro k hk
  have hop : ∃ op, kernelOp? k = some op := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨op, hop⟩ := hop
  have hcases : casesInfo? decls k = none := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> rfl
  refine ⟨hcases, ?_, fun q hq => ?_, fun rv hr => ?_⟩
  · unfold ctorArity?
    split
    · rename_i cv hcv
      obtain ⟨ι, η, s, k', o, hB, -⟩ := henv.lookup_ctor (Extend.findDecl_sub hsub hcv)
      have := hNS k op _ hop hB
      simp [MBinding.isSpecial] at this
    · rfl
  · obtain ⟨η, hB⟩ := henv.lookup_quot (Extend.findDecl_sub hsub hq)
    have := hNS k op _ hop hB
    simp [MBinding.isSpecial] at this
  · obtain ⟨ι, η, s, os, hB, -⟩ := henv.lookup_recr (Extend.findDecl_sub hsub hr)
    have := hNS k op _ hop hB
    simp [MBinding.isSpecial] at this

end

end EraseProof.Machine.Iface7
