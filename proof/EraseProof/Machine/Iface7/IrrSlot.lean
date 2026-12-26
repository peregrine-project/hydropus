import EraseProof.Machine.CollectM

/-!
# The configuration keeps the irrelevant constructor arguments

`irr_of_collect`: a successful run of `collectDepsMachine` whose closure holds an inductive (the
closure always holds `Bool`, a root of `natMachineDeps`) is at `remove_irrel_constr_args = false`:
under that option the fragment test rejects every closure with an inductive. Several
theorems on the traversal, such as `noLimbsProg_of_erase`, have this value of the option as a
hypothesis.

Counterpart: none.
-/

open Lean Erasure EraseProof

namespace EraseProof.Machine.Iface7

/-- **`collectDepsMachine` succeeds only at `remove_irrel_constr_args = false`** when its closure
holds an inductive. Counterpart: none. -/
theorem irr_of_collect {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr}
    {decls : List ConstantInfo} (h : collectDepsMachine view cfg e = .ok decls)
    {iv : InductiveVal} (hiv : ConstantInfo.inductInfo iv ∈ decls) :
    cfg.remove_irrel_constr_args = false := by
  cases hr : cfg.remove_irrel_constr_args with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨cs₀, cases₀, hcs₀, hcl₀, -⟩ := collectDepsMachine_ok h
    unfold collectDepsMachine at h
    dsimp only at h
    split at h
    · obtain ⟨cs, hcs, h⟩ := OracleWhnf.ok_of_bind h
      split at h
      · cases h
      · obtain ⟨⟨ds, cases⟩, hcl, h⟩ := OracleWhnf.ok_of_bind h
        have hcs_eq : cs = cs₀ := Except.ok.inj (hcs.symm.trans hcs₀)
        rw [hcs_eq, hcl₀] at hcl
        have hds : ds = decls := (congrArg Prod.fst (Except.ok.inj hcl)).symm
        rw [hds] at h
        dsimp only at h
        cases he : eliminatedUndecided decls cases with
        | some n => rw [he] at h; cases h
        | none =>
          rw [he] at h
          dsimp only at h
          split at h
          · cases h
          · rename_i hnone
            have hf : (decls.find? (· matches .inductInfo _)).isSome := by
              rw [List.find?_isSome]; exact ⟨_, hiv, rfl⟩
            obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hf
            have hp := List.find?_some hci
            cases ci with
            | inductInfo iv' => exact hnone iv' hci
            | _ => simp at hp
    · obtain ⟨_, h1, -⟩ := OracleWhnf.ok_of_bind h
      cases h1

end EraseProof.Machine.Iface7
