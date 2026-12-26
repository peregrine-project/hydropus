import Middle.InstSpec.Redirect
import EraseProof.Machine.Trav.M.NoLimbsT
import EraseProof.Machine.Iface3.SatSubst
import EraseProof.Machine.Iface6.NoLimbsRun
import EraseProof.Machine.Iface6.CtorZSNR

/-!
# Facts about `Nat` and the kernames in the closure

The closure is the list of declarations that the erased program needs. `CoreEnvM`, `NatCasesEnvM`
and `NatEnvM` are the assumptions on it and on the environment.

* `hnatC_of`: a constructor of `Nat` in the closure is `Nat.zero` or `Nat.succ`.
* `hz0_of`, `hs1_of`: `Nat.zero` has no field and `Nat.succ` has one; `Nat` has no parameter.
* `knNotBlock_natRec`, `knNotBlock_natAx`: the kernames of `Nat.rec` and of the four operations of
  `natAxNames` are not names of inductive blocks.
* `axDeclOKM_of`: `AxDeclOKM` from its part about the declarations of these operations.

Counterpart: none (the machine encoding of `Nat`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5 EraseProof.Machine.Iface3
  EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- **A constructor of `Nat` in the closure is `Nat.zero` or `Nat.succ`**: its inductive is in the
closure (`CoreEnvM.deps`) and lists it (`SimInd.ctor_block`), and the closure's `Nat` has these two
constructors (`NatCasesEnvM.natInd`). Counterpart: none. -/
theorem hnatC_of (hG : CoreEnvM E B P decls view cfg) (hNE : NatCasesEnvM decls) :
    ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ := by
  intro c cv hc hN
  have hcP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hc
  obtain ⟨ι₀, ζ₀, E₀, B₀, η₀, lps₀, Is, Cs, Rs, orders, s₀, k₀, hblk, hcv, hIs⟩ :=
    SrcProof.ctor_mem_block hG.prog (findDecl_eq_some hcP).1
  have hfI := CasesWhred.findDecl_of_nodup hG.prog.fresh hIs
  obtain ⟨-, -, hind, -⟩ := hblk.ctor s₀ k₀
  rw [CasesWhred.name_inductInfo, ← hind, ← hcv] at hfI
  obtain ⟨-, -, -, hcl, -⟩ := hG.deps _ (findDecl_eq_some hc).1
  obtain ⟨ci₁, hci₁⟩ := Option.isSome_iff_exists.mp (hcl cv rfl)
  have h1 := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hci₁
  rw [hfI] at h1
  cases h1
  obtain ⟨hpos, -⟩ := SimInd.ctor_block (σ := evalEnvOf view cfg decls) hG.prog hG.sub hc hci₁
  rw [hN] at hci₁
  obtain ⟨hctors, -, -⟩ := hNE.natInd _ hci₁
  rw [hctors] at hpos
  have hm := List.mem_of_getElem? hpos
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h
  · exact .inl h
  · exact .inr h

/-- **The premise `hkd` of the assembly from `KernameInj`**, when `Nat.rec` is in the closure: a
constant whose kername is that of `Nat.rec` is `Nat.rec`. Counterpart: none. -/
theorem hkd_of (hinj : KernameInj decls) (hrec : (findDecl decls ``Nat.rec).isSome) :
    ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec :=
  fun c _ hc hne heq => hne (hinj c ``Nat.rec (by rw [hc]; rfl) hrec heq)

/-- **`Nat.zero` has no parameter and no field**, from `CoreEnvM` and `NatEnvM`: it is the
constructor of `Nat`'s signature with no field (`ProgEnv.lookup_ctor`). Counterpart: none. -/
theorem hz0_of (hG : CoreEnvM E B P decls view cfg) (hNv : NatEnvM E B) :
    ∀ cv, findDecl decls ``Nat.zero = some (.ctorInfo cv) → cv.numParams + cv.numFields = 0 := by
  intro cv hc
  have hcP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hc
  obtain ⟨ι, η, s, k, o, hB, -, hnp, hnf, -, -⟩ := hG.prog.lookup_ctor hcP
  obtain ⟨ηNat, o₀, o₁, -, hBz, -⟩ := hNv.binds
  rw [hBz] at hB
  cases hB
  rw [hnp, hnf]
  rfl

/-- **`Nat.succ` has one argument**, from `CoreEnvM` and `NatEnvM`: it is the
constructor of `Nat`'s signature with one (recursive) field. Counterpart: none. -/
theorem hs1_of (hG : CoreEnvM E B P decls view cfg) (hNv : NatEnvM E B) :
    ∀ cv, findDecl decls ``Nat.succ = some (.ctorInfo cv) → cv.numParams + cv.numFields = 1 := by
  intro cv hc
  have hcP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hc
  obtain ⟨ι, η, s, k, o, hB, -, hnp, hnf, -, -⟩ := hG.prog.lookup_ctor hcP
  obtain ⟨ηNat, o₀, o₁, -, -, hBs⟩ := hNv.binds
  rw [hBs] at hB
  cases hB
  rw [hnp, hnf]
  rfl

/-- **The premise `hdec` of the assembly from `DecDeclM`**: `Decidable` is an inductive of
`decls`, since its `IndIdOf` is defined. Counterpart: none. -/
theorem hdec_of (hdd : EraseProof.Machine.Trav.DecDeclM (evalEnvOf view cfg decls)) :
    ∃ iv, findDecl decls ``Decidable = some (.inductInfo iv) := by
  obtain ⟨h, -⟩ := hdd
  unfold IndIdOf at h
  split at h
  · rename_i iv hiv
    exact ⟨iv, hiv⟩
  · cases h

/-- **The kername of `Nat.rec` is no block name**: it has the module path of `Nat`, and
a block's kername is a root kername (`mutualBlockKername`). Counterpart: none. -/
theorem knNotBlock_natRec (σ : EvalEnv) : KnNotBlock σ ``Nat.rec := by
  intro iv _ h
  have hmp := congrArg Kername.mp h
  have hb : (blockKername iv).mp = .MPfile [] := rfl
  rw [hb] at hmp
  revert hmp
  decide

/-- **The four axioms' names are no block names**: their kernames have the module path of `Nat`.
Counterpart: none. -/
theorem knNotBlock_natAx (σ : EvalEnv) : ∀ n ∈ natAxNames, KnNotBlock σ n := by
  intro n hn iv _ h
  have hmp := congrArg Kername.mp h
  have hb : (blockKername iv).mp = .MPfile [] := rfl
  rw [hb] at hmp
  simp only [natAxNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> revert hmp <;> decide

/-- **`AxDeclOKM` without its `KnNotBlock` part** (`knNotBlock_natAx`). Counterpart: none. -/
theorem axDeclOKM_of {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    (h : ∀ n ∈ natAxNames, ∃ ci, findDecl σ.decls n = some ci ∧ ErasesDeclM E B σ ci ⟨none⟩) :
    AxDeclOKM E B σ := fun n hn => by
  obtain ⟨ci, hc, he⟩ := h n hn
  exact ⟨ci, hc, he, knNotBlock_natAx σ n hn⟩

end

end EraseProof.Machine.Iface6
