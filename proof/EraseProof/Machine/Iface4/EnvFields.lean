import EraseProof.Machine.Iface3.DepsSat

/-!
# The fields `lenvWfix` and `axNoBody` of `WfLB` for the λ□ environment

`EntriesMR E B σ lenv`
states that `ErasesDepsMR` reaches every constant entry of `lenv` with a body: each such entry
`(kn, cb)` is the entry `lookupConst` finds for `kn` (no entry is shadowed), and the λ□ constant
`kn` is related (by the rule `const`, an erasure of a collected declaration, or `natRec`, the
registered body of `Nat.rec`). Entries without body are exempt: they satisfy the two fields
trivially. Under `EntriesMR`:

* `lenvWfix_of_entriesMR`: the fixpoints of the stored bodies are guarded (`LenvWfix`);
* `axNoBody_of_entriesMRV`: the realised operations have no body (`AxNoBody`), if every declaration
  with a value that names a realised operation is axiomatized by the erasure configuration
  (`RealisedAxV`).

`EntriesMR` is a premise in this file. `EntriesL.lean` splits it into two parts.

Counterpart: MetaRocq's `erases_deps` (`MR E/Extract.v:306`) carried for the whole erased
environment by MetaRocq's `erase_global_deps` (`MR E/ErasureFunction.v:1602`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N Pipeline.Spec

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Iface3

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}

/-- **`ErasesDepsMR` reaches every constant entry with a body of the λ□ environment**: every
such entry is the one `lookupConst` finds for its kername, and the λ□ constant is related by
`ErasesDepsMR`. Counterpart: MetaRocq's `erases_deps` over the erased global environment (`MR E/Extract.v:306`). -/
def EntriesMR (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv) (lenv : GlobalDeclarations) :
    Prop :=
  ∀ d ∈ lenv, ∀ cb, d.2 = .constantDecl cb → cb.cst_body = none ∨
    lookupConst lenv d.1 = some cb ∧ ErasesDepsMR E B σ lenv (.const d.1)

theorem lookupConst_mem {lenv : GlobalDeclarations} {kn : Kername} {cb : ConstantBody}
    (h : lookupConst lenv kn = some cb) : ∃ d ∈ lenv, d.1 = kn ∧ d.2 = .constantDecl cb := by
  unfold lookupConst at h
  split at h
  · rename_i a hf
    cases h
    have hm := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    exact ⟨_, hm, StateLemmas.kername_eq_of_beq hk, rfl⟩
  · cases h

theorem EntriesMR.lookup {σ : EvalEnv} {lenv : GlobalDeclarations} (h : EntriesMR E B σ lenv)
    {kn : Kername} {cb : ConstantBody} (hl : lookupConst lenv kn = some cb) {b : LBTerm}
    (hb : cb.cst_body = some b) : ErasesDepsMR E B σ lenv (.const kn) := by
  obtain ⟨d, hd, rfl, hcd⟩ := lookupConst_mem hl
  rcases h d hd cb hcd with hn | h'
  · rw [hn] at hb; cases hb
  · exact h'.2

/-- **`WfLB.lenvWfix` at every entry** under `EntriesMR`. Counterpart: none. -/
theorem lenvWfix_of_entriesMR {σ : EvalEnv} {lenv : GlobalDeclarations}
    (h : EntriesMR E B σ lenv) : LcnfProof.LBEnv.G0.LenvWfix lenv :=
  fun _ _ _ hl hb => wfix0_of_erasesDepsMR_const (h.lookup hl hb) hl hb

/-- Every collected declaration with a value named by a realised operation (`natOpOf`) is
axiomatized by the erasure configuration. The condition does not ask this of declarations without
value, because these erase to no body; it would fail at the constructor `Nat.succ`, a realised
operation without value that is never axiomatized. Counterpart: none. -/
def RealisedAxV (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Prop :=
  ∀ ci ∈ decls, (natOpOf (toKername ci.name)).isSome = true →
    (ci.value? (allowOpaque := true)).isSome = true → axiomatized view cfg ci = true

theorem realisedAxV_of_realisedAx {view : EnvView} {cfg : ErasureConfig}
    {decls : List ConstantInfo} (h : RealisedAx view cfg decls) : RealisedAxV view cfg decls :=
  fun ci hci hn _ => h ci hci hn

/-- **A realised operation reached by `ErasesDepsMR` has no stored body** under `RealisedAxV`.
Counterpart: none. -/
theorem axNoBody_of_erasesDepsMR_constV {view : EnvView} {cfg : ErasureConfig}
    {decls : List ConstantInfo} {lenv : GlobalDeclarations} {kn : Kername} {cb : ConstantBody}
    (hax : RealisedAxV view cfg decls)
    (h : ErasesDepsMR E B (evalEnvOf view cfg decls) lenv (.const kn))
    (hn : (natOpOf kn).isSome = true) (hl : lookupConst lenv kn = some cb) :
    cb.cst_body = none := by
  cases h with
  | const hf hl' hd _ _ =>
    rw [hl] at hl'
    cases hl'
    obtain ⟨hm, hname⟩ := findDecl_eq_some hf
    unfold ErasesDeclMR at hd
    split at hd
    · exact hd
    · rename_i v hv
      have ha := hax _ hm (by rw [hname]; exact hn) (by rw [hv]; rfl)
      rcases hd with ⟨-, hnone⟩ | ⟨hf', -⟩ | ⟨hf', -⟩
      · exact hnone
      · exact absurd ha (by simp [evalEnvOf] at hf'; simp [hf'])
      · exact absurd ha (by simp [evalEnvOf] at hf'; simp [hf'])
  | natRec =>
    exact absurd hn (by decide)

/-- **`WfLB.axNoBody` at every entry** under `EntriesMR` and `RealisedAxV`. Counterpart: none. -/
theorem axNoBody_of_entriesMRV {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {lenv : GlobalDeclarations} (hax : RealisedAxV view cfg decls)
    (h : EntriesMR E B (evalEnvOf view cfg decls) lenv) : LcnfProof.LBEnv.G0.N.AxNoBody lenv :=
  by
    intro c hn cb hl
    cases hb : cb.cst_body with
    | none => rfl
    | some b =>
      rw [axNoBody_of_erasesDepsMR_constV hax (h.lookup hl hb) hn hl] at hb
      cases hb

/-- **`WfLB.axNoBody` at every entry** under `EntriesMR` and `RealisedAx`. Counterpart: none. -/
theorem axNoBody_of_entriesMR {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {lenv : GlobalDeclarations} (hax : RealisedAx view cfg decls)
    (h : EntriesMR E B (evalEnvOf view cfg decls) lenv) : LcnfProof.LBEnv.G0.N.AxNoBody lenv :=
  by
    intro c hn cb hl
    cases hb : cb.cst_body with
    | none => rfl
    | some b =>
      rw [axNoBody_of_erasesDepsMR_const hax (h.lookup hl hb) hn hl] at hb
      cases hb

end EraseProof.Machine.Iface4
