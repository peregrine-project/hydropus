import EraseProof.Machine.Iface4.AxResN

/-!
# Distinct kernames in the traversal's λ□ environment

`NoShadow` of a λ□ environment says that every constant entry is the one that `lookupConst` finds.
The state invariant `StateOKMX` does not give it, since it admits two entries with one kername.

* `KnNodup`: the kernames of the environment are distinct.
* `noShadow_of_nodup`: `KnNodup` gives `NoShadow`.
* `KnNodup.cons`: adding an entry whose kername is not in the environment keeps `KnNodup`.

Counterpart: MetaRocq's `fresh_global` (`MR common/theories/EnvironmentTyping.v`), the freshness
of each declaration added by MetaRocq's `erase_global_deps` (`MR E/ErasureFunction.v:1602`).
-/

open Lean Erasure EraseProof AsmNat

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4

/-- **The kernames of a λ□ environment are distinct.** -/
def KnNodup (lenv : GlobalDeclarations) : Prop := (lenv.map (·.1)).Nodup

/-- **Distinct kernames give `NoShadow`**: `lookupConst` finds the only entry of its kername. -/
theorem noShadow_of_nodup : ∀ {lenv : GlobalDeclarations}, KnNodup lenv → NoShadow lenv
  | [], _ => fun _ hd => nomatch hd
  | e :: l, h => by
    intro d hd cb hcb
    rw [KnNodup, List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hd with rfl | hd'
    · unfold lookupConst
      obtain ⟨kn, g⟩ := d
      dsimp only at hcb
      subst hcb
      simp
    · have hne : (e.1 == d.1) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        exact h.1 (heq ▸ List.mem_map_of_mem hd')
      have ih := noShadow_of_nodup h.2 d hd' cb hcb
      unfold lookupConst at ih ⊢
      rw [List.find?_cons_of_neg (by simp [hne])]
      exact ih

/-- **A fresh entry keeps the kernames distinct.** -/
theorem KnNodup.cons {lenv : GlobalDeclarations} (h : KnNodup lenv) {kn : Kername}
    {g : GlobalDecl} (hf : ∀ d ∈ lenv, d.1 ≠ kn) : KnNodup ((kn, g) :: lenv) := by
  rw [KnNodup, List.map_cons, List.nodup_cons]
  refine ⟨fun hm => ?_, h⟩
  obtain ⟨d, hd, hk⟩ := List.mem_map.1 hm
  exact hf d hd hk

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}

/-- **The kername of an unregistered emitted constant is fresh** in a state with `StateOKMX`:
an entry with that kername would be the entry of a registered constant with the same kername
(`KernameInj` makes it the constant itself) or the entry of an inductive block with that name
(`BlockNamesInj` excludes it). -/
theorem toKername_fresh {st : ErasureState} (hok : StateOKMX E B σ st)
    (hinj : KernameInj σ.decls) (hbn : BlockNamesInj σ.decls) {c : Name} {ci : ConstantInfo}
    (hc : findDecl σ.decls c = some ci) (hem : EmitsConst ci = true)
    (hnew : st.constants[c]? = none) : ∀ d ∈ st.gdecls, d.1 ≠ toKername c := by
  intro d hd heq
  rcases hok.entries d hd with ⟨c', hc'⟩ | ⟨T, r, hT, hbl⟩
  · obtain ⟨hk, ci', cb, hf', -⟩ := hok.registered c' d.1 hc'
    have hcc : c' = c := hinj c' c (by rw [hf']; rfl) (by rw [hc]; rfl) (hk ▸ heq)
    subst hcc
    rw [hnew] at hc'
    cases hc'
  · obtain ⟨hid, -, iv, hfT, -⟩ := hok.inductives T r hT
    unfold IndIdOf at hid
    rw [hfT] at hid
    obtain ⟨j, -, hj⟩ := Option.map_eq_some_iff.1 hid
    have hmT := (findDecl_eq_some hfT).1
    have hmc := findDecl_eq_some hc
    have := (hbn iv iv ⟨_, hmT, rfl⟩ ⟨_, hmT, rfl⟩).2 ci hmc.1 hem
    apply this
    rw [hmc.2, ← heq, ← hbl, ← hj]
    rfl

end

end EraseProof.Machine.Iface6
