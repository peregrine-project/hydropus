import EraseProof.Machine.Iface4.ToMR
import EraseProof.Machine.Trav.M.LenvZ

/-!
# `EntriesMR` from its lookup form and the absence of shadowed entries

`EntriesMR` (`EnvFields.lean`) asks, of every constant entry with a body, that it is the entry
`lookupConst` finds for its kername and that `ErasesDepsMR` relates the λ□ constant. It splits:

* `EntriesLMR`: every constant that `lookupConst` finds with a body is related (the lookup form);
* `NoShadow`: every constant entry is the one `lookupConst` finds for its kername (the eraser
  registers a kername once);
* `entriesMR_of`: the two give `EntriesMR`.

This file does not prove `NoShadow` of the eraser's output. A fresh extension of the λ□ environment
(`LenvExt`) does not say that the kernames inside the extension are distinct.

Counterpart: MetaRocq's `erases_deps` of the erased environment (`MR E/ErasureFunction.v:1602`) and
MetaRocq's `fresh_global` (its environments have distinct kernames).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}

/-- **The lookup form of `EntriesMR`**: every constant that `lookupConst` finds with a body is
related by `ErasesDepsMR`. Counterpart: MetaRocq's `erases_deps` (`MR E/Extract.v:306`). -/
def EntriesLMR (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv) (lenv : GlobalDeclarations) :
    Prop :=
  ∀ kn cb b, lookupConst lenv kn = some cb → cb.cst_body = some b →
    ErasesDepsMR E B σ lenv (.const kn)

/-- **No constant entry is shadowed**: every constant entry is the one `lookupConst` finds for
its kername. Counterpart: MetaRocq's `fresh_global`. -/
def NoShadow (lenv : GlobalDeclarations) : Prop :=
  ∀ d ∈ lenv, ∀ cb, d.2 = .constantDecl cb → lookupConst lenv d.1 = some cb

/-- The lookup form and the absence of shadowed entries give `EntriesMR`. -/
theorem entriesMR_of {σ : EvalEnv} {lenv : GlobalDeclarations} (hL : EntriesLMR E B σ lenv)
    (hN : NoShadow lenv) : EntriesMR E B σ lenv := by
  intro d hd cb hcb
  cases hb : cb.cst_body with
  | none => exact .inl rfl
  | some b => exact .inr ⟨hN d hd cb hcb, hL _ _ _ (hN d hd cb hcb) hb⟩

end EraseProof.Machine.Iface4

namespace EraseProof.Machine.Trav.M

open Steps TravFrame Machine Machine.Trav

/-- **A constant that `lookupConst` finds in a state with `StateOKM` is related by `ErasesDepsM`**
(`StateOKM.body_deps` for the constant itself). -/
theorem StateOKM.const_deps {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {st : ErasureState} (hok : StateOKM E B σ st) {kn : Kername} {cb : ConstantBody}
    (hl : lookupConst st.gdecls kn = some cb) :
    ErasesDepsM E B σ st.gdecls (.const kn) := by
  have hf := hl
  unfold lookupConst at hf
  split at hf
  · rename_i k cb' hfind
    cases hf
    have hmem := List.mem_of_find?_eq_some hfind
    have hk : (k == kn) = true := by simpa using List.find?_some hfind
    rcases hok.entries _ hmem with ⟨c, hc⟩ | ⟨T, r, hT, hname⟩
    · obtain ⟨hkc, ci, cb'', hf', -, hl', hd, hdeps⟩ := hok.registered c _ hc
      have hk' := StateLemmas.kername_eq_of_beq hk
      subst hk'
      simp only at hkc
      rw [hkc] at hl' ⊢
      exact .const hf' hl' hd hdeps
    · obtain ⟨hid, ⟨iv, hiv, hall⟩, -⟩ := hok.inductives T r hT
      unfold IndIdOf at hid
      rw [hiv] at hid
      obtain ⟨j, hj, hjr⟩ := Option.map_eq_some_iff.1 hid
      have hjv : iv.all[j]? = some T := by
        obtain ⟨hlt, heq, -⟩ := List.idxOf?_eq_some_iff.mp hj
        rw [List.getElem?_eq_getElem hlt]
        simpa using heq
      obtain ⟨-, mib, ob, -, hli, -⟩ := hall j T hjv
      have hk' := StateLemmas.kername_eq_of_beq hk
      simp only at hk' hname
      unfold lookupInd at hli
      rw [← hjr] at hname
      simp only at hname
      rw [hname, hk', hfind] at hli
      cases hli
  · cases hf

/-- **The lookup form at the corrected relations from `StateOKM`**, on closures without the
recursor of `Nat` (`noNatRecB`). Counterpart: none. -/
theorem entriesLMR_of_stateOKM {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo} {st : ErasureState}
    (hnr : noNatRecB decls = true) (hok : StateOKM E B (evalEnvOf view cfg decls) st) :
    Iface4.EntriesLMR E B (evalEnvOf view cfg decls) st.gdecls := by
  obtain ⟨hNR, hKR⟩ := noNatRec_of_B (view := view) (cfg := cfg) hnr
  exact fun _ _ _ hl _ => ErasesDepsM.toMR hNR hKR (StateOKM.const_deps hok hl)

/-- **The lookup form on the fragment with `Nat.casesOn` spines**, at the corrected
relations, on closures without the recursor of `Nat`: the output's λ□ environment is the final
state's (`erasePureD_finalState_fragSNW`), which has `StateOKM`. Counterpart: none. -/
theorem erasePureD_entriesLMR_fragSNW {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    (h : CondSMNW E B P decls view cfg Q) (hnr : noNatRecB decls = true)
    {lps : List Name} {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : Option LBTerm}
    {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    Iface4.EntriesLMR E B (evalEnvOf view cfg decls) lenv := by
  obtain ⟨u, st₁, ps₁, st', ps', hd, hgr, hl⟩ :=
    erasePureD_finalState_fragSNW h hsc hcE hQ he hty hrun
  rw [← hl]
  exact entriesLMR_of_stateOKM hnr hgr.inv

end EraseProof.Machine.Trav.M
