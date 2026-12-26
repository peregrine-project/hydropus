import EraseProof.Core.StepsRecMut
import Metalean.Checker.Slow.Infer

/-!
# A check that types the minor premises of a recursor spine

The erasure step of a recursor spine needs each argument's translation typed in the traversal's
context `Γ`. For a constructor whose induction hypotheses precede a field, Metalean's recursor
node holds the minor wrapped by the front end (`Frontend.wrapCase`), and its typing types the
minor only past the case telescope; typing it in `Γ` is a strengthening property. This file
replaces the strengthening by a check: Metalean's certified inference
`Metalean.Checker.Slow.infer` returns a typing derivation with its result, so a run that succeeds
at the minor in `Γ` types it there.

* `minorTypedB`: the check, Metalean's inference run on a term in a context.
* `minorTypedB_sound`: its soundness; `strengthen_of_minorTypedB`, strengthening at a minor where
  the check passes.
* `MinorsChecked`: the check at the minor premises of a recursor spine (the translations of the
  Lean arguments at the minors' positions).
* `rec_args_typedC`: the arguments of a typed recursor spine are translated and typed, with
  induction hypotheses at any field position, from `MinorsChecked`.

The check runs in the Metalean context `Γ` and on the minors' translations, which the traversal
has only in its proof (`CtxOK` relates the traversal's local context to `Γ`); the hook through
which a per-program run could supply `MinorsChecked` to the traversal is `TravMinorsChecked`
(not discharged). Counterpart: none (MetaRocq's erasure proof types each subterm in its context;
PCUIC keeps constructor arguments in declaration order).
-/

open Lean Erasure EraseProof
open Metalean (Defeq TypeEq EnvWF Head)

namespace EraseProof.MinorCheck

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The check of route 5**: Metalean's certified inference (`Metalean.Checker.Slow.infer`,
`ML Checker/Slow/Infer.lean:64`) succeeds on `m` in the context `Γ`. -/
def minorTypedB (hE : EnvWF E) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (m : Metalean.Expr ζ ℓ n) : Bool :=
  match Metalean.Checker.Slow.infer hE hΓ m with
  | .isTrue _ _ => true
  | .isFalse _ => false

/-- **Soundness of the check**: a term on which Metalean's inference succeeds is typed. -/
theorem minorTypedB_sound {hE : EnvWF E} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {hΓ : E[Γ] ⊢ ok} {m : Metalean.Expr ζ ℓ n} (h : minorTypedB hE hΓ m = true) :
    ∃ T, E[Γ] ⊢ m : T := by
  unfold minorTypedB at h
  split at h
  · rename_i T hT _
    exact ⟨T, hT⟩
  · cases h

/-- **Strengthening at a minor where the check passes**: a term typed in `Γ ++ Δ` after
weakening past `Δ`, on which the check passes in `Γ`, is typed in `Γ`. -/
theorem strengthen_of_minorTypedB {hE : EnvWF E} {ℓ n k : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {hΓ : E[Γ] ⊢ ok} {Δ : Metalean.Ctx ζ ℓ n (n + k)} {m : Metalean.Expr ζ ℓ n}
    {T : Metalean.Expr ζ ℓ (n + k)} (_h : E[Γ ++ Δ] ⊢ m.wkN k : T)
    (hc : minorTypedB hE hΓ m = true) : ∃ T', E[Γ] ⊢ m : T' :=
  minorTypedB_sound hc

/-- **The check at the minor premises of a recursor spine**: the translation of every Lean
argument at a minor's position (after the parameters and motives, before the indices) passes
`minorTypedB` in `Γ`. -/
def MinorsChecked (hE : EnvWF E) {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    (hΓ : E[Γ] ⊢ ok) (B : Binds ζ) (Δ : MLCtx ζ lps.length n) (rv : RecursorVal) (e : Lean.Expr) :
    Prop :=
  ∀ j a, (Steps.spineArgs e)[j]? = some a → rv.numParams + rv.numMotives ≤ j →
    j < rv.numParams + rv.numMotives + rv.numMinors →
    ∀ a', TrM E B lps Γ Δ a a' → minorTypedB hE hΓ a' = true

/-- **The static step of a recursor spine with induction hypotheses at any field position, from
the check** (no premise on the field positions of the induction hypotheses): the arguments
of a typed spine of the recursor of a member of a block are translated and typed when the minors
pass `minorTypedB`. -/
theorem rec_args_typedC (hG : Steps.CoreEnv E B P decls view cfg) {c : Name}
    {us : List Level} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal}
    {cvs : List ConstructorVal}
    (hcr : findDecl decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {e : Lean.Expr} {t U : Metalean.Expr ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    (hfn : e.getAppFn = .const c us) (he : TrM E B lps Γ Δ e t) (ht : E[Γ] ⊢ t : U)
    (hchk : MinorsChecked hG.wf hΓ B Δ rv e) :
    ∀ a ∈ Steps.spineArgs e, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, -, -, hBc, -, rfl, rfl⟩ :=
    MutFrag.rec_block_mut (σ := evalEnvOf view cfg decls) hG.prog hG.sub hcr hT hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, -⟩ := hIB.recr s
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by
    rw [← hfn]; exact Steps.mkAppN_spine e
  have he' := he
  rw [← hsp] at he'
  obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hBc rfl he'
  have htyped : ∀ a' ∈ as', ∃ A, E[Γ] ⊢ a' : A := by
    cases hsat with
    | recrEta => exact (InstPre.appList_inv ht).2
    | recrSat mo A rest mins hRL hls hmo hw =>
      obtain ⟨⟨F, hF⟩, hrest⟩ := InstPre.appList_inv ht
      obtain ⟨-, hps, hms, -, his, hmaj⟩ := Metalean.Defeq.recr_typed hG.wf hF
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
        obtain ⟨b, rfl⟩ := Metalean.IndSig.RecrBinder.resolve_surjective i
        cases b with
        | param p => exact ⟨_, hps p⟩
        | motive t => exact ⟨_, hms t⟩
        | case t c =>
          have hjl : ((Metalean.IndSig.RecrBinder.case (s := s) t c).resolve).val <
              (List.ofFn A).length := by rw [List.length_ofFn]; exact Fin.isLt _
          have hj : (List.ofFn A ++ rest)[((Metalean.IndSig.RecrBinder.case (s := s) t c).resolve).val]? =
              some (A (Metalean.IndSig.RecrBinder.case (s := s) t c).resolve) := by
            rw [List.getElem?_append_left hjl, List.getElem?_ofFn]
            simp only [Fin.is_lt, ↓reduceDIte]
          obtain ⟨a₀, ha₀⟩ : ∃ a₀, (Steps.spineArgs e)[((Metalean.IndSig.RecrBinder.case
              (s := s) t c).resolve).val]? = some a₀ :=
            ⟨_, List.getElem?_eq_getElem (by rw [hlen]; simp at hjl ⊢; omega)⟩
          have hval : ((Metalean.IndSig.RecrBinder.case (s := s) t c).resolve).val =
              ι.nparams + ι.nsorts + (Fin.encodeSigma ι.nctors ⟨t, c⟩).val := by
            simp [Metalean.IndSig.motivesEnd]
          have hlt := (Fin.encodeSigma ι.nctors ⟨t, c⟩).isLt
          have hmin : (Rs s).numMinors = Fin.sum ι.nctors := by
            rw [hRmin, CasesWhred.fin_sum_eq]
          exact minorTypedB_sound (hchk _ a₀ ha₀ (by rw [hval, hRnp, hRnm]; omega)
            (by rw [hval, hRnp, hRnm, hmin]; omega) _ (hargs _ a₀ _ ha₀ hj))
        | index i => exact ⟨_, his i⟩
        | major => exact ⟨_, hmaj⟩
      · exact hrest a ha
  intro a ha
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨a', ha'⟩ : ∃ a', as'[i]? = some a' :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1)⟩
  exact ⟨a', hargs i a a' hi ha', htyped a' (List.mem_of_getElem? ha')⟩

/-- **The hook that route 5 needs** (not discharged): every recursor spine that the traversal
reaches in a context `Γ` of the program has its minors checked there. A per-program decision of it
needs the Metalean translations of the declarations' bodies with the contexts of their recursor
spines and the well-formedness proofs `hE`, `hΓ`, which the eraser does not compute (it runs on
Lean expressions; `CtxOK` relates its local context to `Γ` only in the proof). -/
def TravMinorsChecked (E : Metalean.Env ζ) (B : Binds ζ) (decls : List ConstantInfo) : Prop :=
  ∀ (hE : EnvWF E) {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    (hΓ : E[Γ] ⊢ ok) {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {t : Metalean.Expr ζ lps.length n}
    {c : Name} {us : List Level} {rv : RecursorVal},
    e.getAppFn = .const c us → findDecl decls c = some (.recInfo rv) →
    TrM E B lps Γ Δ e t → (∃ U, E[Γ] ⊢ t : U) → MinorsChecked hE hΓ B Δ rv e

end EraseProof.MinorCheck
