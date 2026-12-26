import EraseProof.Core.MinorTyped
import Middle.Feat.WF.Det

/-!
# `wrapCase` at a field order that is the identity

The translator wraps the minor premise of a constructor with Metalean's `wrapCase`
(`ML Compat/Frontend/Translate.lean:81`): a λ-telescope around the weakened minor, applied to
the fields in Metalean's order. When the field order is the identity (Lean's constructor lists the
ordinary fields before the recursive ones), `wrapCase` returns the minor itself.

`wrapCase_of_range` proves this for an order `List.range k`. Counterpart: none in MetaRocq.
-/

open Lean Erasure EraseProof
open Metalean (Defeq TypeEq EnvWF Head)

namespace Middle.ComposeK.Iface13

/-- **`wrapCase` at an identity order is the identity**: an order `List.range k` that `wrapCase`
accepts returns the minor. Counterpart: Metalean's `isIdentityOrder` branch of `wrapCase`. -/
theorem wrapCase_of_range {ζ : Metalean.Sigs} {ℓ n : Nat} {ι : Metalean.IndSig}
    {I : Metalean.Inductive ζ ι} {η : Head ζ (.inductive ι)}
    {ls : Fin ι.nlevels → Metalean.Level ℓ} {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n}
    {ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n} {t : Fin ι.nsorts} {c : Fin (ι.nctors t)}
    {mo : List Nat} {minor r : Metalean.Expr ζ ℓ n} (hid : mo = List.range mo.length)
    (h : Metalean.Frontend.wrapCase I η ls ps ms t c mo minor = .ok r) : r = minor := by
  unfold Metalean.Frontend.wrapCase at h
  by_cases hk : mo.length = (ι.ctors t c).nfields + (ι.ctors t c).nrecFields
  · have hb : Metalean.Frontend.isIdentityOrder mo
        ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) = true := by
      unfold Metalean.Frontend.isIdentityOrder
      rw [← hk]; exact beq_iff_eq.2 hid
    simp only [hb, ↓reduceIte] at h
    exact (Except.ok.inj h).symm
  · have hb : Metalean.Frontend.isIdentityOrder mo
        ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) = false := by
      unfold Metalean.Frontend.isIdentityOrder
      apply beq_eq_false_iff_ne.2
      intro he
      exact hk (by rw [he, List.length_range])
    have ho : Metalean.Frontend.orderMaps? mo
        ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) = none := by
      unfold Metalean.Frontend.orderMaps?
      simp [hk]
    simp [hb, ho] at h

/-- **The field orders of `c`'s recursor binding are identities.** -/
def IdOrders {ζ : Metalean.Sigs} (B : Binds ζ) (c : Name) : Prop :=
  ∀ {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (orders : List (List (List Nat))), B c = some (.recr η s orders) →
    ∀ (i j : Nat) (mo : List Nat), (orders[i]?.bind (·[j]?)) = some mo →
      mo = List.range mo.length

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The arguments of a typed spine of a recursor with identity field orders are typed**:
`rec_args_typedT` without the hook, the minors' typing read off Metalean's recursor typing.
Counterpart: `MinorCheck.rec_args_typedT`. -/
theorem spine_args_typed_idOrders (hG : Steps.CoreEnv E B P decls view cfg) {c : Name}
    {us : List Level} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal}
    {cvs : List ConstructorVal}
    (hcr : findDecl decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs)) (hid : IdOrders B c)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {e : Lean.Expr} {t U : Metalean.Expr ζ lps.length n}
    (hfn : e.getAppFn = .const c us) (he : TrM E B lps Γ Δ e t) (ht : E[Γ] ⊢ t : U) :
    ∃ as' : List (Metalean.Expr ζ lps.length n), as'.length = (Steps.spineArgs e).length ∧
      (∀ (i : Nat) a a', (Steps.spineArgs e)[i]? = some a → as'[i]? = some a' →
        TrM E B lps Γ Δ a a') ∧ ∀ a' ∈ as', ∃ A, E[Γ] ⊢ a' : A := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, -, rfl, -, -, hBc, -, rfl, rfl⟩ :=
    MutFrag.rec_block_mut (σ := evalEnvOf view cfg decls) hG.prog hG.sub hcr hT hcT hblk
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by
    rw [← hfn]; exact Steps.mkAppN_spine e
  have he' := he
  rw [← hsp] at he'
  obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hBc rfl he'
  refine ⟨as', hlen.symm, hargs, ?_⟩
  cases hsat with
  | recrEta => exact (InstPre.appList_inv ht).2
  | recrSat mo A rest mins hRL hls hmo hw =>
    obtain ⟨⟨F, hF⟩, hrest⟩ := InstPre.appList_inv ht
    obtain ⟨-, hps, hms, hmins, his, hmaj⟩ := Metalean.Defeq.recr_typed hG.wf hF
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      obtain ⟨b, rfl⟩ := Metalean.IndSig.RecrBinder.resolve_surjective i
      cases b with
      | param p => exact ⟨_, hps p⟩
      | motive t => exact ⟨_, hms t⟩
      | case t c =>
        have hr := wrapCase_of_range (hid η s _ hBc t.val c.val (mo t c) (hmo t c)) (hw t c)
        exact ⟨_, hr ▸ hmins t c⟩
      | index i => exact ⟨_, his i⟩
      | major => exact ⟨_, hmaj⟩
    · exact hrest a ha

/-- **The hook's conclusion at a spine of a recursor with identity field orders**: every
translation of a minor of a typed spine is typed, when the spine's arguments hold no
projection. Counterpart: `MinorCheck.minorsTyped_of_checked` (from the check). -/
theorem minorsTyped_of_idOrders (hG : Steps.CoreEnv E B P decls view cfg) {c : Name}
    {us : List Level} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal}
    {cvs : List ConstructorVal}
    (hcr : findDecl decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs)) (hid : IdOrders B c)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {e : Lean.Expr} {t U : Metalean.Expr ζ lps.length n}
    (hfn : e.getAppFn = .const c us) (he : TrM E B lps Γ Δ e t) (ht : E[Γ] ⊢ t : U)
    (hnp : ∀ a ∈ Steps.spineArgs e, Middle.Feat.WF.noProjB a = true) :
    MinorCheck.MinorsTyped E Γ B Δ rv e := by
  obtain ⟨as', hlen, hargs, htyped⟩ :=
    spine_args_typed_idOrders hG hcr hT hcT hblk hid hfn he ht
  intro j a ha _ _ a' ha'
  obtain ⟨a'', ha''⟩ : ∃ a'', as'[j]? = some a'' :=
    ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact (List.getElem?_eq_some_iff.1 ha).1)⟩
  obtain rfl := Middle.Feat.WF.TrM.det (hnp a (List.mem_of_getElem? ha)) ha'
    (hargs j a a'' ha ha'')
  exact htyped _ (List.mem_of_getElem? ha'')

end

end Middle.ComposeK.Iface13
