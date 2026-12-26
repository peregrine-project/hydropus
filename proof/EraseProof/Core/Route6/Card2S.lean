import EraseProof.Core.Route6.A13
import EraseProof.Core.StepsRecMut

/-!
# The static step of a recursor spine at any field position

The erasure step of a recursor spine needs each argument's translation typed in the traversal's
context. `satTr_recr_typedS` types every argument of a typed image of a recursor spine, given a
strengthening hypothesis on Metalean typing: the minor of a constructor whose field order is not
the identity is wrapped by Metalean's front end (`Frontend.wrapCase`), and the minor is typed
from its wrapper. With it, `rec_args_typedG` translates and types the arguments of a typed
recursor spine of a member of a block, with induction hypotheses at any field position. For an
indexed recursor whose minors have no induction hypotheses the field orders are the identity and
`rec_args_typed_idx` needs no strengthening hypothesis. Counterpart: none in MetaRocq's erasure proof, which types
each subterm in the context in which it occurs (PCUIC keeps constructor arguments in declaration
order).
-/

open Lean Erasure EraseProof
open Metalean (Defeq TypeEq EnvWF Head)

namespace Middle.Feat.BrecOn

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **Every argument of a typed image of a recursor spine is typed, given strengthening**
(`RecWhred.satTr_recr_typed` without its field-order premise): a wrapped minor is typed from its
wrapper. -/
theorem satTr_recr_typedS (hS : MLStrengthen) {lps : List Name} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n}
    {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {os : List (List (List Nat))} {us : List Level} {bs' : List (Metalean.Expr ζ lps.length n)}
    {t T : Metalean.Expr ζ lps.length n} (hE : Metalean.EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hsat : SatTr E lps (.recr η s os) us bs' t) (ht : E[Γ] ⊢ t : T) :
    ∀ a ∈ bs', ∃ A, E[Γ] ⊢ a : A := by
  cases hsat with
  | recrEta => exact (InstPre.appList_inv ht).2
  | recrSat mo A rest mins hRL hls hmo hw =>
    obtain ⟨⟨F, hF⟩, hrest⟩ := InstPre.appList_inv ht
    obtain ⟨-, hps, hms, hmins, his, hmaj⟩ := Metalean.Defeq.recr_typed hE hF
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      obtain ⟨b, rfl⟩ := Metalean.IndSig.RecrBinder.resolve_surjective i
      cases b with
      | param p => exact ⟨_, hps p⟩
      | motive t => exact ⟨_, hms t⟩
      | case t c => exact wrapCase_minor_typed hS hE _ η _ _ _ t c _ hΓ (hw t c) (hmins t c)
      | index i => exact ⟨_, his i⟩
      | major => exact ⟨_, hmaj⟩
    · exact hrest a ha

/-- **The static step of a recursor spine with induction hypotheses at any field position**:
the arguments of a typed spine of the recursor of a member of a block are translated and
typed, given strengthening. No premise on the minors' shape is needed. -/
theorem rec_args_typedG (hS : MLStrengthen) (hG : Steps.CoreEnv E B P decls view cfg) {c : Name}
    {us : List Level} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal}
    {cvs : List ConstructorVal}
    (hcr : findDecl decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {e : Lean.Expr} {t U : Metalean.Expr ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    (hfn : e.getAppFn = .const c us) (he : TrM E B lps Γ Δ e t) (ht : E[Γ] ⊢ t : U) :
    ∀ a ∈ Steps.spineArgs e, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, -, -, hBc, -, rfl, rfl⟩ :=
    MutFrag.rec_block_mut (σ := evalEnvOf view cfg decls) hG.prog hG.sub hcr hT hcT hblk
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by
    rw [← hfn]; exact Steps.mkAppN_spine e
  rw [← hsp] at he
  obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hBc rfl he
  have htyped := satTr_recr_typedS hS hG.wf hΓ hsat ht
  intro a ha
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨a', ha'⟩ : ∃ a', as'[i]? = some a' :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1)⟩
  exact ⟨a', hargs i a a' hi ha', htyped a' (List.mem_of_getElem? ha')⟩

/-- **The static step of a spine of an indexed recursor** (the grammar's `indexed` constructor):
the minors have no induction hypotheses, so Metalean's field orders are the identity
(`RecWhred.orders_identity_at`) and the arguments of a typed spine are translated and typed
(`RecWhred.satTr_recr_typed`); no premise beyond the shape. -/
theorem rec_args_typed_idx (hG : Steps.CoreEnv E B P decls view cfg) {c : Name} {us : List Level}
    {rv : RecursorVal} {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor}
    (hcr : findDecl decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some ([iv], cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hnoih : ∀ mi ∈ minors, mi.ihs = [])
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {e : Lean.Expr} {t U : Metalean.Expr ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    (hfn : e.getAppFn = .const c us) (he : TrM E B lps Γ Δ e t) (ht : E[Γ] ⊢ t : U) :
    ∀ a ∈ Steps.spineArgs e, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A := by
  have hihs : ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []) := by
    intro mi hmi; rw [hnoih mi hmi]; rfl
  exact Steps.rec_args_typed hG hcr hall hcT hblk hshape hihs hΓ hfn he ht

end Middle.Feat.BrecOn
