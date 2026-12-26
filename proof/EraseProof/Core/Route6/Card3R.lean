import EraseProof.Core.Route6.Card3M
import EraseProof.Core.Route6.Card2S
import EraseProof.Core.Route6.Strengthen1
import EraseProof.Core.StepsRecGenC

/-!
# The arguments of a typed recursor spine with wrapped minors

Metalean's front end may wrap the minor premises of a recursor spine. `Route6` is a condition on an
inductive block: no indices, recursive fields of arity zero, a constructor without fields for every
sort, and inhabitants of the ordinary fields of every constructor wherever the recursor is typed
(`Route6Inh`). `satTr_recr_typedR`: if the block satisfies `Route6`, every argument of a typed
image of a recursor spine is typed. The wrapped minors are typed by `wrapCase_minor_typed_recr`
(`Card3M.lean`). The condition `Route6Inh` is a hypothesis here; this file gives no check for it.
Counterpart: none (PCUIC keeps constructor arguments in declaration order, so MetaRocq's erasure
proof has no wrapped minor).
-/

open Lean Erasure EraseProof
open Metalean (Defeq EnvWF Head)

namespace Middle.Feat.BrecOn

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The inhabitant condition of `Route6`**: wherever the block's recursor is typed, the
ordinary fields of every constructor have inhabitants at the recursor's parameters and universe
levels (each field's type instantiated by the parameters and the earlier inhabitants). -/
def Route6Inh (E : Metalean.Env ζ) {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) : Prop :=
  ∀ {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Metalean.Level ℓ} {l : Metalean.Level ℓ}
    {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n} {ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n}
    {mins : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁) → Metalean.Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Metalean.Expr ζ ℓ n} {maj T : Metalean.Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ .recr η s ls l ps ms mins is maj : T →
    ∀ (t : Fin ι.nsorts) (c : Fin (ι.nctors t)),
      ∃ xs₁ : Fin (ι.ctors t c).nfields → Metalean.Expr ζ ℓ n, ∀ f, E[Γ] ⊢ xs₁ f :
        ((((E.get η).block.ctors t c).ordinary f).type{ls}).subst
          (Fin.append ps fun previous : Fin f.val => xs₁ (previous.castLE f.isLt.le))

/-- **A condition on an inductive block under which wrapped minors are typed**: every sort has no indices, every
recursive field of every constructor has arity zero, every sort has a constructor without
fields, and the ordinary fields have inhabitants (`Route6Inh`). -/
def Route6 (E : Metalean.Env ζ) {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) : Prop :=
  (∀ s₁, ι.nindices s₁ = 0) ∧ (∀ t c f, (ι.ctors t c).recursiveArity f = 0) ∧
  (∃ c₀ : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁),
    ∀ s₁, (ι.ctors s₁ (c₀ s₁)).nfields = 0 ∧ (ι.ctors s₁ (c₀ s₁)).nrecFields = 0) ∧
  Route6Inh E η

/-- **Every argument of a typed image of a recursor spine is typed**, if the block satisfies
`Route6`: a wrapped minor is typed by `wrapCase_minor_typed_recr`. -/
theorem satTr_recr_typedR {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {os : List (List (List Nat))} {us : List Level} {bs' : List (Metalean.Expr ζ lps.length n)}
    {t T : Metalean.Expr ζ lps.length n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h6 : Route6 E η)
    (hsat : SatTr E lps (.recr η s os) us bs' t) (ht : E[Γ] ⊢ t : T) :
    ∀ a ∈ bs', ∃ A, E[Γ] ⊢ a : A := by
  obtain ⟨hni, harity, ⟨c₀, h₀⟩, hinh⟩ := h6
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
      | case t c =>
        obtain ⟨xs₁, hxs⟩ := hinh hΓ hF t c
        exact wrapCase_minor_typed_recr hE η hΓ hF t c _ (hw t c) (harity t c) hni c₀
          (fun s₁ => (h₀ s₁).1) (fun s₁ => (h₀ s₁).2) xs₁ hxs
      | index i => exact ⟨_, his i⟩
      | major => exact ⟨_, hmaj⟩
    · exact hrest a ha

/-- **The static step of a recursor spine by route 6** (`rec_args_typedG` with `Route6` on the
recursor's block in place of `MLStrengthen`): the arguments of a typed spine of the recursor of a
member of a block are translated and typed. -/
theorem rec_args_typedR (hG : Steps.CoreEnv E B P decls view cfg) {c : Name}
    {us : List Level} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal}
    {cvs : List ConstructorVal}
    (hcr : findDecl decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (h6 : ∀ {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (os : List (List (List Nat))), B c = some (.recr η s os) → Route6 E η)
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
  have htyped := satTr_recr_typedR hG.wf hΓ (h6 η s _ hBc) hsat ht
  intro a ha
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨a', ha'⟩ : ∃ a', as'[i]? = some a' :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1)⟩
  exact ⟨a', hargs i a a' hi ha', htyped a' (List.mem_of_getElem? ha')⟩

section Trav

open EraseProof.Steps EraseProof.RecFix EraseProof.MutFrag EraseProof.TravFrame

/-- **The traversal's step at a recursor spine with induction hypotheses at any field position, by
route 6** (`StepsG.visitApp_rec_mutC` with `Route6` on the recursor's block in place of the
minors' check `MinorCheck.MinorsChecked`): the static step is `rec_args_typedR`. -/
theorem visitApp_rec_mutR (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {e : Lean.Expr} {c : Name} {us : List Level}
    {rv : RecursorVal} (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hrv : findDecl decls c = some (.recInfo rv))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hmf : MachineFree cfg e) (hnp : NatPlain cfg e)
    {T : Name} {iv : InductiveVal} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hRn : rv.name = mkRecName T) (hT : T ∈ rv.all)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hni : ∀ iv' ∈ ivs, iv'.numIndices = 0)
    (hivT : findDecl decls T = some (.inductInfo iv)) (hrni : rv.numIndices = 0)
    (hbnd : ∀ motives minors, recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors) → ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [])
    (hnsc : recStaysConstant cfg.nat rv ivs cvs = false)
    (hlp : rv.levelParams.length ≠ iv.levelParams.length)
    (hrfA : ∀ a ∈ spineArgs e, RecShaped cfg decls a) (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (h6 : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (os : List (List (List Nat))), B c = some (.recr η s os) → Route6 E η)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  have hQ : ∀ {Q : Lean.Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, mkAppN_spine]; exact h)
  obtain ⟨-, hoccA⟩ := hQ (Q := fun x => ∀ d ls, OccursAt d ls x → InScope tc lps S d ls)
    (fun f a h => ⟨fun d ls hd => h d ls (.inl hd), fun d ls hd => h d ls (.inr hd)⟩) hocc
  obtain ⟨-, hmfA⟩ := hQ (Q := MachineFree cfg) (fun _ _ h => h) hmf
  obtain ⟨-, hnpA⟩ := hQ (Q := NatPlain cfg) (fun _ _ h => h) hnp
  have hcT : c = mkRecName T := (findDecl_eq_some hrv).2.symm.trans hRn
  obtain ⟨U, hU⟩ := ht
  have htyped := rec_args_typedR hG hrv hT hcT hblk h6 hctx.wf hfn he hU
  have hargs : ∀ a ∈ spineArgs e, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ MachineFree cfg a ∧
      NatPlain cfg a ∧ RecShaped cfg decls a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A :=
    fun a ha => ⟨hoccA a ha, hmfA a ha, hnpA a ha, hrfA a ha, htyped a ha⟩
  cases fuel with
  | zero => rw [visitApp] at hrun; cases hrun
  | succ f1 =>
  rw [visitApp] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne c us)
  cases f1 with
  | zero => rw [visitConstApp] at hrun; cases hrun
  | succ f2 =>
  rw [visitConstApp, withApp_eq] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne c us)
  rename_i c' us' hc'
  rw [hfn] at hc'
  cases hc'
  rw [runPure_bind, show (liftM (Backend.casesInfo? (m := PureM) c) :
      EraseT PureM (Option CasesInfo)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((casesInfo? decls c, st), ps) = _; rw [hci], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.ctorArity? (m := PureM) c) :
      EraseT PureM (Option Nat)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((ctorArity? decls c, st), ps) = _; rw [hca], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.findConst? (m := PureM) c) :
      EraseT PureM (Option ConstantInfo)).runPure st tc ⟨decls, view⟩ ps =
        .ok ((some (.recInfo rv), st), ps) by
    show Except.ok ((findConst decls c, st), ps) = _
    rw [show findConst decls c = findDecl decls c from rfl, hrv], ok_bind'] at hrun
  dsimp only at hrun
  exact StepsG.visitRec_spec_mutG hG ⟨fun m hm => ih.expr m (by omega), fun m hm => ih.mutDecl m (by omega)⟩
    hrv hT hcT hblk hni hivT hrni hbnd hnsc hlp hfn he ⟨U, hU⟩ hctx hsc hargs hok hrun

/-- **The hook of route 6**: the binding of the recursor of every block in the shape of the
fourth case of the widened test (`StepsG.recShapeGenInFragment`) satisfies `Route6`. Unlike
`MinorCheck.TravMinorsChecked` it mentions no context: it is a condition on the environment and its
bindings only. Not discharged here; `bindsRoute6_of_noRec` is its vacuous witness. -/
def BindsRoute6 (E : Metalean.Env ζ) (B : Binds ζ) (decls : List ConstantInfo) : Prop :=
  ∀ {c : Name} {rv : RecursorVal} {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (os : List (List (List Nat))),
    findDecl decls c = some (.recInfo rv) →
    (∃ T ivs cvs, rv.name = mkRecName T ∧ T ∈ rv.all ∧
      EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs) ∧
      StepsG.recShapeGenInFragment rv ivs cvs = true) →
    B c = some (.recr η s os) → Route6 E η

/-- **The hook of route 6 holds of a closure without recursors** (vacuously). -/
theorem bindsRoute6_of_noRec (h : ∀ c rv, findDecl decls c ≠ some (.recInfo rv)) :
    BindsRoute6 E B decls := by
  intro c rv _ _ _ _ hrv
  exact absurd hrv (h c rv)

/-- **The recursor step of the traversal under the widened test, by route 6**
(`StepsG.visitApp_recC` with `BindsRoute6` in place of `MinorCheck.TravMinorsChecked`):
`Steps.visitApp_rec` in the first case, `visitApp_rec_mutR` in the second. -/
theorem visitApp_recR (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {e : Lean.Expr} {c : Name} {us : List Level}
    {rv : RecursorVal} (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hrv : findDecl decls c = some (.recInfo rv))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hmf : MachineFree cfg e)
    (hnp : NatPlain cfg e)
    (hrfC : StepsG.RecInFragmentC cfg decls rv) (hrfA : ∀ a ∈ spineArgs e, RecShaped cfg decls a)
    (hook : BindsRoute6 E B decls)
    (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  rcases hrfC with hin | hgen
  · have hrf : RecShaped cfg decls e := by
      rw [← mkAppN_spine e, mkAppN_toArray, hfn]
      refine StepsG.foldl_predC (Q := RecShaped cfg decls) (fun _ _ hf ha => ⟨hf, ha⟩) ?_ hrfA
      intro rv' hrv'
      rw [hrv] at hrv'
      cases hrv'
      exact .inl hin
    exact visitApp_recOld hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hrf hin hok he ht hrun
  · obtain ⟨T, iv, ivs, cvs, hRn, hT, hblk, hni, hivT, hrni, hbnd, hnsc, hlp⟩ :=
      StepsG.recInFragment_factsC (view := view) hgen
    obtain ⟨T₁, ivs₁, cvs₁, hRn₁, hT₁, hblk₁, hsh₁, -⟩ := hgen
    exact visitApp_rec_mutR hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hRn hT hblk hni hivT hrni
      hbnd hnsc hlp hrfA hok he ht
      (fun η s os hB => hook η s os hrv ⟨T₁, ivs₁, cvs₁, hRn₁, hT₁, hblk₁, hsh₁⟩ hB) hrun

end Trav

/-- **`IndBlock.recIHs` in the Lean-side form**: the shape that `recShape` reads from the type of
the recursor `Rs s₀` with the constructors' field counts of the Lean declarations (the form in
which the fragment test calls it). -/
theorem recIHs_lean_of_indBlock {ζ₀ : Metalean.Sigs} {E₀ : Metalean.Env ζ₀} {B₀ : Binds ζ₀}
    {ι : Metalean.IndSig} {η₀ : Head ζ₀ (.inductive ι)} {lps₀ : List Name}
    {Is : Fin ι.nsorts → InductiveVal} {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal}
    {Rs : Fin ι.nsorts → RecursorVal} {orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat}
    (hIB : IndBlock E₀ B₀ η₀ lps₀ Is Cs Rs orders) (s₀ : Fin ι.nsorts) :
    ∃ motives mins, recShape (Rs s₀).numParams (Rs s₀).numMotives (Rs s₀).type
        ((List.ofFn fun t => List.ofFn (Cs t)).flatten.map (·.numFields)) = some (motives, mins) ∧
      ∀ t c, (mins[((List.ofFn fun t => ι.nctors t).take t.val).sum + c.val]?).map
        (fun mi => (mi.fields.length, mi.ihs.map fun h => (h.member, h.field, h.binders.length))) =
        some ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields, List.ofFn fun k =>
          (((ι.ctors t c).recursiveTarget k).val,
            (orders t c).getD ((ι.ctors t c).nfields + k.val) 0, (ι.ctors t c).recursiveArity k)) := by
  obtain ⟨motives, mins, hsh, -, hcl⟩ := hIB.recIHs s₀
  have hRnp : (Rs s₀).numParams = ι.nparams := (hIB.recr s₀).2.2.2.2.2.2.1
  have hRnm : (Rs s₀).numMotives = ι.nsorts := (hIB.recr s₀).2.2.2.2.2.2.2.1
  have hcvs : (List.ofFn fun t => List.ofFn (Cs t)).flatten.map (·.numFields) =
      (List.ofFn fun t => List.ofFn fun c =>
        (ι.ctors t c).nfields + (ι.ctors t c).nrecFields).flatten := by
    rw [List.map_flatten, List.map_ofFn]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun t' => ?_))
    simp only [Function.comp_apply, List.map_ofFn]
    exact congrArg List.ofFn (funext fun c' => (hIB.ctor t' c').2.2.2.2.2.1)
  exact ⟨motives, mins, by rw [hRnp, hRnm, hcvs]; exact hsh, hcl⟩

/-- **The recursive fields have arity zero** when the induction hypotheses that `recShape` reads
from the type of one recursor of the block have no binders (`IndBlock.recIHs`). -/
theorem arity0_of_indBlock {ζ₀ : Metalean.Sigs} {E₀ : Metalean.Env ζ₀} {B₀ : Binds ζ₀}
    {ι : Metalean.IndSig} {η₀ : Head ζ₀ (.inductive ι)} {lps₀ : List Name}
    {Is : Fin ι.nsorts → InductiveVal} {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal}
    {Rs : Fin ι.nsorts → RecursorVal} {orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat}
    (hIB : IndBlock E₀ B₀ η₀ lps₀ Is Cs Rs orders) (s₀ : Fin ι.nsorts)
    (hbnd : ∀ motives minors, recShape (Rs s₀).numParams (Rs s₀).numMotives (Rs s₀).type
        ((List.ofFn fun t => List.ofFn (Cs t)).flatten.map (·.numFields)) = some (motives, minors) →
        ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) :
    ∀ t c f, (ι.ctors t c).recursiveArity f = 0 := by
  intro t c f
  obtain ⟨motives, mins, hsh, hcl⟩ := recIHs_lean_of_indBlock hIB s₀
  have hb := hbnd motives mins hsh
  have h1 := hcl t c
  rcases hmi : mins[((List.ofFn fun t => ι.nctors t).take t.val).sum + c.val]? with _ | mi
  · rw [hmi] at h1; cases h1
  rw [hmi, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
  have h2 := congrArg (List.map fun x => x.2.2) h1.2
  rw [List.map_map, List.map_ofFn] at h2
  have h3 := congrArg (·[f.val]?) h2
  simp only [List.getElem?_map, List.getElem?_ofFn, f.isLt, ↓reduceDIte, Function.comp_apply]
    at h3
  rcases hh : mi.ihs[f.val]? with _ | h
  · rw [hh] at h3; cases h3
  rw [hh] at h3
  simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at h3
  rw [← h3, hb mi (List.mem_of_getElem? hmi) h (List.mem_of_getElem? hh)]
  rfl

/-- **The conditions of `Route6` on the signature from the Lean block** (`IndBlock`): no indices
from the inductives' `numIndices`, recursive fields of arity zero from the binders of the
induction hypotheses that `recShape` reads from one recursor's type (`arity0_of_indBlock`), and a
constructor without fields per sort from a Lean constructor with `numFields = 0`
(`IndBlock.ctor`). -/
theorem route6_sig_of_indBlock {ζ₀ : Metalean.Sigs} {E₀ : Metalean.Env ζ₀} {B₀ : Binds ζ₀}
    {ι : Metalean.IndSig} {η₀ : Head ζ₀ (.inductive ι)} {lps₀ : List Name}
    {Is : Fin ι.nsorts → InductiveVal} {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal}
    {Rs : Fin ι.nsorts → RecursorVal} {orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat}
    (hIB : IndBlock E₀ B₀ η₀ lps₀ Is Cs Rs orders)
    (hni : ∀ s, (Is s).numIndices = 0) (s₀ : Fin ι.nsorts)
    (hbnd : ∀ motives minors, recShape (Rs s₀).numParams (Rs s₀).numMotives (Rs s₀).type
        ((List.ofFn fun t => List.ofFn (Cs t)).flatten.map (·.numFields)) = some (motives, minors) →
        ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [])
    (hnull : ∀ s, ∃ c, (Cs s c).numFields = 0) :
    (∀ s₁, ι.nindices s₁ = 0) ∧ (∀ t c f, (ι.ctors t c).recursiveArity f = 0) ∧
    (∃ c₀ : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁),
      ∀ s₁, (ι.ctors s₁ (c₀ s₁)).nfields = 0 ∧ (ι.ctors s₁ (c₀ s₁)).nrecFields = 0) := by
  refine ⟨fun s => ?_, fun t c f => ?_, ?_⟩
  · rw [← (hIB.ind s).2.2.2.2.1]; exact hni s
  · exact arity0_of_indBlock hIB s₀ hbnd t c f
  · refine ⟨fun s => Classical.choose (hnull s), fun s => ?_⟩
    have h := Classical.choose_spec (hnull s)
    rw [(hIB.ctor s _).2.2.2.2.2.1] at h
    dsimp only
    constructor <;> omega

/-- **`Route6` at one recursor binding from Lean-side conditions and the inhabitant condition**:
for the recursor of a block in the fourth case's shape (`StepsG.recShapeGenInFragment`) whose
every inductive has a constructor without fields in `decls` (`hnull`), the binding satisfies
`Route6` given `Route6Inh`. The conditions on the signature follow through the block's
translation (`route6_sig_of_indBlock`). -/
theorem route6_of_binding (hG : Steps.CoreEnv E B P decls view cfg) {c : Name} {rv : RecursorVal}
    {T : Name} {ivs : List InductiveVal} {cvs : List ConstructorVal} {ι : Metalean.IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {os : List (List (List Nat))}
    (hrv : findDecl decls c = some (.recInfo rv)) (hRn : rv.name = mkRecName T) (hT : T ∈ rv.all)
    (hblk : EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs))
    (hsh : StepsG.recShapeGenInFragment rv ivs cvs = true)
    (hnull : ∀ iv ∈ ivs, ∃ x ∈ iv.ctors, ∃ cv, findDecl decls x = some (.ctorInfo cv) ∧
      cv.numFields = 0)
    (hB : B c = some (.recr η s os)) (hinh : Route6Inh E η) : Route6 E η := by
  have hcT : c = mkRecName T := (findDecl_eq_some hrv).2.symm.trans hRn
  obtain ⟨ι', η', s', lps₀, Is, Cs, Rs, orders, hb, rfl, -, -, hBc, -, rfl, rfl⟩ :=
    MutFrag.rec_block_mut (σ := ⟨decls, fun _ => false, fun _ => none⟩) hG.prog hG.sub hrv hT hcT
      hblk
  rw [hBc] at hB
  cases hB
  obtain ⟨⟨ζ₀, E₀, B₀, η₀, hIB⟩, -, hfd, -, -, -⟩ := hb
  unfold StepsG.recShapeGenInFragment at hsh
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true] at hsh
  obtain ⟨⟨-, hivs0⟩, hm⟩ := hsh
  have hbnd : ∀ motives minors, recShape (Rs s).numParams (Rs s).numMotives (Rs s).type
      ((List.ofFn fun t => List.ofFn (Cs t)).flatten.map (·.numFields)) =
        some (motives, minors) → ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [] := by
    intro motives minors hrs' mi hmi h hh
    rw [hrs'] at hm
    have := List.all_eq_true.1 (List.all_eq_true.1 hm mi hmi) h hh
    simpa using this
  have hnull' : ∀ s₁, ∃ c₁, (Cs s₁ c₁).numFields = 0 := by
    intro s₁
    obtain ⟨x, hx, cv, hcv, h0⟩ := hnull (Is s₁) (List.mem_ofFn.2 ⟨s₁, rfl⟩)
    rw [(hIB.ind s₁).2.2.2.2.2.1] at hx
    obtain ⟨c₁, rfl⟩ := List.mem_ofFn.1 hx
    have hP1 : findDecl P (Cs s₁ c₁).name = some (.ctorInfo cv) := by
      obtain ⟨hmem, hname⟩ := findDecl_eq_some hcv
      rw [← hname]
      exact hG.sub _ hmem
    have hP2 : findDecl P (Cs s₁ c₁).name = some (.ctorInfo (Cs s₁ c₁)) := hfd (.ctorInfo (Cs s₁ c₁))
        (by simp [IndBlock.decls, List.mem_flatten, List.mem_ofFn]; exact ⟨s₁, c₁, rfl⟩)
    rw [hP1] at hP2
    cases hP2
    exact ⟨c₁, h0⟩
  obtain ⟨h1, h2, h3⟩ := route6_sig_of_indBlock hIB
    (fun s₁ => (hivs0 (Is s₁) (List.mem_ofFn.2 ⟨s₁, rfl⟩)).1) s hbnd hnull'
  exact ⟨h1, h2, h3, hinh⟩

/-- **The hook of route 6 from Lean-side conditions and the inhabitant condition**: `BindsRoute6`
holds when every inductive of a block in the fourth case's shape has a constructor without
fields in `decls` (`hnull`, decided by `nullCtorB`) and every recursor binding satisfies
`Route6Inh` (`hinh`, open); `route6_of_binding` at each binding. -/
theorem bindsRoute6_of (hG : Steps.CoreEnv E B P decls view cfg)
    (hnull : ∀ {c : Name} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal}
      {cvs : List ConstructorVal}, findDecl decls c = some (.recInfo rv) →
      rv.name = mkRecName T → T ∈ rv.all →
      EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs) →
      StepsG.recShapeGenInFragment rv ivs cvs = true →
      ∀ iv ∈ ivs, ∃ x ∈ iv.ctors, ∃ cv, findDecl decls x = some (.ctorInfo cv) ∧ cv.numFields = 0)
    (hinh : ∀ {c : Name} {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (os : List (List (List Nat))), B c = some (.recr η s os) → Route6Inh E η) :
    BindsRoute6 E B decls := by
  intro c rv ι η s os hrv hgen hB
  obtain ⟨T, ivs, cvs, hRn, hT, hblk, hsh⟩ := hgen
  exact route6_of_binding hG hrv hRn hT hblk hsh (hnull hrv hRn hT hblk hsh) hB (hinh η s os hB)

/-- **The Lean-side condition of route 6, decided**: every inductive of `ivs` has a constructor
that `decls` declares with no fields. -/
def nullCtorB (decls : List ConstantInfo) (ivs : List InductiveVal) : Bool :=
  ivs.all fun iv => iv.ctors.any fun x =>
    match findDecl decls x with
    | some (.ctorInfo cv) => cv.numFields == 0
    | _ => false

/-- **`nullCtorB` is sound** for `route6_of_binding`'s premise `hnull`. -/
theorem nullCtorB_sound {decls : List ConstantInfo} {ivs : List InductiveVal}
    (h : nullCtorB decls ivs = true) :
    ∀ iv ∈ ivs, ∃ x ∈ iv.ctors, ∃ cv, findDecl decls x = some (.ctorInfo cv) ∧
      cv.numFields = 0 := by
  intro iv hiv
  obtain ⟨x, hx, hx'⟩ := List.any_eq_true.1 (List.all_eq_true.1 h iv hiv)
  refine ⟨x, hx, ?_⟩
  split at hx'
  · rename_i cv hcv
    exact ⟨cv, hcv, by simpa using hx'⟩
  · cases hx'

section Trav6

open EraseProof.Steps EraseProof.RecFix EraseProof.MutFrag EraseProof.TravFrame

/-- **The widened fragment test of route 6**: `RecInFragment`, or `T.rec` of a member `T` of a
block in the fourth case's shape (`StepsG.recShapeGenInFragment`) whose every inductive has a
constructor without fields (`nullCtorB`), outside the cases of `Erasure.recStaysConstant`. A
`Bool` test on the declarations, as `StepsG.RecInFragmentC`; not in `declExclusion`.
Counterpart: none (MetaRocq has no recursors). -/
def RecInFragmentR (cfg : ErasureConfig) (decls : List ConstantInfo) (r : RecursorVal) : Prop :=
  RecInFragment cfg decls r ∨
    ∃ T ivs cvs, r.name = mkRecName T ∧ T ∈ r.all ∧
      EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ r = some (ivs, cvs) ∧
      StepsG.recShapeGenInFragment r ivs cvs = true ∧ nullCtorB decls ivs = true ∧
      recStaysConstant cfg.nat r ivs cvs = false

/-- **The hook of route 6 at the widened test**: the binding of the recursor of every block of
`RecInFragmentR`'s second case satisfies the inhabitant condition `Route6Inh`; the rest of
`Route6` is decided by the test (`route6_of_binding`). Not discharged here;
`bindsRoute6Inh_of_noRec` is its vacuous witness. -/
def BindsRoute6Inh (E : Metalean.Env ζ) (B : Binds ζ) (decls : List ConstantInfo) : Prop :=
  ∀ {c : Name} {rv : RecursorVal} {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (os : List (List (List Nat))),
    findDecl decls c = some (.recInfo rv) →
    (∃ T ivs cvs, rv.name = mkRecName T ∧ T ∈ rv.all ∧
      EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs) ∧
      StepsG.recShapeGenInFragment rv ivs cvs = true ∧ nullCtorB decls ivs = true) →
    B c = some (.recr η s os) → Route6Inh E η

/-- **The hook of route 6 at the widened test holds of a closure without recursors**
(vacuously). -/
theorem bindsRoute6Inh_of_noRec (h : ∀ c rv, findDecl decls c ≠ some (.recInfo rv)) :
    BindsRoute6Inh E B decls := by
  intro c rv _ _ _ _ hrv
  exact absurd hrv (h c rv)

/-- **The recursor step of the traversal under route 6's widened test** (`visitApp_recR` with
`RecInFragmentR` and the hook `BindsRoute6Inh`): `Steps.visitApp_rec` in the first case,
`visitApp_rec_mutR` in the second, with `Route6` from `route6_of_binding`. -/
theorem visitApp_recR6 (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {e : Lean.Expr} {c : Name} {us : List Level}
    {rv : RecursorVal} (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hrv : findDecl decls c = some (.recInfo rv))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hmf : MachineFree cfg e)
    (hnp : NatPlain cfg e)
    (hrfR : RecInFragmentR cfg decls rv) (hrfA : ∀ a ∈ spineArgs e, RecShaped cfg decls a)
    (hook : BindsRoute6Inh E B decls)
    (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  rcases hrfR with hin | ⟨T₁, ivs₁, cvs₁, hRn₁, hT₁, hblk₁, hsh₁, hnc₁, hsc₁⟩
  · have hrf : RecShaped cfg decls e := by
      rw [← mkAppN_spine e, mkAppN_toArray, hfn]
      refine StepsG.foldl_predC (Q := RecShaped cfg decls) (fun _ _ hf ha => ⟨hf, ha⟩) ?_ hrfA
      intro rv' hrv'
      rw [hrv] at hrv'
      cases hrv'
      exact .inl hin
    exact visitApp_recOld hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hrf hin hok he ht hrun
  · obtain ⟨T, iv, ivs, cvs, hRn, hT, hblk, hni, hivT, hrni, hbnd, hnsc, hlp⟩ :=
      StepsG.recInFragment_factsC (view := view)
        ⟨T₁, ivs₁, cvs₁, hRn₁, hT₁, hblk₁, hsh₁, hsc₁⟩
    exact visitApp_rec_mutR hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hRn hT hblk hni hivT hrni
      hbnd hnsc hlp hrfA hok he ht
      (fun η s os hB => route6_of_binding hG hrv hRn₁ hT₁ hblk₁ hsh₁ (nullCtorB_sound hnc₁) hB
        (hook η s os hrv ⟨T₁, ivs₁, cvs₁, hRn₁, hT₁, hblk₁, hsh₁, hnc₁⟩ hB)) hrun

end Trav6

/-! ## Blocks that satisfy `Route6` -/

/-- **Dependent choice along `Fin N`**: if every position has a value for every choice of the
earlier positions' values, then there is a sequence whose every value is related to its prefix. -/
theorem fin_dep_choice {α : Type} {N : Nat} (R : (f : Fin N) → (Fin f.val → α) → α → Prop)
    (h : ∀ f pre, ∃ x, R f pre x) :
    ∃ xs : Fin N → α, ∀ f, R f (fun p => xs (p.castLE f.isLt.le)) (xs f) := by
  suffices H : ∀ k (hk : k ≤ N), ∃ xs : Fin k → α, ∀ (f : Fin k),
      R ⟨f.val, by have := f.isLt; omega⟩ (fun p => xs (p.castLE f.isLt.le)) (xs f) by
    obtain ⟨xs, hxs⟩ := H N (Nat.le_refl N)
    exact ⟨xs, fun f => hxs f⟩
  intro k
  induction k with
  | zero => intro _; exact ⟨Fin.elim0, fun f => f.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨xs, hxs⟩ := ih (by omega)
    obtain ⟨x, hx⟩ := h ⟨k, by omega⟩ xs
    refine ⟨fun i => if hi : i.val < k then xs ⟨i.val, hi⟩ else x, fun f => ?_⟩
    obtain ⟨fv, hfv⟩ := f
    by_cases hf : fv < k
    · have hpre : (fun p : Fin fv =>
          if hi : (p.castLE (Nat.le_of_lt hfv)).val < k then
            xs ⟨(p.castLE (Nat.le_of_lt hfv)).val, hi⟩ else x) =
          fun p => xs (p.castLE (Nat.le_of_lt hf)) := by
        funext p
        have hp : (p.castLE (Nat.le_of_lt hfv)).val < k := by simp; omega
        simp only [hp, ↓reduceDIte]; rfl
      simp only [hf, ↓reduceDIte]
      rw [hpre]
      exact hxs ⟨fv, hf⟩
    · have hfk : fv = k := by omega
      subst hfk
      have hpre : (fun p : Fin fv =>
          if hi : (p.castLE (Nat.le_of_lt hfv)).val < fv then
            xs ⟨(p.castLE (Nat.le_of_lt hfv)).val, hi⟩ else x) = xs := by
        funext p
        have hp : (p.castLE (Nat.le_of_lt hfv)).val < fv := by simp
        simp only [hp, ↓reduceDIte]; rfl
      simp only [hf, ↓reduceDIte]
      rw [hpre]
      exact hx

/-- **`Route6Inh` from ordinary fields whose types are `Π`-types of sorts**: when, wherever the
recursor is typed, every ordinary field's type instantiated by the parameters and any values of
the earlier fields is a `PiSorts` type (`Strengthen1.lean`), the inhabitants are chosen field by
field (`fin_dep_choice`, `Strengthen1.piSorts_inhabited`). -/
theorem route6Inh_of_piSorts {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)}
    (hpi : ∀ {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Metalean.Level ℓ} {l : Metalean.Level ℓ}
      {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n} {ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n}
      {mins : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁) → Metalean.Expr ζ ℓ n}
      {is : Fin (ι.nindices s) → Metalean.Expr ζ ℓ n} {maj T : Metalean.Expr ζ ℓ n},
      E[Γ] ⊢ ok → E[Γ] ⊢ .recr η s ls l ps ms mins is maj : T →
      ∀ (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) (f : Fin (ι.ctors t c).nfields)
        (pre : Fin f.val → Metalean.Expr ζ ℓ n),
        NaturalModel.AdeqUni.Strengthen1.PiSorts (E := E) Γ
          (((((E.get η).block.ctors t c).ordinary f).type{ls}).subst (Fin.append ps pre))) :
    Route6Inh E η := fun hΓ hR t c =>
  fin_dep_choice _ fun f pre =>
    NaturalModel.AdeqUni.Strengthen1.piSorts_inhabited (hpi hΓ hR t c f pre)

/-- **`Route6Inh` from ordinary fields whose types convert to `Π`-types of sorts**
(`route6Inh_of_piSorts` up to `TypeEq`): an inhabitant of the `PiSorts` type is one of the field's
type by conversion (`Metalean.TypeEq.conv`). This is the Metalean end of a link from the Lean
field types, which `IndBlock` relates to Metalean's only up to definitional equality (A16). -/
theorem route6Inh_of_typeEqPiSorts {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)}
    (hpi : ∀ {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Metalean.Level ℓ} {l : Metalean.Level ℓ}
      {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n} {ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n}
      {mins : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁) → Metalean.Expr ζ ℓ n}
      {is : Fin (ι.nindices s) → Metalean.Expr ζ ℓ n} {maj T : Metalean.Expr ζ ℓ n},
      E[Γ] ⊢ ok → E[Γ] ⊢ .recr η s ls l ps ms mins is maj : T →
      ∀ (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) (f : Fin (ι.ctors t c).nfields)
        (pre : Fin f.val → Metalean.Expr ζ ℓ n), ∃ A : Metalean.Expr ζ ℓ n,
        E[Γ] ⊢ (((((E.get η).block.ctors t c).ordinary f).type{ls}).subst (Fin.append ps pre)) ≡
          A typ ∧ NaturalModel.AdeqUni.Strengthen1.PiSorts (E := E) Γ A) :
    Route6Inh E η := fun hΓ hR t c =>
  fin_dep_choice _ fun f pre => by
    obtain ⟨A, hA, hpA⟩ := hpi hΓ hR t c f pre
    obtain ⟨x, hx⟩ := NaturalModel.AdeqUni.Strengthen1.piSorts_inhabited hpA
    exact ⟨x, hA.symm.conv hx⟩

/-- **`Route6` from ordinary fields whose types are `Π`-types of sorts** (`route6Inh_of_piSorts`
with the conditions on the signature). -/
theorem route6_of_piSorts {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)}
    (hni : ∀ s₁, ι.nindices s₁ = 0) (harity : ∀ t c f, (ι.ctors t c).recursiveArity f = 0)
    (c₀ : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁))
    (h₀ : ∀ s₁, (ι.ctors s₁ (c₀ s₁)).nfields = 0 ∧ (ι.ctors s₁ (c₀ s₁)).nrecFields = 0)
    (hpi : ∀ {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Metalean.Level ℓ} {l : Metalean.Level ℓ}
      {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n} {ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n}
      {mins : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁) → Metalean.Expr ζ ℓ n}
      {is : Fin (ι.nindices s) → Metalean.Expr ζ ℓ n} {maj T : Metalean.Expr ζ ℓ n},
      E[Γ] ⊢ ok → E[Γ] ⊢ .recr η s ls l ps ms mins is maj : T →
      ∀ (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) (f : Fin (ι.ctors t c).nfields)
        (pre : Fin f.val → Metalean.Expr ζ ℓ n),
        NaturalModel.AdeqUni.Strengthen1.PiSorts (E := E) Γ
          (((((E.get η).block.ctors t c).ordinary f).type{ls}).subst (Fin.append ps pre))) :
    Route6 E η :=
  ⟨hni, harity, ⟨c₀, h₀⟩, route6Inh_of_piSorts hpi⟩

/-- **`Route6` for a block without ordinary fields** (`route6_of_piSorts` with no field to
inhabit). Such a block has the identity field order, so its minors are not wrapped; the lemma
marks the boundary of `Route6`, not a use of it. -/
theorem route6_of_noOrdinary {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)}
    (hni : ∀ s₁, ι.nindices s₁ = 0) (harity : ∀ t c f, (ι.ctors t c).recursiveArity f = 0)
    (c₀ : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁))
    (hr₀ : ∀ s₁, (ι.ctors s₁ (c₀ s₁)).nrecFields = 0)
    (hnf : ∀ t c, (ι.ctors t c).nfields = 0) : Route6 E η :=
  ⟨hni, harity, ⟨c₀, fun s₁ => ⟨hnf _ _, hr₀ s₁⟩⟩, fun _ _ t c =>
    ⟨fun f => absurd f.isLt (by have := hnf t c; omega),
      fun f => absurd f.isLt (by have := hnf t c; omega)⟩⟩

/-- **`Route6Inh` for ordinary fields of type `Prop` or `Sort (v + 1)`**
(`route6Inh_of_piSorts` at sorts): the instantiated field type is the sort at the instantiated
level, inhabited by `Strengthen1.sort_inhabited`. -/
theorem route6Inh_of_sortFields {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)}
    (hsort : ∀ t c f, ∃ u, (((E.get η).block.ctors t c).ordinary f).type = .sort u ∧
      (u = .zero ∨ ∃ v, u = .succ v)) : Route6Inh E η := by
  refine route6Inh_of_piSorts ?_
  intro ℓ n Γ s ls l ps ms mins is maj T hΓ hR t c f pre
  obtain ⟨u, hu, hu'⟩ := hsort t c f
  rw [hu]
  rcases hu' with rfl | ⟨v, rfl⟩
  · simp only [Metalean.Expr.inst_sort, Metalean.Level.inst_zero, Metalean.Expr.subst.eq_2]
    exact .sort .zero
  · simp only [Metalean.Expr.inst_sort, Metalean.Level.inst_succ, Metalean.Expr.subst.eq_2]
    exact .sort (.succ _)

/-- **`Route6` for ordinary fields of type `Prop` or `Sort (v + 1)`** (`route6Inh_of_sortFields`
with the conditions on the signature). -/
theorem route6_of_sortFields {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)}
    (hni : ∀ s₁, ι.nindices s₁ = 0) (harity : ∀ t c f, (ι.ctors t c).recursiveArity f = 0)
    (c₀ : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁))
    (h₀ : ∀ s₁, (ι.ctors s₁ (c₀ s₁)).nfields = 0 ∧ (ι.ctors s₁ (c₀ s₁)).nrecFields = 0)
    (hsort : ∀ t c f, ∃ u, (((E.get η).block.ctors t c).ordinary f).type = .sort u ∧
      (u = .zero ∨ ∃ v, u = .succ v)) : Route6 E η :=
  ⟨hni, harity, ⟨c₀, h₀⟩, route6Inh_of_sortFields hsort⟩

/-- The signature of `inductive T | leaf | node (l : T) (α : Type)`: one sort without indices,
a constructor without fields, and a constructor whose ordinary field follows its recursive field
in the declaration (so its minor is wrapped). -/
def treeSortSig : Metalean.IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nindices _ := 0
  nctors _ := 2
  ctors _ c := if c.val = 0 then ⟨0, 0, Fin.elim0, Fin.elim0⟩ else ⟨1, 1, fun _ => 0, fun _ => 0⟩

/-- **`Route6` at `treeSortSig`**: the conditions on the signature hold by computation, and the
remaining premise is that the ordinary field's declared type is `Sort 1`. -/
example (η : Head ζ (.inductive treeSortSig))
    (hty : ∀ t c f, (((E.get η).block.ctors t c).ordinary f).type = .sort (.succ .zero)) :
    Route6 E η :=
  route6_of_sortFields (fun _ => rfl)
    (fun t c f => by
      obtain ⟨_ | _ | _, hc⟩ := c
      · exact f.elim0
      · rfl
      · exact absurd hc (by simp [treeSortSig]))
    (fun _ => ⟨0, Nat.zero_lt_two⟩) (fun _ => ⟨rfl, rfl⟩)
    (fun t c f => ⟨_, hty t c f, .inr ⟨_, rfl⟩⟩)

end Middle.Feat.BrecOn
