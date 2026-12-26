import EraseProof.Core.Route6.Card5W
import EraseProof.Core.Route6.Card5T

/-!
# Route 6's step with its condition at the head recursor only

`visitApp_recV6` uses its hook `BindsRoute6InhV` (the closure-wide inhabitant condition) only at
the recursor that heads the spine. With the hook at that recursor:

* `visitApp_recV6H`: `visitApp_recV6` with `Route6Inh` at the head's binding only;
* `ctorTeleSorts_of_declsL1`: `bindsCtorTeleSorts_of_declsLR` at one recursor of the closure, from
  `CtorSortFieldsL` at its block;
* `visitApp_recV6E`: the traversal's recursor step at a head of `RecInFragmentV` from
  `CtorSortFieldsL` at the head's block when the head is not in `RecInFragment`;
* `route6ClosureE_sound`, `visitApp_recV6R`: that hypothesis from the eraser's Boolean on the
  closure, `Erasure.route6ClosureE oldShapes decls` (`LeanToLambdaBox/Erasure/Route6Test.lean`,
  not yet called by `collectDeps`), and the step from it.

Counterpart: none (route 6 has none, R5.4).
-/

open Lean Erasure EraseProof
open Metalean (Defeq EnvWF Head)

namespace Middle.Feat.BrecOn

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **`CtorTeleSorts` at one recursor of the closure from the Lean-side condition at its block**
(`bindsCtorTeleSorts_of_declsLR` at one recursor). -/
theorem ctorTeleSorts_of_declsL1 (hG : Steps.CoreEnv E B P decls view cfg) {c : Name}
    {rv : RecursorVal} {T : Name} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hrv : findDecl decls c = some (.recInfo rv)) (hRn : rv.name = mkRecName T) (hT : T ∈ rv.all)
    (hblk : EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs))
    (hL1 : CtorSortFieldsL P rv ivs cvs) {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {os : List (List (List Nat))} (hB : B c = some (.recr η s os)) :
    ∀ {ℓ : Nat} (ls : Fin ι.nlevels → Metalean.Level ℓ) (t : Fin ι.nsorts) (k : Fin (ι.nctors t)),
      0 < (ι.ctors t k).nfields → CtorTeleSorts E η t k ls := by
  intro ℓ ls t k hpos
  have hcT : c = mkRecName T := (findDecl_eq_some hrv).2.symm.trans hRn
  obtain ⟨ι', η', s', lps₀, Is, Cs, Rs, orders, hb, rfl, -, -, hBc, -, rfl, rfl⟩ :=
    MutFrag.rec_block_mut (σ := ⟨decls, fun _ => false, fun _ => none⟩) hG.prog hG.sub hrv hT hcT
      hblk
  rw [hBc] at hB
  cases hB
  obtain ⟨⟨ζ₀, E₀, B₀, η₀, hIB⟩, -, hfd, hrec, -, hctorB⟩ := hb
  have hmemI : ConstantInfo.inductInfo (Is t) ∈ IndBlock.decls Is Cs Rs := by
    simp [IndBlock.decls, List.mem_ofFn]
  have hmemC : ConstantInfo.ctorInfo (Cs t k) ∈ IndBlock.decls Is Cs Rs := by
    simp only [IndBlock.decls, List.mem_append, List.mem_flatten, List.mem_ofFn]
    exact .inl (.inr ⟨_, ⟨t, rfl⟩, List.mem_ofFn.mpr ⟨k, rfl⟩⟩)
  -- the sort `t` is bound to the block's head
  have hIt : B (Is t).name = some (.ind η t) := by
    obtain ⟨ι₂, η₂, s₂, hB₂, -⟩ := hG.prog.lookup_ind (hfd _ hmemI)
    obtain ⟨lps₂, Is₂, Cs₂, Rs₂, orders₂, hb₂⟩ := CasesWhred.ProgEnv.block hG.prog η₂
    obtain ⟨⟨_, _, _, _, hIB₂⟩, -, -, hrec₂, hindB₂, -⟩ := hb₂
    have hn₂ : (Is t).name = (Is₂ s₂).name := hindB₂ _ _ hB₂
    have hr₂ := hrec₂ s₂
    have hname : (Rs₂ s₂).name = (Rs t).name := by
      rw [(hIB₂.recr s₂).1, (hIB.recr t).1, hn₂]
    rw [hname, hrec t] at hr₂
    injection hr₂ with h1
    injection h1 with hι hη hs _
    subst hι
    cases hη
    cases hs
    exact hB₂
  have hfc := hfd _ hmemC
  obtain ⟨hctB, -, hind, hcidx, hnp, hnf, -, -⟩ := hIB.ctor t k
  obtain ⟨body, idx, hpeel, -, -⟩ := hIB.ctorType t k
  -- the Lean-side condition at the constructor and its minor
  obtain ⟨motives, mins, hsh, hcl⟩ := recIHs_lean_of_indBlock hIB s
  have h1 := hcl t k
  rcases hmi : mins[((List.ofFn fun t => ι.nctors t).take t.val).sum + k.val]? with _ | mi
  · rw [hmi] at h1; cases h1
  rw [hmi, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
  have hoff : (((List.ofFn Is).take t.val).map (·.ctors.length)).sum =
      ((List.ofFn fun t => ι.nctors t).take t.val).sum := by
    rw [List.map_take, List.map_ofFn]
    congr 3
    funext t'
    simp only [Function.comp_apply]
    rw [(hIB.ind t').2.2.2.2.2.1, List.length_ofFn]
  have hLk := hL1 motives mins hsh t.val (Is t)
    (by rw [List.getElem?_ofFn]; simp) k.val (Cs t k).name
    (by rw [(hIB.ind t).2.2.2.2.2.1, List.getElem?_ofFn]; simp) (Cs t k) hfc mi
    (by rw [hoff]; exact hmi)
  obtain ⟨ι₃, η₃, s₃, k₃, order₃, hB₃, H⟩ := ctorTeleSorts_of_lookupPC hG.wf hG.prog hfc
    (by rw [hnf]; omega) hLk.1 (by rw [hnp]; exact hpeel)
  obtain ⟨ι₄, η₄, s₄, k₄, order₄, hB₄, hcidx₄, -, -, -, hI₄⟩ := hG.prog.lookup_ctor hfc
  rw [hB₃] at hB₄
  cases hB₄
  rw [hind, hIt] at hI₄
  cases hI₄
  have hk : k₃ = k := Fin.ext (by rw [← hcidx₄, hcidx])
  subst hk
  have hord : order₃ = orders t k₃ := hctorB _ _ _ _ hB₃
  obtain ⟨-, -, -, -, -, -, -, hperm⟩ := hG.prog.metaOrderOK _ η t k₃ order₃ hB₃
  have hlen : order₃.length = (ι.ctors t k₃).nfields + (ι.ctors t k₃).nrecFields := by
    rw [hperm.length_eq, List.length_range]
  have hndO : order₃.Nodup := hperm.nodup_iff.2 List.nodup_range
  refine H (fun π πinv hπ j hj o ho hor => hLk.2 j (by rw [hnf]; exact hj) fun h hh hfj => ?_) ls
  -- an induction hypothesis about field `j` puts `j` at a recursive position of the order
  obtain ⟨r, hr, hhr⟩ := List.getElem_of_mem hh
  have h2 := congrArg (·[r]?) h1.2
  simp only [List.getElem?_map, List.getElem?_eq_getElem hr, Option.map_some,
    List.getElem?_ofFn] at h2
  split at h2
  · rename_i hrn
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    have hf : h.field = order₃[(ι.ctors t k₃).nfields + r]'(by omega) := by
      rw [← hhr, h2.2.1, ← hord, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    unfold Metalean.Frontend.orderMaps? at hπ
    simp only [hlen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hπ
    obtain ⟨rfl, -⟩ := hπ
    simp only [Option.bind_eq_some_iff] at ho
    obtain ⟨o', ho', hlt⟩ := ho
    split at hlt
    · cases hlt
      obtain ⟨hol, hoe, -⟩ := List.idxOf?_eq_some_iff.1 ho'
      have hlt2 : (ι.ctors t k₃).nfields + r < order₃.length := by omega
      have := (List.Nodup.getElem_inj_iff hndO (hi := hol) (hj := hlt2)).1
        (by rw [hoe, ← hfj, hf])
      have hor' : o' < (ι.ctors t k₃).nfields := hor
      omega
    · cases hlt
  · cases h2

section Trav

open EraseProof.Steps EraseProof.RecFix EraseProof.MutFrag EraseProof.TravFrame

/-- **The recursor step under route 6's widened test with the hook at the head only**
(`visitApp_recV6`, whose hook is used at the spine's head recursor only). -/
theorem visitApp_recV6H (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {e : Lean.Expr} {c : Name} {us : List Level}
    {rv : RecursorVal} (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hrv : findDecl decls c = some (.recInfo rv))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hmf : MachineFree cfg e)
    (hnp : NatPlain cfg e)
    (hrfV : RecInFragmentV cfg decls rv) (hrfA : ∀ a ∈ spineArgs e, RecShaped cfg decls a)
    (hook : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (os : List (List (List Nat))), B c = some (.recr η s os) → Route6Inh E η)
    (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  rcases hrfV with hin | ⟨T₁, ivs₁, cvs₁, hRn₁, hT₁, hblk₁, hsh₁, hnc₁, hsc₁⟩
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
    exact visitApp_rec_mutV hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hRn hT hblk hni hivT hrni
      hbnd hnsc hlp hrfA hok he ht
      (fun η s os hB => route6V_of_binding hG hrv hRn₁ hT₁ hblk₁ hsh₁ hnc₁ hB
        (hook η s os hB)) hrun

/-- **The recursor step at a head of `RecInFragmentV` from the Lean-side condition at the head's
block**, asked only when the head is not in `RecInFragment` (`visitApp_rec` otherwise;
`visitApp_recV6H` with `route6Inh_of_binding` and `ctorTeleSorts_of_declsL1`). -/
theorem visitApp_recV6E (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {e : Lean.Expr} {c : Name} {us : List Level}
    {rv : RecursorVal} (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hrv : findDecl decls c = some (.recInfo rv))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hmf : MachineFree cfg e)
    (hnp : NatPlain cfg e)
    (hrfV : RecInFragmentV cfg decls rv) (hrfA : ∀ a ∈ spineArgs e, RecShaped cfg decls a)
    (hL1 : ∀ (T : Name) (ivs : List InductiveVal) (cvs : List ConstructorVal),
      rv.name = mkRecName T → T ∈ rv.all →
      EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs) →
      StepsG.recShapeGenInFragment rv ivs cvs = true → noRecCtorB rv ivs cvs = true →
      recStaysConstant cfg.nat rv ivs cvs = false → ¬ RecInFragment cfg decls rv →
      CtorSortFieldsL P rv ivs cvs)
    (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  by_cases hin : RecInFragment cfg decls rv
  · have hrf : RecShaped cfg decls e := by
      rw [← mkAppN_spine e, mkAppN_toArray, hfn]
      refine StepsG.foldl_predC (Q := RecShaped cfg decls) (fun _ _ hf ha => ⟨hf, ha⟩) ?_ hrfA
      intro rv' hrv'
      rw [hrv] at hrv'
      cases hrv'
      exact .inl hin
    exact visitApp_recOld hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hrf hin hok he ht hrun
  rcases hrfV with hin' | ⟨T₁, ivs₁, cvs₁, hRn₁, hT₁, hblk₁, hsh₁, hnc₁, hsc₁⟩
  · exact absurd hin' hin
  refine visitApp_recV6H hG ih hfn hci hca hrv hctx hsc hocc hmf hnp
    (.inr ⟨T₁, ivs₁, cvs₁, hRn₁, hT₁, hblk₁, hsh₁, hnc₁, hsc₁⟩) hrfA ?_ hok he ht hrun
  intro ι η s os hB ℓ n' Γ' s₂ ls l ps₀ ms mins is maj T₂ hΓ hR t' k
  exact route6Inh_of_binding hG hrv hRn₁ hT₁ hblk₁ hsh₁ hnc₁ hB
    (ctorTeleSorts_of_declsL1 hG hrv hRn₁ hT₁ hblk₁
      (hL1 T₁ ivs₁ cvs₁ hRn₁ hT₁ hblk₁ hsh₁ hnc₁ hsc₁ hin) hB) hΓ hR t' k

end Trav

/-! ## Route 6's condition on the closure, decided by eraser code -/

/-- The existing shapes of the fragment test (`RecInFragment`'s Boolean). -/
def oldShapes (r : RecursorVal) (ivs : List InductiveVal) (cvs : List ConstructorVal) : Bool :=
  recShapeInFragment r ivs cvs || recShapeIdxInFragment r ivs cvs || recShapeIdxIhInFragment r ivs cvs

theorem recBlockE_eq (decls : List ConstantInfo) (rv : RecursorVal) :
    recBlockE decls rv = EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv := rfl

/-- **Soundness of `route6ClosureE`**: the hypothesis of `visitApp_recV6E` at every recursor of
the closure, from the eraser's Boolean on the closure (`ctorSortFieldsE_eq`,
`ctorSortFieldsB_sound`, `ctorSortFieldsL_mono`). -/
theorem route6ClosureE_sound (hsub : SubEnv decls P)
    (h : route6ClosureE oldShapes decls = true) {c : Name} {rv : RecursorVal}
    (hrv : findDecl decls c = some (.recInfo rv)) :
    ∀ (T : Name) (ivs : List InductiveVal) (cvs : List ConstructorVal),
      rv.name = mkRecName T → T ∈ rv.all →
      EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs) →
      StepsG.recShapeGenInFragment rv ivs cvs = true → noRecCtorB rv ivs cvs = true →
      recStaysConstant cfg.nat rv ivs cvs = false → ¬ RecInFragment cfg decls rv →
      CtorSortFieldsL P rv ivs cvs := by
  intro T ivs cvs hRn hT hblk hsh hnr hsc hnin
  have hold : oldShapes rv ivs cvs = false := by
    cases ho : oldShapes rv ivs cvs
    · rfl
    · exact absurd ⟨T, ivs, cvs, hRn, hT, hblk, ho, hsc⟩ hnin
  have h1 := List.all_eq_true.1 h _ (findDecl_eq_some hrv).1
  simp only [recBlockE_eq, hblk] at h1
  simp only [hold, recShapeGenE_eq, noRecCtorE_eq, hsh, hnr, Bool.and_self, Bool.not_true,
    Bool.or_false, Bool.false_or] at h1
  rw [ctorSortFieldsE_eq] at h1
  exact ctorSortFieldsL_mono (σ := ⟨decls, fun _ => false, fun _ => none⟩) hsub hblk
    (ctorSortFieldsB_sound h1)

section Trav

open EraseProof.Steps EraseProof.RecFix EraseProof.MutFrag EraseProof.TravFrame

/-- **The recursor step at a head of `RecInFragmentV` from the eraser's Boolean on the closure**
(`visitApp_recV6E` with `route6ClosureE_sound`): the form of the dispatch once `collectDeps`
checks `route6ClosureE oldShapes` and `declExclusion` admits route 6's shape. -/
theorem visitApp_recV6R (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {e : Lean.Expr} {c : Name} {us : List Level}
    {rv : RecursorVal} (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hrv : findDecl decls c = some (.recInfo rv))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hmf : MachineFree cfg e)
    (hnp : NatPlain cfg e)
    (hrfV : RecInFragmentV cfg decls rv) (hrfA : ∀ a ∈ spineArgs e, RecShaped cfg decls a)
    (hC : route6ClosureE oldShapes decls = true)
    (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitApp_recV6E hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hrfV hrfA
    (route6ClosureE_sound hG.sub hC hrv) hok he ht hrun

end Trav

end Middle.Feat.BrecOn
