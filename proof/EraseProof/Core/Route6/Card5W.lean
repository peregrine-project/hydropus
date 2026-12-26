import EraseProof.Core.Route6.Card4M

/-!
# Route 6's step with the Lean-side condition at the recursors of its shape only

`visitApp_recV6L` asks `CtorSortFieldsL P` at the block of every recursor of the closure. Its
hook `BindsCtorTeleSorts` reads the condition only at the recursors in route 6's shape
(`StepsG.recShapeGenInFragment` and `noRecCtorB`), so the condition is needed there only:

* `bindsCtorTeleSorts_of_declsLR`: `bindsCtorTeleSorts_of_declsL` with the hypothesis restricted
  to the recursors of route 6's shape;
* `visitApp_recV6LR`: the traversal's recursor step from it.

This is the form a per-recursor widening of the fragment test (`RecInFragment` with
`ctorSortFieldsB` at the recursors of route 6's shape) supplies: the fragment test
does not constrain the other recursors of the closure. Counterpart: none (route 6 has none).
-/

open Lean Erasure EraseProof
open Metalean (Defeq EnvWF Head)

namespace Middle.Feat.BrecOn

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **`BindsCtorTeleSorts` from the Lean-side sort condition at the recursors of route 6's shape** (`bindsCtorTeleSorts_of_decls`
with `CtorSortFields` derived): a Lean field at the Lean position of an ordinary field of
Metalean is not the field of an induction hypothesis of the minor, since the hypotheses are about
the fields at the order's recursive positions (`IndBlock.recIHs`) and the order has no
duplicates (`ProgEnv.metaOrderOK`). -/
theorem bindsCtorTeleSorts_of_declsLR (hG : Steps.CoreEnv E B P decls view cfg)
    (hL : ∀ (c : Name) (rv : RecursorVal) (ivs : List InductiveVal) (cvs : List ConstructorVal),
      findDecl decls c = some (.recInfo rv) →
      EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs) →
      StepsG.recShapeGenInFragment rv ivs cvs = true → noRecCtorB rv ivs cvs = true →
      CtorSortFieldsL P rv ivs cvs) : BindsCtorTeleSorts E B decls := by
  intro c rv ι η s os hrv hfrag hB ℓ ls t k hpos
  obtain ⟨T, ivs, cvs, hRn, hT, hblk, hsh0, hnr0⟩ := hfrag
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
  have hLk := hL _ _ _ _ hrv hblk hsh0 hnr0 motives mins hsh t.val (Is t)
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

/-- **The recursor step of the traversal under route 6's widened test, from the Lean-side sort
condition** (`visitApp_recV6` with its hook `BindsRoute6InhV` discharged by
`bindsRoute6InhV_of_ctorTeles` and `bindsCtorTeleSorts_of_declsL`): at a spine whose head is a
recursor of `RecInFragmentV` and whose arguments name recursors only in the fragment's shape, a successful `visitApp` run
erases the spine, with erased dependencies and grown state, when the blocks of the closure's
recursors satisfy `CtorSortFieldsL`. No hook on the environment remains. -/
theorem visitApp_recV6LR (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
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
    (hL : ∀ (c : Name) (rv : RecursorVal) (ivs : List InductiveVal) (cvs : List ConstructorVal),
      findDecl decls c = some (.recInfo rv) →
      EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs) →
      StepsG.recShapeGenInFragment rv ivs cvs = true → noRecCtorB rv ivs cvs = true →
      CtorSortFieldsL P rv ivs cvs)
    (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitApp_recV6 hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hrfV hrfA
    (bindsRoute6InhV_of_ctorTeles hG (bindsCtorTeleSorts_of_declsLR hG hL)) hok he ht hrun

end Trav

end Middle.Feat.BrecOn
