import EraseProof.Core.Route6.Card4C

/-!
# The Lean-side condition on the eraser's closure

The eraser reads the closure `decls` of the program `P` (`SubEnv decls P`), and
`visitApp_recV6L` asks `CtorSortFieldsL P` of the blocks of the closure's recursors. The
condition is monotone in the list of declarations where the block is read:

* `leanFieldInh_mono`, `ctorNoRecL_mono`: `LeanFieldInh` and `CtorNoRecL` on a sub-environment
  hold on the program.
* `ctorSortFieldsL_mono`: `CtorSortFieldsL` on a sub-environment in which the recursor's block
  is read (`EvalEnv.recBlock?`) holds on the program.
* `visitApp_recV6B`: the traversal's recursor step under route 6's widened test from the
  decision `ctorSortFieldsB` evaluated on the closure.
* `ctorSortClosureB`, `ctorSortClosureB_sound`, `visitApp_recV6C`: one Boolean test on the
  closure (the decision at the block of every recursor of the closure) and the step from it.
* `viewRecs`, `viewRec_sound`, `subEnv_viewRecs`, `ctorSortClosureVB`,
  `ctorSortClosureVB_sound`, `visitApp_recV6D`: the same test on the closure extended by the
  recursors of its inductive types, found through the eraser's view (`ViewAgrees`); the closure
  need not contain them (closedness under dependencies does not require it), and the case of a
  field whose type is an inductive type all of whose constructors have fields reads one.

Counterpart: none in MetaRocq (the monotonicity is `weakening_env`, `MR P/PCUICWeakeningEnv.v`,
for a decidable test).
-/

open Lean Erasure EraseProof
open Metalean (Defeq EnvWF Head)

namespace Middle.Feat.BrecOn

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P D decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- `CtorNoRecL` on a sub-environment holds on the program. -/
theorem ctorNoRecL_mono (hsub : SubEnv D P) {iv : InductiveVal} {k : Nat}
    (h : CtorNoRecL D iv k) : CtorNoRecL P iv k := by
  obtain ⟨hall, hni, hctors, rv, motives, minors, mi, hrv, hsh, hmi, hihs⟩ := h
  have hctors' : ∀ c ∈ iv.ctors, ∃ cv, findDecl P c = some (.ctorInfo cv) := fun c hc => by
    obtain ⟨cv, hcv⟩ := hctors c hc
    exact ⟨cv, Extend.findDecl_sub hsub hcv⟩
  have hmap : iv.ctors.map (ctorNumFields P) = iv.ctors.map (ctorNumFields D) :=
    List.map_congr_left fun c hc => by
      obtain ⟨cv, hcv⟩ := hctors c hc
      simp only [ctorNumFields, hcv, Extend.findDecl_sub hsub hcv]
  exact ⟨hall, hni, hctors', rv, motives, minors, mi, Extend.findDecl_sub hsub hrv,
    by rw [hmap]; exact hsh, hmi, hihs⟩

/-- `LeanFieldInh` on a sub-environment holds on the program. -/
theorem leanFieldInh_mono (hsub : SubEnv D P) {A : Lean.Expr} (h : LeanFieldInh D A) :
    LeanFieldInh P A := by
  induction h with
  | sort u hu => exact .sort u hu
  | ind I us args iv cn cv hI hargs hni hcn hcv hnf =>
    exact .ind I us args iv cn cv (Extend.findDecl_sub hsub hI) hargs hni hcn
      (Extend.findDecl_sub hsub hcv) hnf
  | indF I us args iv k cn cv A isP RL hI hargs hcn hcv hnd hNR hpeel hPar _ _ ihF ihArgs =>
    exact .indF I us args iv k cn cv A isP RL (Extend.findDecl_sub hsub hI) hargs hcn
      (Extend.findDecl_sub hsub hcv) hnd (hNR.imp (ctorNoRecL_mono hsub) (ctorNoRecLM_mono hsub)) hpeel hPar ihF ihArgs
  | pi x A bi _ ih => exact .pi x A bi ih
  | abbr d us dv hd _ ih => exact .abbr d us dv (Extend.findDecl_sub hsub hd) ih

/-- **The field condition with its closed-constant case is monotone in the program**:
`leanFieldInh_mono`, and the closed constant
found in the sub-list is found in the program (`Extend.findDecl_sub`). -/
theorem leanFieldInhPC_mono (hsub : SubEnv D P) {cv : ConstructorVal} {A : Lean.Expr}
    (h : LeanFieldInhPC D cv A) : LeanFieldInhPC P cv A := by
  rcases h with h | ⟨d, ci, hd, hty, hlp⟩
  · exact .inl (h.imp (leanFieldInh_mono hsub) id)
  · exact .inr ⟨d, ci, Extend.findDecl_sub hsub hd, hty, hlp⟩

/-- A `mapM` into `Option` that succeeds, succeeds at every element. -/
theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, x, hx => by cases hx
  | a :: l, r, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y, hy⟩
    · exact mapM_some_mem hys x hx

/-- **`CtorSortFieldsL` on a sub-environment in which the recursor's block is read holds on the
program**: the constructors of the block are those of the sub-environment
(`EvalEnv.recBlock?`), and `LeanFieldInh` is monotone. -/
theorem ctorSortFieldsL_mono {σ : EvalEnv} (hsub : SubEnv σ.decls P) {rv : RecursorVal}
    {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hblk : σ.recBlock? rv = some (ivs, cvs))
    (h : CtorSortFieldsL σ.decls rv ivs cvs) : CtorSortFieldsL P rv ivs cvs := by
  intro motives minors hsh j iv hiv k cn hcn cv hcv mi hmi
  unfold EvalEnv.recBlock? at hblk
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hblk
  obtain ⟨ivs', -, cvs', hcvs, rfl, rfl⟩ := hblk
  have hmem : cn ∈ ivs'.flatMap (·.ctors) :=
    List.mem_flatMap.2 ⟨iv, List.mem_of_getElem? hiv, List.mem_of_getElem? hcn⟩
  obtain ⟨cv', hcv'⟩ := mapM_some_mem hcvs cn hmem
  unfold EvalEnv.ctorOf? at hcv'
  split at hcv'
  · rename_i cv₀ hcv₀
    have h1 := Extend.findDecl_sub hsub hcv₀
    rw [hcv] at h1
    injection h1 with h1
    injection h1 with h1
    subst h1
    obtain ⟨hnd, hf⟩ := h motives minors hsh j iv hiv k cn hcn cv hcv₀ mi hmi
    refine ⟨hnd, fun f hfl hne => ?_⟩
    obtain ⟨x, A, b, bi, hp, hA⟩ := hf f hfl hne
    exact ⟨x, A, b, bi, hp, leanFieldInhPC_mono hsub hA⟩
  · cases hcv'

/-- **The decision on a closure**: `ctorSortFieldsB`, evaluated on `decls`, holds of the block
(`EvalEnv.recBlock?`) of every recursor of `decls`. One Boolean test on the eraser's closure. -/
def ctorSortClosureB (decls : List ConstantInfo) : Bool :=
  decls.all fun ci =>
    match ci with
    | .recInfo rv =>
      match EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv with
      | some (ivs, cvs) => ctorSortFieldsB decls rv ivs cvs
      | none => true
    | _ => true

/-- **Soundness of the decision on a closure.** -/
theorem ctorSortClosureB_sound (h : ctorSortClosureB decls = true) (c : Name)
    (rv : RecursorVal) (ivs : List InductiveVal) (cvs : List ConstructorVal)
    (hc : findDecl decls c = some (.recInfo rv))
    (hblk : EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs)) :
    ctorSortFieldsB decls rv ivs cvs = true := by
  unfold ctorSortClosureB at h
  have h1 := List.all_eq_true.1 h _ (findDecl_eq_some hc).1
  simp only [hblk] at h1
  exact h1

/-! ## The recursors of the closure's inductive types, through the eraser's view -/

/-- The recursors, found through the view, of the inductive types of `decls`. -/
def viewRecs (view : EnvView) (decls : List ConstantInfo) : List ConstantInfo :=
  decls.filterMap fun ci =>
    match ci with
    | .inductInfo iv =>
      match view.find? (mkRecName iv.name) with
      | some (.recInfo rv) => some (.recInfo rv)
      | _ => none
    | _ => none

/-- **The recursor that the view finds for an inductive type of the program is the program's**
(`CasesWhred.ProgEnv.block`: the block's recursor is a declaration of the program;
`ViewAgrees`). -/
theorem viewRec_sound (henv : ProgEnv P ζ E B) (hview : ViewAgrees view P) {iv : InductiveVal}
    (hI : findDecl P iv.name = some (.inductInfo iv)) {rv : RecursorVal}
    (hv : view.find? (mkRecName iv.name) = some (.recInfo rv)) :
    findDecl P (mkRecName iv.name) = some (.recInfo rv) := by
  obtain ⟨ι, η, s, hB, -⟩ := henv.lookup_ind hI
  obtain ⟨lps, Is, Cs, Rs, orders, hb⟩ := CasesWhred.ProgEnv.block henv η
  obtain ⟨⟨ζ₀, E₀, B₀, η₀, hIB⟩, -, hfd, -, hindB, -⟩ := hb
  have hn : iv.name = (Is s).name := hindB _ _ hB
  have hmemI : ConstantInfo.inductInfo (Is s) ∈ IndBlock.decls Is Cs Rs := by
    simp [IndBlock.decls, List.mem_ofFn]
  have hivs : iv = Is s := by
    have h1 := hfd _ hmemI
    have h2 : (ConstantInfo.inductInfo (Is s)).name = iv.name := hn.symm
    rw [h2, hI] at h1
    injection h1 with h1
    injection h1
  subst hivs
  have hmemR : ConstantInfo.recInfo (Rs s) ∈ IndBlock.decls Is Cs Rs := by
    simp [IndBlock.decls, List.mem_ofFn]
  have h1 := hfd _ hmemR
  have h2 : (ConstantInfo.recInfo (Rs s)).name = mkRecName (Is s).name := (hIB.recr s).1
  have h3 := hview _ (findDecl_eq_some h1).1
  rw [h2] at h1 h3
  rw [hv] at h3
  rw [h3]
  exact h1

/-- A sub-environment of the program extended by declarations of the program is one. -/
theorem subEnv_append (hsub : SubEnv decls P) {X : List ConstantInfo}
    (hX : ∀ ci ∈ X, findDecl P ci.name = some ci) : SubEnv (decls ++ X) P := by
  intro ci hci
  rcases List.mem_append.1 hci with h | h
  · exact hsub ci h
  · exact hX ci h

/-- A sub-environment of the program is one of its extensions. -/
theorem subEnv_append_left (hsub : SubEnv decls P) (X : List ConstantInfo) :
    SubEnv decls (decls ++ X) := by
  intro ci hci
  rw [findDecl_append]
  cases hd : findDecl decls ci.name with
  | none => exact absurd (List.mem_map_of_mem hci) (not_mem_of_findDecl_none hd)
  | some ci' =>
    obtain ⟨hm, hn⟩ := findDecl_eq_some hd
    have h1 := hsub ci' hm
    rw [hn, hsub ci hci] at h1
    injection h1 with h1
    rw [h1]
    rfl

/-- **The closure extended by the recursors of its inductive types, found through the view, is a
sub-environment of the program.** -/
theorem subEnv_viewRecs (henv : ProgEnv P ζ E B) (hview : ViewAgrees view P)
    (hsub : SubEnv decls P) : SubEnv (decls ++ viewRecs view decls) P := by
  refine subEnv_append hsub fun ci hci => ?_
  unfold viewRecs at hci
  obtain ⟨ci₀, hci₀, h⟩ := List.mem_filterMap.1 hci
  split at h
  · rename_i iv
    split at h
    · rename_i rv hv
      injection h with h
      subst h
      have hI : findDecl P iv.name = some (.inductInfo iv) := hsub _ hci₀
      have h1 := viewRec_sound henv hview hI hv
      have h2 : (ConstantInfo.recInfo rv).name = mkRecName iv.name := (findDecl_eq_some h1).2
      rw [h2]
      exact h1
    · cases h
  · cases h

/-- **The decision on a closure, with the recursors of the closure's inductive types found
through the view**: `ctorSortFieldsB`, evaluated on `decls` extended by `viewRecs view decls`,
holds of the block of every recursor of `decls`. The case of a field whose type is an inductive
type all of whose constructors have fields reads that type's recursor, which the closure need
not contain. -/
def ctorSortClosureVB (view : EnvView) (decls : List ConstantInfo) : Bool :=
  decls.all fun ci =>
    match ci with
    | .recInfo rv =>
      match EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv with
      | some (ivs, cvs) => ctorSortFieldsB (decls ++ viewRecs view decls) rv ivs cvs
      | none => true
    | _ => true

/-- **Soundness of the decision on a closure with the view's recursors**: `CtorSortFieldsL` at the
program, at the block of every recursor of the closure. -/
theorem ctorSortClosureVB_sound (henv : ProgEnv P ζ E B) (hview : ViewAgrees view P)
    (hsub : SubEnv decls P) (h : ctorSortClosureVB view decls = true) (c : Name)
    (rv : RecursorVal) (ivs : List InductiveVal) (cvs : List ConstructorVal)
    (hc : findDecl decls c = some (.recInfo rv))
    (hblk : EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs)) :
    CtorSortFieldsL P rv ivs cvs := by
  unfold ctorSortClosureVB at h
  have h1 := List.all_eq_true.1 h _ (findDecl_eq_some hc).1
  simp only [hblk] at h1
  have hblk' : EvalEnv.recBlock?
      ⟨decls ++ viewRecs view decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs) :=
    Extend.recBlock?_sub (subEnv_append_left hsub _) hblk
  exact ctorSortFieldsL_mono (σ := ⟨decls ++ viewRecs view decls, fun _ => false, fun _ => none⟩)
    (subEnv_viewRecs henv hview hsub) hblk' (ctorSortFieldsB_sound h1)

section Trav

open EraseProof.Steps EraseProof.RecFix EraseProof.MutFrag EraseProof.TravFrame

/-- **The recursor step of the traversal under route 6's widened test, from the decision on the
closure** (`visitApp_recV6L` with `ctorSortFieldsB_sound` and `ctorSortFieldsL_mono`): at a spine
whose head is a recursor of `RecInFragmentV` and whose arguments name recursors only in the
fragment's shape, a successful
`visitApp` run erases the spine, with erased dependencies and grown state, when
`ctorSortFieldsB`, evaluated on the closure `decls`, holds of the blocks of the closure's
recursors. -/
theorem visitApp_recV6B (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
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
    (hLB : ∀ (c : Name) (rv : RecursorVal) (ivs : List InductiveVal) (cvs : List ConstructorVal),
      findDecl decls c = some (.recInfo rv) →
      EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs) →
      ctorSortFieldsB decls rv ivs cvs = true)
    (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitApp_recV6L hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hrfV hrfA
    (fun c rv ivs cvs hc hblk =>
      ctorSortFieldsL_mono (σ := ⟨decls, fun _ => false, fun _ => none⟩) hG.sub hblk
        (ctorSortFieldsB_sound (hLB c rv ivs cvs hc hblk)))
    hok he ht hrun

/-- **The recursor step of the traversal under route 6's widened test, from one Boolean test on
the closure** (`visitApp_recV6B` with `ctorSortClosureB_sound`). -/
theorem visitApp_recV6C (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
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
    (hC : ctorSortClosureB decls = true)
    (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitApp_recV6B hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hrfV hrfA
    (ctorSortClosureB_sound hC) hok he ht hrun

/-- **The recursor step of the traversal under route 6's widened test, from one Boolean test on
the closure and the view** (`visitApp_recV6L` with `ctorSortClosureVB_sound`): as
`visitApp_recV6C`, with the recursors of the closure's inductive types found through a view that
agrees with the program. -/
theorem visitApp_recV6D (hG : CoreEnv E B P decls view cfg) (hview : ViewAgrees view P)
    {fuel : Nat}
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
    (hC : ctorSortClosureVB view decls = true)
    (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitApp_recV6L hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hrfV hrfA
    (ctorSortClosureVB_sound hG.prog hview hG.sub hC) hok he ht hrun

end Trav

end Middle.Feat.BrecOn
