import EraseProof.Core.Route6.Card4H
import EraseProof.Core.Route6.Card6K

/-!
# The hook of route 6 from the constructors' telescopes

* `route6Inh_of_binding`: `Route6Inh` at a recursor binding of the fourth case's shape with
  `noRecCtorB`, from `CtorTeleSorts` at the block's constructors with an ordinary field
  (`route6Inh_of_ctorTeles`; the conditions on the signature as in `route6V_of_binding`).
* `BindsCtorTeleSorts`: `CtorTeleSorts` at the constructors of the block of every recursor binding
  of `RecInFragmentV`'s second case; `bindsRoute6InhV_of_ctorTeles`: it gives the hook
  `BindsRoute6InhV` of `visitApp_recV6`; `bindsCtorTeleSorts_of_noRec` its vacuous witness.
* `CtorSortFields`, `bindsCtorTeleSorts_of_decls`: the hook from the program's constructors
  (distinct universe parameters; a sort `Sort 0` or `Sort (u + 1)` at the Lean position of every
  ordinary field of Metalean).
* `CtorSortFieldsL`, `bindsCtorTeleSorts_of_declsL`: the same from a condition on the Lean
  declarations alone (every field of a constructor that no induction hypothesis of its minor is
  about has type `Sort 0` or `Sort (u + 1)`; distinct universe parameters).
* `visitApp_recV6L`: the traversal's recursor step under the widened test `RecInFragmentV` from
  that condition, with no hook left.

Counterpart: none in MetaRocq (see `Card4G.lean`).
-/

open Lean Erasure EraseProof
open Metalean (Defeq EnvWF Head)

namespace Middle.Feat.BrecOn

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **`Route6Inh` at one recursor binding from the constructors' telescopes**: for the recursor of
a block in the fourth case's shape (`StepsG.recShapeGenInFragment`) with `noRecCtorB`. -/
theorem route6Inh_of_binding (hG : Steps.CoreEnv E B P decls view cfg) {c : Name}
    {rv : RecursorVal} {T : Name} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {os : List (List (List Nat))}
    (hrv : findDecl decls c = some (.recInfo rv)) (hRn : rv.name = mkRecName T) (hT : T ∈ rv.all)
    (hblk : EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs))
    (hsh : StepsG.recShapeGenInFragment rv ivs cvs = true)
    (hnr : noRecCtorB rv ivs cvs = true)
    (hB : B c = some (.recr η s os))
    (hD : ∀ {ℓ : Nat} (ls : Fin ι.nlevels → Metalean.Level ℓ) (t : Fin ι.nsorts)
      (k : Fin (ι.nctors t)), 0 < (ι.ctors t k).nfields → CtorTeleSorts E η t k ls) :
    Route6Inh E η := by
  have hcT : c = mkRecName T := (findDecl_eq_some hrv).2.symm.trans hRn
  obtain ⟨ι', η', s', lps₀, Is, Cs, Rs, orders, hb, rfl, -, -, hBc, -, rfl, rfl⟩ :=
    MutFrag.rec_block_mut (σ := ⟨decls, fun _ => false, fun _ => none⟩) hG.prog hG.sub hrv hT hcT
      hblk
  rw [hBc] at hB
  cases hB
  obtain ⟨⟨ζ₀, E₀, B₀, η₀, hIB⟩, -, -, -, -, -⟩ := hb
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
  have hni : ∀ s₁, ι.nindices s₁ = 0 := fun s₁ => by
    rw [← (hIB.ind s₁).2.2.2.2.1]
    exact (hivs0 (Is s₁) (List.mem_ofFn.2 ⟨s₁, rfl⟩)).1
  obtain ⟨c₁, hc₁⟩ := noRecCtor_of_indBlock hIB s fun motives minors hrs s₁ =>
    noRecCtorB_sound hnr motives minors hrs (Is s₁) (List.mem_ofFn.2 ⟨s₁, rfl⟩)
  intro ℓ n Γ s₂ ls l ps ms mins is maj T₂ hΓ hR t k
  exact route6Inh_of_ctorTeles hG.wf hni (arity0_of_indBlock hIB s hbnd) c₁ hc₁ hD hΓ hR t k

/-- **The hook of route 6 in terms of the constructors' telescopes**: at the binding of the
recursor of every block of `RecInFragmentV`'s second case, every constructor of the block with an
ordinary field has `CtorTeleSorts` at every universe levels. -/
def BindsCtorTeleSorts (E : Metalean.Env ζ) (B : Binds ζ) (decls : List ConstantInfo) : Prop :=
  ∀ {c : Name} {rv : RecursorVal} {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (os : List (List (List Nat))),
    findDecl decls c = some (.recInfo rv) →
    (∃ T ivs cvs, rv.name = mkRecName T ∧ T ∈ rv.all ∧
      EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs) ∧
      StepsG.recShapeGenInFragment rv ivs cvs = true ∧ noRecCtorB rv ivs cvs = true) →
    B c = some (.recr η s os) →
    ∀ {ℓ : Nat} (ls : Fin ι.nlevels → Metalean.Level ℓ) (t : Fin ι.nsorts)
      (k : Fin (ι.nctors t)), 0 < (ι.ctors t k).nfields → CtorTeleSorts E η t k ls

/-- **`BindsCtorTeleSorts` gives the hook `BindsRoute6InhV`** of `visitApp_recV6`. -/
theorem bindsRoute6InhV_of_ctorTeles (hG : Steps.CoreEnv E B P decls view cfg)
    (h : BindsCtorTeleSorts E B decls) : BindsRoute6InhV E B decls := by
  intro c rv ι η s os hrv hfrag hB
  obtain ⟨T, ivs, cvs, hRn, hT, hblk, hsh, hnr⟩ := hfrag
  intro ℓ n Γ s₂ ls l ps ms mins is maj T₂ hΓ hR t k
  exact route6Inh_of_binding hG hrv hRn hT hblk hsh hnr hB
    (h η s os hrv ⟨T, ivs, cvs, hRn, hT, hblk, hsh, hnr⟩ hB) hΓ hR t k

/-- `BindsCtorTeleSorts` holds of a closure without recursors (vacuously): it is satisfiable. -/
theorem bindsCtorTeleSorts_of_noRec (h : ∀ c rv, findDecl decls c ≠ some (.recInfo rv)) :
    BindsCtorTeleSorts E B decls := by
  intro c rv _ _ _ _ hrv
  exact absurd hrv (h c rv)

/-- **The sort condition on a constructor of the program** (the Lean-side premise of
`ctorTeleSorts_of_lookup` at the constructor's binding): the Lean binder at the Lean position of
every ordinary field of Metalean is in `LeanFieldInh` (a sort `Sort 0` or `Sort (u + 1)`, or an
inductive type of the program without indices, applied to its parameters, that has a constructor
without fields). -/
def CtorSortFields (P : List ConstantInfo) (B : Binds ζ) (c : Name) (cv : ConstructorVal) :
    Prop :=
  ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (k : Fin (ι.nctors s)) (order : List Nat), B c = some (.ctor η s k order) →
    ∀ (π πinv : Fin ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields) →
      Option (Fin ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields))),
    Metalean.Frontend.orderMaps? order ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields) =
      some (π, πinv) →
    ∀ (j : Nat) (hj : j < (ι.ctors s k).nfields + (ι.ctors s k).nrecFields)
      (o : Fin ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields)), π ⟨j, hj⟩ = some o →
      o.val < (ι.ctors s k).nfields →
      ∃ (x : Name) (A b : Lean.Expr) (bi : BinderInfo),
        peelForalls (cv.numParams + j) cv.type = some (.forallE x A b bi) ∧ LeanFieldInhPC P cv A

/-- **`BindsCtorTeleSorts` from the program's constructors.** When every constructor of the
program has distinct universe parameters and `CtorSortFields`, the hook holds: the block of a
recursor binding is a block of the program (`MutFrag.rec_block_mut`), its sorts and constructors
are bound to the block's head (the sort through its recursor's binding, the constructor through
`ProgEnv.lookup_ctor`), and `ctorTeleSorts_of_lookup` applies. -/
theorem bindsCtorTeleSorts_of_decls (hG : Steps.CoreEnv E B P decls view cfg)
    (hL : ∀ (c : Name) (cv : ConstructorVal), findDecl P c = some (.ctorInfo cv) →
      cv.levelParams.Nodup ∧ CtorSortFields P B c cv) : BindsCtorTeleSorts E B decls := by
  intro c rv ι η s os hrv hfrag hB ℓ ls t k hpos
  obtain ⟨T, ivs, cvs, hRn, hT, hblk, hsh, hnr⟩ := hfrag
  have hcT : c = mkRecName T := (findDecl_eq_some hrv).2.symm.trans hRn
  obtain ⟨ι', η', s', lps₀, Is, Cs, Rs, orders, hb, rfl, -, -, hBc, -, rfl, rfl⟩ :=
    MutFrag.rec_block_mut (σ := ⟨decls, fun _ => false, fun _ => none⟩) hG.prog hG.sub hrv hT hcT
      hblk
  rw [hBc] at hB
  cases hB
  obtain ⟨⟨ζ₀, E₀, B₀, η₀, hIB⟩, -, hfd, hrec, -, -⟩ := hb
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
  obtain ⟨ι₃, η₃, s₃, k₃, order₃, hB₃, H⟩ := ctorTeleSorts_of_lookupPC hG.wf hG.prog hfc
    (by rw [hnf]; omega) (hL _ _ hfc).1 (by rw [hnp]; exact hpeel)
  obtain ⟨ι₄, η₄, s₄, k₄, order₄, hB₄, hcidx₄, -, -, -, hI₄⟩ := hG.prog.lookup_ctor hfc
  rw [hB₃] at hB₄
  cases hB₄
  rw [hind, hIt] at hI₄
  cases hI₄
  have hk : k₃ = k := Fin.ext (by rw [← hcidx₄, hcidx])
  subst hk
  exact H (fun π πinv hπ j hj o ho hor => (hL _ _ hfc).2 η t k₃ order₃ hB₃ π πinv hπ j hj o ho
    hor) ls

/-- **The Lean-side sort condition on the constructors of a recursor's block**: for every
constructor of the block, with the minor that `recShape` reads from the recursor's type at its
position, the universe parameters are distinct and every field that no induction hypothesis of
the minor is about has a type in `LeanFieldInh` (`Sort 0`, `Sort (u + 1)`, or an inductive type
of the program without indices, applied to its parameters, that has a constructor without
fields). A condition on the Lean declarations
(decidable: finitely many constructors, fields and hypotheses). -/
def CtorSortFieldsL (P : List ConstantInfo) (rv : RecursorVal) (ivs : List InductiveVal)
    (cvs : List ConstructorVal) : Prop :=
  ∀ motives minors, recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors) →
    ∀ (j : Nat) (iv : InductiveVal), ivs[j]? = some iv → ∀ (k : Nat) (cn : Name),
      iv.ctors[k]? = some cn → ∀ cv, findDecl P cn = some (.ctorInfo cv) →
      ∀ mi, minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi →
      cv.levelParams.Nodup ∧ ∀ f < cv.numFields, (∀ h ∈ mi.ihs, h.field ≠ f) →
        ∃ (x : Name) (A b : Lean.Expr) (bi : BinderInfo),
          peelForalls (cv.numParams + f) cv.type = some (.forallE x A b bi) ∧ LeanFieldInhPC P cv A

/-- **`BindsCtorTeleSorts` from the Lean-side sort condition** (`bindsCtorTeleSorts_of_decls`
with `CtorSortFields` derived): a Lean field at the Lean position of an ordinary field of
Metalean is not the field of an induction hypothesis of the minor, since the hypotheses are about
the fields at the order's recursive positions (`IndBlock.recIHs`) and the order has no
duplicates (`ProgEnv.metaOrderOK`). -/
theorem bindsCtorTeleSorts_of_declsL (hG : Steps.CoreEnv E B P decls view cfg)
    (hL : ∀ (c : Name) (rv : RecursorVal) (ivs : List InductiveVal) (cvs : List ConstructorVal),
      findDecl decls c = some (.recInfo rv) →
      EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs) →
      CtorSortFieldsL P rv ivs cvs) : BindsCtorTeleSorts E B decls := by
  intro c rv ι η s os hrv hfrag hB ℓ ls t k hpos
  obtain ⟨T, ivs, cvs, hRn, hT, hblk, hsh, hnr⟩ := hfrag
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
  have hLk := hL _ _ _ _ hrv hblk motives mins hsh t.val (Is t)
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
theorem visitApp_recV6L (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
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
      CtorSortFieldsL P rv ivs cvs)
    (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitApp_recV6 hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hrfV hrfA
    (bindsRoute6InhV_of_ctorTeles hG (bindsCtorTeleSorts_of_declsL hG hL)) hok he ht hrun

end Trav

end Middle.Feat.BrecOn
