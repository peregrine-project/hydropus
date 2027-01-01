import EraseProof.Core.Route6.Card6V
import EraseProof.Machine.Iface12.HookT
import EraseProof.Machine.Iface11.FragW

/-!
# The typing premise at the recursors of a closure, checked on the declarations

`HookT` asks, at every recursor in `RecSimpleT1` outside `RecSimple` that heads a term of the fragment,
that the arguments of its typed spines are typed. The fragment test at `RecFlag.typed` admits such a
recursor only if it passes `route6SB`, and then `HookT` holds (`hookT_of_typed`): a recursor that is in
the closure only because its inductive type is there is not asked for anything. `hookSB` asks the
condition of every recursor of the closure. A recursor passes it in one of three cases:

* it is in the simple shape (`recSimpleB`);
* it is not in `RecSimpleT1`. This includes the recursor of an inductive proposition that eliminates
  only into propositions, as `Nat.le.rec`: it has as many universe parameters as its type. It also
  includes the recursors of mutual and nested blocks and those with an induction hypothesis that takes
  arguments. Nothing is proved here about the spines of these recursors: where one occurs in a term
  that the traversal reads and is not in the simple shape, the fragment test `constQWB` refuses the term;
* its block passes the conditions of route 6 (`route6SB`): no indices, induction hypotheses without
  arguments at any field position, a constructor without recursive fields, and field types in the
  inhabited class of `ctorSortFieldsE`. Examples are the tree `node left key right` with a key in `Nat`,
  and the same tree with a parameter `α` and a field `Option α`.

The class of field types is not complete. If a recursive field comes before an ordinary one, the check
refuses the recursor when a field has a parameter as its type (`node left (v : α) right`), or is a proof
such as `key < 10`, or has an inhabited type outside the class such as `Fin 1`.

`Iface17/HookR6.lean` has a check on the generated environment instead, for fields of types without
parameters.

Counterpart: none (PCUIC keeps constructor arguments in declaration order).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF Head)

namespace EraseProof.Machine.Iface17

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M EraseProof.Machine.Iface10
  EraseProof.Machine.Iface11 EraseProof.Machine.Iface12 Middle.Feat.BrecOn

/-- **A check of `HookT` on all recursors of a closure**: every recursor is in the simple shape,
or outside `RecSimpleT1`, or passes `route6SB`. It implies the condition at the recursors that terms
name (`constQWB_typed`), which the front asks. Counterpart: none. -/
def hookSB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Bool :=
  decls.all fun ci => match ci with
    | .recInfo rv => recSimpleB view cfg decls rv.name rv || !recSimpleT1B view cfg decls rv.name rv ||
        route6SB view decls rv
    | _ => true

section
variable {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}

/-- `recSimpleT1B` decides `RecSimpleT1`. Counterpart: none. -/
theorem recSimpleT1B_iff {c : Name} {rv : RecursorVal} :
    recSimpleT1B view cfg decls c rv = true ↔ RecSimpleT1 view cfg decls c rv := by
  refine ⟨recSimpleT1B_sound, ?_⟩
  rintro ⟨T, iv, cvs, motives, minors, hall, hcT, hTN, hblk, hsh, hb, hnsc, hlp⟩
  unfold recSimpleT1B
  simp only [hall, hblk, hsh, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  exact ⟨⟨⟨⟨hcT, hTN⟩, hb⟩, hnsc⟩, hlp⟩

/-- **A recursor with as many universe parameters as its inductive type is outside `RecSimpleT1`**:
the recursor of a proposition that eliminates only into propositions. Counterpart: none. -/
theorem not_recSimpleT1_of_small {c : Name} {rv : RecursorVal}
    (h : ∀ T iv, rv.all = [T] → findDecl decls T = some (.inductInfo iv) →
      rv.levelParams.length = iv.levelParams.length) : ¬ RecSimpleT1 view cfg decls c rv := by
  rintro ⟨T, iv, cvs, motives, minors, hall, -, -, hblk, -, -, -, hlp⟩
  exact hlp (h T iv hall (RecWhred.recBlock?_single hall hblk).1)

/-- A constant that passes the test at any parameter passes it at `recFlagTyped`, if the recursors of
the closure pass `hookSB`. Counterpart: none. -/
theorem constQWB_typed {fl : RecFlag} (hS : hookSB view cfg decls = true) {c : Name}
    (h : @constQWB fl view cfg decls c = true) : @constQWB recFlagTyped view cfg decls c = true := by
  unfold constQWB at h ⊢
  split at h
  · rename_i rv hrv
    obtain ⟨hmem, hname⟩ := findDecl_eq_some hrv
    have hc := List.all_eq_true.1 hS _ hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h hc ⊢
    rw [show rv.name = c from hname] at hc
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rcases hc with (hc | hc) | hc
      · exact .inl hc
      · rw [h.1.2] at hc
        cases hc
      · exact .inr (.inr ⟨⟨rfl, h.1.2⟩, .inr hc⟩)
  · exact h
  · exact h
  · exact h

/-- The check `hookTB` implies `hookSB`. Counterpart: none. -/
theorem hookSB_of_hookTB (h : hookTB view cfg decls = true) : hookSB view cfg decls = true := by
  refine List.all_eq_true.2 fun ci hci => ?_
  have h1 := List.all_eq_true.1 h ci hci
  cases ci with
  | recInfo rv =>
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with hn | h1
    · have hT : recSimpleT1B view cfg decls rv.name rv = false := by
        rw [Bool.eq_false_iff]
        intro h2
        rw [hn] at h2
        exact not_recSimpleT1_natRec (recSimpleT1B_sound h2)
      simp only [hT, Bool.not_false, Bool.or_true, Bool.true_or]
    · simp only [h1, Bool.true_or]
  | _ => rfl

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **`CtorTeleSorts` at one recursor of the closure**, from `CtorSortFieldsL` at its block. The same
as `ctorTeleSorts_of_declsL1` (`Core/Route6/Card5H.lean`), which asks for a `Steps.CoreEnv`; the proof
uses only the program, the environment and the inclusion of the closure. Counterpart: none. -/
theorem ctorTeleSorts_of_env (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hsub : SubEnv decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hrv : findDecl decls c = some (.recInfo rv)) (hcT : c = mkRecName T) (hT : T ∈ rv.all)
    (hblk : EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs))
    (hL1 : CtorSortFieldsL P rv ivs cvs) {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {os : List (List (List Nat))} (hB : B c = some (.recr η s os)) :
    ∀ {ℓ : Nat} (ls : Fin ι.nlevels → Metalean.Level ℓ) (t : Fin ι.nsorts) (k : Fin (ι.nctors t)),
      0 < (ι.ctors t k).nfields → CtorTeleSorts E η t k ls := by
  intro ℓ ls t k hpos
  obtain ⟨ι', η', s', lps₀, Is, Cs, Rs, orders, hb, rfl, -, -, hBc, -, rfl, rfl⟩ :=
    MutFrag.rec_block_mut (σ := ⟨decls, fun _ => false, fun _ => none⟩) henv hsub hrv hT hcT hblk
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
    obtain ⟨ι₂, η₂, s₂, hB₂, -⟩ := henv.lookup_ind (hfd _ hmemI)
    obtain ⟨lps₂, Is₂, Cs₂, Rs₂, orders₂, hb₂⟩ := CasesWhred.ProgEnv.block henv η₂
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
  obtain ⟨ι₃, η₃, s₃, k₃, order₃, hB₃, H⟩ := ctorTeleSorts_of_lookupPC hwf henv hfc
    (by rw [hnf]; omega) hLk.1 (by rw [hnp]; exact hpeel)
  obtain ⟨ι₄, η₄, s₄, k₄, order₄, hB₄, hcidx₄, -, -, -, hI₄⟩ := henv.lookup_ctor hfc
  rw [hB₃] at hB₄
  cases hB₄
  rw [hind, hIt] at hI₄
  cases hI₄
  have hk : k₃ = k := Fin.ext (by rw [← hcidx₄, hcidx])
  subst hk
  have hord : order₃ = orders t k₃ := hctorB _ _ _ _ hB₃
  obtain ⟨-, -, -, -, -, -, -, hperm⟩ := henv.metaOrderOK _ η t k₃ order₃ hB₃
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

/-- **The block of a recursor that passes `route6SB` satisfies `Route6V`** in the environment of the
program, if the view agrees with the program's declarations. Counterpart: none. -/
theorem route6V_of_SB (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hsub : SubEnv decls P)
    (hview : ViewAgrees view P) {c : Name} {rv : RecursorVal} {T : Name}
    (hrv : findDecl decls c = some (.recInfo rv)) (hcT : c = mkRecName T) (hT : T ∈ rv.all)
    (h6 : route6SB view decls rv = true) {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {os : List (List (List Nat))} (hB : B c = some (.recr η s os)) :
    Route6V E η := by
  unfold route6SB at h6
  split at h6
  case h_2 => cases h6
  rename_i ivs cvs hblk
  rw [recBlockE_eq] at hblk
  simp only [Bool.and_eq_true] at h6
  obtain ⟨⟨hsh, hnr⟩, hf⟩ := h6
  rw [recShapeGenE_eq] at hsh
  rw [noRecCtorE_eq] at hnr
  rw [ctorSortFieldsE_eq, viewRecsE_eq] at hf
  have hblk' : EvalEnv.recBlock?
      ⟨decls ++ viewRecs view decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs) :=
    Extend.recBlock?_sub (subEnv_append_left hsub _) hblk
  have hL1 : CtorSortFieldsL P rv ivs cvs :=
    ctorSortFieldsL_mono (σ := ⟨decls ++ viewRecs view decls, fun _ => false, fun _ => none⟩)
      (subEnv_viewRecs henv hview hsub) hblk' (ctorSortFieldsB_sound hf)
  have hD := @ctorTeleSorts_of_env _ _ _ _ _ henv hwf hsub _ _ _ _ _ hrv hcT hT hblk hL1 _ _ _ _ hB
  obtain ⟨ι', η', s', lps₀, Is, Cs, Rs, orders, hb, rfl, -, -, hBc, -, rfl, rfl⟩ :=
    MutFrag.rec_block_mut (σ := ⟨decls, fun _ => false, fun _ => none⟩) henv hsub hrv hT hcT hblk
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
  have har := arity0_of_indBlock hIB s hbnd
  exact route6V_of_noRec hwf hni har c₁ hc₁ (route6Inh_of_ctorTeles hwf hni har c₁ hc₁ hD)

/-- **The arguments of a typed recursor spine are typed**, if the recursor passes `route6SB`.
Counterpart: none. -/
theorem rec_args_typedS (hG : CoreEnvM E B P decls view cfg) (hview : ViewAgrees view P) {c : Name}
    {rv : RecursorVal} (hrv : findDecl decls c = some (.recInfo rv))
    (hS : RecSimpleT1 view cfg decls c rv) (h6 : route6SB view decls rv = true) :
    TravArgsTypedAt E B decls c := by
  obtain ⟨T, iv, cvs, motives, minors, hall, hcT, -, hblk, -⟩ := hS
  have hT : T ∈ rv.all := by rw [hall]; exact List.mem_singleton_self T
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, -, rfl, -, -, hBc, -, -, -⟩ :=
    MutFrag.rec_block_mut (σ := evalEnvOf view cfg decls) hG.prog hG.sub hrv hT hcT hblk
  have h6V : Route6V E η := route6V_of_SB hG.prog hG.wf hG.sub hview hrv hcT hT h6 hBc
  intro lps n Γ hΓ Δ e t us rv' hfn _ he ht
  obtain ⟨U, ht⟩ := ht
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by
    rw [← hfn]; exact Steps.mkAppN_spine e
  rw [← hsp] at he
  obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hBc rfl he
  have htyped := satTr_recr_typedV hG.wf hΓ h6V hsat ht
  intro a ha
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨a', ha'⟩ : ∃ a', as'[i]? = some a' :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1)⟩
  exact ⟨a', hargs i a a' hi ha', htyped a' (List.mem_of_getElem? ha')⟩

/-- **`HookT` holds of a fragment whose terms pass the test at `RecFlag.typed`**, in the environment of
a program whose view agrees with its declarations. Counterpart: none. -/
theorem hookT_of_typed [RecFlag] (hty : RecFlag.typed = true) {Q : Lean.Expr → Prop}
    (hQ : ∀ e, Q e → QW view cfg decls e) (hG : CoreEnvM E B P decls view cfg)
    (hview : ViewAgrees view P) : HookT view cfg E B decls Q := by
  intro e c us rv hq he hrv hT1 hRS
  have hc := constQWB_of_getAppFn (hQ e hq) he
  simp only [constQWB, hrv, hty, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_true,
    Bool.false_eq_true, false_or] at hc
  rcases hc with hc | ⟨rfl, -⟩ | hc
  · exact (hRS (recSimpleB_sound hc)).elim
  · exact (not_recSimpleT1_natRec hT1).elim
  · exact .inr (rec_args_typedS hG hview hrv hT1 hc.2)

end

end EraseProof.Machine.Iface17
