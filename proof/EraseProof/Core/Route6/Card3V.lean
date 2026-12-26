import EraseProof.Core.Route6.Card3R
import MetaleanExt.Compat.Typing.Inductive

/-!
# Route 6 from values of the block's sorts

`wrapCase_minor_typed_recr` (`Card3M.lean`) closes the case telescope of a wrapped minor with the
values of constructors without fields. Any value of each sort of the block serves: the recursive
fields of arity zero take the value of their target sort, and the induction hypotheses the
recursor at that value (`recr_val_typed`), so that `wrapCase_minor_typed_recrV` needs, besides
the ordinary fields' inhabitants, only a value `v s` of the inductive at the recursor's
parameters for every sort `s`. Such a value is a constructor without recursive fields applied to
inhabitants of its ordinary fields (`ctor_noRec_typed`, Metalean's constructor rule with fields),
or a variable of `Γ`. `Route6V` is `Route6` with such values in place of field-less
constructors (`route6V_of_route6`), and `rec_args_typedV` the static step under it. With
`Route6Inh`, a constructor without recursive fields per sort gives the values
(`route6V_of_noRec`); on the Lean side that is a constructor whose minor premise has no induction
hypotheses (`noRecCtorB`, `noRecCtor_of_indBlock`), so the widened test `RecInFragmentV` and the
traversal's step `visitApp_recV6` need only `Route6Inh` at the bindings (`BindsRoute6InhV`, not
discharged). `route6Inh_of_typeEqClosed` gives `Route6Inh` for ordinary fields whose types
convert to `Π`-types of sorts or to closed inductive types with a constructor without fields
(`ClosedInh`, as `Bool`). Counterpart: none (PCUIC keeps constructor arguments in declaration order,
so MetaRocq's erasure proof has no wrapped minor).
-/

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq Head)

namespace Middle.Feat.BrecOn

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **A wrapped minor is typed from values of the block's sorts** (`wrapCase_minor_typed_nullary`
with any values `v` in place of the field-less constructors' values): in a block without
indices, for a constructor `c` whose recursive fields have arity zero, given a value `v s` of
every sort at the parameters `ps`, a term `m₀ s` of the motive's type at it, and inhabitants
`xs₁` of the ordinary fields of `c`. -/
theorem wrapCase_minor_typed_val {ι : Metalean.IndSig}
    (η : Metalean.Head ζ (.inductive ι)) {ℓ n : Nat}
    (ls : Fin ι.nlevels → Metalean.Level ℓ) (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n) (t : Fin ι.nsorts) (c : Fin (ι.nctors t))
    (metaOrder : List Nat) {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {minor w A : Metalean.Expr ζ ℓ n}
    (hw : Metalean.Frontend.wrapCase (E.get η).block η ls ps ms t c metaOrder minor = .ok w)
    (h : E[Γ] ⊢ w : A)
    (harity : ∀ f, (ι.ctors t c).recursiveArity f = 0) (hni : ∀ s, ι.nindices s = 0)
    (v : Fin ι.nsorts → Metalean.Expr ζ ℓ n)
    (hv : ∀ s, E[Γ] ⊢ v s : .ind η s ls ps (fun i => absurd i.isLt (by have := hni s; omega)))
    (m₀ : Fin ι.nsorts → Metalean.Expr ζ ℓ n)
    (hm₀ : ∀ s, E[Γ] ⊢ m₀ s : .app (ms s) (v s))
    (xs₁ : Fin (ι.ctors t c).nfields → Metalean.Expr ζ ℓ n)
    (hfields : ∀ f, E[Γ] ⊢ xs₁ f :
      ((((E.get η).block.ctors t c).ordinary f).type{ls}).subst
        (Fin.append ps fun previous : Fin f.val => xs₁ (previous.castLE f.isLt.le))) :
    ∃ T : Metalean.Expr ζ ℓ n, E[Γ] ⊢ minor : T := by
  refine wrapCase_minor_typed_ctor (E.get η).block η ls ps ms t c metaOrder hΓ hw h xs₁
    (fun f => v ((ι.ctors t c).recursiveTarget f))
    (fun f => m₀ ((ι.ctors t c).recursiveTarget f)) hfields (fun f => ?_) (fun f => ?_)
  · exact typed_instantiatedType_of_arity0 _ (harity f) (hni _) ls ps _ (hv _)
  · unfold Metalean.Ctor.ihTypeWith
    exact typed_ihType_of_arity0 _ (harity f) (hni _) ls ms _ _ (hm₀ _)

/-- **The recursor at a value of a sort has the motive's type there**, in a block without indices
(`recr_nullary_typed` at any value `v` of the sort). -/
theorem recr_val_typed (hE : EnvWF E) {ι : Metalean.IndSig}
    (η : Metalean.Head ζ (.inductive ι)) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (s : Fin ι.nsorts) {ls : Fin ι.nlevels → Metalean.Level ℓ}
    {l : Metalean.Level ℓ} {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n}
    {ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n}
    {mins : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁) → Metalean.Expr ζ ℓ n}
    (hrec : (E.get η).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ s₁, E[Γ] ⊢ ms s₁ : (E.get η).block.motiveType η ls ps l s₁)
    (hmins : ∀ s₁ c₁, E[Γ] ⊢ mins s₁ c₁ : (E.get η).block.caseFnType η ls ps ms s₁ c₁)
    (hni : ι.nindices s = 0) {x : Metalean.Expr ζ ℓ n}
    (hx : E[Γ] ⊢ x : .ind η s ls ps (fun i => absurd i.isLt (by omega))) :
    E[Γ] ⊢ .recr η s ls l ps ms mins (fun i => absurd i.isLt (by omega)) x :
      .app (ms s) x := by
  have his : ∀ i : Fin (ι.nindices s), E[Γ] ⊢ (fun i : Fin (ι.nindices s) =>
      (absurd i.isLt (by omega) : Metalean.Expr ζ ℓ n)) i :
      (E.get η).block.indexType ls s ps (fun i => absurd i.isLt (by omega)) i :=
    fun i => absurd i.isLt (by omega)
  have h := Metalean.Defeq.recrDF hrec hps hms hmins his hx
    ((hE.entryWF η).block.motiveResult_congr hΓ hps hms his hx)
  unfold Metalean.Inductive.motiveResult at h
  rwa [apps_of_eq_zero hni] at h

/-- **Route 6 from the recursor node's typing and values of the sorts**
(`wrapCase_minor_typed_recr` with values `v` of the sorts in place of field-less constructors): in
a typed recursor node of a block without indices, the minor that the front end wraps for a
constructor `c` whose recursive fields have arity zero is typed in `Γ`, given a value of every
sort at the node's parameters and inhabitants of the ordinary fields of `c`; the induction
hypotheses are the recursor at those values (`recr_val_typed`). -/
theorem wrapCase_minor_typed_recrV (hE : EnvWF E) {ι : Metalean.IndSig}
    (η : Metalean.Head ζ (.inductive ι)) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Metalean.Level ℓ} {l : Metalean.Level ℓ}
    {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n} {ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n}
    {mins : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁) → Metalean.Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Metalean.Expr ζ ℓ n} {maj T : Metalean.Expr ζ ℓ n}
    (hR : E[Γ] ⊢ .recr η s ls l ps ms mins is maj : T)
    (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) (metaOrder : List Nat) {minor : Metalean.Expr ζ ℓ n}
    (hw : Metalean.Frontend.wrapCase (E.get η).block η ls ps ms t c metaOrder minor =
      .ok (mins t c))
    (harity : ∀ f, (ι.ctors t c).recursiveArity f = 0) (hni : ∀ s₁, ι.nindices s₁ = 0)
    (v : Fin ι.nsorts → Metalean.Expr ζ ℓ n)
    (hv : ∀ s₁, E[Γ] ⊢ v s₁ : .ind η s₁ ls ps (fun i => absurd i.isLt (by have := hni s₁; omega)))
    (xs₁ : Fin (ι.ctors t c).nfields → Metalean.Expr ζ ℓ n)
    (hfields : ∀ f, E[Γ] ⊢ xs₁ f :
      ((((E.get η).block.ctors t c).ordinary f).type{ls}).subst
        (Fin.append ps fun previous : Fin f.val => xs₁ (previous.castLE f.isLt.le))) :
    ∃ T' : Metalean.Expr ζ ℓ n, E[Γ] ⊢ minor : T' := by
  obtain ⟨hrec, hps, hms, hmins, -, -⟩ := Metalean.Defeq.recr_typed hE hR
  exact wrapCase_minor_typed_val η ls ps ms t c metaOrder hΓ hw (hmins t c) harity hni v hv _
    (fun s₁ => recr_val_typed hE η hΓ s₁ hrec hps hms hmins (hni s₁) (hv s₁)) xs₁ hfields

/-- **A constructor without recursive fields applied to inhabitants of its ordinary fields is a
value of its sort**, in a block without indices (`Defeq.ctorDF` with fields; each field type's
level from the field's typing, `Defeq.regular`). -/
theorem ctor_noRec_typed (hE : EnvWF E) {ι : Metalean.IndSig}
    (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) {ℓ n : Nat}
    (ls : Fin ι.nlevels → Metalean.Level ℓ) (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n)
    {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hr : (ι.ctors s c).nrecFields = 0) (hni : ι.nindices s = 0)
    (fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ ℓ n)
    (hfds : ∀ f, E[Γ] ⊢ fds f :
      ((((E.get η).block.ctors s c).ordinary f).type{ls}).subst
        (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) :
    E[Γ] ⊢ .ctor η s c ls ps fds (fun f => absurd f.isLt (by omega)) :
      .ind η s ls ps (fun i => absurd i.isLt (by omega)) := by
  have hlev : ∀ f, ∃ u, E[Γ] ⊢ ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fds f :
      .sort u := fun f => (hfds f).regular
  choose fieldLevels hfl using hlev
  have h := Metalean.Defeq.ctorDF (η := η) (s := s) (c := c) (ls := ls) (ps₁ := ps) (ps₂ := ps)
    (fds₁ := fds) (fds₂ := fds)
    (recFds₁ := fun f => absurd f.isLt (by omega)) (recFds₂ := fun f => absurd f.isLt (by omega))
    (fieldLevels := fieldLevels)
    (recFieldLevels := fun f => absurd f.isLt (by omega))
    hps hfds (fun f => absurd f.isLt (by omega)) hfl (fun f => absurd f.isLt (by omega))
    ((hE.entryWF η).ctorType s c hps hfds)
  have hi : ((E.get η).block.ctors s c).targetIndex ls ps fds =
      fun i => absurd i.isLt (by omega) := by
    funext i
    exact absurd i.isLt (by omega)
  rwa [hi] at h

/-- **The conditions of route 6 with values of the sorts** (`Route6` with a value of every sort, in
every context in which the block's recursor is typed, in place of a constructor without fields
per sort): no indices, recursive fields of arity zero, the values, and the ordinary fields'
inhabitants (`Route6Inh`). -/
def Route6V (E : Metalean.Env ζ) {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) : Prop :=
  ∃ hni : ∀ s₁, ι.nindices s₁ = 0, (∀ t c f, (ι.ctors t c).recursiveArity f = 0) ∧
  (∀ {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Metalean.Level ℓ} {l : Metalean.Level ℓ}
    {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n} {ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n}
    {mins : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁) → Metalean.Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Metalean.Expr ζ ℓ n} {maj T : Metalean.Expr ζ ℓ n},
    E[Γ] ⊢ ok → E[Γ] ⊢ .recr η s ls l ps ms mins is maj : T →
    ∃ v : Fin ι.nsorts → Metalean.Expr ζ ℓ n, ∀ s₁, E[Γ] ⊢ v s₁ :
      .ind η s₁ ls ps (fun i => absurd i.isLt (by have := hni s₁; omega))) ∧
  Route6Inh E η

/-- **`Route6` gives `Route6V`**: the values are those of the constructors without fields
(`ctor_nullary_typed`). -/
theorem route6V_of_route6 (hE : EnvWF E) {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)}
    (h : Route6 E η) : Route6V E η := by
  obtain ⟨hni, harity, ⟨c₀, h₀⟩, hinh⟩ := h
  refine ⟨hni, harity, fun hΓ hR => ?_, hinh⟩
  obtain ⟨-, hps, -, -, -, -⟩ := Metalean.Defeq.recr_typed hE hR
  exact ⟨fun s₁ => .ctor η s₁ (c₀ s₁) _ _ (fun f => absurd f.isLt (by have := (h₀ s₁).1; omega))
      (fun f => absurd f.isLt (by have := (h₀ s₁).2; omega)),
    fun s₁ => ctor_nullary_typed hE η s₁ (c₀ s₁) _ _ hps (h₀ s₁).1 (h₀ s₁).2 (hni s₁)⟩

/-- **`Route6V` from a constructor without recursive fields per sort** (`route6V_of_route6`
without asking that constructor to have no fields): with `Route6Inh`, its ordinary fields are
inhabited and `ctor_noRec_typed` gives the value. -/
theorem route6V_of_noRec (hE : EnvWF E) {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)}
    (hni : ∀ s₁, ι.nindices s₁ = 0) (harity : ∀ t c f, (ι.ctors t c).recursiveArity f = 0)
    (c₁ : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁))
    (hr₁ : ∀ s₁, (ι.ctors s₁ (c₁ s₁)).nrecFields = 0) (hinh : Route6Inh E η) :
    Route6V E η := by
  refine ⟨hni, harity, fun hΓ hR => ?_, hinh⟩
  obtain ⟨-, hps, -, -, -, -⟩ := Metalean.Defeq.recr_typed hE hR
  choose xs hxs using fun s₁ => hinh hΓ hR s₁ (c₁ s₁)
  exact ⟨fun s₁ => .ctor η s₁ (c₁ s₁) _ _ (xs s₁)
      (fun f => absurd f.isLt (by have := hr₁ s₁; omega)),
    fun s₁ => ctor_noRec_typed hE η s₁ (c₁ s₁) _ _ hps (hr₁ s₁) (hni s₁) (xs s₁) (hxs s₁)⟩

/-- **Every argument of a typed image of a recursor spine is typed, by route 6 with values**
(`satTr_recr_typedR` with `Route6V`): a wrapped minor is typed by `wrapCase_minor_typed_recrV`. -/
theorem satTr_recr_typedV {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {os : List (List (List Nat))} {us : List Level} {bs' : List (Metalean.Expr ζ lps.length n)}
    {t T : Metalean.Expr ζ lps.length n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h6 : Route6V E η)
    (hsat : SatTr E lps (.recr η s os) us bs' t) (ht : E[Γ] ⊢ t : T) :
    ∀ a ∈ bs', ∃ A, E[Γ] ⊢ a : A := by
  obtain ⟨hni, harity, hval, hinh⟩ := h6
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
        obtain ⟨v, hv⟩ := hval hΓ hF
        exact wrapCase_minor_typed_recrV hE η hΓ hF t c _ (hw t c) (harity t c) hni v hv xs₁ hxs
      | index i => exact ⟨_, his i⟩
      | major => exact ⟨_, hmaj⟩
    · exact hrest a ha

/-- **The static step of a recursor spine by route 6 with values** (under
`Route6V` on the recursor's block). -/
theorem rec_args_typedV (hG : Steps.CoreEnv E B P decls view cfg) {c : Name}
    {us : List Level} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal}
    {cvs : List ConstructorVal}
    (hcr : findDecl decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (h6 : ∀ {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (os : List (List (List Nat))), B c = some (.recr η s os) → Route6V E η)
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
  have htyped := satTr_recr_typedV hG.wf hΓ (h6 η s _ hBc) hsat ht
  intro a ha
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨a', ha'⟩ : ∃ a', as'[i]? = some a' :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1)⟩
  exact ⟨a', hargs i a a' hi ha', htyped a' (List.mem_of_getElem? ha')⟩

/-! ## The decided condition of route 6 with values -/

/-- **Every sort has a constructor without recursive fields**, from the Lean side: when every
inductive `Is s` of the block has a constructor whose minor premise in the shape that `recShape`
reads from one recursor's type has no induction hypotheses (`IndBlock.recIHs`: their number is the
constructor's number of recursive fields). -/
theorem noRecCtor_of_indBlock {ζ₀ : Metalean.Sigs} {E₀ : Metalean.Env ζ₀} {B₀ : Binds ζ₀}
    {ι : Metalean.IndSig} {η₀ : Head ζ₀ (.inductive ι)} {lps₀ : List Name}
    {Is : Fin ι.nsorts → InductiveVal} {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal}
    {Rs : Fin ι.nsorts → RecursorVal} {orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat}
    (hIB : IndBlock E₀ B₀ η₀ lps₀ Is Cs Rs orders) (s₀ : Fin ι.nsorts)
    (hnr : ∀ motives minors, recShape (Rs s₀).numParams (Rs s₀).numMotives (Rs s₀).type
        ((List.ofFn fun t => List.ofFn (Cs t)).flatten.map (·.numFields)) = some (motives, minors) →
        ∀ s, ∃ (k : Nat) (cv : ConstructorVal) (mi : RecMinor),
          (List.ofFn fun t => List.ofFn (Cs t)).flatten[k]? = some cv ∧
          cv.induct = (Is s).name ∧ minors[k]? = some mi ∧ mi.ihs = []) :
    ∃ c₁ : (s : Fin ι.nsorts) → Fin (ι.nctors s), ∀ s, (ι.ctors s (c₁ s)).nrecFields = 0 := by
  obtain ⟨motives, mins, hsh, hcl⟩ := recIHs_lean_of_indBlock hIB s₀
  have key : ∀ s, ∃ c : Fin (ι.nctors s), (ι.ctors s c).nrecFields = 0 := by
    intro s
    obtain ⟨k, cv, mi, hcv, hind, hmi, hih⟩ := hnr motives mins hsh s
    obtain ⟨t, c, rfl, rfl⟩ := MutFrag.getElem?_flatten_ofFn hcv
    have hts : t = s := by
      have hBt := (hIB.ind t).1
      have hBs := (hIB.ind s).1
      rw [← (hIB.ctor t c).2.2.1, hind, hBs] at hBt
      cases hBt
      rfl
    subst hts
    refine ⟨c, ?_⟩
    have h1 := hcl t c
    rw [hmi, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    have h2 := congrArg List.length h1.2
    rw [hih, List.map_nil, List.length_nil, List.length_ofFn] at h2
    exact h2.symm
  choose c₁ hc₁ using key
  exact ⟨c₁, hc₁⟩

/-- **The Lean-side condition of route 6 with values, decided**: every inductive of `ivs` has a
constructor in `cvs` whose minor premise in the recursor's shape (`recShape`) has no induction
hypotheses. -/
def noRecCtorB (rv : RecursorVal) (ivs : List InductiveVal) (cvs : List ConstructorVal) : Bool :=
  match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
  | some (_, minors) => ivs.all fun iv => (List.range cvs.length).any fun k =>
      match cvs[k]?, minors[k]? with
      | some cv, some mi => cv.induct == iv.name && mi.ihs.isEmpty
      | _, _ => false
  | none => false

/-- **`noRecCtorB` is sound** for `noRecCtor_of_indBlock`'s premise. -/
theorem noRecCtorB_sound {rv : RecursorVal} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (h : noRecCtorB rv ivs cvs = true) :
    ∀ motives minors, recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors) → ∀ iv ∈ ivs, ∃ (k : Nat) (cv : ConstructorVal) (mi : RecMinor),
        cvs[k]? = some cv ∧
        cv.induct = iv.name ∧ minors[k]? = some mi ∧ mi.ihs = [] := by
  intro motives minors hrs iv hiv
  unfold noRecCtorB at h
  rw [hrs] at h
  obtain ⟨k, -, hk⟩ := List.any_eq_true.1 (List.all_eq_true.1 h iv hiv)
  split at hk
  · rename_i cv mi hcv hmi
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hk
    exact ⟨k, cv, mi, hcv, hk.1, hmi, hk.2⟩
  · cases hk

/-- **`Route6V` at one recursor binding from the decided conditions and `Route6Inh`**: for the
recursor of a block in the fourth case's shape (`StepsG.recShapeGenInFragment`) with
`noRecCtorB`, the binding satisfies `Route6V` given `Route6Inh` (`route6V_of_noRec`, the
conditions on the signature through the block's translation). -/
theorem route6V_of_binding (hG : Steps.CoreEnv E B P decls view cfg) {c : Name}
    {rv : RecursorVal} {T : Name} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {os : List (List (List Nat))}
    (hrv : findDecl decls c = some (.recInfo rv)) (hRn : rv.name = mkRecName T) (hT : T ∈ rv.all)
    (hblk : EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs))
    (hsh : StepsG.recShapeGenInFragment rv ivs cvs = true)
    (hnr : noRecCtorB rv ivs cvs = true)
    (hB : B c = some (.recr η s os)) (hinh : Route6Inh E η) : Route6V E η := by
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
  exact route6V_of_noRec hG.wf hni (arity0_of_indBlock hIB s hbnd) c₁ hc₁ hinh

/-! ## The traversal's step by route 6 with values -/

section TravV

open EraseProof.Steps EraseProof.RecFix EraseProof.MutFrag EraseProof.TravFrame

/-- **The traversal's step at a recursor spine with induction hypotheses at any field position, by
route 6 with values** (with `Route6V` in place of `Route6`): the static step is
`rec_args_typedV`. -/
theorem visitApp_rec_mutV (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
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
      (os : List (List (List Nat))), B c = some (.recr η s os) → Route6V E η)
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
  have htyped := rec_args_typedV hG hrv hT hcT hblk h6 hctx.wf hfn he hU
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

/-- **The widened fragment test of route 6 with values**: `RecInFragment`, or `T.rec` of a member
`T` of a block in the fourth case's shape (`StepsG.recShapeGenInFragment`) whose every inductive
has a constructor whose minor premise has no induction hypotheses (`noRecCtorB`), outside the
cases of `Erasure.recStaysConstant`. A block whose every inductive has a constructor without
fields passes this condition, since such a minor has no induction hypotheses. A `Bool` test on
the declarations; not in `declExclusion`. Counterpart: none (MetaRocq has no recursors). -/
def RecInFragmentV (cfg : ErasureConfig) (decls : List ConstantInfo) (r : RecursorVal) : Prop :=
  RecInFragment cfg decls r ∨
    ∃ T ivs cvs, r.name = mkRecName T ∧ T ∈ r.all ∧
      EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ r = some (ivs, cvs) ∧
      StepsG.recShapeGenInFragment r ivs cvs = true ∧ noRecCtorB r ivs cvs = true ∧
      recStaysConstant cfg.nat r ivs cvs = false

/-- **The hook of route 6 with values at the widened test**: the binding of the recursor of every
block of `RecInFragmentV`'s second case satisfies `Route6Inh`; the rest of `Route6V` is decided by
the test (`route6V_of_binding`). Not discharged here; `bindsRoute6InhV_of_noRec` is its vacuous
witness. -/
def BindsRoute6InhV (E : Metalean.Env ζ) (B : Binds ζ) (decls : List ConstantInfo) : Prop :=
  ∀ {c : Name} {rv : RecursorVal} {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (os : List (List (List Nat))),
    findDecl decls c = some (.recInfo rv) →
    (∃ T ivs cvs, rv.name = mkRecName T ∧ T ∈ rv.all ∧
      EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs) ∧
      StepsG.recShapeGenInFragment rv ivs cvs = true ∧ noRecCtorB rv ivs cvs = true) →
    B c = some (.recr η s os) → Route6Inh E η

/-- **The hook of route 6 with values holds of a closure without recursors** (vacuously). -/
theorem bindsRoute6InhV_of_noRec (h : ∀ c rv, findDecl decls c ≠ some (.recInfo rv)) :
    BindsRoute6InhV E B decls := by
  intro c rv _ _ _ _ hrv
  exact absurd hrv (h c rv)

/-- **The recursor step of the traversal under route 6's widened test with values**
(with `RecInFragmentV` and `BindsRoute6InhV`): `Steps.visitApp_rec` in the
first case, `visitApp_rec_mutV` in the second, with `Route6V` from `route6V_of_binding`. -/
theorem visitApp_recV6 (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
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
    (hook : BindsRoute6InhV E B decls)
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
        (hook η s os hrv ⟨T₁, ivs₁, cvs₁, hRn₁, hT₁, hblk₁, hsh₁, hnc₁⟩ hB)) hrun

end TravV

/-! ## Inhabitants of ordinary fields: sorts and closed inductive types -/

/-- **A closed inductive type with a constructor without fields is inhabited**: an inductive
sort without parameters or indices, at any levels, by that constructor's value
(`ctor_nullary_typed`). -/
theorem ind_nullary_inhabited (hE : EnvWF E) {ι' : Metalean.IndSig}
    (η' : Head ζ (.inductive ι')) (s' : Fin ι'.nsorts) (c' : Fin (ι'.nctors s')) {ℓ n : Nat}
    (ls' : Fin ι'.nlevels → Metalean.Level ℓ) (ps' : Fin ι'.nparams → Metalean.Expr ζ ℓ n)
    (is' : Fin (ι'.nindices s') → Metalean.Expr ζ ℓ n) {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hnp : ι'.nparams = 0) (hni : ι'.nindices s' = 0) (hf : (ι'.ctors s' c').nfields = 0)
    (hr : (ι'.ctors s' c').nrecFields = 0) :
    ∃ x, E[Γ] ⊢ x : .ind η' s' ls' ps' is' := by
  have hps : ∀ p, E[Γ] ⊢ ps' p : (E.get η').block.paramType ls' ps' p :=
    fun p => absurd p.isLt (by omega)
  have his : is' = fun i => absurd i.isLt (by omega) := funext fun i => absurd i.isLt (by omega)
  rw [his]
  exact ⟨_, ctor_nullary_typed hE η' s' c' ls' ps' hps hf hr hni⟩

/-- The types that `route6Inh_of_typeEqClosed` inhabits: `Π`-types of inhabited sorts
(`Strengthen1.PiSorts`), and closed inductive types with a constructor without fields (as `Bool`,
`Nat`, `Unit`). -/
def ClosedInh (E : Metalean.Env ζ) {ℓ n : Nat} (Γ : Metalean.Ctx ζ ℓ 0 n)
    (A : Metalean.Expr ζ ℓ n) : Prop :=
  NaturalModel.AdeqUni.Strengthen1.PiSorts (E := E) Γ A ∨
    ∃ (ι' : Metalean.IndSig) (η' : Head ζ (.inductive ι')) (s' : Fin ι'.nsorts)
      (ls' : Fin ι'.nlevels → Metalean.Level ℓ) (ps' : Fin ι'.nparams → Metalean.Expr ζ ℓ n)
      (is' : Fin (ι'.nindices s') → Metalean.Expr ζ ℓ n) (c' : Fin (ι'.nctors s')),
      A = .ind η' s' ls' ps' is' ∧ ι'.nparams = 0 ∧ ι'.nindices s' = 0 ∧
        (ι'.ctors s' c').nfields = 0 ∧ (ι'.ctors s' c').nrecFields = 0

/-- **A `ClosedInh` type is inhabited** (`Strengthen1.piSorts_inhabited`,
`ind_nullary_inhabited`). -/
theorem closedInh_inhabited (hE : EnvWF E) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {A : Metalean.Expr ζ ℓ n} (h : ClosedInh E Γ A) : ∃ x, E[Γ] ⊢ x : A := by
  rcases h with h | ⟨ι', η', s', ls', ps', is', c', rfl, hnp, hni, hf, hr⟩
  · exact NaturalModel.AdeqUni.Strengthen1.piSorts_inhabited h
  · exact ind_nullary_inhabited hE η' s' c' ls' ps' is' hnp hni hf hr

/-- **`Route6Inh` from ordinary fields whose types convert to `ClosedInh` types**
(closed inductive types with a constructor without fields
and `Π`-types of sorts): fields of types such as `Bool` or `Type`. -/
theorem route6Inh_of_typeEqClosed (hE : EnvWF E) {ι : Metalean.IndSig}
    {η : Head ζ (.inductive ι)}
    (hpi : ∀ {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {s : Fin ι.nsorts}
      {ls : Fin ι.nlevels → Metalean.Level ℓ} {l : Metalean.Level ℓ}
      {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n} {ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n}
      {mins : (s₁ : Fin ι.nsorts) → Fin (ι.nctors s₁) → Metalean.Expr ζ ℓ n}
      {is : Fin (ι.nindices s) → Metalean.Expr ζ ℓ n} {maj T : Metalean.Expr ζ ℓ n},
      E[Γ] ⊢ ok → E[Γ] ⊢ .recr η s ls l ps ms mins is maj : T →
      ∀ (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) (f : Fin (ι.ctors t c).nfields)
        (pre : Fin f.val → Metalean.Expr ζ ℓ n), ∃ A : Metalean.Expr ζ ℓ n,
        E[Γ] ⊢ (((((E.get η).block.ctors t c).ordinary f).type{ls}).subst (Fin.append ps pre)) ≡
          A typ ∧ ClosedInh E Γ A) :
    Route6Inh E η := fun hΓ hR t c =>
  fin_dep_choice _ fun f pre => by
    obtain ⟨A, hA, hcA⟩ := hpi hΓ hR t c f pre
    obtain ⟨x, hx⟩ := closedInh_inhabited hE hcA
    exact ⟨x, hA.symm.conv hx⟩

end Middle.Feat.BrecOn
