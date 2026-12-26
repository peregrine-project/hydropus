import CaseTrees.Bridge
import MetaleanExt.Compat.OldSet.SetSemantics.Consistency.Main

open Metalean.OldSet

/-!
# Exhaustiveness of case trees in Metalean's set model (`SemCover`)

In the set model that Metalean builds for an inductive block (`Env.Model.addInductive`), the atom
of a type `.ind η s ls vps vis` is the fibre of the block's W-type-like set over the sort key
(`InductiveModel.sortValue`), and the atom of a constructor is the tagged packing of its field
values (Metalean's `StrongInductiveModel.ctorResult`). `IndAtomsExact` states these two equations for a head;
`ind_cover` shows that then every element of the denotation of a type without indices is the
denotation of a constructor applied to field values that satisfy the field telescope, and
`semCover_of_exact` derives the hypothesis `SemCover` of `elab_unique_sem` for every well-typed
case tree.

`addInductive_exact`, `AtomsExact.extend` and `classical_exact` show that the set model that
Metalean's `consistency` theorem uses (`Env.Model.classical.extend`, built entry by entry by
`Env.Model.addInductive`, `addDef`, `addOpaque`, `addQuotient` and `addAxiom`) has exact atoms
(`model_exact`), so that the uniqueness theorem holds in that model without hypothesis on the
interpretation (`elab_unique_classical`).
-/

namespace CaseTrees

open Metalean ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

/-- The atoms of the inductive head `η` at the levels `ls` are those of Metalean's set model of its
block: the type atoms are the fibres of the block's set (`sortValue`) and the constructor atoms
are the packed field values (`ctorResult`), for a model `model` of the block in an environment
`E₁` of which `E` is an extension. `Env.Model.addInductive` defines the atoms of a new block in
this way (`addInductive_exact`). -/
def IndAtomsExact (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{u}) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) : Prop :=
  ∃ (ζ₁ : Sigs) (E₁ : Env ζ₁) (ε₁ : Atom ζ₁ 0 → ZFSet.{u}) (I : Inductive ζ₁ ι)
    (model : StrongInductiveModel E₁ ε₁ I ls) (pre : E₁.as ⟶ E.as),
    AtomsMap pre.sigs ε₁ ε ∧ (E.get η).block = I.map pre.sigs ∧
    (∀ s vps vis, ε (.ind η s ls vps vis) = model.toModel.sortValue s vps vis) ∧
    (∀ s c vps vfds vrecFds,
      ε (.ctor η s c ls vps vfds vrecFds) = model.ctorResult s c vps vfds vrecFds)

/-- Semantic validity of an appended context, entry by entry. -/
theorem semCtx_append {ℓ : Nat} {ε : Atom ζ ℓ → ZFSet.{u}} {ν : Param ℓ → Nat} {n m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m} {δ : Slots m}
    (hΓ : ε[ν] ⊨ (fun v => δ (v.castLE Δ.le)) : Γ)
    (hΔ : ∀ (v : Fin m) (hv : n ≤ v.val),
      δ v ∈ ε[ν; fun x => δ (x.castLE v.isLt.le)]⟦Δ.entry hv v.isLt⟧) :
    ε[ν] ⊨ δ : (Γ ++ Δ) := by
  intro v
  rw [Ctx.get_eq_entry_rename _ _ v.val v.isLt rfl, Expr.denote_rename]
  by_cases h : v.val < n
  · rw [Ctx.entry_append_left _ _ (Nat.zero_le _) h]
    have hv := hΓ ⟨v.val, h⟩
    rw [Ctx.get_eq_entry_rename _ _ v.val h rfl, Expr.denote_rename] at hv
    exact hv
  · rw [Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega)]
    exact hΔ v (by omega)

section Inversion

variable {ζ₁ : Sigs} {E₁ : Env ζ₁} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {ι : IndSig}
  {I : Inductive ζ₁ ι} {ls : Fin ι.nlevels → Level 0}

/-- An element of the denotation of a sort of the block is a packed constructor value. -/
theorem mem_sortValue (model : StrongInductiveModel E₁ ε₁ I ls)
    {s : Fin ι.nsorts} {vps : Slots ι.nparams} {vis : Slots (ι.nindices s)} {raw : ZFSet.{u}}
    (hraw : raw ∈ model.toModel.sortValue s vps vis) :
    ∃ c : Fin (ι.nctors s), ∃ vargs ∈ (model.codeOf s c).argSet (model.toModel.block vps) vps,
      raw = propVal model.toModel.level (entryValue (tagOf s c) vargs) := by
  unfold InductiveModel.sortValue at hraw
  have hw : ∃ w ∈ fibreOp (model.toModel.block vps) (sortKey s.val (Encode.encode vis)),
      raw = propVal model.toModel.level w := by
    by_cases hL : model.toModel.level = 0
    · rw [hL, propSet_zero] at hraw
      obtain ⟨w, hw, rfl⟩ := mem_squash.mp hraw
      exact ⟨w, hw, by rw [hL, propVal_zero]⟩
    · simp only [propSet, hL, ↓reduceIte] at hraw
      exact ⟨raw, hraw, (propVal_of_ne_zero hL raw).symm⟩
  obtain ⟨w, hw, rfl⟩ := hw
  have hentry := mem_fibre.mp hw
  unfold InductiveModel.block at hentry
  rw [← indSet_unfold (model.mapsTo vps)] at hentry
  obtain ⟨s', c, vargs, hargs, heq⟩ := mem_indOp.mp hentry
  rw [entry_eq] at heq
  have hkey := pair_inj.mp heq
  have hs : s' = s := by
    have h := hkey.1
    rw [model.codeOf_targetIndex] at h
    exact Fin.ext (congrArg Prod.fst (sortKey_injective h))
  subst hs
  exact ⟨c, vargs, hargs, by rw [← hkey.2]⟩

/-- The field values read off a packed argument tuple. -/
noncomputable def fieldsOf (model : StrongInductiveModel E₁ ε₁ I ls)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vps : Slots ι.nparams) (vargs : ZFSet.{u}) :
    Slots (ι.ctors s c).nfields :=
  fun f => (model.codeOf s c).ordinary.values vps vargs (Fin.natAdd ι.nparams f)

/-- The (erased) recursive field values read off a packed argument tuple. -/
noncomputable def recFieldsOf (model : StrongInductiveModel E₁ ε₁ I ls)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vps : Slots ι.nparams) (vargs : ZFSet.{u}) :
    Slots (ι.ctors s c).nrecFields :=
  fun f => eraseRecField ((model.codeOf s c).recursive f).tele model.toModel.level
    ((model.codeOf s c).ordinary.values vps vargs)
    (tupleValues (model.codeOf s c).nrecFields ((model.codeOf s c).ordinary.tail vargs) f)

theorem ctorResult_fieldsOf (model : StrongInductiveModel E₁ ε₁ I ls)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {vps : Slots ι.nparams} {vargs : ZFSet.{u}}
    (hargs : vargs ∈ (model.codeOf s c).argSet (model.toModel.block vps) vps) :
    model.ctorResult s c vps (fieldsOf model s c vps vargs) (recFieldsOf model s c vps vargs) =
      propVal model.toModel.level (entryValue (tagOf s c) vargs) :=
  (model.codeOf s c).pack_erase hargs _ _


variable {ζ₂ : Sigs} {E₂ : Env ζ₂} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}} {η : Head ζ₂ (.inductive ι)}

/-- The denotation of the type of a recursive field is the set of recursive field values of the
model (the converse direction of Metalean's `StrongInductiveModel.recFieldsMem`). -/
theorem recField_denote (model : StrongInductiveModel E₁ ε₁ I ls)
    (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs ε₁ ε₂)
    (hsorts : ∀ s vps vis, ε₂ (.ind η s ls vps vis) = model.toModel.sortValue s vps vis)
    {n : Nat} {γ : Slots n} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ps : Fin ι.nparams → Expr ζ₂ 0 n} {fds : Fin (ι.ctors s c).nfields → Expr ζ₂ 0 n}
    (hparamReach : Reachable ⊤ model.paramsSem (ε₂[γ]⟦ps ·⟧))
    (hfieldsReach : Reachable (· = (ε₂[γ]⟦ps ·⟧)) (model.ctors s c).source.ordinary.sem (Fin.append (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦fds ·⟧)))
    (f : Fin (ι.ctors s c).nrecFields) :
    ε₂[γ]⟦(((I.map pre.sigs).ctors s c).recursive f).instantiatedType η ls ps
        (Fin.append ps fds)⟧ =
      model.recFieldSet s c f (ε₂[γ]⟦ps ·⟧) (Fin.append (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦fds ·⟧)) := by
  have hdomain := StrongRecursiveFieldSource.type_denotes ((I.ctors s c).recursive f)
    ((model.ctors s c).source.recursive f) pre hatoms
    (block := fun _ => model.toModel.block (ε₂[γ]⟦ps ·⟧)) (level := model.toModel.level)
    (σ := Fin.append ps fds) γ (Fin.append (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦fds ·⟧))
    (Reachable.append (Reachable.mono hfieldsReach ((by rintro _ rfl; exact hparamReach))))
    (Fin.append_comp ps fds fun e => ε₂[γ]⟦e⟧) (hsorts _)
    (fun δ hδ => by
      have hpsEq : (fun param : Fin ι.nparams => δ (param.castLE (by omega))) =
          (ε₂[γ]⟦ps ·⟧) := by
        funext param
        have h0 := Reachable.base hδ
        have h := congrFun h0 (param.castAdd (ι.ctors s c).nfields)
        rw [Fin.append_left] at h
        exact h
      rw [← hpsEq]
      exact model.recursiveField_apply s c f δ)
  simp only [Fin.append_left] at hdomain
  exact hdomain

end Inversion

variable {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}

/-- **Inversion in the set model.** If the atoms of `η` are those of the model, every element of
the denotation of `.ind η s ls ps is` is the denotation of a constructor applied to the fields, at
a valuation of the field telescope that extends the given one. -/
theorem ind_cover {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    (hex : IndAtomsExact E ε η ls) {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Slots n}
    (hγ : ε[![]] ⊨ γ : Γ) {s : Fin ι.nsorts} {ps : Fin ι.nparams → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n}
    (hps : ∀ p, ε[![]; γ] ⊨ ps p ≡ ps p : (E.get η).block.paramType ls ps p)
    {x : ZFSet.{u}} (hx : x ∈ ε[![]; γ]⟦.ind η s ls ps is⟧) :
    ∃ c : Fin (ι.nctors s), ∃ δ : Slots (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields),
      ε[![]] ⊨ δ : (Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps) ∧
      Fin.snoc γ x = fun v => ε[![]; δ]⟦ctorSubst η s c ls ps v⟧ := by
  obtain ⟨ζ₁, E₁, ε₁, I, model, pre, hatoms, hblock, hsorts, hctors⟩ := hex
  rw [hblock] at hps
  have hparamReach := model.paramsReachable pre hatoms hps
  simp only [Expr.denote] at hx
  rw [hsorts] at hx
  obtain ⟨c, vargs, hargs, hxeq⟩ := mem_sortValue model hx
  let vps : Slots ι.nparams := (ε[![]; γ]⟦ps ·⟧)
  let vfds := fieldsOf model s c vps vargs
  let vrec := recFieldsOf model s c vps vargs
  let δ : Slots (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) :=
    Fin.append (Fin.append γ vfds) vrec
  have hvalues : (model.codeOf s c).ordinary.values vps vargs = Fin.append vps vfds :=
    (model.codeOf s c).ordinary.values_eq_append vps vargs
  obtain ⟨hreach, htail, -⟩ := SemTele.mem_sigma.mp hargs
  have hrecRaw := (mem_tupleSet.mp htail).1
  rw [hvalues] at hreach
  have hδγ : ∀ (v : Fin (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) (w : Fin n),
      v.val = w.val → δ v = γ w := by
    intro v w h
    obtain rfl : v = Fin.castAdd _ (Fin.castAdd _ w) := Fin.ext h
    simp only [δ, Fin.append_left]
  have hδf : ∀ (v : Fin (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields))
      (i : Fin (ι.ctors s c).nfields), v.val = n + i.val → δ v = vfds i := by
    intro v i h
    obtain rfl : v = Fin.castAdd _ (Fin.natAdd n i) := Fin.ext h
    simp only [δ, Fin.append_left, Fin.append_right]
  have hδr : ∀ (v : Fin (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields))
      (i : Fin (ι.ctors s c).nrecFields), v.val = n + (ι.ctors s c).nfields + i.val →
        δ v = vrec i := by
    intro v i h
    obtain rfl : v = Fin.natAdd _ i := Fin.ext h
    simp only [δ, Fin.append_right]
  have hpf : ∀ (v : Fin (ι.nparams + (ι.ctors s c).nfields)) (i : Fin (ι.ctors s c).nfields),
      v.val = ι.nparams + i.val → Fin.append vps vfds v = vfds i := by
    intro v i h
    obtain rfl : v = Fin.natAdd _ i := Fin.ext h
    simp only [Fin.append_right]
  have hpp : ∀ (v : Fin (ι.nparams + (ι.ctors s c).nfields)) (p : Fin ι.nparams),
      v.val = p.val → Fin.append vps vfds v = vps p := by
    intro v p h
    obtain rfl : v = Fin.castAdd _ p := Fin.ext h
    simp only [Fin.append_left]
  have hγeq : ∀ (g : Fin n → Fin (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields)),
      (∀ w, (g w).val = w.val) → (fun w => δ (g w)) = γ :=
    fun g hg => funext fun w => hδγ _ _ (hg w)
  refine ⟨c, δ, ?_, ?_⟩
  · rw [hblock]
    refine semCtx_append ?_ ?_
    · have hbase : ∀ h, (fun v : Fin n => δ (v.castLE h)) = γ := fun h => funext fun v => by
        change δ (Fin.castAdd _ (Fin.castAdd _ v)) = γ v
        simp only [δ, Fin.append_left]
      rw [hbase]; exact hγ
    intro v hv
    cases v using Fin.addCases with
    | left w =>
      cases w using Fin.addCases with
      | left u => exact absurd hv (by simp)
      | right f =>
        unfold Ctor.fieldTele
        rw [Ctx.entry_append_left _ _ hv (by simp)]
        unfold Ctor.ordinaryFieldTele
        erw [Ctor.ordinaryFieldTeleAux_entry]
        rw [Expr.denote_subst, Expr.denote_substLiftN]
        have hord := (model.ctors s c).source.ordinary.realizes.mapInst pre hatoms
        simp only [Ctor.ordinaryTele, Ctor.ordinaryTeleAux_map] at hord
        have hslots : Reachable (Reachable ⊤ model.params.sem) (model.ctors s c).source.ordinary.sem (Fin.append vps vfds) :=
          Reachable.mono hreach ((by rintro _ rfl; exact hparamReach))
        have hmem := ((hord.reachable_iff _).mp hslots).2 (Fin.natAdd ι.nparams f) (by simp)
        erw [← Ctx.entry_instL, Ctx.entry_ofEntries] at hmem
        have hx : δ (Fin.castAdd (ι.ctors s c).nrecFields (Fin.natAdd n f)) =
            Fin.append vps vfds (Fin.natAdd ι.nparams f) := by
          simp only [δ, Fin.append_left, Fin.append_right]
        rw [hx]
        have hmem' : Fin.append vps vfds (Fin.natAdd ι.nparams f) ∈
            ε[![]; fun x : Fin (ι.nparams + f.val) =>
              Fin.append vps vfds (x.castLE (by omega))]⟦((Ctor.map pre.sigs (I.ctors s c)).ordinary
                (Fin.castLE le_rfl f)).type{ls}⟧ := hmem
        convert hmem' using 2
        · funext v
          cases v using Fin.addCases with
          | left p =>
            rw [Fin.append_left, hpp _ p (by simp), hγeq _ (fun w => by simp)]
          | right i =>
            rw [Fin.append_right, hpf _ (Fin.castLE (by omega) i) (by simp)]
            exact hδf _ _ (by simp)
        · rfl
    | right j =>
      unfold Ctor.fieldTele
      rw [Ctx.entry_append_right _ _ hv (by simp)]
      unfold Ctor.recursiveFieldTeleAux
      erw [Ctx.entry_ofTypes]
      rw [Expr.denote_wkN]
      have hps' : (fun x => ε[![]; Fin.append γ vfds]⟦(ps x).wkN (ι.ctors s c).nfields⟧) = vps :=
        funext fun x => by simp only [Expr.denote_wkN, Fin.append_left, vps]
      have hfd : (fun x => ε[![]; Fin.append γ vfds]⟦Expr.boundVars n (ι.ctors s c).nfields 0 x⟧) =
          vfds := funext fun i => by
        simp only [Expr.boundVars, Expr.denote]
        obtain h : (Fin.castAdd 0 (Fin.natAdd n i) : Fin (n + (ι.ctors s c).nfields)) =
            Fin.natAdd n i := Fin.ext rfl
        rw [h, Fin.append_right]
      have h := recField_denote model pre hatoms hsorts (γ := Fin.append γ vfds)
        (ps := fun i => (ps i).wkN (ι.ctors s c).nfields)
        (fds := Expr.boundVars n (ι.ctors s c).nfields 0)
        (by rw [hps']; exact hparamReach) (by rw [hps', hfd]; exact hreach) j
      rw [hps', hfd] at h
      have key : vrec j ∈ ε[![]; Fin.append γ vfds]⟦(((I.map pre.sigs).ctors s c).recursive j).instantiatedType
          η ls (fun i => (ps i).wkN (ι.ctors s c).nfields)
          (Fin.append (fun i => (ps i).wkN (ι.ctors s c).nfields)
            (Expr.boundVars n (ι.ctors s c).nfields 0))⟧ := by
        rw [h]
        unfold StrongInductiveModel.recFieldSet
        have hr := hrecRaw j
        rw [hvalues] at hr
        show eraseRecField _ _ ((model.codeOf s c).ordinary.values vps vargs) _ ∈ _
        rw [hvalues]
        exact eraseRecField_mem _ _ hr
      have hj : ∀ h, (Fin.castLE h j : Fin (ι.ctors s c).nrecFields) = j := fun _ => Fin.ext rfl
      rw [hj]
      convert key using 2
      · funext v
        cases v using Fin.addCases with
        | left w => rw [Fin.append_left]; exact hδγ _ _ (by simp)
        | right i => rw [Fin.append_right]; exact hδf _ _ (by simp)
      · exact hδr _ _ rfl
  · funext v
    cases v using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, hxeq]
      simp only [ctorSubst, Subst.extend_last, ctorTerm, Expr.denote]
      rw [hctors, ← ctorResult_fieldsOf model hargs]
      congr 1
      · funext p
        simp [CtorSig.fieldParams, δ]
      · funext f
        simp only [CtorSig.fieldOrdinary, Expr.denote_wkN, Expr.denote, δ]
        rw [Fin.append_left, Fin.append_right]
      · funext f
        simp only [CtorSig.fieldRecursive, Expr.denote, δ]
        rw [Fin.append_right]
    | cast v =>
      simp only [ctorSubst, Subst.extend_castSucc, wkSubst, Expr.var_wkN, Expr.denote, δ,
        Fin.snoc_castSucc]
      rw [Fin.append_left, Fin.append_left]

/-- The atoms of every inductive head of `E`, at all levels, are those of the set model. -/
def AtomsExact (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{u}) : Prop :=
  ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0), IndAtomsExact E ε η ls

/-- **Exhaustiveness.** In an interpretation whose inductive atoms are those of the set model, the
clauses of every well-typed case tree cover every valuation of its context (`SemCover`). -/
theorem semCover_of_exact (hdecl : SemDecls E ε ![]) (hrule : SemDeclRules E ε ![])
    (hE : EnvWF E) (hex : AtomsExact E ε) {n : Nat} {Γ : Ctx ζ 0 0 n} {ct : CaseTree ζ 0 n}
    {T : Expr ζ 0 n} (h : Typed E Γ ct T) (hΓ : E[Γ] ⊢ ok) :
    SemCover ε ![] Γ (clauses E Γ ct) := by
  induction h with
  | @leaf n Γ rhs T hrhs =>
    intro γ hγ
    exact ⟨_, List.mem_singleton_self _, γ, hγ, funext fun v => by simp [Subst.id, Expr.denote]⟩
  | conv _ _ ih => exact ih hΓ
  | @split n Γ ι η s ls l ps is T br hsort hidx hrec hps his hmot hT hbr ih =>
    intro γ hγ
    have .snoc hΓ₀ _ := hΓ
    have hB := (hE.entryWF η).block
    have hγ₀ : ε[![]] ⊨ Fin.init γ : Γ := fun v => by
      have h := hγ v.castSucc
      rw [Ctx.get_castSucc, ← Fin.snoc_init_self γ, Expr.denote_wk] at h
      simpa [Fin.init] using h
    have hx : γ (Fin.last n) ∈ ε[![]; Fin.init γ]⟦.ind η s ls ps is⟧ := by
      have h := hγ (Fin.last n)
      rw [Ctx.get_last, ← Fin.snoc_init_self γ, Expr.denote_wk] at h
      simpa using h
    have hpsS := fun p => soundness hdecl hrule hE (hps p) (Fin.init γ) hγ₀
    obtain ⟨c, δ, hδ, heq⟩ := ind_cover (hex η ls) hγ₀ hpsS hx
    have hctx := ((hB.ctors s c).fieldTele rfl hΓ₀ hps).appendCtxWF hΓ₀
    obtain ⟨q', hq', δ', hδ', rfl⟩ := ih s c hctx δ hδ
    refine ⟨⟨q'.m, q'.Δ, fun v => (ctorSubst η s c ls ps v).subst q'.σ, q'.rhs⟩, ?_, δ', hδ', ?_⟩
    · simp only [clauses, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨c, q', hq', rfl⟩
    · rw [← Fin.snoc_init_self γ, heq]
      funext v
      simp only [Expr.denote_subst]
  | @splitAt n r Γ ι η s ls l u ps is Θ T br hsort hidx hrec hps hΘ hTu hP hbr ih =>
    intro γ hγ
    have hΓA := ctxWF_of_append hΓ
    have .snoc hΓ₀ _ := hΓA
    have hB := (hE.entryWF η).block
    let γ₁ : Slots (n + 1) := fun v => γ (v.castAdd r)
    let θ : Slots r := fun i => γ (i.natAdd (n + 1))
    have hγ₁ : ε[![]] ⊨ γ₁ : Γ.snoc (.ind η s ls ps is) := fun v => by
      have h := hγ (v.castAdd r)
      rw [Ctx.get_append, Expr.denote_wkN] at h
      exact h
    have hγ₀ : ε[![]] ⊨ Fin.init γ₁ : Γ := fun v => by
      have h := hγ₁ v.castSucc
      rw [Ctx.get_castSucc, ← Fin.snoc_init_self γ₁, Expr.denote_wk] at h
      simpa [Fin.init] using h
    have hx : γ₁ (Fin.last n) ∈ ε[![]; Fin.init γ₁]⟦.ind η s ls ps is⟧ := by
      have h := hγ₁ (Fin.last n)
      rw [Ctx.get_last, ← Fin.snoc_init_self γ₁, Expr.denote_wk] at h
      simpa using h
    have hpsS := fun p => soundness hdecl hrule hE (hps p) (Fin.init γ₁) hγ₀
    obtain ⟨c, δ, hδ, heq⟩ := ind_cover (hex η ls) hγ₀ hpsS hx
    rw [Fin.snoc_init_self] at heq
    have hctx := ((hB.ctors s c).fieldTele rfl hΓ₀ hps).appendCtxWF hΓ₀
    have hσc := ctorSubst_typed (is := is) hE hΓ₀ c hidx hps
    have hctx' := (hΘ.substitution hσc).appendCtxWF hctx
    let δ₂ := Fin.append δ θ
    have hδ₂ : ε[![]] ⊨ δ₂ : (Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps ++
        Θ.substN (ctorSubst η s c ls ps) r) := by
      refine semCtx_append ?_ ?_
      · have hbase : ∀ h, (fun v => δ₂ (Fin.castLE h v)) = δ := fun h => funext fun v => by
          change δ₂ (Fin.castAdd r v) = δ v
          simp only [δ₂, Fin.append_left]
        rw [hbase]; exact hδ
      intro v hv
      cases v using Fin.addCases with
      | left w => exact absurd hv (by simp)
      | right i =>
        erw [Ctx.entry_substN (ctorSubst η s c ls ps) r Θ i.val (by omega) (by omega) (by omega) (by omega)]
        rw [Expr.denote_subst, Expr.denote_substLiftN]
        have h := hγ (Fin.natAdd (n + 1) i)
        rw [Ctx.get_eq_entry_rename _ _ (n + 1 + i.val) (by omega) rfl, Expr.denote_rename,
          Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega)] at h
        have hval : δ₂ (Fin.natAdd _ i) = γ (Fin.natAdd (n + 1) i) := by
          simp only [δ₂, Fin.append_right, θ]
        rw [hval]
        convert h using 2
        funext v
        cases v using Fin.addCases with
        | left w =>
          rw [Fin.append_left]
          have hδδ : (fun v => δ₂ (Fin.castLE (by omega) (Fin.castAdd i.val v))) = δ :=
            funext fun x => by
              rw [show (Fin.castLE (by omega) (Fin.castAdd i.val x) :
                Fin (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields + r)) =
                  Fin.castAdd r x from Fin.ext rfl]
              simp only [δ₂, Fin.append_left]
          rw [hδδ, ← congrFun heq w]
          exact congrArg γ (Fin.ext rfl)
        | right j =>
          rw [Fin.append_right]
          change δ₂ (Fin.natAdd _ (Fin.castLE (by omega) j)) = _
          simp only [δ₂, Fin.append_right, θ]
          exact congrArg γ (Fin.ext (by simp))
    obtain ⟨q', hq', δ', hδ', hδeq⟩ := ih s c hctx' δ₂ hδ₂
    refine ⟨⟨q'.m, q'.Δ, fun v => ((ctorSubst η s c ls ps).liftN r v).subst q'.σ, q'.rhs⟩,
      ?_, δ', hδ', ?_⟩
    · simp only [clauses, splitCtx_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and]
      exact ⟨c, q', hq', rfl⟩
    · have hfun : (fun x => ε[![]; δ₂]⟦(ctorSubst η s c ls ps).liftN r x⟧) =
          Fin.append (fun x => ε[![]; δ]⟦ctorSubst η s c ls ps x⟧) θ := by
        rw [Expr.denote_substLiftN]
        have h1 : (fun v => δ₂ (Fin.castAdd r v)) = δ := funext fun v => by
          simp only [δ₂, Fin.append_left]
        have h2 : (fun v => δ₂ (Fin.natAdd _ v)) = θ := funext fun v => by
          simp only [δ₂, Fin.append_right]
        rw [h1, h2]
      funext v
      simp only [Expr.denote_subst]
      rw [← hδeq, congrFun hfun v]
      cases v using Fin.addCases with
      | left w => rw [Fin.append_left]; exact (congrFun heq w)
      | right i => rw [Fin.append_right]

/-- **Uniqueness in the set model.** In an interpretation whose inductive atoms are those of the
set model (and which satisfies the premises of Metalean's `soundness`), a term that satisfies all
clauses of a well-typed case tree has the denotation of the elaborated term at every valuation of
the context. This is `elab_unique_sem` with its hypothesis `SemCover` discharged. -/
theorem elab_unique_sem_model (hdecl : SemDecls E ε ![]) (hrule : SemDeclRules E ε ![])
    (hE : EnvWF E) (hex : AtomsExact E ε) {n : Nat} {Γ : Ctx ζ 0 0 n} {ct : CaseTree ζ 0 n}
    {T g : Expr ζ 0 n} (h : Typed E Γ ct T) (hΓ : E[Γ] ⊢ ok)
    (hcl : ∀ q ∈ clauses E Γ ct, E[q.Δ] ⊢ g.subst q.σ ≡ q.rhs : T.subst q.σ) :
    ∀ γ : Fin n → ZFSet, ε[![]] ⊨ γ : Γ → ε[![]; γ]⟦g⟧ = ε[![]; γ]⟦«elab» E ct⟧ :=
  elab_unique_sem hdecl hrule hE h hΓ hcl (semCover_of_exact hdecl hrule hE hex h hΓ)

/-- `split_unique_sem_of_whred` in the set model, without the hypothesis `SemCover`. -/
theorem split_unique_sem_model_of_whred (hdecl : SemDecls E ε ![])
    (hrule : SemDeclRules E ε ![]) (hE : EnvWF E) (hex : AtomsExact E ε)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {T : Expr ζ 0 (n + 1)}
    {br : (s' : Fin ι.nsorts) → (c : Fin (ι.nctors s')) →
      CaseTree ζ 0 (n + (ι.ctors s' c).nfields + (ι.ctors s' c).nrecFields)}
    (hsort : ∀ s', s' = s) (hidx : ι.nindices s = 0)
    (hrec : (E.get η).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hT : E[Γ.snoc (.ind η s ls ps is)] ⊢ T : .sort l)
    (hbr : ∀ s' c, Typed E (Γ ++ ((E.get η).block.ctors s' c).fieldTele η ls ps) (br s' c)
      (T.subst (ctorSubst η s' c ls ps)))
    {g : Expr ζ 0 (n + 1)} (hg : E[Γ.snoc (.ind η s ls ps is)] ⊢ g : T)
    (hred : ∀ c, E ⊢ g.subst (ctorSubst η s c ls ps) ⤳* «elab» E (br s c)) :
    ∀ γ : Fin (n + 1) → ZFSet, ε[![]] ⊨ γ : Γ.snoc (.ind η s ls ps is) →
      ε[![]; γ]⟦g⟧ = ε[![]; γ]⟦«elab» E (.split η s ls l ps is T br)⟧ := by
  have hA : E[Γ] ⊢ (Expr.ind η s ls ps is) typ :=
    ⟨_, Defeq.indDF hps fun i => absurd i.isLt (by omega)⟩
  exact split_unique_sem_of_whred hdecl hrule hE hΓ hsort hidx hrec hps hT hbr hg hred
    (semCover_of_exact hdecl hrule hE hex (Typed.split' hE hΓ hsort hidx hrec hps hT hbr)
      (hΓ.snoc hA))

/-! ## The atoms of Metalean's model construction -/

open CategoryTheory in
/-- Exactness is preserved by the extension of the environment with a new entry, whose atoms
extend the previous ones (`atomBelow`). -/
theorem IndAtomsExact.snoc {sig : Sig} {entry : Entry ζ sig}
    {fresh : Atom (.snoc ζ sig) 0 → ZFSet.{u}} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {ls : Fin ι.nlevels → Level 0} (h : IndAtomsExact E ε η ls) :
    IndAtomsExact (E.snoc entry) (atomBelow ε fresh) (η.map (.step .refl)) ls := by
  obtain ⟨ζ₁, E₁, ε₁, I, model, pre, hatoms, hblock, hsorts, hctors⟩ := h
  let step : E.as ⟶ (E.snoc entry).as := .step .refl
  have hstep : AtomsMap step.sigs ε (atomBelow ε fresh) := atomBelow.map ε fresh
  refine ⟨ζ₁, E₁, ε₁, I, model, pre ≫ step, ?_, ?_, ?_, ?_⟩
  · simpa [dsimp% Env.forget.map_comp pre step] using hatoms.trans hstep
  · have hnat := (Env.lookup _).naturality_apply step η
    have hmap := ((Env.forget ⋙ Inductive.functor ι).map_comp_apply pre step I).symm
    simp only [Functor.comp_map] at hmap
    have hb := congrArg Entry.block hnat.symm
    simp at hb
    change ((E.snoc entry).get (Head.map step.sigs η)).block = _
    rw [← hb, hblock]
    simpa using hmap
  · intro s vps vis
    exact (congrFun hstep (.ind η s ls vps vis)).trans (hsorts s vps vis)
  · intro s c vps vfds vrecFds
    exact (congrFun hstep (.ctor η s c ls vps vfds vrecFds)).trans (hctors s c vps vfds vrecFds)

/-- The model of a new inductive block built by `Env.Model.addInductive` has exact atoms. -/
theorem addInductive_exact {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} (m : Env.Model.{u} E)
    (hE : EnvWF E) (hwf : EntryWF E (.inductive I)) (ls : Fin ι.nlevels → Level 0) :
    IndAtomsExact (E.snoc (.inductive I)) (m.addInductive hE hwf).atoms .here ls := by
  have hblock : InductiveWF E I := by cases hwf; assumption
  refine ⟨ζ, E, m.atoms, I, Classical.choice (hblock.model m.semDecls m.semDeclRules hE),
    .step .refl, ?_, rfl, ?_, ?_⟩
  · unfold Env.Model.addInductive
    exact atomBelow.map _ _
  · intro s vps vis
    unfold Env.Model.addInductive
    rfl
  · intro s c vps vfds vrecFds
    unfold Env.Model.addInductive
    rfl

/-- Exactness of all inductive heads is preserved by a new entry that is not an inductive
block. -/
theorem AtomsExact.snoc {sig : Sig} {entry : Entry ζ sig}
    {fresh : Atom (.snoc ζ sig) 0 → ZFSet.{u}} (hsig : ∀ ι, sig ≠ .inductive ι)
    (h : AtomsExact E ε) : AtomsExact (E.snoc entry) (atomBelow ε fresh) := by
  intro ι η ls
  cases η with
  | here => exact absurd rfl (hsig ι)
  | there η => exact (h η ls).snoc

/-- Exactness of all inductive heads is preserved by `Env.Model.addInductive`. -/
theorem AtomsExact.addInductive {ι : IndSig} {I : Inductive ζ ι} {m : Env.Model.{u} E}
    (hE : EnvWF E) (hwf : EntryWF E (.inductive I)) (h : AtomsExact E m.atoms) :
    AtomsExact (E.snoc (.inductive I)) (m.addInductive hE hwf).atoms := by
  intro ι' η ls
  cases η with
  | here => exact addInductive_exact m hE hwf ls
  | there η =>
    unfold Env.Model.addInductive
    exact (h η ls).snoc

theorem AtomsExact.extend {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.as ⟶ E₂.as)
    (hax : pre.Forall fun entry => ¬ IsAxiom entry) (hE : EnvWF E₂) (m : Env.Model.{u} E₁)
    (h : AtomsExact E₁ m.atoms) : AtomsExact E₂ (m.extend pre hax hE).atoms := by
  induction pre with
  | refl => exact h
  | @step ζ₂ sig E₁' E₂ entry pre ih =>
    have hpre : EnvWF E₂ := hE.comap (.step .refl)
    have hprefix : pre.Forall fun entry => ¬ IsAxiom entry :=
      have .step hprefix _ := hax
      hprefix
    have hm := ih hprefix hpre
    cases entry with
    | «axiom» type => exact (have .step _ hfree := hax; hfree (.intro type)).elim
    | «opaque» =>
      intro ι η ls
      exact AtomsExact.snoc (by intro _ h; cases h) (hm m h) η ls
    | «def» =>
      intro ι η ls
      exact AtomsExact.snoc (by intro _ h; cases h) (hm m h) η ls
    | «inductive» I =>
      intro ι η ls
      have hwf : EntryWF E₂ (.inductive I) := by have .snoc _ hwf := hE; exact hwf
      exact AtomsExact.addInductive hpre hwf (hm m h) η ls
    | quot =>
      intro ι η ls
      exact AtomsExact.snoc (by intro _ h; cases h) (hm m h) η ls

theorem AtomsExact.addAxiom {nlevels : Nat} {type : Expr ζ nlevels 0} {m : Env.Model.{u} E}
    (hvalid : ∀ ls : Fin nlevels → Level 0, ∃ v, v ∈ m.atoms[![]]⟦type{ls}⟧)
    (h : AtomsExact E m.atoms) : AtomsExact (E.snoc (.axiom type)) (m.addAxiom hvalid).atoms := by
  intro ι η ls
  exact AtomsExact.snoc (by intro _ h; cases h) h η ls

/-- The model `Env.Model.classical` of Lean's axioms has exact inductive atoms. -/
theorem classical_exact : AtomsExact ClassicalEnv.E (Env.Model.classical.{u}).atoms := by
  unfold Env.Model.classical
  refine AtomsExact.addAxiom _ (AtomsExact.addAxiom _ (AtomsExact.addAxiom _ ?_))
  exact AtomsExact.extend _ _ _ _ (fun η => by cases η)

/-- **The concrete model.** For every well-formed axiom-free extension `E` of Lean's axioms, the
set model `Env.Model.classical.extend` (the model of Metalean's `consistency` theorem) has exact
inductive atoms. -/
theorem model_exact {E : Env ζ} (pre : ClassicalEnv.E.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ IsAxiom entry) (hE : EnvWF E) :
    AtomsExact E ((Env.Model.classical.{u}).extend pre hax hE).atoms :=
  AtomsExact.extend pre hax hE _ classical_exact

/-- **Uniqueness in Metalean's model of Lean.** For a well-formed axiom-free extension `E` of
Lean's axioms and the set model `M` of `consistency`, a term that satisfies all clauses of a
well-typed case tree denotes in `M`, at every valuation of the context, the same set as the
elaborated term. No hypothesis on the interpretation remains. -/
theorem elab_unique_classical {E : Env ζ} (pre : ClassicalEnv.E.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ IsAxiom entry) (hE : EnvWF E)
    {n : Nat} {Γ : Ctx ζ 0 0 n} {ct : CaseTree ζ 0 n} {T g : Expr ζ 0 n}
    (h : Typed E Γ ct T) (hΓ : E[Γ] ⊢ ok)
    (hcl : ∀ q ∈ clauses E Γ ct, E[q.Δ] ⊢ g.subst q.σ ≡ q.rhs : T.subst q.σ) :
    ∀ γ : Fin n → ZFSet.{u},
      ((Env.Model.classical.{u}).extend pre hax hE).atoms[![]] ⊨ γ : Γ →
      ((Env.Model.classical.{u}).extend pre hax hE).atoms[![]; γ]⟦g⟧ =
        ((Env.Model.classical.{u}).extend pre hax hE).atoms[![]; γ]⟦«elab» E ct⟧ :=
  let M := (Env.Model.classical.{u}).extend pre hax hE
  elab_unique_sem_model M.semDecls M.semDeclRules hE (model_exact pre hax hE) h hΓ hcl

end CaseTrees
