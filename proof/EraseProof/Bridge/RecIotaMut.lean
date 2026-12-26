import EraseProof.Bridge.RecBlockMut

/-!
# Reduction of a recursor of a mutual block on a constructor value

`recIota_whred_mut`: a saturated recursor `T.rec` of a member `T` of a
block without indices, applied to parameters, motives, minors and a constructor value of `T`,
translates to a Metalean recursor node that reduces by ι and β to the translation of the
constructor's minor applied to the fields and to the induction hypotheses, each the recursor of
the member that the recursive field targets (`U.rec ps ms mvs f` for a field `f` of type `U`).
`recIota_whred` is the case of a single inductive type.
-/

open Lean Erasure
open Metalean (WHRed WHRedS Head Defeq)

namespace EraseProof

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}

namespace MutFrag

open RecWhred

/-- The parameter, motive and case binders of the recursors of a block resolve to the same
positions for every sort. -/
theorem resolve_param_val {ι : Metalean.IndSig} (s t : Fin ι.nsorts) (p : Fin ι.nparams) :
    ((Metalean.IndSig.RecrBinder.param (s := t) p).resolve).val =
      ((Metalean.IndSig.RecrBinder.param (s := s) p).resolve).val := rfl

theorem resolve_motive_val {ι : Metalean.IndSig} (s t : Fin ι.nsorts) (u : Fin ι.nsorts) :
    ((Metalean.IndSig.RecrBinder.motive (s := t) u).resolve).val =
      ((Metalean.IndSig.RecrBinder.motive (s := s) u).resolve).val := rfl

theorem resolve_case_val {ι : Metalean.IndSig} (s t : Fin ι.nsorts) (u : Fin ι.nsorts)
    (c : Fin (ι.nctors u)) :
    ((Metalean.IndSig.RecrBinder.case (s := t) u c).resolve).val =
      ((Metalean.IndSig.RecrBinder.case (s := s) u c).resolve).val := rfl

/-- The recursor of a sibling sort `t` (without indices, as `s`) applied to the parameters,
motives and minors of a spine of the recursor of `s` and to `rf` translates to Metalean's recursor
node of `t` at the same arguments. -/
theorem trM_recr_major_at {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {c' : Name} {us : List Level} {pre : List Expr} {mj : Expr}
    {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s t : Fin ι.nsorts}
    {orders : List (List (List Nat))} (hBc : B c' = some (.recr η t orders))
    (hnis : ι.nindices s = 0) (hnit : ι.nindices t = 0)
    (hlen : (pre ++ [mj]).length = ι.recrEnd s)
    {ls : Fin ι.nlevels → Metalean.Level lps.length} {l : Metalean.Level lps.length}
    {mo : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat}
    {A : Fin (ι.recrEnd s) → Metalean.Expr ζ lps.length n}
    {mins : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Metalean.Expr ζ lps.length n}
    (hA : ∀ i : Fin (ι.recrEnd s), ∃ a, (pre ++ [mj])[i.val]? = some a ∧ TrM E B lps Γ Δ a (A i))
    (hmo : ∀ t c, (orders[t.val]?.bind (·[c.val]?)) = some (mo t c))
    (hw : ∀ t c, Metalean.Frontend.wrapCase (E.get η).block η ls
      (fun p => A (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
      (fun t => A (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve) t c (mo t c)
      (A (Metalean.IndSig.RecrBinder.case (s := s) t c).resolve) = .ok (mins t c))
    {us' : List Level} (hRL : RecrLevels (E.get η).block lps us l us')
    (hTL : TrLevels lps us' ι.nlevels = some ls)
    {rf : Expr} {x : Metalean.Expr ζ lps.length n} (hx : TrM E B lps Γ Δ rf x)
    (is₀ : Fin (ι.nindices t) → Metalean.Expr ζ lps.length n) :
    TrM E B lps Γ Δ (mkAppN (.const c' us) (pre ++ [rf]).toArray)
      (.recr η t ls l (fun p => A (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
        (fun t => A (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve) mins is₀ x) := by
  have hst : ι.recrEnd t = ι.recrEnd s := by simp only [Metalean.IndSig.recrEnd, hnis, hnit]
  let A' : Fin (ι.recrEnd t) → Metalean.Expr ζ lps.length n := fun i => A (Fin.cast hst i)
  have hP : (fun p => A' (Metalean.IndSig.RecrBinder.param (s := t) p).resolve) =
      fun p => A (Metalean.IndSig.RecrBinder.param (s := s) p).resolve :=
    funext fun p => congrArg A (Fin.ext (resolve_param_val s t p))
  have hM : (fun u => A' (Metalean.IndSig.RecrBinder.motive (s := t) u).resolve) =
      fun u => A (Metalean.IndSig.RecrBinder.motive (s := s) u).resolve :=
    funext fun u => congrArg A (Fin.ext (resolve_motive_val s t u))
  have hC : ∀ u c, A' (Metalean.IndSig.RecrBinder.case (s := t) u c).resolve =
      A (Metalean.IndSig.RecrBinder.case (s := s) u c).resolve :=
    fun u c => congrArg A (Fin.ext (resolve_case_val s t u c))
  have h := trM_recr_major (A := A') (mins := mins) hBc (by rw [hst]; exact hlen)
    (fun i => hA (Fin.cast hst i)) hmo (fun u c => by rw [hP, hM, hC]; exact hw u c) hRL hTL hx
  rw [hP, hM] at h
  have hi : (fun i => A' (Metalean.IndSig.RecrBinder.index i).resolve) = is₀ :=
    funext fun i => absurd i.isLt (by omega)
  rw [hi] at h
  exact h

/-- The members of a block have distinct names. -/
theorem names_inj {ι : Metalean.IndSig} {Is : Fin ι.nsorts → InductiveVal}
    {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal} {Rs : Fin ι.nsorts → RecursorVal}
    (hnd : ((IndBlock.decls Is Cs Rs).map (·.name)).Nodup) :
    Function.Injective fun t => (Is t).name := by
  unfold IndBlock.decls at hnd
  rw [List.map_append] at hnd
  have hc := (List.nodup_append.1 hnd).2.1
  rw [List.map_ofFn] at hc
  exact List.nodup_ofFn.1 hc

/-- The position `idxOf?` finds of a member's name in the block's names is its sort. -/
theorem idxOf_sort {ι : Metalean.IndSig} {Is : Fin ι.nsorts → InductiveVal}
    (hinj : Function.Injective fun t => (Is t).name) {s : Fin ι.nsorts} {j : Nat}
    (hj : (List.ofFn fun t => (Is t).name).idxOf? (Is s).name = some j) : j = s.val := by
  rw [List.idxOf?_eq_some_iff] at hj
  obtain ⟨h1, h2, -⟩ := hj
  have := hinj (show (Is ⟨j, by simpa using h1⟩).name = (Is s).name by simpa using h2)
  exact congrArg Fin.val this

/-- `recIota_whred_gen` for a block without indices whose recursive fields come last and take no
arguments. The block form of `RecWhred.recIota_whred`. -/
theorem recIota_whred_mut {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {c : Name} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal}
    {cvs : List ConstructorVal} {motives : List (List Name)} {minors : List RecMinor}
    {mj : Expr} {j k : Nat} {mi : RecMinor} {mk : Expr} {us : List Level}
    {ps ms mvs fs rfs : List Expr} {t : Metalean.Expr ζ lps.length n}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some (ivs, cvs)) (hni : ∀ iv ∈ ivs, iv.numIndices = 0)
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hihs : ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []))
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hmvs : mvs.length = rv.numMinors)
    (hcv : CtorValue σ T mj k fs) (hj : rv.all.idxOf? T = some j)
    (hmi : minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi)
    (hmk : mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk)
    (hrfs : (mi.ihs.mapM fun h => fs[h.field]?) = some rfs)
    (he : TrM E B lps Γ Δ (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [mj]).toArray) t) :
    ∃ (a₁ : Metalean.Expr ζ lps.length n) (fs₀ ihs₀ : List (Metalean.Expr ζ lps.length n)),
      TrM E B lps Γ Δ mk a₁ ∧ List.Forall₂ (TrM E B lps Γ Δ) fs fs₀ ∧
      List.Forall₂ (TrM E B lps Γ Δ)
        ((mi.ihs.zip rfs).map fun p => mkAppN (.const (mkRecName (rv.all.getD p.1.member .anonymous)) us)
          (ps ++ ms ++ mvs ++ [p.2]).toArray) ihs₀ ∧
      E ⊢ t ⤳* a₁.appList (fs₀ ++ ihs₀) := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, hTs, hBT, hBc, hall, rfl, rfl⟩ :=
    rec_block_mut henv hsub hcr hT hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, hnd, -, hrec, -, hctorB⟩ := hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  have hnist : ∀ t, ι.nindices t = 0 := fun t => by
    rw [← (hIB.ind t).2.2.2.2.1]; exact hni _ (List.mem_ofFn.mpr ⟨t, rfl⟩)
  have hnis := hnist s
  have hinj := names_inj hnd
  have hjs : j = s.val := by
    rw [hall, hTs] at hj
    exact idxOf_sort hinj hj
  subst hjs
  have hoff : ((List.ofFn Is).take s.val).map (·.ctors.length) =
      (List.ofFn fun t => ι.nctors t).take s.val := by
    rw [List.map_take, List.map_ofFn]
    congr 2
    funext t
    simp [(hIB.ind t).2.2.2.2.2.1]
  rw [hoff] at hmi hmk
  have hlen : (ps ++ ms ++ mvs ++ [mj]).length = ι.recrEnd s := by
    show _ = ι.nparams + ι.nsorts + Fin.sum ι.nctors + ι.nindices s + 1
    simp only [List.length_append, List.length_singleton, hps, hms, hmvs, hRnp, hRnm, hRmin,
      CasesWhred.fin_sum_eq, hnis]
  obtain ⟨ls, l, mo, A, mins, hA, hmo, hw, rfl, us', hRL, hTL⟩ :=
    CasesWhred.trM_recr_inv hBc hlen he
  have hpre : (ps ++ ms ++ mvs).length = ι.recrEnd s - 1 := by
    simp only [List.length_append, List.length_singleton] at hlen ⊢; omega
  -- the major: a constructor node
  obtain ⟨a₀, ha₀, htr₀⟩ := hA (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve
  have hlast : ((Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve).val =
      ι.recrEnd s - 1 := rfl
  rw [hlast, ← hpre, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at ha₀
  cases ha₀
  obtain ⟨k', order, ls₂, ps₂, fds, recFds, fsT, C, hk', -, hBC, hmoC, hmaj, hlT, hfsT, hperm⟩ :=
    major_ctor henv hsub hBT hcv htr₀
  obtain rfl := hctorB _ _ _ _ hBC
  have hmok : mo s k' = orders s k' := by
    have := hmo s k'
    simp only [List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.bind_some] at this
    exact (Option.some.inj this).symm
  -- the minor of the constructor
  obtain ⟨a₁, ha₁, htr₁⟩ := hA (Metalean.IndSig.RecrBinder.case (s := s) s k').resolve
  have hpos₁ : ((Metalean.IndSig.RecrBinder.case (s := s) s k').resolve).val =
      ps.length + ms.length + (((List.ofFn fun t => ι.nctors t).take s.val).sum + k) := by
    simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_castAdd,
      Fin.val_natAdd, CasesWhred.encodeSigma_val, Metalean.IndSig.motivesEnd]
    rw [hps, hms, hRnp, hRnm, hk']
  have hkm : ((List.ofFn fun t => ι.nctors t).take s.val).sum + k < mvs.length :=
    (List.getElem?_eq_some_iff.mp hmk).1
  rw [hpos₁, List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp), List.length_append,
    show ps.length + ms.length + (((List.ofFn fun t => ι.nctors t).take s.val).sum + k) -
      (ps.length + ms.length) = ((List.ofFn fun t => ι.nctors t).take s.val).sum + k by omega,
    hmk] at ha₁
  cases ha₁
  -- ι, then β through `wrapCase`
  have hw' := hw s k'
  rw [hmok] at hw'
  have hstep : E ⊢ Metalean.Expr.recr η s ls l
      (fun p => A (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
      (fun t => A (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve) mins
      (fun i => A (Metalean.IndSig.RecrBinder.index i).resolve)
      (A (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve) ⤳
      (E.get η).block.iotaRhs η ls l
        (fun p => A (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
        (fun t => A (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve) mins s k' fds recFds := by
    rw [hmaj]; exact WHRed.iota
  rw [Metalean.Inductive.iotaRhs] at hstep
  have hiota := Relation.ReflTransGen.head hstep
    (ctorSat_iota hw' hmoC fsT hlT fds recFds hperm _)
  -- the shape of the minor premise (`IndBlock.recIHs`)
  obtain ⟨motives', mins', hsh', -, hcl⟩ := hIB.recIHs s
  have hinput : ((List.ofFn fun t => List.ofFn (Cs t)).flatten).map (·.numFields) =
      (List.ofFn fun t => List.ofFn fun c =>
        (ι.ctors t c).nfields + (ι.ctors t c).nrecFields).flatten := by
    rw [List.map_flatten, List.map_ofFn]
    congr 1
    congr 1
    funext t
    rw [Function.comp_apply, List.map_ofFn]
    congr 1
    funext c
    exact (hIB.ctor t c).2.2.2.2.2.1
  rw [hinput, hRnp, hRnm, hsh'] at hshape
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hshape)
  have hcl' := hcl s k'
  rw [hk', hmi] at hcl'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcl'
  obtain ⟨-, hcl'⟩ := hcl'
  have hih := hihs mi (List.mem_of_getElem? hmi)
  have hnr : mi.ihs.length = (ι.ctors s k').nrecFields := by
    have := congrArg List.length hcl'
    simpa using this
  obtain ⟨hrl, hrget⟩ := mapM_get hrfs
  -- each recursive field: no binders, into the member `h.member`, translated as Metalean's field
  have hfield : ∀ j : Fin (ι.ctors s k').nrecFields,
      (ι.ctors s k').recursiveArity j = 0 ∧ ∃ h rf, mi.ihs[j.val]? = some h ∧
        h.member = ((ι.ctors s k').recursiveTarget j).val ∧
        rfs[j.val]? = some rf ∧ TrM E B lps Γ Δ rf (recFds j) := by
    intro j
    obtain ⟨h, hh⟩ : ∃ h, mi.ihs[j.val]? = some h :=
      ⟨_, List.getElem?_eq_getElem (by rw [hnr]; exact j.isLt)⟩
    have e1 := congrArg (·[j.val]?) hcl'
    simp only [List.getElem?_map, hh, Option.map_some, List.getElem?_ofFn, j.isLt,
      ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at e1
    obtain ⟨hmem, hfld, har⟩ := e1
    have e2 := congrArg (·[j.val]?) hih
    simp only [List.getElem?_map, hh, Option.map_some, List.getElem?_range', Option.some.injEq,
      Prod.mk.injEq] at e2
    have hjr : j.val < (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).length := by
      simp [hnr]
    have hbin : h.binders = [] := by
      rw [List.getElem?_eq_getElem hjr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e2
      exact e2.2
    refine ⟨by rw [← har, hbin]; rfl, h, ?_⟩
    obtain ⟨rf, hrf, hfx⟩ := hrget j.val h hh
    refine ⟨rf, hh, hmem, hrf, ?_⟩
    obtain ⟨j', a, h1, h2, h3⟩ := hperm (Fin.natAdd _ j)
    rw [Fin.append_right] at h3
    subst h3
    have hj' : h.field = j' := by
      rw [hfld]; simp only [Fin.val_natAdd] at h1; rw [List.getD_eq_getElem?_getD, h1]; rfl
    subst hj'
    obtain ⟨y, hy, hty⟩ := CasesWhred.forall₂_getElem? hfsT hfx
    rw [h2] at hy
    cases hy
    exact hty
  let N : Fin (ι.ctors s k').nrecFields → Metalean.Expr ζ lps.length n := fun j =>
    .recr η ((ι.ctors s k').recursiveTarget j) ls l
      (fun p => A (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
      (fun t => A (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve) mins
      (fun i => absurd i.isLt (by have := hnist ((ι.ctors s k').recursiveTarget j); omega))
      (recFds j)
  have hN : (E.get η).block.iotaIHs η ls l
      (fun p => A (Metalean.IndSig.RecrBinder.param (s := s) p).resolve)
      (fun t => A (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve) mins s k' fds recFds =
      N := by
    funext j
    obtain ⟨har, -⟩ := hfield j
    exact iotaIH_eq _ har rfl (hnist _) _ _ _ _ _ _ _ _ _
  have hIHs : List.Forall₂ (TrM E B lps Γ Δ)
      ((mi.ihs.zip rfs).map fun p => mkAppN (.const (mkRecName
        ((List.ofFn fun t => (Is t).name).getD p.1.member .anonymous)) us)
        (ps ++ ms ++ mvs ++ [p.2]).toArray) (List.ofFn N) := by
    refine CasesWhred.forall₂_of_getElem? (by simp [hrl, hnr]) fun j x y h1 h2 => ?_
    rw [List.getElem?_ofFn] at h2
    split at h2
    · rename_i hj
      cases h2
      obtain ⟨-, h, rf, hh, hmem, hrf, htr⟩ := hfield ⟨j, hj⟩
      rw [List.getElem?_map, (List.getElem?_zip_eq_some (z := (h, rf))).2 ⟨hh, hrf⟩, Option.map_some,
        Option.some.injEq] at h1
      subst h1
      dsimp only
      rw [hmem, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [Fin.is_lt, ↓reduceDIte, Option.getD_some, Fin.eta]
      rw [← (hIB.recr _).1]
      exact trM_recr_major_at (hrec _) hnis (hnist _) hlen hA hmo hw hRL hTL htr _
    · cases h2
  refine ⟨_, _, List.ofFn N, htr₁, hfsT, by rw [hall]; exact hIHs, hiota.trans ?_⟩
  rw [hN, ← appList_ofFn, ← TrApps.appList_append]

end MutFrag

end EraseProof
