import NaturalModel.EraseSim4.TypedCaseFix
import NaturalModel.EraseSim2.TermsMain
import NaturalModel.EraseSim3.RecLet
import NaturalModel.EraseSim4.TypedProj
import NaturalModel.EraseSim4.TypedCtor
import NaturalModel.EraseSim2.CtorD
import NaturalModel.EraseSim3.ProjEr
import NaturalModel.EraseSim3.RecFix
import NaturalModel.EraseSim4.TypedCasesM

/-!
# The typed term lemma

The motive of `erases_orelD` with the typed relation: for a typed erasure
derivation of a Lean term `e` at skeleton `A` in a context of λ-bound locals with skeletons `Γs`,
the pipeline's output `tb` and `erG Ep t` of every translation `t` of `e` are related by `ORT Γs A`.

* `LamCtx Δ`: every local of `Δ` is λ-bound (its denotation is a Metalean variable, erased to the
  λ□ variable of the same index), so the left and the right closing substitutions have the same
  length and `SRT` relates them. The contexts the induction enters (`pushLam`) stay of this form.
* `ErasesT`: the erasure relation with skeletons (a typed erasure derivation), for the rules `bvar`, `lam`,
  `app`, `const`, `box`, `mdata` and the recursor rule `recLet` (one sort, no indices, identity
  field orders, no extra arguments), plus the constructor rule with field skeletons. `ErasesT.erases`
  forgets the skeletons.
-/

namespace NaturalModel.EraseSim4

open Erasure (casesInfo? findConst ctorAlts altFields minorArity indexFields)
open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real NaturalModel.Asm

variable {ζ : Metalean.Sigs}

/-! ## Contexts of λ-bound locals -/

/-- Every local is λ-bound: its denotation is the Metalean variable of the same de Bruijn index. -/
def LamCtx {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) : Prop :=
  Δ.length = n ∧ ∀ (i : Nat) (t : Metalean.Expr ζ ℓ n), Δ.findB i = some t →
    ∃ v : Fin n, t = .var v ∧ n - 1 - v.val = i

theorem lamCtx_nil {ℓ : Nat} : LamCtx (ζ := ζ) (ℓ := ℓ) (n := 0) [] :=
  ⟨rfl, fun i t h => by simp [MLCtx.findB] at h⟩

theorem lamCtx_push {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} (h : LamCtx Δ) : LamCtx (Δ.pushLam none) := by
  refine ⟨by simp [MLCtx.pushLam, h.1], fun i t ht => ?_⟩
  cases i with
  | zero =>
    simp only [MLCtx.pushLam, MLCtx.findB, MLDecl.denote, Option.some.injEq] at ht
    exact ⟨Fin.last n, ht.symm, by simp⟩
  | succ i =>
    simp only [MLCtx.pushLam, MLCtx.findB] at ht
    rw [NaturalModel.EraseSim.findB_map_wk] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨v, rfl, hv⟩ := h.2 i t₀ ht₀
    refine ⟨v.castSucc, by simp [Metalean.Expr.wk], ?_⟩
    simp only [Fin.val_castSucc]; omega

theorem erG_of_lamCtx {Ep : ErParams ζ} {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} (h : LamCtx Δ) {i : Nat}
    {t : Metalean.Expr ζ ℓ n} (ht : Δ.findB i = some t) : erG Ep t = .bvar i := by
  obtain ⟨v, rfl, hv⟩ := h.2 i _ ht
  show LBTerm.bvar _ = _
  rw [hv]

/-! ## The recursor case under binders (Metalean level) -/

section Rec
variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

/-- **The recursor spine against Metalean's `recr` node under `recEnc`**, typed, in any
context: `orelD_recSpine` without its condition on the left majors. -/
theorem ortM_recSpine (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ}
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    {ℓ n : Nat} {Γs : List TyC} {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Metalean.Level ℓ} {l : Metalean.Level ℓ}
    {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n} {ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n}
    {mins : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Metalean.Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Metalean.Expr ζ ℓ n} {maj : Metalean.Expr ζ ℓ n}
    {I : InductiveId} {pks : List TyC} {B : TyC} (As : List TyC)
    (minsL : List LBTerm) (minors : List Erasure.RecMinor) (maj' F : LBTerm)
    (hlen : minors.length = minsL.length)
    (hlen' : minsL.length = (List.ofFn fun t => List.ofFn fun c => erG (recEnc Ep₀ Fr) (mins t c)).flatten.length)
    (hAs : As.length = minsL.length)
    (hm : ∀ (i : Nat) (a e : LBTerm) (A : TyC), minsL[i]? = some a →
      (List.ofFn fun t => List.ofFn fun c => erG (recEnc Ep₀ Fr) (mins t c)).flatten[i]? = some e →
      As[i]? = some A → ORT fl lenv T Γs A a e)
    (hmaj : ORT fl lenv T Γs (.ind I pks) maj' (erG (recEnc Ep₀ Fr) maj))
    (hFr : Fr η s.val = F) (hF : closedn minsL.length F = true)
    (hfix : ORT fl lenv T As.reverse (.pi (.ind I pks) B) F F) :
    ORT fl lenv T Γs B (recLets 0 (minsL.zip minors) (.app F (lbLift minsL.length 0 maj')))
      (erG (recEnc Ep₀ Fr) (.recr η s ls l ps ms mins is maj)) := by
  have hzl : (minsL.zip minors).length = minsL.length := by simp [hlen]
  set es := (List.ofFn fun t => List.ofFn fun c => erG (recEnc Ep₀ Fr) (mins t c)).flatten with hes
  have her : erG (recEnc Ep₀ Fr) (.recr η s ls l ps ms mins is maj) =
      recApps 0 es (.app (recBody es.length (Fr η s.val)) (lbLift es.length 0 (erG (recEnc Ep₀ Fr) maj))) :=
    rfl
  have hbody : recBody es.length (Fr η s.val) = F := by
    rw [hFr, recBody, ← hlen', ite_eq_left hF]
  rw [her, hbody, ← hlen']
  have := ort_recSpine hcl hfl (minsL.zip minors) es As (by rw [hzl, hlen']) (by rw [← hlen', hAs])
    (fun i a mi e A h₁ h₂ h₃ => by
      have ha : minsL[i]? = some a := by
        rw [List.getElem?_zip_eq_some] at h₁; exact h₁.1
      exact hm i a e A ha h₂ h₃) hmaj hfix
  rwa [hzl] at this

/-- **The erasure rule for a recursor spine as `let`s** (one sort, no indices, no extra arguments,
identity field orders), typed, at any depth: `orelD_recLet` without its condition on the left
majors. -/
theorem ortM_recLet (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ}
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {n : Nat}
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
    {c : Name} {us : List Level} {ps ms mins : List Expr} {maj : Expr}
    {mins' : List LBTerm} {maj' F : LBTerm} {minors : List Erasure.RecMinor}
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {orders : List (List (List Nat))} (hB : B c = some (.recr η s orders))
    (hord : ∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
      (orders[t.val]?.bind (·[c'.val]?)) = some o →
      Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true)
    (hns : ι.nsorts = 1) (hni : ι.nindices s = 0)
    (hps : ps.length = ι.nparams) (hms : ms.length = 1) (hmins : mins.length = Fin.sum ι.nctors)
    (hlen' : mins.length = mins'.length) (hlenm : minors.length = mins'.length)
    {I : InductiveId} {pks : List TyC} {Bm : TyC} {As : List TyC} (hAs : As.length = mins'.length)
    (ihm : ∀ (i : Nat) a a' (A : TyC), mins[i]? = some a → mins'[i]? = some a' → As[i]? = some A →
      ∀ Γ'' ta, TrM E B lps Γ'' Δ a ta → ORT fl lenv T Γs A a' (erG (recEnc Ep₀ Fr) ta))
    (ihM : ∀ Γ'' ta, TrM E B lps Γ'' Δ maj ta → ORT fl lenv T Γs (.ind I pks) maj' (erG (recEnc Ep₀ Fr) ta))
    (hFr : Fr η s.val = F) (hF : closedn mins'.length F = true)
    (hfix : ORT fl lenv T As.reverse (.pi (.ind I pks) Bm) F F) {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil).toArray) t) :
    ORT fl lenv T Γs Bm
      (mkApps (recLets 0 (mins'.zip minors)
        (mkApps F ((List.nil ++ [maj']).map (lbLift mins'.length 0)))) List.nil)
      (erG (recEnc Ep₀ Fr) t) := by
  have hargs : (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil).length = ι.recrEnd s := by
    simp only [List.length_append, List.length_nil, List.length_singleton, hps, hms, hmins,
      Metalean.IndSig.recrEnd, Metalean.IndSig.casesEnd, Metalean.IndSig.motivesEnd, hni, hns]
  obtain ⟨ls, l, mo, A, minsT, hA, hmo, hw, rfl, -⟩ :=
    CasesWhred.trM_recr_inv hB hargs ht
  have hid : ∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)),
      minsT t c' = A (Metalean.IndSig.RecrBinder.case (s := s) t c').resolve := by
    intro t c'
    have h := hw t c'
    unfold Metalean.Frontend.wrapCase at h
    simp only [hord t c' _ (hmo t c'), ite_true] at h
    exact (Except.ok.inj h).symm
  simp only [List.nil_append, List.map_cons, List.map_nil, mkApps]
  refine ortM_recSpine hcl hfl As mins' minors maj' F hlenm ?_ hAs ?_ ?_ hFr hF hfix
  · rw [flatten_ofFn_one _ hns, List.length_ofFn, ← hlen', hmins, sum_one _ hns]
  · intro i a e Am ha he hAm
    rw [flatten_ofFn_one _ hns, List.getElem?_ofFn] at he
    have hi : i < ι.nctors ⟨0, by omega⟩ := by
      by_contra hc; simp [hc] at he
    simp only [hi, dite_true, Option.some.injEq] at he
    subst he
    rw [hid]
    obtain ⟨x, hx, htx⟩ := hA (Metalean.IndSig.RecrBinder.case (s := s) ⟨0, by omega⟩ ⟨i, hi⟩).resolve
    have hres : ((Metalean.IndSig.RecrBinder.case (s := s) (⟨0, by omega⟩ : Fin ι.nsorts)
        ⟨i, hi⟩).resolve).val = ps.length + ms.length + i := by
      simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_castAdd,
        Fin.val_natAdd, Metalean.IndSig.motivesEnd]
      rw [encodeSigma_zero _ _ _ rfl]; simp only [hps, hms]; omega
    have him : i < mins.length := by rw [hmins, sum_one _ hns]; exact hi
    rw [hres, args_idx_minor ps ms mins maj i him] at hx
    exact ihm i x a Am hx ha hAm _ _ htx
  · obtain ⟨x, hx, htx⟩ := hA (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve
    have hres : ((Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve).val =
        ps.length + ms.length + mins.length := by
      simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_last, Metalean.IndSig.casesEnd,
        Metalean.IndSig.motivesEnd, hni, hps, hms, hmins, hns]
      omega
    rw [hres, args_idx_major] at hx
    cases hx
    exact ihM _ _ htx

end Rec

section Proj
variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

/-- **The erasure rule for a projection** of a structure under `recEnc`, typed, at any depth:
`orelD_proj` without its condition on the left structure values. -/
theorem ortM_proj (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ}
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {n : Nat}
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
    {S : Name} {i : Nat} {e : Expr} {e' : LBTerm} {p : ProjectionInfo} (hpi : p.fieldIdx = i)
    {nm na : BinderName} {ns : List BinderName} {ps fts : List TyC} {A : TyC}
    (hsig : T.sig p.indType ps 0 = some fts) (hfa : fts[p.fieldIdx]? = some A)
    (hstr : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (c : Fin (ι.nctors s)), B S = some (.ind η s) → (∀ d, d = c) → (E.get η).block.IsStructure s c)
    (hFr : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (c : Fin (ι.nctors s)), B S = some (.ind η s) →
      Fr η s.val = structFix nm na p.indType p.paramCount ns ∧ (ι.ctors s c).nfields = ns.length)
    (hcF : closedn 1 (structFix nm na p.indType p.paramCount ns) = true)
    (ihe : ∀ Γ'' ta, TrM E B lps Γ'' Δ e ta →
      ORT fl lenv T Γs (.ind p.indType ps) e' (erG (recEnc Ep₀ Fr) ta))
    {t : Metalean.Expr ζ lps.length n} (ht : TrM E B lps Γ' Δ (.proj S i e) t) :
    ORT fl lenv T Γs A (.proj p e') (erG (recEnc Ep₀ Fr) t) := by
  generalize hx : Expr.proj S i e = x at ht
  cases ht with
  | projStruct hst hi hB htr _ =>
    cases hx
    rename_i ι η s c ls e₀ ps' is _
    obtain ⟨hF, hnf⟩ := hFr η s c hB
    have hie := ihe _ _ htr
    have her := erG_projTerm (recEnc Ep₀ Fr) hst η ls ps' ⟨i, hi⟩ e₀
    rw [her]
    show ORT fl lenv T Γs A (.proj p e') (recApps 0 _ (.app (recBody 1 (Fr η s.val)) _))
    rw [hF, recBody, ite_eq_left hcF]
    simp only [List.length_singleton]
    rw [hnf, ← hpi]
    exact ort_projRec hcl hfl hsig hfa (by rw [hpi, ← hnf]; exact hi) hcF hie
  | projProof hi₀ hB _ hc _ _ hns _ _ =>
    cases hx
    exact absurd (hstr _ _ _ hB hc) hns
  | _ =>
    first
    | cases hx
    | (have h1 := congrArg Expr.getAppFn hx
       rw [mkAppN_const_getAppFn] at h1
       cases h1)

end Proj

section Ctor
variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

/-- **The erasure rule for a constructor spine**, typed, at any depth: a saturated constructor spine (no extra arguments)
with the pipeline's parameters `□`, the Metalean field order the Lean order, under an encoding
that puts `□` for the parameters (`CtorEncP`). -/
theorem ortM_ctor (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep : ErParams ζ} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {lps : List Name} {n : Nat}
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
    (hEpP : CtorEncP B σ Ep) {c : Name} {us : List Level} {cv : ConstructorVal} {iid : InductiveId}
    (hfind : findDecl σ.decls c = some (.ctorInfo cv)) (hiid : IndIdOf σ cv.induct = some iid)
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {k : Fin (ι.nctors s)} {order : List Nat} (hB : B c = some (.ctor η s k order))
    (hnp : cv.numParams = ι.nparams)
    (hnf : cv.numFields = (ι.ctors s k).nfields + (ι.ctors s k).nrecFields)
    (hord : ∀ o, o < cv.numFields → order[o]? = some o)
    {mdecl : MutualInductiveBody} {idecl : OneInductiveBody} {cdecl : ConstructorBody}
    (hlk : lookupCtor lenv iid cv.cidx = some (mdecl, idecl, cdecl))
    (hmnp : mdecl.npars = cv.numParams) (hmna : cdecl.nargs = cv.numFields)
    {ps fts : List TyC} (hsig : T.sig iid ps cv.cidx = some fts) (hfts : fts.length = cv.numFields)
    {as : List Expr} {as' : List LBTerm} (hlen : as.length = cv.numParams + cv.numFields)
    (hlen' : as.length = as'.length) (hpar : ∀ i, i < cv.numParams → as'[i]? = some .box)
    (ih : ∀ (i : Nat) a a' (A : TyC), cv.numParams ≤ i → as[i]? = some a → as'[i]? = some a' →
      fts[i - cv.numParams]? = some A → ∀ Γ'' ta, TrM E B lps Γ'' Δ a ta → ORT fl lenv T Γs A a' (erG Ep ta))
    {t : Metalean.Expr ζ lps.length n}
    (hrz : RzO fl lenv T Γs (.ind iid ps) (erG Ep t))
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) as.toArray) t) :
    ORT fl lenv T Γs (.ind iid ps) (mkApps (.construct iid cv.cidx List.nil) as') (erG Ep t) := by
  obtain ⟨ls, ps', fds, recFds, fs, rest, rfl, hfs, hl, hargs, hperm⟩ :=
    trM_ctor_inv' hB (by omega) ht
  set np := cv.numParams with hnpd
  set m := (ι.ctors s k).nfields + (ι.ctors s k).nrecFields with hm
  have hps : (List.ofFn ps').length = np := by simp [hnp]
  have hrest : rest = List.nil := by
    apply List.eq_nil_of_length_eq_zero
    have := hl; simp only [List.length_append, List.length_ofFn] at this; omega
  subst hrest
  have hws : (List.ofFn (fun f => erCoreG Ep (znG (fds f))) ++
      List.ofFn (fun f => erCoreG Ep (znG (recFds f)))) =
      List.ofFn (fun o => erG Ep (Fin.append fds recFds o)) := by
    rw [← List.ofFn_fin_append]
    congr 1
    funext o
    refine Fin.addCases (fun i => ?_) (fun i => ?_) o <;> simp [erG]
  set ws := List.ofFn (fun o => erG Ep (Fin.append fds recFds o)) with hwsdef
  obtain ⟨L, hEpL, hLlen, hLperm⟩ := hEpP c cv η s k order iid hfind hB hiid ws (by simp [hwsdef])
  have hLm : L.length = m := by rw [hLlen, hwsdef, List.length_ofFn]
  have hLws : ∀ j, j < m → L[j]? = ws[j]? := fun j hj =>
    hLperm j j (by rw [hwsdef, List.length_ofFn]; exact hj) (hord j (by omega))
  have hr : erG Ep ((Metalean.Expr.ctor η s k ls ps' fds recFds).appList List.nil) =
      mkApps (.construct iid cv.cidx List.nil) (List.replicate np .box ++ L) := by
    rw [erG_appList]
    show mkApps (Ep.ctor η s.val k.val (List.ofFn (fun f => erCoreG Ep (znG (fds f))) ++
        List.ofFn (fun f => erCoreG Ep (znG (recFds f))))) _ = _
    rw [hws, hEpL]; rfl
  rw [hr] at hrz ⊢
  refine ort_ctorSpine hcl hfl hlk hsig (by omega) as' (List.replicate np .box ++ L) (by omega)
    (by simp [hLm]; omega) (fun q hq => ⟨hpar q (by omega), ?_⟩) ?_ hrz
  · have hq2 : q < np := by omega
    rw [List.getElem?_append_left (by simpa using hq2)]
    simp [hq2]
  · intro q a b A hq ha hb hA
    have hq' : q - np < m := by
      have := (List.getElem?_eq_some_iff.mp ha).1; omega
    obtain ⟨x, hx⟩ : ∃ x, as[q]? = some x := es_exists_getElem? (by have := (List.getElem?_eq_some_iff.mp ha).1; omega)
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate, hLws _ hq', hwsdef,
      List.getElem?_ofFn] at hb
    rw [dite_eq_left hq'] at hb
    simp only [Option.some.injEq] at hb
    obtain ⟨j, a₀, hj, hfa, hap⟩ := hperm ⟨q - np, hq'⟩
    rw [hord _ (by omega)] at hj
    cases hj
    have ha₀ : (List.ofFn ps' ++ fs ++ List.nil)[q]? = some a₀ := by
      rw [List.append_nil, List.getElem?_append_right (by simp; omega)]
      simpa [hnp] using hfa
    have hta := hargs q x a₀ hx ha₀
    rw [← hb, hap]
    exact ih q x a A (by omega) hx ha (by rw [← hmnp]; exact hA) _ _ hta

end Ctor

/-- **From `recLet` to `recFix`**, typed: a relation of the let-spine over closed stable minor
values gives one of the substituted fixpoint applied to the major. -/
theorem ort_recFix_of_recLet {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}
    {Γs : List TyC} {B : TyC} {r : LBTerm}
    {ws : List LBTerm} {minors : List Erasure.RecMinor} {F maj' : LBTerm}
    (hlen : minors.length = ws.length)
    (hws : ∀ w ∈ ws, closedn 0 w = true ∧ ∀ y, LBEval fl lenv w y → y = w)
    (hF : closedn ws.length F = true) (hmaj : closedn Γs.length maj' = true)
    (h : ORT fl lenv T Γs B (recLets 0 (ws.zip minors) (.app F (lbLift ws.length 0 maj'))) r) :
    ORT fl lenv T Γs B (mkApps (substl ws.reverse F) (List.nil ++ [maj'] ++ List.nil)) r := by
  have hwc : ∀ w ∈ ws.reverse, closedn 0 w = true := fun w hw => (hws w (List.mem_reverse.mp hw)).1
  have hcF : closedn 0 (substl ws.reverse F) = true := inst_closed hwc (by simp) hF
  have hfst : (ws.zip minors).map Prod.fst = ws := List.map_fst_zip (by omega)
  have hL : ∀ p ∈ ws.zip minors, closedn 0 p.1 = true ∧ ∀ y, LBEval fl lenv p.1 y → y = p.1 :=
    fun p hp => hws p.1 (List.of_mem_zip hp).1
  have hLc : ∀ p ∈ ws.zip minors, closedn 0 p.1 = true := fun p hp => (hL p hp).1
  have hzl : (ws.zip minors).length = ws.length := by simp [hlen]
  refine ⟨?_, h.2.1, ?_⟩
  · simp only [List.nil_append, List.append_nil, mkApps, closedn, Bool.and_eq_true]
    exact ⟨TargetLift.closedn_mono _ 0 _ hcF (Nat.zero_le _), hmaj⟩
  · intro k σl σr hσ i hi r' hr
    have cl := (srt_closed hσ).1
    simp only [List.nil_append, List.append_nil, mkApps, substl_app, substl_closed _ _ hcF] at hr ⊢
    obtain ⟨v, hv, hrel⟩ := h.2.2 k σl σr hσ i hi r' hr
    refine ⟨v, ?_, hrel⟩
    rw [substl_recLets σl _ _ cl hLc, hzl, substlK_app, substlK_closed _ _ _ hF,
      substlK_lift _ _ _ cl] at hv
    have := lbeval_recLets_vals _ _ v hL hv
    rw [hfst, substl_app, show lbLift ws.length 0 (substl σl maj') =
      lbLift ws.reverse.length 0 (substl σl maj') by simp, substl_lift_self] at this
    exact this

/-! ## Typed erasure derivations -/

/-- **Typed erasure derivations**: a fragment of the erasure relation, with skeletons. `Kty c us` is the skeleton
of the constant `c`; `RecOK c As I ps B` lists the admissible skeletons of a recursor spine of `c`
(minors `As`, major `ind I ps`, motive `B`). The contexts are those of λ-bound locals, with the
skeletons `Γs`. -/
inductive ErasesT (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (σ : EvalEnv)
    (Kty : Name → List Level → TyC)
    (RecOK : Name → List TyC → InductiveId → List TyC → TyC → Prop)
    (ProjOK : Name → Nat → List TyC → TyC → Prop) (CtorOK : Name → List TyC → List TyC → Prop)
    (CasesOK : Name → List TyC → TyC → List (List TyC) → Prop) (RedOK : Name → Expr → TyC → Prop)
    (CstOK : Name → Prop) :
    {n : Nat} → Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n → List TyC → Expr → LBTerm →
      TyC → Prop
  | bvar {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {i : Nat} {A : TyC} : Γs[i]? = some A → ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs (.bvar i) (.bvar i) A
  | lam {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {x : Name} {A : Expr} {A' : Metalean.Expr ζ lps.length n} {b : Expr} {b' : LBTerm}
      {bi : BinderInfo} {D C : TyC} :
      TrM E B lps Γ Δ A A' → E[Γ] ⊢ A' typ →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK (Γ.snoc A') (Δ.pushLam none) (D :: Γs) b b' C →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs (.lam x A b bi) (.lambda (Erasure.binderNameOf x) b') (.pi D C)
  | app {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {f a : Expr} {f' a' : LBTerm} {D C : TyC} :
      ¬ SpecialSpine σ f → ¬ SpecialHead B f → ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs f f' (.pi D C) →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs a a' D →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs (.app f a) (.app f' a') C
  /-- A constant, admitted by `CstOK` (the constants for which the environment relation `cst`
  is assumed). -/
  | const {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} :
      σ.isAtom c = false → specialArity σ c = none →
      (∀ rv, findDecl σ.decls c ≠ some (.recInfo rv)) →
      (∃ (kind : Metalean.ConstKind) (nl : Nat) (η : Metalean.Head ζ (.const kind nl)),
        B c = some (.const η)) → CstOK c →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs (.const c us) (.const (toKername c)) (Kty c us)
  /-- The erasure rule for a recursive constant: a structurally recursive constant erased as the fixpoint of its compiled
  pre-definition, at the constant's skeleton. -/
  | constFix {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {ci : ConstantInfo} {pre : Expr} {x : FVarId} {b : LBTerm}
      {t₀ : Metalean.Expr ζ lps.length 0} :
      findDecl σ.decls c = some ci → ci.isDefinition = true → σ.casesOn? c = none →
      σ.isAtom c = false → σ.axiomatized ci = false → σ.recPre? ci = some pre →
      ConstAt c (ci.levelParams.map .param) pre →
      (∃ p : Metalean.Expr ζ ci.levelParams.length 0, TrM E B ci.levelParams .nil List.nil pre p) →
      TrM E B lps .nil List.nil (.const c us) t₀ →
      Erases E B lps σ .nil ((some x, MLDecl.vfix t₀) :: List.nil) (Erasure.Pure.instLevels ci.levelParams us pre) b →
      closedn 1 (toBvar x 0 b) = true → (∀ y, hasFVar y (toBvar x 0 b) = false) →
      (∃ (kind : Metalean.ConstKind) (nl : Nat) (η : Metalean.Head ζ (.const kind nl)),
        B c = some (.const η)) →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs (.const c us)
        (.fix (⟨Erasure.fixDefName c, toBvar x 0 b, 0⟩ :: List.nil) 0) (Kty c us)
  | mdata {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {e : Expr} {e' : LBTerm} {d : MData} {A : TyC} :
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs e e' A → ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs (.mdata d e) e' A
  | box {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {e : Expr} : ErasableS E B lps Γ Δ e → ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs e .box .er
  /-- The erasure rule for a constructor spine: a saturated constructor spine without extra arguments, the parameters
  erased to `□`, the fields at the skeletons `fts` of the constructor. -/
  | ctor {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {as : List Expr} {as' : List LBTerm} {cv : ConstructorVal}
      {iid : InductiveId} {ps fts : List TyC} :
      findDecl σ.decls c = some (.ctorInfo cv) → ¬ PropInductive E B cv.induct →
      IndIdOf σ cv.induct = some iid → as.length = cv.numParams + cv.numFields →
      as.length = as'.length → (∀ i, i < cv.numParams → as'[i]? = some .box) →
      (∀ (i : Nat) a a', i < cv.numParams → as[i]? = some a → as'[i]? = some a' →
        Erases E B lps σ Γ Δ a a') →
      CtorOK c ps fts → fts.length = cv.numFields →
      (∀ (i : Nat) a a' (A : TyC), cv.numParams ≤ i → as[i]? = some a → as'[i]? = some a' →
        fts[i - cv.numParams]? = some A → ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs a a' A) →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs (mkAppN (.const c us) as.toArray)
        (mkApps (.construct iid cv.cidx List.nil) as') (.ind iid ps)
  /-- The erasure rule for `casesOn`, without extra arguments: the major at `ind iid ps`, each alternative at
  `piN fts Bm` with the erasure of the λ-telescope over its branch. -/
  | cases {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {iv : InductiveVal} {iid : InductiveId} {pre alts : List Expr}
      {maj : Expr} {maj' : LBTerm} {brs : List (List BinderName × LBTerm)} {ps : List TyC} {Bm : TyC}
      {ftss : List (List TyC)} :
      σ.casesOn? c = some iv → ¬ CasesReduced iv us → Subsingleton E B iv.name →
      IndIdOf σ iv.name = some iid → pre.length = casesMajor iv → alts.length = iv.ctors.length →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs maj maj' (.ind iid ps) →
      brs.length = alts.length → (∀ (i : Nat) cn, iv.ctors[i]? = some cn → (ctorFields σ cn).isSome) →
      (∀ (i : Nat) cn alt br k, iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields σ cn = some k → ErasesAlt E B lps σ Γ Δ k alt br) →
      CasesOK c ps Bm ftss →
      (∀ (i : Nat) br fts, brs[i]? = some br → ftss[i]? = some fts → br.1.length = fts.length) →
      (∀ (i : Nat) alt br fts, alts[i]? = some alt → brs[i]? = some br → ftss[i]? = some fts →
        ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs alt (lamsN br.1 br.2) (piN fts Bm)) →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs
        (mkAppN (.const c us) (pre ++ [maj] ++ alts ++ List.nil).toArray)
        (mkApps (.case (iid, iv.numParams) maj' brs) List.nil) Bm
  /-- The erasure rule for a reduced `casesOn`, without extra arguments: the alternative at `piN (er…) Bm`, the major
  admitted by `RedOK`. -/
  | casesReduced {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      {Γs : List TyC} {c : Name} {us : List Level} {iv : InductiveVal} {cn : Name}
      {cv : ConstructorVal} {pre : List Expr} {maj alt : Expr} {alt' : LBTerm} {Bm : TyC} :
      σ.casesOn? c = some iv → FieldsErasable E B iv.name → iv.ctors = [cn] →
      findDecl σ.decls cn = some (.ctorInfo cv) →
      (indexFields cv.numParams cv.type).all (·.isNone) = true → pre.length = casesMajor iv →
      RedOK c maj Bm →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs alt alt'
        (piN (List.replicate cv.numFields .er) Bm) →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs
        (mkAppN (.const c us) (pre ++ [maj] ++ [alt] ++ List.nil).toArray)
        (mkApps alt' (List.replicate cv.numFields .box ++ List.nil)) Bm
  /-- The erasure rule for `Quot.mk`, without extra arguments: a quotient at the skeleton of its carrier. -/
  | quotMk {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {qv : QuotVal} {us : List Level} {α r a : Expr} {a' : LBTerm} {A : TyC} :
      findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .ctor →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs a a' A →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs
        (mkAppN (.const c us) ((α :: r :: a :: List.nil) ++ List.nil).toArray) (mkApps a' List.nil) A
  /-- The erasure rule for `Quot.lift`, without extra arguments. -/
  | quotLift {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {qv : QuotVal} {us : List Level} {α r β f hh q : Expr} {f' q' : LBTerm} {A Bq : TyC} :
      findDecl σ.decls c = some (.quotInfo qv) → qv.kind = .lift →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs f f' (.pi A Bq) →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs q q' A →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs
        (mkAppN (.const c us) ((α :: r :: β :: f :: hh :: q :: List.nil) ++ List.nil).toArray)
        (mkApps f' (q' :: List.nil)) Bq
  | litZero {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {iid : InductiveId} : IndIdOf σ ``Nat = some iid →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs (.lit (.natVal 0)) (.construct iid 0 List.nil)
        (.ind iid List.nil)
  | litSucc {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {iid : InductiveId} {k : Nat} {t : LBTerm} : IndIdOf σ ``Nat = some iid →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs (.lit (.natVal k)) t (.ind iid List.nil) →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs (.lit (.natVal (k + 1)))
        (.app (.construct iid 1 List.nil) t) (.ind iid List.nil)
  /-- The erasure rule for a projection, at the skeleton `A` of the projected field of a structure at `ind iid ps`. -/
  | proj {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {S : Name} {i : Nat} {e : Expr} {e' : LBTerm} {iid : InductiveId} {iv : InductiveVal}
      {ps : List TyC} {A : TyC} :
      Subsingleton E B S → IndIdOf σ S = some iid → findDecl σ.decls S = some (.inductInfo iv) →
      (PropInductive E B S ∨ ∃ n u, Erasure.arityShape iv.type = some (n, u) ∧ u.isNeverZero = true) →
      ProjOK S i ps A → ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs e e' (.ind iid ps) →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs (.proj S i e) (.proj ⟨iid, iv.numParams, i⟩ e') A
  /-- The erasure rule for a recursor as a fixpoint, without indices and extra arguments: the closed minor values `ws`
  substituted into the fixpoint. -/
  | recFix {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {rv : RecursorVal} {minors : List Erasure.RecMinor} {F : LBTerm}
      {ps ms mins : List Expr} {maj : Expr} {ws : List LBTerm} {maj' : LBTerm}
      {As : List TyC} {I : InductiveId} {pks : List TyC} {Bm : TyC} :
      findDecl σ.decls c = some (.recInfo rv) → RecFixOf E B σ rv us minors F →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      rv.numIndices = 0 → mins.length = ws.length →
      (∀ w ∈ ws, closedn 0 w = true ∧ (∀ x, hasFVar x w = false) ∧ LBFixed w) →
      As.length = ws.length → RecOK c As I pks Bm →
      (∀ (i : Nat) x x' (A : TyC), mins[i]? = some x → ws[i]? = some x' → As[i]? = some A →
        ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs x x' A) →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs maj maj' (.ind I pks) →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs
        (mkAppN (.const c us) (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil).toArray)
        (mkApps (substl ws.reverse F) (List.nil ++ [maj'] ++ List.nil)) Bm
  /-- The erasure rule for a recursor spine as `let`s, without indices and extra arguments, with the minors at the skeletons
  `As`, the major at `ind I pks`, the spine at the motive skeleton `Bm`. -/
  | recLet {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
      {c : Name} {us : List Level} {rv : RecursorVal} {minors : List Erasure.RecMinor} {F : LBTerm}
      {ps ms mins : List Expr} {maj : Expr} {mins' : List LBTerm} {maj' : LBTerm}
      {As : List TyC} {I : InductiveId} {pks : List TyC} {Bm : TyC} :
      findDecl σ.decls c = some (.recInfo rv) → RecFixOf E B σ rv us minors F →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      rv.numIndices = 0 → mins.length = mins'.length → As.length = mins'.length →
      RecOK c As I pks Bm →
      (∀ (i : Nat) x x' (A : TyC), mins[i]? = some x → mins'[i]? = some x' → As[i]? = some A →
        ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs x x' A) →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs maj maj' (.ind I pks) →
      ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs
        (mkAppN (.const c us) (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil).toArray)
        (mkApps (recLets 0 (mins'.zip minors)
          (mkApps F ((List.nil ++ [maj']).map (lbLift rv.numMinors 0)))) List.nil) Bm

/-- A typed erasure derivation is an erasure derivation. -/
theorem ErasesT.erases {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}
    {Kty : Name → List Level → TyC} {RecOK : Name → List TyC → InductiveId → List TyC → TyC → Prop}
    {ProjOK : Name → Nat → List TyC → TyC → Prop} {CtorOK : Name → List TyC → List TyC → Prop}
    {CasesOK : Name → List TyC → TyC → List (List TyC) → Prop} {RedOK : Name → Expr → TyC → Prop}
    {CstOK : Name → Prop} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
    {e : Expr} {tb : LBTerm} {A : TyC} (h : ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs e tb A) :
    Erases E B lps σ Γ Δ e tb := by
  induction h with
  | bvar _ => exact .bvar
  | lam hA hty _ ih => exact .lam hA hty ih
  | app hns _ _ _ ihf iha => exact .app hns ihf iha
  | const h₁ h₂ h₃ _ _ => exact .const h₁ h₂ h₃
  | constFix h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ _ => exact .constFix1 h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  | mdata _ ih => exact .mdata ih
  | box h => exact .box h
  | proj h₁ h₂ h₃ h₄ _ _ ih => exact .proj h₁ h₂ h₃ h₄ ih
  | cases h₁ h₂ h₃ h₄ h₅ h₆ _ h₈ h₉ h₁₀ _ _ _ ihM _ =>
    exact .cases (extra := List.nil) (extra' := List.nil) h₁ h₂ h₃ h₄ h₅ h₆ ihM h₈ h₉ h₁₀ rfl
      (fun i a a' ha _ => by simp at ha)
  | casesReduced h₁ h₂ h₃ h₄ h₅ h₆ _ _ ih =>
    exact .casesReduced (extra := List.nil) (extra' := List.nil) h₁ h₂ h₃ h₄ h₅ h₆ ih rfl
      (fun i a a' ha _ => by simp at ha)
  | quotMk h₁ h₂ _ ih =>
    exact .quotMk (extra := List.nil) (extra' := List.nil) h₁ h₂ ih rfl (fun i x x' hx _ => by simp at hx)
  | quotLift h₁ h₂ _ _ ihf ihq =>
    exact .quotLift (extra := List.nil) (extra' := List.nil) h₁ h₂ ihf ihq rfl
      (fun i x x' hx _ => by simp at hx)
  | litZero h => exact .litZero h
  | litSucc h _ ih => exact .litSucc h ih
  | @ctor n Γ Δ Γs c us as as' cv iid ps fts h₁ h₂ h₃ h₄ h₅ _ hp _ hfts _ ih =>
    refine .ctor h₁ h₂ h₃ (by omega) h₅ fun i a a' ha ha' => ?_
    by_cases hi : i < cv.numParams
    · exact hp i a a' hi ha ha'
    · have hi' : i - cv.numParams < fts.length := by
        have := (List.getElem?_eq_some_iff.mp ha).1; omega
      exact ih i a a' _ (by omega) ha ha' (List.getElem?_eq_getElem hi')
  | recFix h₁ h₂ h₃ h₄ h₅ h₆ h₇ hw h₈ _ _ _ ihm ihM =>
    exact .recFix (is := List.nil) (is' := List.nil) (extra := List.nil) (extra' := List.nil)
      h₁ h₂ h₃ h₄ h₅ (by simp [h₆]) h₇
      (fun i x x' hx hx' => by
        have hi := (List.getElem?_eq_some_iff.mp hx').1
        rw [← h₈] at hi
        exact ihm i x x' _ hx hx' (List.getElem?_eq_getElem hi))
      hw rfl (fun i x x' hx _ => by simp at hx) ihM rfl (fun i x x' hx _ => by simp at hx)
  | recLet h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ _ _ _ ihm ihM =>
    exact .recLet (is := List.nil) (is' := List.nil) (extra := List.nil) (extra' := List.nil)
      h₁ h₂ h₃ h₄ h₅ (by simp [h₆]) h₇
      (fun i x x' hx hx' => by
        have hi := (List.getElem?_eq_some_iff.mp hx').1
        rw [← h₈] at hi
        exact ihm i x x' _ hx hx' (List.getElem?_eq_getElem hi))
      rfl (fun i x x' hx _ => by simp at hx) ihM rfl (fun i x x' hx _ => by simp at hx)

/-! ## The typed term lemma -/

section Main
variable (fl : WcbvFlags) (lenv : GlobalDeclarations) (T : TEnv) (E : Metalean.Env ζ) (B : Binds ζ)
  (lps : List Name) (σ : EvalEnv) (Kty : Name → List Level → TyC)
  (RecOK : Name → List TyC → InductiveId → List TyC → TyC → Prop)
  (ProjOK : Name → Nat → List TyC → TyC → Prop) (CtorOK : Name → List TyC → List TyC → Prop)
  (CasesOK : Name → List TyC → TyC → List (List TyC) → Prop) (RedOK : Name → Expr → TyC → Prop)
  (CstOK : Name → Prop) (Ep₀ : ErParams ζ)
  (Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm)

/-- The hypotheses of the typed term lemma. -/
structure ErasesSim4Hyp : Prop where
  /-- The right side realizes: the erasure of a translation of a typed node evaluates only to
  realizers of its skeleton (the fundamental theorem of the assembly model over `TEnv.ofAsm`). -/
  rz : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
    {e : Expr} {tb : LBTerm} {A : TyC}, ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs e tb A →
    ∀ (Γ' : Metalean.Ctx ζ lps.length 0 n) t, TrM E B lps Γ' Δ e t →
      RzO fl lenv T Γs A (erG (recEnc Ep₀ Fr) t)
  /-- The typed environment relation at the constants that `CstOK` admits (`GoodK2` in the
  typed relation). The `const` rule of the typed derivation carries `CstOK`, so `CstOK` can be
  the set of constants that the emitted environment declares with a body. -/
  cst : ∀ (c : Name) (us : List Level) {kind : Metalean.ConstKind} {nl : Nat}
    (η : Metalean.Head ζ (.const kind nl)), B c = some (.const η) → CstOK c →
      ∀ j, CRT fl lenv T j (Kty c us) (.const (toKername c)) ((recEnc Ep₀ Fr).cst η)
  /-- **`PreDefRel`**: the compiled pre-definition of a structurally recursive constant (its
  fixpoint, left) is related at the constant's skeleton to the erasure of the constant (right, the
  erasure of the kernel value through `brecOn`). Nothing among the pipeline's hypotheses gives
  it. -/
  PreDefRel : ∀ {c : Name} {us : List Level} {ci : ConstantInfo} {pre : Expr} {x : FVarId}
    {b : LBTerm} {t₀ : Metalean.Expr ζ lps.length 0}, findDecl σ.decls c = some ci →
    σ.recPre? ci = some pre →
    Erases E B lps σ .nil ((some x, MLDecl.vfix t₀) :: List.nil) (Erasure.Pure.instLevels ci.levelParams us pre) b →
    closedn 1 (toBvar x 0 b) = true →
    ∀ {kind : Metalean.ConstKind} {nl : Nat} (η : Metalean.Head ζ (.const kind nl)),
      B c = some (.const η) → ∀ j, CRT fl lenv T j (Kty c us)
        (.fix (⟨Erasure.fixDefName c, toBvar x 0 b, 0⟩ :: List.nil) 0) ((recEnc Ep₀ Fr).cst η)
  /-- The `casesOn` constants at their admissible skeletons: the facts of
  `erase_sim_casesTop` (one sort, identity field orders, all fields kept, the branch shape of
  `recFix`), the erasure of `casesOn`'s value (`hEp` for its head), and the field skeletons. -/
  cases : ∀ {c : Name} {iv : InductiveVal} {iid : InductiveId} {ps : List TyC} {Bm : TyC}
    {ftss : List (List TyC)}, σ.casesOn? c = some iv → IndIdOf σ iv.name = some iid →
    CasesOK c ps Bm ftss →
    ∃ (decls : List ConstantInfo) (ci : Lean.CasesInfo) (d : DefinitionVal) (Tn : Name)
      (I : InductiveVal) (R : RecursorVal) (η : Metalean.Head ζ (.const .def d.levelParams.length))
      (ι : Metalean.IndSig) (ηi : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (orders : List (List (List Nat))) (nm na : BinderName) (brsF : List (List BinderName × LBTerm)),
      casesInfo? decls c = some ci ∧ findConst decls c = some (.defnInfo d) ∧ B c = some (.const η) ∧
      TrM E B d.levelParams .nil List.nil d.value (E.get η).defValue ∧
      (recEnc Ep₀ Fr).cst η = erG (recEnc Ep₀ Fr) (E.get η).defValue ∧
      findConst decls Tn = some (.inductInfo I) ∧ findConst decls (mkRecName Tn) = some (.recInfo R) ∧
      c = .str Tn "casesOn" ∧ B R.name = some (.recr ηi s orders) ∧
      (∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
        (orders[t.val]?.bind (·[c'.val]?)) = some o →
        Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true) ∧
      ι.nsorts = 1 ∧ ι.nindices s = I.numIndices ∧ I.numParams = ι.nparams ∧ R.numMotives = 1 ∧
      R.numMinors = Fin.sum ι.nctors ∧ R.numParams = I.numParams ∧ R.numIndices = I.numIndices ∧
      R.all.idxOf Tn = 0 ∧ I.ctors.length = Fin.sum ι.nctors ∧
      Fr ηi s.val = caseFix nm na iid iv.numParams brsF ∧
      closedn I.ctors.length (caseFix nm na iid iv.numParams brsF) = true ∧
      (∀ alts, ctorAlts decls I.ctors = some alts → ∀ i,
        altFields alts i ≤ minorArity R.type (I.numParams + 1 + i)) ∧
      (∀ alts, ctorAlts decls I.ctors = some alts → ∀ (c' : Nat) (nsF : List BinderName)
        (bF : LBTerm), brsF[c']? = some (nsF, bF) → c' < I.ctors.length ∧ ∃ rest,
        bF = mkApps (.bvar (nsF.length + 2 + (I.ctors.length - 1 - c'))) (fieldVars nsF.length ++ rest) ∧
        (∀ t ∈ rest, BrArg nsF.length t) ∧
        minorArity R.type (I.numParams + 1 + c') = nsF.length + rest.length ∧
        altFields alts c' = nsF.length) ∧
      casesMajor iv = I.numParams + 1 + I.numIndices ∧ iv.ctors.length = I.ctors.length ∧
      brsF.length = I.ctors.length ∧
      ∀ (c' : Nat) (nsF : List BinderName) (bF : LBTerm), brsF[c']? = some (nsF, bF) →
        ∃ fts, ftss[c']? = some fts ∧ T.sig iid ps c' = some fts ∧ fts.length = nsF.length
  /-- The reduced `casesOn` constants: the facts of `cases` for one constructor, and the shape of
  the right values of the admitted majors (spines of the constructor whose fields realize the
  skeleton `.er`: a property of the assembly model's realizers of the structure). -/
  casesRed : ∀ {c : Name} {iv : InductiveVal} {cn : Name} {cv : ConstructorVal} {maj : Expr} {Bm : TyC},
    σ.casesOn? c = some iv → iv.ctors = [cn] → findDecl σ.decls cn = some (.ctorInfo cv) →
    RedOK c maj Bm →
    ∃ (decls : List ConstantInfo) (ci : Lean.CasesInfo) (d : DefinitionVal) (Tn : Name)
      (I : InductiveVal) (R : RecursorVal) (η : Metalean.Head ζ (.const .def d.levelParams.length))
      (ι : Metalean.IndSig) (ηi : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (orders : List (List (List Nat))) (nm na : BinderName) (ind : InductiveId) (pars : Nat)
      (nsF : List BinderName) (rest : List LBTerm),
      casesInfo? decls c = some ci ∧ findConst decls c = some (.defnInfo d) ∧ B c = some (.const η) ∧
      TrM E B d.levelParams .nil List.nil d.value (E.get η).defValue ∧
      (recEnc Ep₀ Fr).cst η = erG (recEnc Ep₀ Fr) (E.get η).defValue ∧
      findConst decls Tn = some (.inductInfo I) ∧ findConst decls (mkRecName Tn) = some (.recInfo R) ∧
      c = .str Tn "casesOn" ∧ B R.name = some (.recr ηi s orders) ∧
      (∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
        (orders[t.val]?.bind (·[c'.val]?)) = some o →
        Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true) ∧
      ι.nsorts = 1 ∧ ι.nindices s = I.numIndices ∧ I.numParams = ι.nparams ∧ R.numMotives = 1 ∧
      R.numMinors = Fin.sum ι.nctors ∧ R.numParams = I.numParams ∧ R.numIndices = I.numIndices ∧
      R.all.idxOf Tn = 0 ∧ I.ctors.length = Fin.sum ι.nctors ∧ I.ctors.length = 1 ∧
      Fr ηi s.val = caseFix nm na ind pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil) ∧
      closedn I.ctors.length (caseFix nm na ind pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil)) = true ∧
      (∀ t ∈ rest, BrArg nsF.length t) ∧
      (∀ alts, ctorAlts decls I.ctors = some alts → ∀ i,
        altFields alts i ≤ minorArity R.type (I.numParams + 1 + i)) ∧
      (∀ alts, ctorAlts decls I.ctors = some alts →
        minorArity R.type (I.numParams + 1 + 0) = nsF.length + rest.length ∧
        altFields alts 0 = nsF.length) ∧
      casesMajor iv = I.numParams + 1 + I.numIndices ∧ nsF.length = cv.numFields ∧
      ∀ {n : Nat} (Γ' : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n) (Γs : List TyC) ta,
        LamCtx Δ → Γs.length = n → TrM E B lps Γ' Δ maj ta → ∀ k σl σr, SRT fl lenv T Γs k σl σr →
        ∀ i w', LBEvalN fl lenv (substl σr (erG (recEnc Ep₀ Fr) ta)) w' i → ∃ pr rs : List LBTerm,
          w' = mkApps (.construct ind 0 List.nil) (pr ++ rs) ∧ pr.length = pars ∧
          rs.length = nsF.length ∧ ∀ r ∈ rs, closedn 0 r = true ∧ LBEval fl lenv r r ∧ T.rz .er r
  /-- The quotient constants are bound to Metalean's quotient heads. -/
  quot : ∀ {c : Name} {qv : QuotVal}, findDecl σ.decls c = some (.quotInfo qv) →
    ∃ η, B c = some (.quot η (quotKindOf qv.kind))
  /-- `Nat`'s constructors: the encoding of the literals, the skeletons of the fields and the λ□
  declaration. -/
  lit : ∀ (ηNat : Metalean.Head ζ (.inductive natSig)) (iid : InductiveId),
    B ``Nat = some (.ind ηNat 0) → IndIdOf σ ``Nat = some iid →
    (recEnc Ep₀ Fr).ctor ηNat 0 0 List.nil = .construct iid 0 List.nil ∧
    (∀ w, (recEnc Ep₀ Fr).ctor ηNat 0 1 (w :: List.nil) = .app (.construct iid 1 List.nil) w) ∧
    T.sig iid List.nil 0 = some List.nil ∧ T.sig iid List.nil 1 = some (.ind iid List.nil :: List.nil) ∧
    (∃ (mdecl : MutualInductiveBody) (idecl : OneInductiveBody) (c₀ : ConstructorBody),
      lookupCtor lenv iid 0 = some (mdecl, idecl, c₀) ∧ mdecl.npars = 0 ∧ c₀.nargs = 0) ∧
    (∃ (mdecl : MutualInductiveBody) (idecl : OneInductiveBody) (c₁ : ConstructorBody),
      lookupCtor lenv iid 1 = some (mdecl, idecl, c₁) ∧ mdecl.npars = 0 ∧ c₁.nargs = 1)
  /-- The constructor encoding puts `□` for the parameters and the fields in Lean order. -/
  ctorEnc : CtorEncP B σ (recEnc Ep₀ Fr)
  /-- The constructors at their admissible skeletons: the field skeletons, the λ□ declaration,
  and identity Metalean field orders. -/
  ctor : ∀ {c : Name} {cv : ConstructorVal} {iid : InductiveId} {ps fts : List TyC},
    findDecl σ.decls c = some (.ctorInfo cv) → IndIdOf σ cv.induct = some iid → CtorOK c ps fts →
    T.sig iid ps cv.cidx = some fts ∧
    (∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (order : List Nat), B c = some (.ctor η s k order) ∧
      cv.numParams = ι.nparams ∧ cv.numFields = (ι.ctors s k).nfields + (ι.ctors s k).nrecFields ∧
      ∀ o, o < cv.numFields → order[o]? = some o) ∧
    ∃ (mdecl : MutualInductiveBody) (idecl : OneInductiveBody) (cdecl : ConstructorBody),
      lookupCtor lenv iid cv.cidx = some (mdecl, idecl, cdecl) ∧ mdecl.npars = cv.numParams ∧
      cdecl.nargs = cv.numFields
  /-- The structures at their admissible projection skeletons: the field skeletons, the
  encoding's fixpoint `structFix` (`recFix_struct`), and the exclusion of
  `TrM.projProof` (`hstr`). -/
  proj : ∀ {S : Name} {i : Nat} {iid : InductiveId} {iv : InductiveVal} {ps : List TyC} {A : TyC},
    findDecl σ.decls S = some (.inductInfo iv) → IndIdOf σ S = some iid → ProjOK S i ps A →
    ∃ (nm na : BinderName) (ns : List BinderName) (fts : List TyC),
      T.sig iid ps 0 = some fts ∧ fts[i]? = some A ∧
      closedn 1 (structFix nm na iid iv.numParams ns) = true ∧
      (∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
        (c : Fin (ι.nctors s)), B S = some (.ind η s) → (∀ d, d = c) →
          (E.get η).block.IsStructure s c) ∧
      (∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
        (c : Fin (ι.nctors s)), B S = some (.ind η s) →
          Fr η s.val = structFix nm na iid iv.numParams ns ∧ (ι.ctors s c).nfields = ns.length)
  /-- Closed λ□ values that the erasure rule `recFix` substitutes evaluate only to themselves under
  the flags of the run (`LBFixed` is stated for the default flags). -/
  fixedEval : ∀ w, LBFixed w → ∀ y, LBEval fl lenv w y → y = w
  /-- The recursors at their admissible skeletons: the restrictions of
  `orelD_recLet` (one sort, no indices, identity field orders), the encoding condition
  `Fr η s = F`, and the typed fixpoint condition (`ort_caseFix` for `recFix`'s one-member
  fixpoints). -/
  recr : ∀ {c : Name} {us : List Level} {rv : RecursorVal} {minors : List Erasure.RecMinor}
    {F : LBTerm} {As : List TyC} {I : InductiveId} {pks : List TyC} {Bm : TyC},
    findDecl σ.decls c = some (.recInfo rv) → RecFixOf E B σ rv us minors F → RecOK c As I pks Bm →
    ∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (orders : List (List (List Nat))), B c = some (.recr η s orders) ∧
      (∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
        (orders[t.val]?.bind (·[c'.val]?)) = some o →
        Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true) ∧
      ι.nsorts = 1 ∧ ι.nindices s = 0 ∧ rv.numParams = ι.nparams ∧ rv.numMotives = 1 ∧
      rv.numMinors = Fin.sum ι.nctors ∧ Fr η s.val = F ∧
      ORT fl lenv T As.reverse (.pi (.ind I pks) Bm) F F

variable {fl lenv T E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Ep₀ Fr}

/-- **The typed term lemma** (`erases_orelD` in the typed relation, with the recursor case at any
depth): for a typed erasure derivation in a context of λ-bound locals with skeletons `Γs`, the
pipeline's output and the erasure of every translation are related at the
skeleton. -/
theorem erases_orelT (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hc₀ : Ep₀.Closed) (H : ErasesSim4Hyp fl lenv T E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Ep₀ Fr) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC} {e : Expr}
    {tb : LBTerm} {A : TyC} (h : ErasesT E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Γ Δ Γs e tb A) :
    LamCtx Δ → Γs.length = n → ∀ (Γ' : Metalean.Ctx ζ lps.length 0 n) t,
      TrM E B lps Γ' Δ e t → ORT fl lenv T Γs A tb (erG (recEnc Ep₀ Fr) t) := by
  have hc := recEnc_closed hc₀ Fr
  induction h with
  | bvar hA =>
    intro hΔ _ Γ' t ht
    rw [erG_of_lamCtx hΔ (trM_bvar_inv ht)]
    exact ort_bvar hA
  | lam hA hty hb ih =>
    intro hΔ hn Γ' t ht
    obtain ⟨A₀, b₀, rfl, hb'⟩ := trM_lam_inv ht
    have ih' := ih (lamCtx_push hΔ) (by simp [hn]) _ _ hb'
    have hrz := H.rz (ErasesT.lam hA hty hb) Γ' _ ht
    rw [erG_lam] at hrz ⊢
    exact ort_lam ih' hrz
  | app _ hsh _ _ ihf iha =>
    intro hΔ hn Γ' t ht
    obtain ⟨tf, ta, rfl, htf, hta⟩ := trM_app_inv hsh ht
    rw [erG_app]
    exact ort_app hcl hfl (ihf hΔ hn _ _ htf) (iha hΔ hn _ _ hta)
  | @const n Γ Δ Γs c us _ _ _ hη hok =>
    intro hΔ hn Γ' t ht
    obtain ⟨kind₀, nl₀, η₀, hB₀⟩ := hη
    generalize he : Expr.const c us = e at ht
    cases ht with
    | @const _ _ _ _ _ kind nl η ls hB _ =>
      cases he
      have hcr := H.cst c us η hB hok
      refine ⟨rfl, by rw [hn]; exact TargetLift.closedn_mono _ _ _ (hc.cst η) (Nat.zero_le _),
        fun k σl σr _ => ?_⟩
      show CRT fl lenv T k (Kty c us) (substl σl (.const (toKername c))) (substl σr ((recEnc Ep₀ Fr).cst η))
      rw [substl_closed σl _ rfl, substl_closed σr _ (hc.cst η)]
      exact hcr k
    | special hB hsp _ _ _ =>
      have hfn := congrArg Expr.getAppFn he
      rw [mkAppN_const_getAppFn] at hfn
      simp only [Expr.getAppFn, Expr.const.injEq] at hfn
      obtain ⟨rfl, rfl⟩ := hfn
      rw [hB₀] at hB
      cases hB
      simp [MBinding.isSpecial] at hsp
    | _ => cases he
  | @constFix n Γ Δ Γs c us ci pre x b t₀ h₁ _ _ _ _ h₆ _ _ _ h₁₀ h₁₁ _ hη =>
    intro hΔ hn Γ' t ht
    obtain ⟨kind₀, nl₀, η₀, hB₀⟩ := hη
    generalize he : Expr.const c us = e at ht
    cases ht with
    | @const _ _ _ _ _ kind nl η ls hB _ =>
      cases he
      have hcr := H.PreDefRel (us := us) h₁ h₆ h₁₀ h₁₁ η hB
      have hcf : closedn 0 (LBTerm.fix (⟨Erasure.fixDefName c, toBvar x 0 b, 0⟩ :: List.nil) 0) = true := by
        simp [closedn, closednD, h₁₁]
      refine ⟨by rw [hn]; exact TargetLift.closedn_mono _ _ _ hcf (Nat.zero_le _),
        by rw [hn]; exact TargetLift.closedn_mono _ _ _ (hc.cst η) (Nat.zero_le _),
        fun k σl σr _ => ?_⟩
      show CRT fl lenv T k (Kty c us) (substl σl _) (substl σr ((recEnc Ep₀ Fr).cst η))
      rw [substl_closed σl _ hcf, substl_closed σr _ (hc.cst η)]
      exact hcr k
    | special hB hsp _ _ _ =>
      have hfn := congrArg Expr.getAppFn he
      rw [mkAppN_const_getAppFn] at hfn
      simp only [Expr.getAppFn, Expr.const.injEq] at hfn
      obtain ⟨rfl, rfl⟩ := hfn
      rw [hB₀] at hB
      cases hB
      simp [MBinding.isSpecial] at hsp
    | _ => cases he
  | mdata _ ih =>
    intro hΔ hn Γ' t ht
    exact ih hΔ hn _ _ (trM_mdata_inv ht)
  | box hE =>
    intro hΔ hn Γ' t ht
    refine ort_box hcl hfl ?_ (H.rz (ErasesT.box hE) Γ' t ht)
    rw [hn]; exact erG_closed hc t
  | @ctor n Γ Δ Γs c us as as' cv iid ps fts h₁ h₂ h₃ h₄ h₅ h₆ h₇ hok hfts hsub ih =>
    intro hΔ hn Γ' t ht
    obtain ⟨hsig, ⟨ι, η, s, k, order, hB, hnp, hnf, hord⟩, mdecl, idecl, cdecl, hlk, hmnp, hmna⟩ :=
      H.ctor h₁ h₃ hok
    exact ortM_ctor hcl hfl H.ctorEnc h₁ h₃ hB hnp hnf hord hlk hmnp hmna hsig hfts h₄ h₅ h₆
      (fun i a a' A hi ha ha' hA Γ'' ta hta => ih i a a' A hi ha ha' hA hΔ hn Γ'' ta hta)
      (H.rz (ErasesT.ctor h₁ h₂ h₃ h₄ h₅ h₆ h₇ hok hfts hsub) Γ' t ht) ht
  | @cases n Γ Δ Γs c us iv iid pre alts maj maj' brs ps Bm ftss h₁ _ _ h₄ h₅ h₆ _ h₈ _ _ hok hbl _
      ihM ihA =>
    intro hΔ hn Γ' t ht
    obtain ⟨decls, ci, d, Tn, I, R, η, ι, ηi, s, orders, nm, na, brsF, hci, hd, hBc, hval, hEp, hT, hR,
      hcT, hB, hord, hns, hni, hnp, hnm, hnmin, hRp, hRi, hj, hnc, hFr, hF, hnf, hshape, hcm, hivc,
      hbrsF, hfts⟩ := H.cases h₁ h₄ hok
    rw [List.append_nil] at ht
    show ORT fl lenv T Γs Bm (.case (iid, iv.numParams) maj' brs) _
    refine ortM_cases (ps := ps) hcl hfl hc₀ hci hd hBc hval hEp hT hR hcT hB hord hns hni hnp hnm
      hnmin hRp hRi hj hnc hFr hF hnf hshape hn (by rw [h₅, hcm]) (by rw [h₆, hivc])
      (fun Γ'' ta hta => ihM hΔ hn Γ'' ta hta) ?_ (by rw [h₈, h₆, hivc, hbrsF]) ht
    intro c' nsF bF hb
    obtain ⟨fts, hft, hsig, hftl⟩ := hfts c' nsF bF hb
    have hc' : c' < brs.length := by
      rw [h₈, h₆, hivc, ← hbrsF]; exact (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨⟨nsL, bL⟩, hbr⟩ : ∃ x, brs[c']? = some x := ⟨_, List.getElem?_eq_getElem hc'⟩
    refine ⟨nsL, bL, fts, hbr, by rw [hbl c' _ fts hbr hft, hftl], hsig, hftl, fun a ha Γ'' ta hta => ?_⟩
    exact ihA c' a (nsL, bL) fts ha hbr hft hΔ hn Γ'' ta hta
  | @casesReduced n Γ Δ Γs c us iv cn cv pre maj alt alt' Bm h₁ _ h₃ h₄ _ h₆ hok _ ihA =>
    intro hΔ hn Γ' t ht
    obtain ⟨decls, ci, d, Tn, I, R, η, ι, ηi, s, orders, nm, na, ind, pars, nsF, rest, hci, hd, hBc,
      hval, hEp, hT, hR, hcT, hB, hord, hns, hni, hnp, hnm, hnmin, hRp, hRi, hj, hnc, hone, hFr, hF,
      hrest, hnf, hshape, hcm, hnsF, hmajR⟩ := H.casesRed h₁ h₃ h₄ hok
    rw [List.append_nil] at ht
    rw [List.append_nil, ← hnsF]
    rw [← hnsF] at ihA
    exact ortM_casesReduced hcl hfl hc₀ hci hd hBc hval hEp hT hR hcT hB hord hns hni hnp hnm hnmin
      hRp hRi hj hnc hone hFr hF hrest hnf hshape hn (by rw [h₆, hcm])
      (fun ta hta k σl σr hσ i w' hw' => hmajR Γ' Δ Γs ta hΔ hn hta k σl σr hσ i w' hw')
      (fun ta hta => ihA hΔ hn Γ' ta hta) ht
  | @quotMk n Γ Δ Γs c qv us α r a a' A h₁ h₂ _ ih =>
    intro hΔ hn Γ' t ht
    obtain ⟨η, hB⟩ := H.quot h₁
    rw [h₂] at hB
    obtain ⟨u, α', r', a₀, rest, rfl, hta, hlr, htx⟩ := trM_quotMk_inv hB ht
    have hrest : rest = List.nil := List.eq_nil_of_length_eq_zero (by simpa using hlr.symm)
    subst hrest
    have := ih hΔ hn _ _ hta
    exact this
  | @quotLift n Γ Δ Γs c qv us α r β f hh q f' q' A Bq h₁ h₂ _ _ ihf ihq =>
    intro hΔ hn Γ' t ht
    obtain ⟨η, hB⟩ := H.quot h₁
    rw [h₂] at hB
    obtain ⟨u, v, α', r', β', f₀, h₀, q₀, rest, rfl, htf, htq, hlr, htx⟩ := trM_quotLift_inv hB ht
    have hrest : rest = List.nil := List.eq_nil_of_length_eq_zero (by simpa using hlr.symm)
    subst hrest
    exact ort_app hcl hfl (ihf hΔ hn _ _ htf) (ihq hΔ hn _ _ htq)
  | @litZero n Γ Δ Γs iid h₁ =>
    intro hΔ hn Γ' t ht
    obtain ⟨ηNat, hB, rfl⟩ := trM_lit_inv' ht
    obtain ⟨h0, -, hs0, -, ⟨md, id, c₀, hlk, hnp, hna⟩, -⟩ := H.lit ηNat iid hB h₁
    have hrz : RzO fl lenv T Γs (.ind iid List.nil) ((recEnc Ep₀ Fr).ctor ηNat 0 0 List.nil) :=
      H.rz (ErasesT.litZero (Γ := Γ) (Γs := Γs) h₁) Γ' _ ht
    show ORT fl lenv T Γs _ _ ((recEnc Ep₀ Fr).ctor ηNat 0 0 List.nil)
    rw [h0] at hrz ⊢
    exact ort_ctorSpine (al := List.nil) (ar := List.nil) hcl hfl hlk hs0 (by simp [hna])
      (by simp [hnp, hna]) rfl (fun q hq => by omega) (fun q a b A _ ha _ _ => by simp at ha) hrz
  | @litSucc n Γ Δ Γs iid k tb h₁ hE ih =>
    intro hΔ hn Γ' t ht
    obtain ⟨ηNat, hB, rfl⟩ := trM_lit_inv' ht
    obtain ⟨-, h1, -, hs1, -, ⟨md, id, c₁, hlk, hnp, hna⟩⟩ := H.lit ηNat iid hB h₁
    have hrz : RzO fl lenv T Γs (.ind iid List.nil) ((recEnc Ep₀ Fr).ctor ηNat 0 1
        (List.nil ++ List.cons (erG (recEnc Ep₀ Fr) (natLitM ηNat k)) List.nil)) :=
      H.rz (ErasesT.litSucc (Γ := Γ) (Γs := Γs) h₁ hE) Γ' _ ht
    have ih' := ih hΔ hn _ _ (trM_lit_pred ht)
    show ORT fl lenv T Γs _ _ ((recEnc Ep₀ Fr).ctor ηNat 0 1
      (List.nil ++ List.cons (erG (recEnc Ep₀ Fr) (natLitM ηNat k)) List.nil))
    rw [List.nil_append, h1] at hrz ⊢
    exact ort_ctorSpine (al := tb :: List.nil) (ar := erG (recEnc Ep₀ Fr) (natLitM ηNat k) :: List.nil)
      hcl hfl hlk hs1 (by simp [hna]) (by simp [hnp, hna]) rfl (fun q hq => by omega)
      (fun q a b A _ ha hb hA => by
        match q, ha, hb, hA with
        | 0, ha, hb, hA => simp at ha hb hA; subst ha hb hA; exact ih'
        | q + 1, ha, _, _ => simp at ha) hrz
  | @proj n Γ Δ Γs S i e e' iid iv ps A _ h₂ h₃ _ hok _ ih =>
    intro hΔ hn Γ' t ht
    obtain ⟨nm, na, ns, fts, hsig, hfa, hcF, hstr, hFr⟩ := H.proj h₃ h₂ hok
    exact ortM_proj (p := ⟨iid, iv.numParams, i⟩) hcl hfl rfl hsig hfa hstr hFr hcF
      (fun Γ'' ta hta => ih hΔ hn Γ'' ta hta) ht
  | @recFix n Γ Δ Γs c us rv minors F ps ms mins maj ws maj' As I pks Bm h₁ h₂ h₃ h₄ h₅ h₆ h₇ hw
      h₈ hok _ _ ihm ihM =>
    intro hΔ hn Γ' t ht
    obtain ⟨ι, η, s, orders, hB, hord, hns, hni, hnp, hnm, hnmin, hFr, hfix⟩ := H.recr h₁ h₂ hok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hml, _, _, _, _, _, _, _, _, hFc, _⟩ := h₂
    have hlm : rv.numMinors = ws.length := by omega
    have hps : ps.length = ι.nparams := by omega
    have hms : ms.length = 1 := by omega
    have hmins : mins.length = Fin.sum ι.nctors := by omega
    have hargs : (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil).length = ι.recrEnd s := by
      simp only [List.length_append, List.length_nil, List.length_singleton, hps, hms, hmins,
        Metalean.IndSig.recrEnd, Metalean.IndSig.casesEnd, Metalean.IndSig.motivesEnd, hni, hns]
    obtain ⟨_, _, _, A₀, _, hA, -⟩ := CasesWhred.trM_recr_inv hB hargs ht
    obtain ⟨x, hx, htx⟩ := hA (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve
    have hres : ((Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve).val =
        ps.length + ms.length + mins.length := by
      simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_last, Metalean.IndSig.casesEnd,
        Metalean.IndSig.motivesEnd, hni, hps, hms, hmins, hns]
      omega
    rw [hres, args_idx_major] at hx
    cases hx
    have hmaj := (ihM hΔ hn _ _ htx).1
    have hlet := ortM_recLet hcl hfl (mins' := ws) (minors := minors) hB hord hns hni (by omega) (by omega)
      (by omega) h₇ (by omega) h₈
      (fun i a a' A ha ha' hA Γ'' ta hta => ihm i a a' A ha ha' hA hΔ hn Γ'' ta hta)
      (fun Γ'' ta hta => ihM hΔ hn Γ'' ta hta) hFr (by rw [← hlm]; exact hFc) hfix ht
    exact ort_recFix_of_recLet (by omega) (fun w hw' => ⟨(hw w hw').1, H.fixedEval w (hw w hw').2.2⟩)
      (by rw [← hlm]; exact hFc) hmaj hlet
  | @recLet n Γ Δ Γs c us rv minors F ps ms mins maj mins' maj' As I pks Bm h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      hok _ _ ihm ihM =>
    intro hΔ hn Γ' t ht
    obtain ⟨ι, η, s, orders, hB, hord, hns, hni, hnp, hnm, hnmin, hFr, hfix⟩ := H.recr h₁ h₂ hok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hml, _, _, _, _, _, _, _, _, hFc, _⟩ := h₂
    have hlm : rv.numMinors = mins'.length := by omega
    rw [hlm]
    exact ortM_recLet hcl hfl hB hord hns hni (by omega) (by omega) (by omega) h₇ (by omega) h₈
      (fun i a a' A ha ha' hA Γ'' ta hta => ihm i a a' A ha ha' hA hΔ hn Γ'' ta hta)
      (fun Γ'' ta hta => ihM hΔ hn Γ'' ta hta) hFr (by rw [← hlm]; exact hFc) hfix ht

end Main

end NaturalModel.EraseSim4
