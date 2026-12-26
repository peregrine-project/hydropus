import NaturalModel.EraseSim4.TypedOpenS

/-!
# The Metalean-level case lemmas over a substitution relation

`ortM_recSpine`, `ortM_recLet`, `ortM_proj`, `ortM_ctor` (TermsT) and `ortM_cases`,
`ortM_casesReduced` (TypedCasesM) restated over `OTS` with an arbitrary substitution relation
`Sb` satisfying `SubOK` (`ortSM_recLet`, `ortSM_proj` and so on). The proofs are those of the `ORT` versions; they use the
substitution relation only through `SubOK` and the λ□ lemmas of TypedOpenS. Instantiated at
`SDT` they give the cases of the typed term lemma over contexts with `let`-bound locals.
-/

namespace NaturalModel.EraseSim4

open Erasure (casesInfo? findConst ctorAlts altFields minorArity indexFields)
open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real NaturalModel.Asm

variable {ζ : Metalean.Sigs}

/-! ## The recursor case under binders (Metalean level) -/

section Rec
variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

/-- **The recursor spine against Metalean's `recr` node under `recEnc`**, typed, in any
context: `orelD_recSpine` without its condition on the left majors. -/
theorem ortSM_recSpine (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ}
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    {ℓ n : Nat} {Sb : Nat → List LBTerm → List LBTerm → Prop} {nl : Nat} (hS : SubOK fl lenv Sb nl n) {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)}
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
      As[i]? = some A → OTS fl lenv T Sb nl n A a e)
    (hmaj : OTS fl lenv T Sb nl n (.ind I pks) maj' (erG (recEnc Ep₀ Fr) maj))
    (hFr : Fr η s.val = F) (hF : closedn minsL.length F = true)
    (hfix : ORT fl lenv T As.reverse (.pi (.ind I pks) B) F F) :
    OTS fl lenv T Sb nl n B (recLets 0 (minsL.zip minors) (.app F (lbLift minsL.length 0 maj')))
      (erG (recEnc Ep₀ Fr) (.recr η s ls l ps ms mins is maj)) := by
  have hzl : (minsL.zip minors).length = minsL.length := by simp [hlen]
  set es := (List.ofFn fun t => List.ofFn fun c => erG (recEnc Ep₀ Fr) (mins t c)).flatten with hes
  have her : erG (recEnc Ep₀ Fr) (.recr η s ls l ps ms mins is maj) =
      recApps 0 es (.app (recBody es.length (Fr η s.val)) (lbLift es.length 0 (erG (recEnc Ep₀ Fr) maj))) :=
    rfl
  have hbody : recBody es.length (Fr η s.val) = F := by
    rw [hFr, recBody, ← hlen', ite_eq_left hF]
  rw [her, hbody, ← hlen']
  have := ots_recSpine hcl hfl hS (minsL.zip minors) es As (by rw [hzl, hlen']) (by rw [← hlen', hAs])
    (fun i a mi e A h₁ h₂ h₃ => by
      have ha : minsL[i]? = some a := by
        rw [List.getElem?_zip_eq_some] at h₁; exact h₁.1
      exact hm i a e A ha h₂ h₃) hmaj hfix
  rwa [hzl] at this

/-- **The erasure rule for a recursor spine as `let`s** (one sort, no indices, no extra arguments,
identity field orders), typed, at any depth: `orelD_recLet` without its condition on the left
majors. -/
theorem ortSM_recLet (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ}
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {n : Nat}
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Sb : Nat → List LBTerm → List LBTerm → Prop} {nl : Nat} (hS : SubOK fl lenv Sb nl n)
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
      ∀ Γ'' ta, TrM E B lps Γ'' Δ a ta → OTS fl lenv T Sb nl n A a' (erG (recEnc Ep₀ Fr) ta))
    (ihM : ∀ Γ'' ta, TrM E B lps Γ'' Δ maj ta → OTS fl lenv T Sb nl n (.ind I pks) maj' (erG (recEnc Ep₀ Fr) ta))
    (hFr : Fr η s.val = F) (hF : closedn mins'.length F = true)
    (hfix : ORT fl lenv T As.reverse (.pi (.ind I pks) Bm) F F) {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil).toArray) t) :
    OTS fl lenv T Sb nl n Bm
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
  refine ortSM_recSpine hcl hfl hS As mins' minors maj' F hlenm ?_ hAs ?_ ?_ hFr hF hfix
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
theorem ortSM_proj (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ}
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {n : Nat}
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Sb : Nat → List LBTerm → List LBTerm → Prop} {nl : Nat} (hS : SubOK fl lenv Sb nl n)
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
      OTS fl lenv T Sb nl n (.ind p.indType ps) e' (erG (recEnc Ep₀ Fr) ta))
    {t : Metalean.Expr ζ lps.length n} (ht : TrM E B lps Γ' Δ (.proj S i e) t) :
    OTS fl lenv T Sb nl n A (.proj p e') (erG (recEnc Ep₀ Fr) t) := by
  generalize hx : Expr.proj S i e = x at ht
  cases ht with
  | projStruct hst hi hB htr _ =>
    cases hx
    rename_i ι η s c ls e₀ ps' is _
    obtain ⟨hF, hnf⟩ := hFr η s c hB
    have hie := ihe _ _ htr
    have her := erG_projTerm (recEnc Ep₀ Fr) hst η ls ps' ⟨i, hi⟩ e₀
    rw [her]
    show OTS fl lenv T Sb nl n A (.proj p e') (recApps 0 _ (.app (recBody 1 (Fr η s.val)) _))
    rw [hF, recBody, ite_eq_left hcF]
    simp only [List.length_singleton]
    rw [hnf, ← hpi]
    exact ots_projRec hcl hfl hS hsig hfa (by rw [hpi, ← hnf]; exact hi) hcF hie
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
theorem ortSM_ctor (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep : ErParams ζ} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {lps : List Name} {n : Nat}
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Sb : Nat → List LBTerm → List LBTerm → Prop} {nl : Nat} (hS : SubOK fl lenv Sb nl n)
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
      fts[i - cv.numParams]? = some A → ∀ Γ'' ta, TrM E B lps Γ'' Δ a ta → OTS fl lenv T Sb nl n A a' (erG Ep ta))
    {t : Metalean.Expr ζ lps.length n}
    (hrz : RzS fl lenv T Sb (.ind iid ps) (erG Ep t))
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) as.toArray) t) :
    OTS fl lenv T Sb nl n (.ind iid ps) (mkApps (.construct iid cv.cidx List.nil) as') (erG Ep t) := by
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
  refine ots_ctorSpine hcl hfl hS hlk hsig (by omega) as' (List.replicate np .box ++ L) (by omega)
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

section Cases
/-- **The erasure rule for `casesOn`** (no extra arguments), typed, at any depth. -/
theorem ortSM_cases (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ} (hc₀ : Ep₀.Closed)
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    {decls : List ConstantInfo} {c Tn : Name} {ci : Lean.CasesInfo} {d : DefinitionVal}
    {I : InductiveVal} {R : RecursorVal}
    (hci : casesInfo? decls c = some ci) (hd : findConst decls c = some (.defnInfo d))
    {η : Metalean.Head ζ (.const .def d.levelParams.length)} (hBc : B c = some (.const η))
    (hval : TrM E B d.levelParams .nil List.nil d.value (E.get η).defValue)
    (hEp : (recEnc Ep₀ Fr).cst η = erG (recEnc Ep₀ Fr) (E.get η).defValue)
    (hT : findConst decls Tn = some (.inductInfo I))
    (hR : findConst decls (mkRecName Tn) = some (.recInfo R)) (hcT : c = .str Tn "casesOn")
    {ι : Metalean.IndSig} {ηi : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {orders : List (List (List Nat))} (hB : B R.name = some (.recr ηi s orders))
    (hord : ∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
      (orders[t.val]?.bind (·[c'.val]?)) = some o →
      Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true)
    (hns : ι.nsorts = 1) (hni : ι.nindices s = I.numIndices) (hnp : I.numParams = ι.nparams)
    (hnm : R.numMotives = 1) (hnmin : R.numMinors = Fin.sum ι.nctors)
    (hRp : R.numParams = I.numParams) (hRi : R.numIndices = I.numIndices) (hj : R.all.idxOf Tn = 0)
    (hnc : I.ctors.length = Fin.sum ι.nctors)
    {nm na : BinderName} {ind : InductiveId} {pars : Nat}
    {brsL brsF : List (List BinderName × LBTerm)}
    (hFr : Fr ηi s.val = caseFix nm na ind pars brsF)
    (hF : closedn I.ctors.length (caseFix nm na ind pars brsF) = true)
    (hnf : ∀ alts, ctorAlts decls I.ctors = some alts → ∀ i,
      altFields alts i ≤ minorArity R.type (I.numParams + 1 + i))
    (hshape : ∀ alts, ctorAlts decls I.ctors = some alts → ∀ (c' : Nat) (nsF : List BinderName)
      (bF : LBTerm), brsF[c']? = some (nsF, bF) → c' < I.ctors.length ∧ ∃ rest,
      bF = mkApps (.bvar (nsF.length + 2 + (I.ctors.length - 1 - c'))) (fieldVars nsF.length ++ rest) ∧
      (∀ t ∈ rest, BrArg nsF.length t) ∧
      minorArity R.type (I.numParams + 1 + c') = nsF.length + rest.length ∧
      altFields alts c' = nsF.length)
    {n : Nat} {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Sb : Nat → List LBTerm → List LBTerm → Prop} {nl : Nat}
    (hS : SubOK fl lenv Sb nl n) {ps : List TyC} {Bm : TyC}
    {us : List Level} {pre altsE : List Expr} {maj : Expr} {maj' : LBTerm}
    (hpre : pre.length = I.numParams + 1 + I.numIndices) (haltsE : altsE.length = I.ctors.length)
    (ihM : ∀ Γ'' ta, TrM E B lps Γ'' Δ maj ta → OTS fl lenv T Sb nl n (.ind ind ps) maj' (erG (recEnc Ep₀ Fr) ta))
    (halt : ∀ (c' : Nat) (nsF : List BinderName) (bF : LBTerm), brsF[c']? = some (nsF, bF) →
      ∃ (nsL : List BinderName) (bL : LBTerm) (fts : List TyC), brsL[c']? = some (nsL, bL) ∧
        nsL.length = nsF.length ∧ T.sig ind ps c' = some fts ∧ fts.length = nsF.length ∧
        ∀ a, altsE[c']? = some a → ∀ Γ'' ta, TrM E B lps Γ'' Δ a ta →
          OTS fl lenv T Sb nl n (piN fts Bm) (lamsN nsL bL) (erG (recEnc Ep₀ Fr) ta))
    (hlb : brsL.length = brsF.length)
    {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) (pre ++ ([maj]) ++ altsE).toArray) t) :
    OTS fl lenv T Sb nl n Bm (.case (ind, pars) maj' brsL) (erG (recEnc Ep₀ Fr) t) := by
  have hc := recEnc_closed hc₀ Fr
  have hns' : ¬ SpecialHead B (.const c us) := by
    rintro ⟨c', us', b, hfn, hb, hs⟩
    cases hfn
    rw [hBc] at hb; cases hb; cases hs
  have hcr := erG_closed hc t
  obtain ⟨h', as', hh, has, rfl⟩ := CasesWhred.trM_spine_inv hns' _ ht
  obtain ⟨ls, rfl⟩ := CasesWhred.trM_const_inv hBc hh
  rw [erG_appList] at hcr ⊢
  have hH := erG_closed hc (E.get η).defValue
  rw [← hEp] at hH
  show OTS fl lenv T Sb nl n Bm _ (mkApps ((recEnc Ep₀ Fr).cst η) _)
  obtain ⟨T', I', R', hn', hT', hR', H⟩ := erG_casesOn_full (recEnc Ep₀ Fr) hci hd hval
  rw [hcT] at hn'
  cases hn'
  rw [hT] at hT'; cases hT'
  rw [hR] at hR'; cases hR'
  obtain ⟨alts, ha, he⟩ := H hB hord hns hni hnp hnm hnmin hRp hRi hj hnc
  rw [hEp, he] at hH
  change closedn n (mkApps ((recEnc Ep₀ Fr).cst η) _) = true at hcr
  rw [hEp, he] at hcr
  rw [hEp, he]
  have hbody : recBody (List.ofFn fun i : Fin I.ctors.length =>
      wrapMinor (minorArity R.type (I.numParams + 1 + i.val)) (altFields alts i.val)
        (.bvar (minorArity R.type (I.numParams + 1 + i.val) + (I.ctors.length - 1 - i.val)))).length
      (Fr ηi s.val) = caseFix nm na ind pars brsF := by
    rw [hFr, recBody, List.length_ofFn, ite_eq_left hF]
  show OTS fl lenv T Sb nl n Bm _ (mkApps (lams _ (recApps 0 _ (.app (recBody _ (Fr ηi s.val)) _))) _)
  rw [hbody]
  change closedn n (mkApps (lams _ (recApps 0 _ (.app (recBody _ (Fr ηi s.val)) _))) _) = true at hcr
  change closedn 0 (lams _ (recApps 0 _ (.app (recBody _ (Fr ηi s.val)) _))) = true at hH
  rw [hbody] at hcr hH
  rw [List.length_ofFn] at hcr hH ⊢
  have hal : as'.length = pre.length + 1 + altsE.length := by
    rw [← has.length_eq]; simp; omega
  -- translations of the major and of the alternatives
  have hmajT : ∃ y, as'[I.numParams + I.numIndices + 1]? = some y ∧ TrM E B lps Γ' Δ maj y :=
    f2_get has (show (pre ++ ([maj]) ++ altsE)[I.numParams + I.numIndices + 1]? = some maj by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
      simp [hpre])
  obtain ⟨ym, hym, htym⟩ := hmajT
  have haltT : ∀ (c' : Nat) (hc' : c' < altsE.length), ∃ y, as'[I.numParams + I.numIndices + 2 + c']? = some y ∧
      TrM E B lps Γ' Δ altsE[c'] y := fun c' hc' =>
    f2_get has (show (pre ++ ([maj]) ++ altsE)[I.numParams + I.numIndices + 2 + c']? =
        some altsE[c'] by
      rw [List.getElem?_append_right (by simp; omega), ← List.getElem?_eq_getElem hc']
      congr 1; simp [hpre]; omega)
  have hihM := ihM _ _ htym
  -- the left branches are closed
  have hbrc : ∀ (c' : Nat) (ns : List BinderName) (b : LBTerm), brsL[c']? = some (ns, b) →
      closedn (nl + ns.length) b = true := by
    intro c' ns b hb
    have hc' : c' < brsF.length := by rw [← hlb]; exact (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨⟨nsF, bF⟩, hbF⟩ : ∃ x, brsF[c']? = some x := ⟨_, List.getElem?_eq_getElem hc'⟩
    obtain ⟨nsL, bL, fts, hbl, _, _, _, hO⟩ := halt c' nsF bF hbF
    rw [hb] at hbl; cases hbl
    have hc'' : c' < altsE.length := by
      rw [haltsE]; exact (hshape alts ha c' nsF bF hbF).1
    obtain ⟨y, -, hty⟩ := haltT c' hc''
    have := (hO _ (List.getElem?_eq_getElem hc'') _ _ hty).1
    rwa [closedn_lamsN] at this
  refine ⟨by simp only [closedn, Bool.and_eq_true]; exact ⟨hihM.1, closednB_of_getElem hbrc⟩,
    hcr, fun k σl σr hσ => ?_⟩
  have cl := hS.closedL hσ
  have cr := hS.closedR hσ
  rw [substl_case, EraseSim2.substl_mkApps, substl_closed _ _ hH, List.map_map]
  have hargc : ∀ a ∈ as'.map (substl σr ∘ erG (recEnc Ep₀ Fr)), closedn 0 a = true := by
    intro a ha'
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha'
    exact inst_closed cr (hS.right hσ).1 (erG_closed hc y)
  have hgetD : ∀ q y, as'[q]? = some y →
      (as'.map (substl σr ∘ erG (recEnc Ep₀ Fr))).getD q .box = substl σr (erG (recEnc Ep₀ Fr) y) := by
    intro q y hy
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hy]; rfl
  refine crt_casesOnSpineT (ps := ps) (p := I.numParams + I.numIndices) (n := I.ctors.length)
    (Ls := fun i => minorArity R.type (I.numParams + 1 + i)) (nfs := fun i => altFields alts i)
    hcl hfl (hnf alts ha) (by omega) (by simp [hal, hpre, haltsE]) hargc hF ?_ ?_ ?_
  · rw [hgetD _ ym hym]; exact hihM.2.2 k σl σr hσ
  · intro c' nsF bF hb
    obtain ⟨h1, rest, h2, h3, h4, h5⟩ := hshape alts ha c' nsF bF hb
    exact ⟨h1, rest, h2, h3, h4, h5⟩
  · intro c' nsF bF hb
    obtain ⟨nsL, bL, fts, hbl, hnsl, hsig, hfts, hO⟩ := halt c' nsF bF hb
    have hc'' : c' < altsE.length := by rw [haltsE]; exact (hshape alts ha c' nsF bF hb).1
    obtain ⟨y, hy, hty⟩ := haltT c' hc''
    have hO' := hO _ (List.getElem?_eq_getElem hc'') _ _ hty
    refine ⟨nsL, substlK nsL.length σl bL, fts, ?_, hnsl, hsig, hfts, substl σl (lamsN nsL bL), ?_, ?_⟩
    · rw [substlB_eq, List.getElem?_map, hbl]; rfl
    · intro ls hls hlsv u hu
      rw [substl_lamsN] at hu
      exact lbeval_lamsNApp_inv nsL ls _ u (by omega) hlsv hu
    · rw [show I.numParams + I.numIndices + 2 + c' = I.numParams + I.numIndices + 2 + c' from rfl,
        hgetD _ y hy]
      exact hO'.2.2 k σl σr hσ

/-- **The erasure rule for a reduced `casesOn`** (no extra arguments), typed, at any depth: the
right values of the major are spines of the one constructor whose fields realize the skeleton `.er`
(`hmajR`). -/
theorem ortSM_casesReduced (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ} (hc₀ : Ep₀.Closed)
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    {decls : List ConstantInfo} {c Tn : Name} {ci : Lean.CasesInfo} {d : DefinitionVal}
    {I : InductiveVal} {R : RecursorVal}
    (hci : casesInfo? decls c = some ci) (hd : findConst decls c = some (.defnInfo d))
    {η : Metalean.Head ζ (.const .def d.levelParams.length)} (hBc : B c = some (.const η))
    (hval : TrM E B d.levelParams .nil List.nil d.value (E.get η).defValue)
    (hEp : (recEnc Ep₀ Fr).cst η = erG (recEnc Ep₀ Fr) (E.get η).defValue)
    (hT : findConst decls Tn = some (.inductInfo I))
    (hR : findConst decls (mkRecName Tn) = some (.recInfo R)) (hcT : c = .str Tn "casesOn")
    {ι : Metalean.IndSig} {ηi : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {orders : List (List (List Nat))} (hB : B R.name = some (.recr ηi s orders))
    (hord : ∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
      (orders[t.val]?.bind (·[c'.val]?)) = some o →
      Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true)
    (hns : ι.nsorts = 1) (hni : ι.nindices s = I.numIndices) (hnp : I.numParams = ι.nparams)
    (hnm : R.numMotives = 1) (hnmin : R.numMinors = Fin.sum ι.nctors)
    (hRp : R.numParams = I.numParams) (hRi : R.numIndices = I.numIndices) (hj : R.all.idxOf Tn = 0)
    (hnc : I.ctors.length = Fin.sum ι.nctors)
    {nm na : BinderName} {ind : InductiveId} {pars : Nat}
    {nsF : List BinderName} {rest : List LBTerm} (hone : I.ctors.length = 1)
    (hFr : Fr ηi s.val = caseFix nm na ind pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil))
    (hF : closedn I.ctors.length (caseFix nm na ind pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil)) = true)
    (hrest : ∀ t ∈ rest, BrArg nsF.length t)
    (hnf : ∀ alts, ctorAlts decls I.ctors = some alts → ∀ i,
      altFields alts i ≤ minorArity R.type (I.numParams + 1 + i))
    (hshape : ∀ alts, ctorAlts decls I.ctors = some alts →
      minorArity R.type (I.numParams + 1 + 0) = nsF.length + rest.length ∧
      altFields alts 0 = nsF.length)
    {n : Nat} {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Sb : Nat → List LBTerm → List LBTerm → Prop} {nl : Nat}
    (hS : SubOK fl lenv Sb nl n) {Bm : TyC}
    {us : List Level} {pre : List Expr} {maj alt : Expr} {alt' : LBTerm}
    (hpre : pre.length = I.numParams + 1 + I.numIndices)
    (hmajR : ∀ ta, TrM E B lps Γ' Δ maj ta → ∀ k σl σr, Sb k σl σr → ∀ i w',
      LBEvalN fl lenv (substl σr (erG (recEnc Ep₀ Fr) ta)) w' i → ∃ pr rs : List LBTerm,
        w' = mkApps (.construct ind 0 List.nil) (pr ++ rs) ∧ pr.length = pars ∧ rs.length = nsF.length ∧
        ∀ r ∈ rs, closedn 0 r = true ∧ LBEval fl lenv r r ∧ T.rz .er r)
    (ihA : ∀ ta, TrM E B lps Γ' Δ alt ta →
      OTS fl lenv T Sb nl n (piN (List.replicate nsF.length .er) Bm) alt' (erG (recEnc Ep₀ Fr) ta))
    {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) (pre ++ ([maj]) ++ ([alt])).toArray) t) :
    OTS fl lenv T Sb nl n Bm (mkApps alt' (List.replicate nsF.length .box)) (erG (recEnc Ep₀ Fr) t) := by
  have hc := recEnc_closed hc₀ Fr
  have hns' : ¬ SpecialHead B (.const c us) := by
    rintro ⟨c', us', b, hfn, hb, hs⟩
    cases hfn
    rw [hBc] at hb; cases hb; cases hs
  have hcr := erG_closed hc t
  obtain ⟨h', as', hh, has, rfl⟩ := CasesWhred.trM_spine_inv hns' _ ht
  obtain ⟨ls, rfl⟩ := CasesWhred.trM_const_inv hBc hh
  rw [erG_appList] at hcr ⊢
  have hH := erG_closed hc (E.get η).defValue
  rw [← hEp] at hH
  show OTS fl lenv T Sb nl n Bm (mkApps alt' (List.replicate nsF.length .box)) (mkApps ((recEnc Ep₀ Fr).cst η) _)
  obtain ⟨T', I', R', hn', hT', hR', H⟩ := erG_casesOn_full (recEnc Ep₀ Fr) hci hd hval
  rw [hcT] at hn'
  cases hn'
  rw [hT] at hT'; cases hT'
  rw [hR] at hR'; cases hR'
  obtain ⟨alts, ha, he⟩ := H hB hord hns hni hnp hnm hnmin hRp hRi hj hnc
  rw [hEp, he] at hH
  change closedn n (mkApps ((recEnc Ep₀ Fr).cst η) _) = true at hcr
  rw [hEp, he] at hcr
  rw [hEp, he]
  have hbody : recBody (List.ofFn fun i : Fin I.ctors.length =>
      wrapMinor (minorArity R.type (I.numParams + 1 + i.val)) (altFields alts i.val)
        (.bvar (minorArity R.type (I.numParams + 1 + i.val) + (I.ctors.length - 1 - i.val)))).length
      (Fr ηi s.val) = caseFix nm na ind pars ((nsF, mkApps (.bvar (nsF.length + 2)) (fieldVars nsF.length ++ rest)) :: List.nil) := by
    rw [hFr, recBody, List.length_ofFn, ite_eq_left hF]
  show OTS fl lenv T Sb nl n Bm _ (mkApps (lams _ (recApps 0 _ (.app (recBody _ (Fr ηi s.val)) _))) _)
  rw [hbody]
  change closedn n (mkApps (lams _ (recApps 0 _ (.app (recBody _ (Fr ηi s.val)) _))) _) = true at hcr
  change closedn 0 (lams _ (recApps 0 _ (.app (recBody _ (Fr ηi s.val)) _))) = true at hH
  rw [hbody] at hcr hH
  rw [List.length_ofFn] at hcr hH ⊢
  have hal : as'.length = pre.length + 1 + 1 := by
    rw [← has.length_eq]; simp
  obtain ⟨ym, hym, htym⟩ := f2_get has (show (pre ++ ([maj]) ++ ([alt]))[I.numParams + I.numIndices + 1]? = some maj by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
      simp [hpre])
  obtain ⟨ya, hya, htya⟩ := f2_get has (show (pre ++ ([maj]) ++ ([alt]))[I.numParams + I.numIndices + 2]? = some alt by
      rw [List.getElem?_append_right (by simp; omega)]
      simp [hpre])
  have hA := ihA _ htya
  refine ⟨by rw [cl_mkApps]; exact ⟨hA.1, fun x hx => by simp at hx; rw [hx.2]; rfl⟩,
    hcr, fun k σl σr hσ => ?_⟩
  have cl := hS.closedL hσ
  have cr := hS.closedR hσ
  rw [EraseSim2.substl_mkApps, EraseSim2.substl_mkApps, substl_closed _ _ hH, List.map_map]
  have hbx : (List.replicate nsF.length LBTerm.box).map (substl σl) = List.replicate nsF.length .box := by
    simp [substl_box]
  rw [hbx]
  have hargc : ∀ a ∈ as'.map (substl σr ∘ erG (recEnc Ep₀ Fr)), closedn 0 a = true := by
    intro a ha'
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha'
    exact inst_closed cr (hS.right hσ).1 (erG_closed hc y)
  have hgetD : ∀ q y, as'[q]? = some y →
      (as'.map (substl σr ∘ erG (recEnc Ep₀ Fr))).getD q .box = substl σr (erG (recEnc Ep₀ Fr) y) := by
    intro q y hy
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hy]; rfl
  obtain ⟨hLs, hnfs⟩ := hshape alts ha
  refine crt_casesReducedSpineT (p := I.numParams + I.numIndices) (n := I.ctors.length)
    (Ls := fun i => minorArity R.type (I.numParams + 1 + i)) (nfs := fun i => altFields alts i)
    hcl hfl hone (hnf alts ha) (by omega) (by simp [hal, hpre]; omega) hargc hF hrest hLs hnfs
    (inst_closed cl (hS.left hσ).1 hA.1) ?_ ?_
  · intro i hi w' hw'
    rw [hgetD _ ym hym] at hw'
    exact hmajR ym htym k σl σr hσ i w' hw'
  · rw [hgetD _ ya hya]; exact hA.2.2 k σl σr hσ

end Cases

end NaturalModel.EraseSim4
