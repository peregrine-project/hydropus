import NaturalModel.EraseSim4.EtaCtor
import NaturalModel.EraseSim4.TermsTS

/-!
# η-expanded constructor spines at the Metalean level

`trM_ctor_inv_eta`: an unsaturated constructor spine translates to Metalean's constructor term
(`Frontend.ctorTerm`, weakened) applied to the translations of the arguments (`SatTr.ctorEta`).
`ortSM_ctorEta`: the pipeline's η-expansion (λs around the constructor applied to the lifted
argument erasures and the bound variables) against `er` of every translation, over a substitution
relation `Sb`, at field orders that are permutations, for a total realizability overlay
(`crt_ctorEtaR`); `ortSM_ctorEtaP` for fewer arguments than parameters.
-/

namespace NaturalModel.EraseSim4

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real NaturalModel.Asm

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {n : Nat}

theorem trM_ctor_inv_eta {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {C : Name} {us : List Level} {as : List Expr}
    {t : Metalean.Expr ζ lps.length n} {ι : Metalean.IndSig}
    {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts} {k : Fin (ι.nctors s)}
    {order : List Nat} (hB : B C = some (.ctor η s k order))
    (hlen : as.length < ι.nparams + ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields))
    (h : TrM E B lps Γ Δ (mkAppN (.const C us) as.toArray) t) :
    ∃ (ls : Fin ι.nlevels → Metalean.Level lps.length) (t₀ : Metalean.Expr ζ lps.length 0)
      (as' : List (Metalean.Expr ζ lps.length n)),
      Metalean.Frontend.ctorTerm (E.get η).block η s k ls order = .ok t₀ ∧
      t = t₀.wkClosed.appList as' ∧ as.length = as'.length ∧
      (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → TrM E B lps Γ Δ a a') := by
  rw [mkAppN_eq_foldl] at h
  generalize hm : as.foldl Expr.app (Expr.const C us) = m at h
  have hfn : m.getAppFn = .const C us := by rw [← hm, foldl_app_getAppFn]; rfl
  cases h with
  | bvar | fvar | sort | lam | forallE | letE | mdata | lit | projStruct | projProof =>
    cases hfn
  | const hc =>
    cases hfn
    rw [hB] at hc
    cases hc
  | app hns =>
    exact absurd ⟨C, us, _, hfn, hB, rfl⟩ hns
  | @special c us' _ _ _ as₂ as' b _ hb _ hl hargs hsat =>
    rw [mkAppN_eq_foldl] at hm
    obtain ⟨rfl, rfl, rfl⟩ := foldl_app_const_inj hm
    rw [hB] at hb
    cases hb
    cases hsat with
    | ctorEta hls _ hct => exact ⟨_, _, as', hct, rfl, hl, hargs⟩
    | ctorSat ps fs rest fds recFds _ hfs _ _ =>
      exfalso
      simp only [List.length_append, List.length_ofFn] at hl
      omega

theorem erG_wkClosed {Ep : ErParams ζ} (hE : EpLift Ep) (hc : Ep.Closed) {ℓ : Nat}
    (t : Metalean.Expr ζ ℓ 0) : ∀ m : Nat, erG Ep (t.wkClosed (n := m)) = erG Ep t
  | 0 => rfl
  | m + 1 => by
    show erG Ep (t.wkClosed (n := m)).wk = _
    rw [erG_wk hE, erG_wkClosed hE hc t m]
    exact TargetLift.lbLift_closedn 1 _ 0 (erG_closed hc t)

theorem substl_lams' : ∀ (σ : List LBTerm) (r : Nat) (X : LBTerm),
    substl σ (lams r X) = lams r (substlK r σ X)
  | [], _, _ => rfl
  | u :: σ, r, X => by
    show substl σ (csubst u 0 (lams r X)) = lams r (substlK r σ (csubst u r X))
    rw [csubst_lams, Nat.zero_add, substl_lams' σ r]

theorem substlK_mkApps_closedHead (K : Nat) : ∀ (σ : List LBTerm) (h : LBTerm) (xs : List LBTerm),
    closedn 0 h = true → substlK K σ (mkApps h xs) = mkApps h (xs.map (substlK K σ))
  | [], h, xs, _ => by
    show mkApps h xs = mkApps h (xs.map (fun x => x))
    rw [List.map_id']
  | u :: σ, h, xs, hh => by
    show substlK K σ (csubst u K (mkApps h xs)) = _
    rw [csubst_mkApps', TargetSubst.csubst_closedn u h 0 K hh (Nat.zero_le _),
      substlK_mkApps_closedHead K σ h _ hh, List.map_map]
    rfl

theorem substlK_boundVarsR (K : Nat) {r : Nat} (hr : r ≤ K) :
    ∀ (σ : List LBTerm), (boundVarsR r).map (substlK K σ) = boundVarsR r
  | [] => by
    show (boundVarsR r).map (fun x => x) = _
    rw [List.map_id']
  | u :: σ => by
    have h := substlK_boundVarsR K hr σ
    have h2 := boundVarsR_csubst_lt u hr
    calc (boundVarsR r).map (substlK K (u :: σ))
        = ((boundVarsR r).map (csubst u K)).map (substlK K σ) := by
          rw [List.map_map]; rfl
      _ = boundVarsR r := by rw [h2, h]

theorem ofFn_bvars_eq (nf nr : Nat) :
    List.ofFn (fun f : Fin nf => LBTerm.bvar (nf + nr - 1 - f.val)) ++
      List.ofFn (fun r : Fin nr => LBTerm.bvar (nr - 1 - r.val)) = boundVarsR (nf + nr) := by
  apply List.ext_getElem
  · simp [boundVarsR]
  · intro q h1 h2
    simp only [boundVarsR, List.getElem_map, List.getElem_range]
    by_cases hq : q < nf
    · rw [List.getElem_append_left (by simpa using hq)]
      simp only [List.getElem_ofFn]
    · rw [List.getElem_append_right (by simpa using hq)]
      simp only [List.getElem_ofFn, List.length_ofFn]
      have h2' : q < nf + nr := by simpa [boundVarsR] using h2
      congr 1; omega

theorem order_eq_range {ζ' : Metalean.Sigs} {ℓ : Nat} {ι : Metalean.IndSig} {I : Metalean.Inductive ζ' ι}
    {η : Metalean.Head ζ' (.inductive ι)} {s : Fin ι.nsorts} {k : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Metalean.Level ℓ} {order : List Nat} {t₀ : Metalean.Expr ζ' ℓ 0}
    (hct : Metalean.Frontend.ctorTerm I η s k ls order = .ok t₀)
    (hord : ∀ o, o < (ι.ctors s k).nfields + (ι.ctors s k).nrecFields → order[o]? = some o) :
    order = List.range ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields) := by
  have hlen : order.length = (ι.ctors s k).nfields + (ι.ctors s k).nrecFields := by
    by_contra hne
    unfold Metalean.Frontend.ctorTerm at hct
    simp only [Metalean.Frontend.orderMaps?, hne, ↓reduceIte] at hct
    cases hct
  apply List.ext_getElem (by simp [hlen])
  intro q h1 h2
  have := hord q (by omega)
  rw [List.getElem?_eq_getElem h1] at this
  simp only [Option.some.injEq] at this
  rw [this, List.getElem_range]

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

/-- **The η rule of the erasure on a constructor**, typed, over `Sb`: the pipeline's η-expansion (all
parameters supplied, any field order that is a permutation) against the erasure of every translation
(Metalean's constructor term applied to the arguments). -/
theorem ortSM_ctorEta (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hrz : ∀ A w, T.rz A w) {Ep : ErParams ζ} (hE : EpLift Ep) (hc : Ep.Closed) {σ : EvalEnv}
    (hEpP : CtorEncP B σ Ep) {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {Sb : Nat → List LBTerm → List LBTerm → Prop} {nl : Nat} (hS : SubOK fl lenv Sb nl n)
    {c : Name} {us : List Level} {cv : ConstructorVal} {iid : InductiveId}
    (hfind : findDecl σ.decls c = some (.ctorInfo cv)) (hiid : IndIdOf σ cv.induct = some iid)
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {k : Fin (ι.nctors s)} {order : List Nat} (hB : B c = some (.ctor η s k order))
    (hnp : cv.numParams = ι.nparams)
    (hnf : cv.numFields = (ι.ctors s k).nfields + (ι.ctors s k).nrecFields)
    (hsurj : ∀ j, j < cv.numFields → ∃ o, o < cv.numFields ∧ order[o]? = some j)
    {mdecl : MutualInductiveBody} {idecl : OneInductiveBody} {cdecl : ConstructorBody}
    (hlk : lookupCtor lenv iid cv.cidx = some (mdecl, idecl, cdecl))
    (hmnp : mdecl.npars = cv.numParams) (hmna : cdecl.nargs = cv.numFields)
    {ps fts : List TyC} (hsig : T.sig iid ps cv.cidx = some fts) (hfts : fts.length = cv.numFields)
    {as : List Expr} {as' : List LBTerm} (hlt : as.length < cv.numParams + cv.numFields)
    (hnpl : cv.numParams ≤ as.length) (hlen' : as.length = as'.length)
    (hpar : ∀ i, i < cv.numParams → as'[i]? = some .box)
    (ih : ∀ (i : Nat) a a' (A : TyC), cv.numParams ≤ i → as[i]? = some a → as'[i]? = some a' →
      fts[i - cv.numParams]? = some A → ∀ Γ'' ta, TrM E B lps Γ'' Δ a ta →
        OTS fl lenv T Sb nl n A a' (erG Ep ta))
    {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) as.toArray) t) :
    OTS fl lenv T Sb nl n (piN (fts.drop (as.length - cv.numParams)) (.ind iid ps))
      (lams (cv.numParams + cv.numFields - as.length)
        (mkApps (.construct iid cv.cidx List.nil)
          (as'.map (lbLift (cv.numParams + cv.numFields - as.length) 0) ++
            boundVarsR (cv.numParams + cv.numFields - as.length))))
      (erG Ep t) := by
  set r := cv.numParams + cv.numFields - as.length with hrdef
  obtain ⟨ls, t₀, asM, hct, rfl, hl, hargs⟩ := trM_ctor_inv_eta hB (by omega) ht
  obtain ⟨g, hg, he0⟩ := erG_ctorTerm_perm Ep _ η s k ls hct
  obtain ⟨L, hEpL, hLlen, hLperm⟩ := hEpP c cv η s k order iid hfind hB hiid
    (List.ofFn (fun o => LBTerm.bvar ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields - 1 - g o)))
    (by simp)
  have hL : L = boundVarsR ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields) := by
    apply List.ext_getElem (by rw [hLlen]; simp [boundVarsR])
    intro q h1 h2
    have hqM : q < (ι.ctors s k).nfields + (ι.ctors s k).nrecFields := by simpa [boundVarsR] using h2
    obtain ⟨o, ho, hoq⟩ := hsurj q (by omega)
    have hLo := hLperm o q (by simp; omega) hoq
    have hgo := (hg ⟨o, by omega⟩).1
    rw [hoq] at hgo
    rw [List.getElem?_eq_getElem h1, List.getElem?_ofFn] at hLo
    rw [dite_eq_left_of_eq_true (eq_true (by omega))] at hLo
    simp only [Option.some.injEq] at hLo
    rw [hLo, ← Option.some.inj hgo]
    simp [boundVarsR]
  have hr : erG Ep (t₀.wkClosed.appList asM) =
      mkApps (lams (mdecl.npars + cdecl.nargs) (mkApps (.construct iid cv.cidx List.nil)
        (List.replicate mdecl.npars .box ++ boundVarsR cdecl.nargs))) (asM.map (erG Ep)) := by
    rw [erG_appList, erG_wkClosed hE hc, he0, hEpL, hL, hmnp, hmna, hnp, hnf]
  have hHc : closedn 0 (lams (mdecl.npars + cdecl.nargs) (mkApps (.construct iid cv.cidx List.nil)
      (List.replicate mdecl.npars .box ++ boundVarsR cdecl.nargs))) = true := by
    rw [closedn_lams, Nat.zero_add]
    refine cl_mkApps.mpr ⟨rfl, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · rw [List.eq_of_mem_replicate hx]; rfl
    · exact closedn_boundVarsR (by omega) x hx
  -- the translations of the arguments
  have hT : ∀ (i : Nat) a, as[i]? = some a → ∃ y, asM[i]? = some y ∧ TrM E B lps Γ' Δ a y := by
    intro i a ha
    obtain ⟨y, hy⟩ : ∃ y, asM[i]? = some y :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hl]; exact (List.getElem?_eq_some_iff.mp ha).1)⟩
    exact ⟨y, hy, hargs i a y ha hy⟩
  have hO : ∀ (i : Nat) a', as'[i]? = some a' → cv.numParams ≤ i → ∃ A y, fts[i - cv.numParams]? = some A ∧
      asM[i]? = some y ∧ OTS fl lenv T Sb nl n A a' (erG Ep y) := by
    intro i a' ha' hi
    have hi' : i < as.length := by rw [hlen']; exact (List.getElem?_eq_some_iff.mp ha').1
    obtain ⟨a, ha⟩ : ∃ a, as[i]? = some a := ⟨_, List.getElem?_eq_getElem hi'⟩
    obtain ⟨y, hy, hty⟩ := hT i a ha
    obtain ⟨A, hA⟩ : ∃ A, fts[i - cv.numParams]? = some A :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact ⟨A, y, hA, hy, ih i a a' A hi ha ha' hA _ _ hty⟩
  have hcla : ∀ a' ∈ as', closedn nl a' = true := by
    intro a' ha'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'
    by_cases hip : i < cv.numParams
    · have := hpar i hip; rw [List.getElem?_eq_getElem hi] at this
      rw [Option.some.inj this]; rfl
    · obtain ⟨A, y, -, -, hOt⟩ := hO i _ (List.getElem?_eq_getElem hi) (by omega)
      exact hOt.1
  refine ⟨?_, erG_closed hc _, fun k0 σl σr hσ => ?_⟩
  · rw [closedn_lams]
    refine cl_mkApps.mpr ⟨rfl, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hx
      exact TargetLift.closedn_lbLift r a' nl 0 (hcla a' ha') (Nat.zero_le _)
    · exact closedn_boundVarsR (by omega) x hx
  have cl := hS.closedL hσ
  have cr := hS.closedR hσ
  rw [hr, EraseSim2.substl_mkApps, substl_closed _ _ hHc, substl_lams',
    substlK_mkApps_closedHead _ _ _ _ rfl, List.map_append, substlK_boundVarsR r (Nat.le_refl _),
    List.map_map]
  have hlm : (as'.map ((substlK r σl) ∘ (lbLift r 0))) = as'.map (substl σl) := by
    apply List.map_congr_left
    intro a' ha'
    simp only [Function.comp_apply]
    rw [substlK_lift r σl a' cl, TargetLift.lbLift_closedn r _ 0
      (inst_closed cl (hS.left hσ).1 (hcla a' ha'))]
  rw [hlm, List.map_map]
  have hrr : as.length + r = mdecl.npars + cdecl.nargs := by omega
  have := crt_ctorEtaR (fl := fl) (lenv := lenv) hcl hfl hrz hlk hsig (by omega) k0 r
    (as'.map (substl σl)) (asM.map (substl σr ∘ erG Ep)) (by simp only [List.length_map]; omega)
    (by simp; omega) (by simp; omega) (by omega)
    (fun q hq => by
      rw [List.getElem?_map, hpar q (by omega)]
      simp [substl_box])
    (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact inst_closed cr (hS.right hσ).1 (erG_closed hc y))
    (fun q a b A hq ha hb hA => by
      rw [List.getElem?_map] at ha hb
      obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨A', y, hA', hy, hOt⟩ := hO q a₀ ha₀ (by omega)
      rw [hy] at hb₀; cases hb₀
      rw [show q - mdecl.npars = q - cv.numParams by omega, hA'] at hA
      cases hA
      exact ⟨inst_closed cl (hS.left hσ).1 hOt.1, hOt.2.2 k0 σl σr hσ⟩)
  simpa [hlen', show as'.length - mdecl.npars = as.length - cv.numParams by omega] using this

/-- **The η rule of the erasure on a constructor with missing parameters**, typed, over `Sb`: the arguments are
parameters (erased); the pipeline's η-expansion is closed. -/
theorem ortSM_ctorEtaP (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hrz : ∀ A w, T.rz A w) {Ep : ErParams ζ} (hE : EpLift Ep) (hc : Ep.Closed) {σ : EvalEnv}
    (hEpP : CtorEncP B σ Ep) {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {Sb : Nat → List LBTerm → List LBTerm → Prop} {nl : Nat} (hS : SubOK fl lenv Sb nl n)
    {c : Name} {us : List Level} {cv : ConstructorVal} {iid : InductiveId}
    (hfind : findDecl σ.decls c = some (.ctorInfo cv)) (hiid : IndIdOf σ cv.induct = some iid)
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {k : Fin (ι.nctors s)} {order : List Nat} (hB : B c = some (.ctor η s k order))
    (hnp : cv.numParams = ι.nparams)
    (hnf : cv.numFields = (ι.ctors s k).nfields + (ι.ctors s k).nrecFields)
    (hsurj : ∀ j, j < cv.numFields → ∃ o, o < cv.numFields ∧ order[o]? = some j)
    {mdecl : MutualInductiveBody} {idecl : OneInductiveBody} {cdecl : ConstructorBody}
    (hlk : lookupCtor lenv iid cv.cidx = some (mdecl, idecl, cdecl))
    (hmnp : mdecl.npars = cv.numParams) (hmna : cdecl.nargs = cv.numFields)
    {ps fts : List TyC} (hsig : T.sig iid ps cv.cidx = some fts) (hfts : fts.length = cv.numFields)
    {as : List Expr} (hlt : as.length < cv.numParams)
    {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) as.toArray) t) :
    OTS fl lenv T Sb nl n (piN (List.replicate (cv.numParams - as.length) .er ++ fts) (.ind iid ps))
      (lams (cv.numParams - as.length + cv.numFields)
        (mkApps (.construct iid cv.cidx List.nil)
          (List.replicate cv.numParams .box ++ boundVarsR cv.numFields)))
      (erG Ep t) := by
  obtain ⟨ls, t₀, asM, hct, rfl, hl, -⟩ := trM_ctor_inv_eta hB (by omega) ht
  obtain ⟨g, hg, he0⟩ := erG_ctorTerm_perm Ep _ η s k ls hct
  obtain ⟨L, hEpL, hLlen, hLperm⟩ := hEpP c cv η s k order iid hfind hB hiid
    (List.ofFn (fun o => LBTerm.bvar ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields - 1 - g o)))
    (by simp)
  have hL : L = boundVarsR ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields) := by
    apply List.ext_getElem (by rw [hLlen]; simp [boundVarsR])
    intro q h1 h2
    have hqM : q < (ι.ctors s k).nfields + (ι.ctors s k).nrecFields := by simpa [boundVarsR] using h2
    obtain ⟨o, ho, hoq⟩ := hsurj q (by omega)
    have hLo := hLperm o q (by simp; omega) hoq
    have hgo := (hg ⟨o, by omega⟩).1
    rw [hoq] at hgo
    rw [List.getElem?_eq_getElem h1, List.getElem?_ofFn] at hLo
    rw [dite_eq_left_of_eq_true (eq_true (by omega))] at hLo
    simp only [Option.some.injEq] at hLo
    rw [hLo, ← Option.some.inj hgo]
    simp [boundVarsR]
  have hr : erG Ep (t₀.wkClosed.appList asM) =
      mkApps (lams (mdecl.npars + cdecl.nargs) (mkApps (.construct iid cv.cidx List.nil)
        (List.replicate mdecl.npars .box ++ boundVarsR cdecl.nargs))) (asM.map (erG Ep)) := by
    rw [erG_appList, erG_wkClosed hE hc, he0, hEpL, hL, hmnp, hmna, hnp, hnf]
  have hHc : closedn 0 (lams (mdecl.npars + cdecl.nargs) (mkApps (.construct iid cv.cidx List.nil)
      (List.replicate mdecl.npars .box ++ boundVarsR cdecl.nargs))) = true := by
    rw [closedn_lams, Nat.zero_add]
    refine cl_mkApps.mpr ⟨rfl, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · rw [List.eq_of_mem_replicate hx]; rfl
    · exact closedn_boundVarsR (by omega) x hx
  have hLc : closedn 0 (lams (cv.numParams - as.length + cv.numFields)
      (mkApps (.construct iid cv.cidx List.nil)
        (List.replicate cv.numParams .box ++ boundVarsR cv.numFields))) = true := by
    rw [closedn_lams, Nat.zero_add]
    refine cl_mkApps.mpr ⟨rfl, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · rw [List.eq_of_mem_replicate hx]; rfl
    · exact closedn_boundVarsR (by omega) x hx
  refine ⟨TargetLift.closedn_mono _ 0 _ hLc (Nat.zero_le _), erG_closed hc _, fun k0 σl σr hσ => ?_⟩
  have cr := hS.closedR hσ
  rw [hr, EraseSim2.substl_mkApps, substl_closed _ _ hHc, substl_closed _ _ hLc, List.map_map]
  have := crt_ctorEtaRP (fl := fl) (lenv := lenv) hcl hfl hrz hlk hsig (by omega) k0
    (asM.map (substl σr ∘ erG Ep)) (by simp only [List.length_map]; omega)
    (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact inst_closed cr (hS.right hσ).1 (erG_closed hc y))
  simpa [hmnp, hmna, hl] using this

theorem trM_quot_inv_eta {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {C : Name} {us : List Level} {as : List Expr} {t : Metalean.Expr ζ lps.length n}
    {η : Metalean.Head ζ .quot} {kind : Metalean.Export.QuotKind}
    (hB : B C = some (.quot η kind)) (hlen : as.length < quotArity kind)
    (h : TrM E B lps Γ Δ (mkAppN (.const C us) as.toArray) t) :
    ∃ (ls' : List (Metalean.Level lps.length)) (t₀ : Metalean.Expr ζ lps.length 0)
      (as' : List (Metalean.Expr ζ lps.length n)),
      Metalean.Frontend.quotTerm η (E.get η).eqHead kind ls' = .ok t₀ ∧
      t = t₀.wkClosed.appList as' ∧ as.length = as'.length ∧
      (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → TrM E B lps Γ Δ a a') := by
  rw [mkAppN_eq_foldl] at h
  generalize hm : as.foldl Expr.app (Expr.const C us) = m at h
  have hfn : m.getAppFn = .const C us := by rw [← hm, foldl_app_getAppFn]; rfl
  cases h with
  | bvar | fvar | sort | lam | forallE | letE | mdata | lit | projStruct | projProof =>
    cases hfn
  | const hc =>
    cases hfn
    rw [hB] at hc
    cases hc
  | app hns =>
    exact absurd ⟨C, us, _, hfn, hB, rfl⟩ hns
  | @special c us' _ _ _ as₂ as' b _ hb _ hl hargs hsat =>
    rw [mkAppN_eq_foldl] at hm
    obtain ⟨rfl, rfl, rfl⟩ := foldl_app_const_inj hm
    rw [hB] at hb
    cases hb
    cases hsat with
    | quotEta _ _ hq => exact ⟨_, _, as', hq, rfl, hl, hargs⟩
    | _ => exfalso; simp [quotArity] at hlen hl; omega

theorem erG_quotTerm_ctor {Ep : ErParams ζ} {ℓ : Nat} {η : Metalean.Head ζ .quot}
    {eqH : Metalean.Head ζ (.inductive Metalean.Eq.sig)} {ls' : List (Metalean.Level ℓ)}
    {t₀ : Metalean.Expr ζ ℓ 0} (h : Metalean.Frontend.quotTerm η eqH .ctor ls' = .ok t₀) :
    erG Ep t₀ = lams 3 (.bvar 0) := by
  match ls', h with
  | [u], h =>
    simp only [Metalean.Frontend.quotTerm] at h
    cases h
    rw [erG_ctxLam]
    rfl
  | [], h => simp [Metalean.Frontend.quotTerm] at h
  | _ :: _ :: _, h => simp [Metalean.Frontend.quotTerm] at h

/-- **The η rule of the erasure on `Quot.mk`**, typed, over `Sb`: the η-expansion with missing arguments is the
identity under the missing binders, at any carrier skeleton `A`. -/
theorem ortSM_quotMkEta (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hrz : ∀ A w, T.rz A w) {Ep : ErParams ζ} (hE : EpLift Ep) (hc : Ep.Closed)
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {Sb : Nat → List LBTerm → List LBTerm → Prop} {nl : Nat} (hS : SubOK fl lenv Sb nl n)
    {c : Name} {us : List Level} {η : Metalean.Head ζ .quot} (hB : B c = some (.quot η .ctor))
    {as : List Expr} (hlt : as.length < 3) (A : TyC) {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) as.toArray) t) :
    OTS fl lenv T Sb nl n (piN (List.replicate (2 - as.length) .er ++ (A :: List.nil)) A)
      (lams (3 - as.length) (.bvar 0)) (erG Ep t) := by
  obtain ⟨ls', t₀, asM, hq, rfl, hl, -⟩ := trM_quot_inv_eta hB (by simp [quotArity]; exact hlt) ht
  have he0 := erG_quotTerm_ctor (Ep := Ep) hq
  have hr : erG Ep (t₀.wkClosed.appList asM) = mkApps (lams 3 (.bvar 0)) (asM.map (erG Ep)) := by
    rw [erG_appList, erG_wkClosed hE hc, he0]
  have hHc : closedn 0 (lams 3 (LBTerm.bvar 0)) = true := by rw [closedn_lams]; rfl
  have hLc : closedn 0 (lams (3 - as.length) (LBTerm.bvar 0)) = true := by
    rw [closedn_lams]; simp [closedn]; omega
  refine ⟨TargetLift.closedn_mono _ 0 _ hLc (Nat.zero_le _), erG_closed hc _, fun k0 σl σr hσ => ?_⟩
  have cr := hS.closedR hσ
  rw [hr, EraseSim2.substl_mkApps, substl_closed _ _ hHc, substl_closed _ _ hLc, List.map_map]
  have := crt_quotMkEtaR (fl := fl) (lenv := lenv) hcl hfl hrz A k0
    (asM.map (substl σr ∘ erG Ep)) (by simp only [List.length_map]; omega)
    (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact inst_closed cr (hS.right hσ).1 (erG_closed hc y))
  simpa [hl] using this

theorem erG_quotTerm_lift {Ep : ErParams ζ} {ℓ : Nat} {η : Metalean.Head ζ .quot}
    {eqH : Metalean.Head ζ (.inductive Metalean.Eq.sig)} {ls' : List (Metalean.Level ℓ)}
    {t₀ : Metalean.Expr ζ ℓ 0} (h : Metalean.Frontend.quotTerm η eqH .lift ls' = .ok t₀) :
    erG Ep t₀ = lams 6 (.app (.bvar 2) (.bvar 0)) := by
  match ls', h with
  | [u, v], h =>
    simp only [Metalean.Frontend.quotTerm] at h
    cases h
    rw [erG_ctxLam]
    rfl
  | [], h => simp [Metalean.Frontend.quotTerm] at h
  | [_], h => simp [Metalean.Frontend.quotTerm] at h
  | _ :: _ :: _ :: _, h => simp [Metalean.Frontend.quotTerm] at h

theorem substlK_bvar0 (r : Nat) (hr : 0 < r) : ∀ σ : List LBTerm, substlK r σ (.bvar 0) = .bvar 0
  | [] => rfl
  | u :: σ => by
    show substlK r σ (csubst u r (.bvar 0)) = _
    have : csubst u r (LBTerm.bvar 0) = .bvar 0 := by
      simp only [csubst]; rw [if_neg (by omega), if_neg (by omega)]
    rw [this, substlK_bvar0 r hr σ]

/-- **The η rule of the erasure on `Quot.lift` with `f` missing**, typed, over `Sb`. -/
theorem ortSM_quotLiftEta3 (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hrz : ∀ A w, T.rz A w) {Ep : ErParams ζ} (hE : EpLift Ep) (hc : Ep.Closed)
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {Sb : Nat → List LBTerm → List LBTerm → Prop} {nl : Nat} (hS : SubOK fl lenv Sb nl n)
    {c : Name} {us : List Level} {η : Metalean.Head ζ .quot} (hB : B c = some (.quot η .lift))
    {as : List Expr} (hlt : as.length ≤ 3) (A Bq : TyC) {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) as.toArray) t) :
    OTS fl lenv T Sb nl n
      (piN (List.replicate (3 - as.length) .er ++ (.pi A Bq :: .er :: A :: List.nil)) Bq)
      (lams (6 - as.length) (.app (.bvar 2) (.bvar 0))) (erG Ep t) := by
  obtain ⟨ls', t₀, asM, hq, rfl, hl, -⟩ := trM_quot_inv_eta hB (by simp [quotArity]; omega) ht
  have he0 := erG_quotTerm_lift (Ep := Ep) hq
  have hr : erG Ep (t₀.wkClosed.appList asM) =
      mkApps (lams 6 (.app (.bvar 2) (.bvar 0))) (asM.map (erG Ep)) := by
    rw [erG_appList, erG_wkClosed hE hc, he0]
  have hHc : closedn 0 (lams 6 (LBTerm.app (.bvar 2) (.bvar 0))) = true := by rw [closedn_lams]; rfl
  have hLc : closedn 0 (lams (6 - as.length) (LBTerm.app (.bvar 2) (.bvar 0))) = true := by
    rw [closedn_lams]; simp [closedn]; omega
  refine ⟨TargetLift.closedn_mono _ 0 _ hLc (Nat.zero_le _), erG_closed hc _, fun k0 σl σr hσ => ?_⟩
  have cr := hS.closedR hσ
  rw [hr, EraseSim2.substl_mkApps, substl_closed _ _ hHc, substl_closed _ _ hLc, List.map_map]
  have := crt_quotLiftEtaR3 (fl := fl) (lenv := lenv) hcl hfl hrz A Bq k0
    (asM.map (substl σr ∘ erG Ep)) (by simp only [List.length_map]; omega)
    (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact inst_closed cr (hS.right hσ).1 (erG_closed hc y))
  simpa [hl] using this

/-- **The η rule of the erasure on `Quot.lift` with `f` given** (4 or 5 arguments), typed, over `Sb`. -/
theorem ortSM_quotLiftEtaF (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (hrz : ∀ A w, T.rz A w) {Ep : ErParams ζ} (hE : EpLift Ep) (hc : Ep.Closed)
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {Sb : Nat → List LBTerm → List LBTerm → Prop} {nl : Nat} (hS : SubOK fl lenv Sb nl n)
    {c : Name} {us : List Level} {η : Metalean.Head ζ .quot} (hB : B c = some (.quot η .lift))
    {as : List Expr} (hge : 4 ≤ as.length) (hlt : as.length < 6) {A Bq : TyC}
    {f : Expr} {f' : LBTerm} (hf : as[3]? = some f)
    (ihf : ∀ Γ'' ta, TrM E B lps Γ'' Δ f ta → OTS fl lenv T Sb nl n (.pi A Bq) f' (erG Ep ta))
    {t : Metalean.Expr ζ lps.length n}
    (ht : TrM E B lps Γ' Δ (mkAppN (.const c us) as.toArray) t) :
    OTS fl lenv T Sb nl n (piN ((TyC.er :: A :: List.nil).drop (as.length - 4)) Bq)
      (lams (6 - as.length) (.app (lbLift (6 - as.length) 0 f') (.bvar 0))) (erG Ep t) := by
  obtain ⟨ls', t₀, asM, hq, rfl, hl, hargs⟩ := trM_quot_inv_eta hB (by simp [quotArity]; omega) ht
  have he0 := erG_quotTerm_lift (Ep := Ep) hq
  have hr : erG Ep (t₀.wkClosed.appList asM) =
      mkApps (lams 6 (.app (.bvar 2) (.bvar 0))) (asM.map (erG Ep)) := by
    rw [erG_appList, erG_wkClosed hE hc, he0]
  have hHc : closedn 0 (lams 6 (LBTerm.app (.bvar 2) (.bvar 0))) = true := by rw [closedn_lams]; rfl
  obtain ⟨y, hy⟩ : ∃ y, asM[3]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hO := ihf _ _ (hargs 3 f y hf hy)
  set r := 6 - as.length with hrd
  have hr0 : 0 < r := by omega
  refine ⟨?_, erG_closed hc _, fun k0 σl σr hσ => ?_⟩
  · rw [closedn_lams]
    simp only [closedn, Bool.and_eq_true]
    exact ⟨by simpa [Nat.add_comm] using TargetLift.closedn_lbLift r f' nl 0 hO.1 (Nat.zero_le _),
      by simp; omega⟩
  have cl := hS.closedL hσ
  have cr := hS.closedR hσ
  have hFc : closedn 0 (substl σl f') = true := inst_closed cl (hS.left hσ).1 hO.1
  rw [hr, EraseSim2.substl_mkApps, substl_closed _ _ hHc, List.map_map, substl_lams', substlK_app,
    substlK_lift r σl f' cl, substlK_bvar0 r hr0, TargetLift.lbLift_closedn r _ 0 hFc]
  have hargsc : ∀ x ∈ asM.map (substl σr ∘ erG Ep), closedn 0 x = true := fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact inst_closed cr (hS.right hσ).1 (erG_closed hc y)
  have haf : (asM.map (substl σr ∘ erG Ep))[3]? = some (substl σr (erG Ep y)) := by
    rw [List.getElem?_map, hy]; rfl
  have hFr := hO.2.2 k0 σl σr hσ
  rcases (show as.length = 4 ∨ as.length = 5 by omega) with h4 | h5
  · have := crt_quotLiftEtaR4 (fl := fl) (lenv := lenv) hcl hfl hrz hFc
      (asM.map (substl σr ∘ erG Ep)) (by simp only [List.length_map]; omega) hargsc haf hFr
    rw [hrd, h4]; simpa [h4, piN] using this
  · have := crt_quotLiftEtaR5 (fl := fl) (lenv := lenv) hcl hfl hrz hFc
      (asM.map (substl σr ∘ erG Ep)) (by simp only [List.length_map]; omega) hargsc haf hFr
    rw [hrd, h5]; simpa [h5, piN] using this

end NaturalModel.EraseSim4
