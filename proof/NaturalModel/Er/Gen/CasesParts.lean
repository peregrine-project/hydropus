import EraseProof.Bridge.CasesWhred

/-!
# A `casesOn` is a recursor

`casesOn_parts`: a recognized `T.casesOn` applied to `x` reduces to a recursor of the kernel at the major premise of
`x`, for every `x`; and at a constructor the right side of the computation rule of this recursor reduces to the
alternative of `x` applied to the fields. The parts of the recursor are fixed terms over the arguments, so the lemma
can be used at a substitution and at a weakening of it. The proof follows `CasesWhred.casesOn_whred_core`, which joins
the two parts at a major premise that is a constructor.
-/

set_option autoImplicit false

open Lean Erasure
open Metalean (WHRed WHRedS Head)

namespace EraseProof.CasesWhred

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}

theorem casesOn_parts {σ : EvalEnv} {c : Name} {iv : InductiveVal}
    {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hcs : σ.casesOn? c = some iv) (hBT : B iv.name = some (.ind η s)) :
    ∃ (nl : Nat) (ηc : Head ζ (.const .def nl)) (orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat),
      B c = some (.const ηc) ∧ casesMajor iv = ι.nparams + 1 + ι.nindices s ∧
      casesArity iv = casesMajor iv + 1 + ι.nctors s ∧
      (∀ x t k o, B x = some (.ctor η t k o) → o = orders t k) ∧
      ∃ (lsR : Fin ι.nlevels → Metalean.Level nl) (lR : Metalean.Level nl)
        (PS : Fin ι.nparams → Metalean.Expr ζ nl (0 + casesArity iv))
        (MS : Fin ι.nsorts → Metalean.Expr ζ nl (0 + casesArity iv))
        (MINS : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Metalean.Expr ζ nl (0 + casesArity iv))
        (IS : Fin (ι.nindices s) → Metalean.Expr ζ nl (0 + casesArity iv)),
        ∀ {ℓ n : Nat} (lsc : Metalean.Param nl → Metalean.Level ℓ) (x : Metalean.Subst ζ ℓ (0 + casesArity iv) n),
          (∀ h : casesMajor iv < 0 + casesArity iv,
            E ⊢ (Metalean.Expr.const ηc lsc).appList (List.ofFn x) ⤳*
              .recr η s lsR{lsc} lR{lsc} (fun p => ((PS p){lsc}).subst x) (fun t => ((MS t){lsc}).subst x)
                (fun t k => ((MINS t k){lsc}).subst x) (fun i => ((IS i){lsc}).subst x) (x ⟨casesMajor iv, h⟩)) ∧
          ∀ (k : Fin (ι.nctors s)) (fds : Fin (ι.ctors s k).nfields → Metalean.Expr ζ ℓ n)
            (recFds : Fin (ι.ctors s k).nrecFields → Metalean.Expr ζ ℓ n) (fs : List (Metalean.Expr ζ ℓ n)),
            fs.length = (ι.ctors s k).nfields + (ι.ctors s k).nrecFields → FieldsPerm (orders s k) fs fds recFds →
            ∀ h : casesMajor iv + 1 + k.val < 0 + casesArity iv,
            E ⊢ (E.get η).block.iotaRhs η lsR{lsc} lR{lsc} (fun p => ((PS p){lsc}).subst x)
                (fun t => ((MS t){lsc}).subst x) (fun t k => ((MINS t k){lsc}).subst x) s k fds recFds ⤳*
              (x ⟨casesMajor iv + 1 + k.val, h⟩).appList fs := by
  have hP : ∀ {x ci}, findDecl σ.decls x = some ci → findDecl P x = some ci := fun h => by
    obtain ⟨hm, rfl⟩ := findDecl_eq_some h; exact hsub _ hm
  obtain ⟨d, R, j, before, alts, body, rargs, -, hd, hiv, hR, -, -, -, -, hj, hbe, halts, hbody,
    hbdy, hrlen, -, -, hmin, -, hmaj⟩ := casesOn_shape hcs
  obtain ⟨lps₀, Is, Cs, Rs, orders, ⟨_, _, _, _, hIB⟩, hnd, hfd, hrec, hindB, hctorB⟩ :=
    ProgEnv.block henv η
  have hT : iv.name = (Is s).name := hindB _ _ hBT
  have hmemI : ∀ t, ConstantInfo.inductInfo (Is t) ∈ IndBlock.decls Is Cs Rs := fun t => by
    simp [IndBlock.decls, List.mem_ofFn]
  have hmemC : ∀ t c, ConstantInfo.ctorInfo (Cs t c) ∈ IndBlock.decls Is Cs Rs := fun t c => by
    simp only [IndBlock.decls, List.mem_append, List.mem_flatten, List.mem_ofFn]
    exact .inl (.inr ⟨_, ⟨t, rfl⟩, List.mem_ofFn.mpr ⟨c, rfl⟩⟩)
  have hmemR : ∀ t, ConstantInfo.recInfo (Rs t) ∈ IndBlock.decls Is Cs Rs := fun t => by
    simp [IndBlock.decls, List.mem_ofFn]
  have hfdI : ∀ t, findDecl P (Is t).name = some (.inductInfo (Is t)) := fun t => hfd _ (hmemI t)
  have hfdC : ∀ t c, findDecl P (Cs t c).name = some (.ctorInfo (Cs t c)) := fun t c =>
    hfd _ (hmemC t c)
  have hfdR : ∀ t, findDecl P (Rs t).name = some (.recInfo (Rs t)) := fun t => hfd _ (hmemR t)
  have hivs : iv = Is s := by
    have h1 := hP hiv
    rw [hT, hfdI s] at h1
    cases h1; rfl
  subst hivs
  have hRs : R = Rs s := by
    have h1 := hP hR
    rw [← (hIB.recr s).1, hfdR s] at h1
    cases h1; rfl
  subst hRs
  obtain ⟨-, -, hall, hInp, hIni, hIctors, -, -⟩ := hIB.ind s
  obtain ⟨hRname, -, -, -, -, hRall, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  have hnodupI : (List.ofFn fun t => (Is t).name).Nodup := by
    have h1 := hnd
    simp only [IndBlock.decls, List.map_append, List.map_ofFn] at h1
    exact (List.nodup_append.mp h1).2.1
  have hidx : (Rs s).all.idxOf (Is s).name = s.val := by
    rw [hRall, hall]
    have := hnodupI.idxOf_getElem s.val (by simp)
    simpa using this
  have hbefore : before = ((List.ofFn fun t => ι.nctors t).take s.val).sum := by
    rw [hidx, hRall, hall] at hbe
    refine blockCtorCount_sum (List.forall₂_take _ (forall₂_of_getElem? (by simp)
      fun j x y h1 h2 => ?_)) hbe
    rw [List.getElem?_ofFn] at h1 h2
    split at h1
    · rename_i hj
      simp only [hj, ↓reduceDIte, Option.some.injEq] at h2
      cases h1; cases h2
      intro it hit
      have := hP hit
      rw [hfdI ⟨j, hj⟩] at this
      cases this
      rw [(hIB.ind ⟨j, hj⟩).2.2.2.2.2.1, List.length_ofFn]
    · cases h1
  have hD : casesArity (Is s) = ι.nparams + 1 + ι.nindices s + 1 + ι.nctors s := by
    simp only [casesArity, casesMajor, hInp, hIni, hIctors, List.length_ofFn]
  have hcM : casesMajor (Is s) = ι.nparams + 1 + ι.nindices s := by
    simp only [casesMajor, hInp, hIni]
  have hrecrEnd : rargs.length = ι.recrEnd s := by
    rw [hrlen, hRnp, hRnm, hRmin, hRni]
    show _ = ι.nparams + ι.nsorts + Fin.sum ι.nctors + ι.nindices s + 1
    rw [fin_sum_eq]
  obtain ⟨ηc, hBc, htrv⟩ := ProgEnv.lookup_def henv (hP hd)
  obtain ⟨Θ, b, Γ', hdef, hb⟩ := trM_peel _ hbody htrv
  rw [hbdy] at hb
  obtain ⟨lsR, lR, mo, A, mins, hA, hmo', hw, hbeq, -⟩ := trM_recr_inv (hrec s) hrecrEnd hb
  refine ⟨_, ηc, orders, hBc, hcM, by omega, hctorB, lsR, lR,
    fun p => A (Metalean.IndSig.RecrBinder.param (s := s) p).resolve,
    fun t => A (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve, mins,
    fun i => A (Metalean.IndSig.RecrBinder.index i).resolve, ?_⟩
  intro ℓ n lsc x
  let σ₀ : Metalean.Subst ζ ℓ 0 n := Fin.elim0
  let g : Fin (casesArity (Is s)) → Metalean.Expr ζ ℓ n := fun j => x (Fin.natAdd 0 j)
  have hx : Fin.append σ₀ g = x := by
    funext v
    rw [append_elim0]
    show x _ = x v
    congr 1
    exact Fin.ext (by simp)
  constructor
  · intro hmlt
    have hδβ : E ⊢ (Metalean.Expr.const ηc lsc).appList (List.ofFn x) ⤳* b{lsc}.subst x := by
      refine (appList_whredS (E := E) (Relation.ReflTransGen.single
        (WHRed.delta (η := ηc) (ls := lsc))) _).trans ?_
      rw [hdef, ← Metalean.Expr.subst_closed _ σ₀,
        appList_eq_apps _ g (by simp) (fun j => by simp [g])]
      have := lams_beta (E := E) Θ b lsc σ₀ g
      rwa [hx] at this
    obtain ⟨a₀, ha₀, htr₀⟩ := hA (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve
    have hpos : ((Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve).val =
        (Is s).numParams + (Rs s).numMotives + (Rs s).numMinors + (Is s).numIndices := by
      simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_last, hInp, hRnm, hRmin, hIni,
        Metalean.IndSig.casesEnd, Metalean.IndSig.motivesEnd, fin_sum_eq]
    rw [hpos, hmaj] at ha₀
    cases ha₀
    have hfb := trM_bvar_inv htr₀
    rw [findB_pushLams_lt _ _ _ (by omega)] at hfb
    have hAmaj : ((A (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve){lsc}).subst x =
        x ⟨casesMajor (Is s), hmlt⟩ := by
      rw [← Option.some.inj hfb]
      show x _ = _
      congr 1
      exact Fin.ext (by simp; omega)
    rw [hbeq] at hδβ
    rw [← hAmaj]
    exact hδβ
  · intro k fds recFds fsT hlT hpermT hklt
    have hmo := (hIB.ctor s k).2.2.2.2.2.2.2
    have hmok : mo s k = orders s k := by
      have := hmo' s k
      simp only [List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.bind_some] at this
      exact (Option.some.inj this).symm
    have hw' := wrapCase_subst _ _ _ _ _ _ _ _ x (wrapCase_instL _ _ _ _ _ _ _ _ lsc (hw s k))
    rw [hmok] at hw'
    obtain ⟨ihs, hiota⟩ : ∃ ihs : Fin (ι.ctors s k).nrecFields → Metalean.Expr ζ ℓ n,
        E ⊢ (E.get η).block.iotaRhs η lsR{lsc} lR{lsc}
            (fun p => ((A (Metalean.IndSig.RecrBinder.param (s := s) p).resolve){lsc}).subst x)
            (fun t => ((A (Metalean.IndSig.RecrBinder.motive (s := s) t).resolve){lsc}).subst x)
            (fun t c => ((mins t c){lsc}).subst x) s k fds recFds ⤳*
          ((((A (Metalean.IndSig.RecrBinder.case (s := s) s k).resolve){lsc}).subst x).appList fsT).apps ihs := by
      rw [Metalean.Inductive.iotaRhs]
      exact ⟨_, ctorSat_iota hw' hmo _ hlT fds recFds hpermT _⟩
    refine hiota.trans ?_
    -- the canonical minor of constructor `k`
    obtain ⟨haltlen, haltf⟩ := ctorAlts_spec halts
    have hk' : k.val < alts.length := by rw [haltlen, hIctors, List.length_ofFn]; exact k.isLt
    obtain ⟨a₁, mb, ha₁, hpeel, hmb⟩ := hmin k.val hk'
    have hnfalt : altFields alts k.val = (ι.ctors s k).nfields + (ι.ctors s k).nrecFields := by
      obtain ⟨cv', h1, h2⟩ := haltf k.val (by rw [hIctors, List.length_ofFn]; exact k.isLt)
      rw [h2]
      have h3 := hP h1
      simp only [hIctors, List.getElem_ofFn] at h3
      rw [hfdC s k] at h3
      cases h3
      exact (hIB.ctor s k).2.2.2.2.2.1
    have hcanon : (Is s).numParams + (Rs s).numMotives + before + k.val =
        ι.nparams + ι.nsorts + ((List.ofFn fun t => ι.nctors t).take s.val).sum + k.val := by
      rw [hInp, hRnm, hbefore]
    rw [hcanon] at ha₁ hpeel hmb
    rw [hIB.minors s s k] at hpeel hmb
    rw [hnfalt] at hmb
    obtain ⟨a₁', ha₁', htr₁⟩ := hA (Metalean.IndSig.RecrBinder.case (s := s) s k).resolve
    have hpos₁ : ((Metalean.IndSig.RecrBinder.case (s := s) s k).resolve).val =
        ι.nparams + ι.nsorts + ((List.ofFn fun t => ι.nctors t).take s.val).sum + k.val := by
      simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_castAdd,
        Fin.val_natAdd, encodeSigma_val, Metalean.IndSig.motivesEnd]
      exact (Nat.add_assoc _ _ _).symm
    rw [hpos₁, ha₁] at ha₁'
    cases ha₁'
    generalize hL : (ι.ctors s k).nfields + 2 * (ι.ctors s k).nrecFields = L at hpeel hmb
    obtain rfl : L = (ι.ctors s k).nfields + (ι.ctors s k).nrecFields + (ι.ctors s k).nrecFields := by
      omega
    obtain ⟨Θ₂, b₂, Γ₂, hA₂, hb₂⟩ := trM_peel _ hpeel htr₁
    obtain ⟨as, rfl, haslen, hasf⟩ := isMinorBody_spec hmb
    have hns₂ : ¬ SpecialHead B (.bvar ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields +
        (ι.ctors s k).nrecFields + (casesArity (Is s) - 1 - (casesMajor (Is s) + 1 + k.val)))) := by
      rintro ⟨_, _, _, h1, -⟩; cases h1
    obtain ⟨h₂, as₂, hh₂, has₂, rfl⟩ := trM_spine_inv hns₂ as hb₂
    have hfb₂ := trM_bvar_inv hh₂
    rw [findB_pushLams_ge, findB_pushLams_lt _ _ _ (by omega)] at hfb₂
    rw [hA₂]
    let gT : Fin ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields) → Metalean.Expr ζ ℓ n :=
      fun j => fsT[j.val]'(by omega)
    rw [appList_eq_apps _ gT hlT (fun j => by simp [gT]), ← Metalean.Expr.apps_append]
    refine (lams_beta (E := E) Θ₂ _ lsc x (Fin.append gT ihs)).trans ?_
    rw [ML.Expr.instL_appList, subst_appList]
    have hh : (h₂{lsc}).subst (Fin.append x (Fin.append gT ihs)) = x ⟨casesMajor (Is s) + 1 + k.val, hklt⟩ := by
      simp only [Option.map_some, Option.some.injEq] at hfb₂
      rw [← hfb₂, Metalean.Expr.wkN_instL, Metalean.Expr.wkN_subst_append]
      show x _ = _
      congr 1
      exact Fin.ext (by simp; omega)
    have hl : List.map (fun t => t.subst (Fin.append x (Fin.append gT ihs)))
        (as₂.map (·{lsc})) = fsT := by
      apply List.ext_getElem
      · simp [← has₂.length_eq, haslen, hlT]
      · intro f h1 h2
        have hf : f < (ι.ctors s k).nfields + (ι.ctors s k).nrecFields := by
          simpa [← has₂.length_eq, haslen] using h1
        obtain ⟨y, hy, hty⟩ := forall₂_getElem? has₂ (hasf f hf)
        have hfy := trM_bvar_inv hty
        rw [findB_pushLams_lt _ _ _ (by omega)] at hfy
        simp only [List.getElem_map]
        rw [(List.getElem_of_getElem? hy).2, ← Option.some.inj hfy]
        show Fin.append x (Fin.append gT ihs) _ = _
        rw [append_val_right _ _ (by omega), append_val_left _ _ (by omega)]
        simp only [gT]
        congr 1
        omega
    exact hh ▸ hl ▸ .refl

end EraseProof.CasesWhred
