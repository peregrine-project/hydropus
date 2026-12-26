import LcnfProof.Init.FunCases
import LcnfProof.Init.CloRet

/-!
# `cases` and `⊥` concluding `FSemT`

`fchkRT` (`Init/FunChkRT.lean`) synthesises the run-time type at which code returns and concludes
`FSemT` (`Init/CloRet.lean`). Its `cases` case needs `fsem_casesR` (`Init/FunCases.lean`) with
every alternative related by `FSemT` at one type `t`: `fsem_casesRT`. `⊥` against a kernel term
without a value satisfies `FSemT` at every `t`: `fsemT_noVal`.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Init.FunCasesT

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloVar LcnfProof.Init.FunParam
  LcnfProof.Init.CloRet

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- **`⊥` at every type**: a kernel term without a value (`noValHead`) is related to every code. -/
theorem fsemT_noVal {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {t : FTy} {e : Expr} {c : Code .pure}
    (h : noValHead σ 4 e = true) : FSemT σ C P H Φ N R t e c := by
  intro θ ρ B v _ _ _ _ _ _ _ hev
  exact absurd hev (noValHead_sound h _ v)

/-- **`cases` concluding `FSemT`** (`fsem_casesR` with `FSemT`): every alternative related at
the type `t` the alternatives agree on (no alternative returning the discriminant: its value is
data, not a result at `t`). Counterpart: CertiRocq's `Ecase_correct`
(`LambdaANF/closure_conversion_correct.v:590`), the alternatives related at the result's
relation. -/
theorem fsem_casesRT {P : Prog} (hwf : CtorsWF σ) (_hN : NatOK σ P) {H : Nat → Prop}
    {Φ : List (FVarId × FTy × Expr)} {N : List FVarId} {R : RCtx} {t : FTy}
    {c : Name} {dv : DefinitionVal} {us : List Level} {iv : InductiveVal} {as : List Expr}
    {x : FVarId} {cs : Cases .pure}
    (hdef : findDecl σ.decls c = some (.defnInfo dv)) (hcs : σ.casesOn? c = some iv)
    (hlen : as.length = casesArity iv) (hnat : iv.name ≠ ``Nat) (hprop : σ.propInd iv.name = false)
    (hsort : ∀ l, casesSortLevel iv us = some l → EvidentZero l = false)
    (hm : as[casesMajor iv]? = some (.fvar x)) (hdx : cs.discr = x) (hx : x ∉ dom Φ)
    (halts : ∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
      k ≠ ``Nat.zero ∧ k ≠ ``Nat.succ ∧ P.ctor? k = some (cv.numParams, cv.numFields) ∧
      ∃ minor ps code, as[casesMajor iv + 1 + cv.cidx]? = some minor ∧
        altFor cs.alts.toList k = some (ps, code) ∧ ps.length = cv.numFields ∧ ps.Nodup ∧
        cv.numFields ≤ lamArity minor ∧ (∀ y ∈ ps, fvOcc y minor = false))
    (hcode : ∀ k cv minor ps code, findDecl σ.decls k = some (.ctorInfo cv) →
      cv.induct = iv.name → as[casesMajor iv + 1 + cv.cidx]? = some minor →
      altFor cs.alts.toList k = some (ps, code) →
      FSemT σ C P H Φ N (R.ext (.fvar x) ps) t (betaN minor (ps.map .fvar)) code) :
    FSemT σ C P H Φ N R t (mkAppN (.const c us) as.toArray) (.cases cs) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  let θ0 := phiSubst Φ ++ θ
  rw [substF_mkAppN, substF_const] at hev
  obtain ⟨m', mv, i, fs, alt, hm', hmv, ⟨k, us', cv, ps0, hk, hind, hidx, hpl, hfl, hmvE⟩,
    halt, hv⟩ := srcEval_cases_inv hdef hcs (by rw [List.length_map]; exact hlen) hnat hsort hev
  rw [List.getElem?_map, hm] at hm'; cases hm'
  have hx0 : substF θ0 0 (.fvar x) = substF θ 0 (.fvar x) :=
    substF_ext _ 0 fun q hq => by
      have : x = q := by simpa [fvOcc] using hq
      subst this; exact sfind_phi_data hx
  rw [hx0] at hmv
  -- the discriminant: bound in `θ`, its value the major's
  obtain ⟨b, hb⟩ : ∃ b, sfind θ x = some b := by
    cases hb : sfind θ x with
    | none => rw [substF_fvar_none hb] at hmv; exact (srcEval_fvar_inv hmv).elim
    | some b => exact ⟨b, rfl⟩
  rw [substF_fvar_some hb] at hmv
  obtain ⟨hrb, w, hw, hvw⟩ := hsr x b hb
  have hmvb : mv = b := by cases hrb with | mk _ hfix _ => exact hfix mv hmv
  subst hmvb
  obtain ⟨h0, h1, hpc, minor, ps, code, hminor, haltf, hpsl, hnd, hlam, hocc⟩ := halts k cv hk hind
  subst hidx hmvE
  rw [List.getElem?_map, hminor] at halt; cases halt
  have hcode1 := hcode k cv minor ps code hk hind hminor haltf
  obtain ⟨ws, rfl, hvl⟩ := vrel_ctor_inv hwf hk h0 h1 (hind ▸ hprop) hvw
  have hres : ∀ a ∈ ps0 ++ fs, SimIota.Res σ C a := by
    cases hrb with
    | mk _ _ hargs => exact hargs k us' cv (ps0 ++ fs) hk rfl
  have hvf : VRelL σ fs (ws.drop cv.numParams) := by
    have := VRelL.drop (as := ps0) hvl; rwa [hpl] at this
  let θ' : List (FVarId × Expr) := (ps.zip fs).reverse ++ θ
  let ρ' : Env := bindParams ρ ps (ws.drop cv.numParams)
  have hθp : ∀ (j : Nat) q f, ps[j]? = some q → fs[j]? = some f → sfind θ' q = some f :=
    fun j q f hq hf => lk_bind_mem ps fs θ hnd j q f hq hf
  have hθn : ∀ q, q ∉ ps → sfind θ' q = sfind θ q := fun q hq => lk_bind_notin ps fs θ hq
  have hρn : ∀ q, q ∉ ps → ρ'.find? q = ρ.find? q := fun q hq => lk_bind_notin ps _ ρ hq
  have hfr' := hfr.letFresh (by intro _ _ _ h; cases h)
  cases hfr' with
  | cases hfresh hfa =>
    have hpsΦ : ∀ y ∈ ps, y ∉ dom Φ := fun y hy => hΦ.bound (hfresh k ps code haltf y hy)
    have hsr' : SubstRel σ C θ' ρ' := by
      intro q a hq
      by_cases hqp : q ∈ ps
      · obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hqp
        have hfj : j < fs.length := by rw [hfl, ← hpsl]; exact hj
        have ha : a = fs[j] := by
          rw [hθp j q fs[j] (by rw [← hjq]; simp [hj]) (by simp [hfj])] at hq
          cases hq; rfl
        subst ha
        obtain ⟨wj, hwj, hvj⟩ := VRelL.getElem? hvf (k := j) (a := fs[j]) (by simp [hfj])
        refine ⟨hres _ (by simp [List.getElem_mem]), wj, ?_, hvj⟩
        exact lk_bind_mem ps _ ρ hnd j q wj (by rw [← hjq]; simp [hj]) hwj
      · rw [hθn q hqp] at hq
        obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
        exact ⟨hr, w', by rw [hρn q hqp]; exact hw', hv'⟩
    have hsz' : SzOK (R.ext (.fvar x) ps) θ' B :=
      hsz.ext hsr (hfresh k ps code haltf) hnd (by rw [hpsl, hfl]) hb
        (fun f hf => Total.vsz_lt_mkAppN _ (List.mem_append_right _ hf))
    -- the kernel side of the alternative
    have hfix : ∀ f ∈ fs, SimIota.Fixed σ C f := by
      intro f hf
      cases hres f (by simp [hf]) with
      | mk _ hfx _ => exact hfx
    have hv1 := srcEval_betaN fs
      (by rw [hfl]; exact Nat.le_trans hlam (lamArity_substF θ0 minor 0)) hfix v hv
    have hθp' : ∀ (j : Nat) q f, ps[j]? = some q → fs[j]? = some f →
        sfind (phiSubst Φ ++ θ') q = some f := by
      intro j q f hq hf
      rw [sfind_phi_data (hpsΦ q (List.mem_of_getElem? hq))]
      exact hθp j q f hq hf
    have hext : substF θ0 0 minor = substF (phiSubst Φ ++ θ') 0 minor :=
      substF_ext minor 0 fun q hq => by
        have hqp : q ∉ ps := fun hm => by rw [hocc q hm] at hq; cases hq
        by_cases hqΦ : q ∈ dom Φ
        · simp only [θ0, θ']
          unfold sfind
          rw [List.find?_append, List.find?_append]
          have : (phiSubst Φ).find? (·.1 == q) ≠ none := by
            intro hn
            rw [List.find?_eq_none] at hn
            simp only [dom, List.mem_map] at hqΦ
            obtain ⟨z, hz, rfl⟩ := hqΦ
            exact hn (z.1, z.2.2) (by simp [phiSubst]; exact ⟨z.2.1, hz⟩) (by simp)
          cases h : (phiSubst Φ).find? (·.1 == q) with
          | none => exact absurd h this
          | some _ => rfl
        · rw [sfind_phi_data hqΦ, sfind_phi_data hqΦ, hθn q hqp]
    rw [hext, ← substF_betaN minor ps fs (by rw [hpsl, hfl]) (by rw [hpsl]; exact hlam) hθp']
      at hv1
    obtain ⟨n, w', hrun, hkv, hv'⟩ := hcode1 θ' ρ' B v
      (hne.bindParams (hfresh k ps code haltf) _)
      (by rw [RCtx.ext_ty]; exact hty.bindParams (hfresh k ps code haltf) _) hsr' hsz' hH
      (hΦ.bindParams (hfresh k ps code haltf) _) (Or.inl (hfa k ps code haltf _)) hv1
    have hfind : ρ.find? cs.discr = some (.ctor k ws) := by rw [hdx]; exact hw
    refine ⟨n + 1, w', ?_, hkv, hv'⟩
    simp only [evalCode, hfind, haltf, hpc]
    rw [evalCode_cases_bind]
    exact hrun


end LcnfProof.Init.FunCasesT
