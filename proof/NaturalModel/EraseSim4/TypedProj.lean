import NaturalModel.EraseSim4.TypedRec
import NaturalModel.EraseSim3.Proj

/-!
# Projections in the typed relation

`crt_projRec` / `ort_projRec`: the lemmas `cr_projRec` / `or_projRec` (λ□'s `proj` against the
recursor encoding of Metalean's structure projection) in the typed relation: the structure is
related at `ind I ps`, the projection at the skeleton of the projected field. That the left
structure value is not `□` follows from the relation at `ind I ps`.
-/

namespace NaturalModel.EraseSim4

open EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

/-- **Projection against the recursor encoding**, typed (λ□ level). -/
theorem crt_projRec (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) {j : Nat}
    {p : ProjectionInfo} {nm na : BinderName} {ns : List BinderName} {d M : LBTerm}
    {ps fts : List TyC} {A : TyC} (hsig : T.sig p.indType ps 0 = some fts)
    (hfa : fts[p.fieldIdx]? = some A)
    (hi : p.fieldIdx < ns.length)
    (hcF : closedn 1 (structFix nm na p.indType p.paramCount ns) = true)
    (hcM : closedn 0 M = true) (hdM : CRT fl lenv T j (.ind p.indType ps) d M) :
    CRT fl lenv T j A (.proj p d)
      (.app (substl ([projMinor ns.length p.fieldIdx]) (structFix nm na p.indType p.paramCount ns)) M) := by
  intro i hi' r hr
  have hcP : closedn 0 (projMinor ns.length p.fieldIdx) = true := by
    unfold projMinor; rw [closedn_lams]; simp [closedn]; omega
  have hcm := inst_closed (σ := [projMinor ns.length p.fieldIdx]) (by simpa using hcP) rfl hcF
  unfold structFix caseFix at hr hcm
  rw [substl_fix1] at hr hcm
  simp only [substlK_lambda] at hr hcm
  obtain ⟨w, n₀, n₁, h₀, h₁, hn⟩ := lbevalN_fixApp_inv' (by simp [cunfoldFix]; rfl) hr
  obtain ⟨v, hd, hvw⟩ := hdM n₀ (by omega) w h₀
  have hw : LBEval fl lenv w w := h₀.toEval.idem
  have hcw : closedn 0 w = true := LBEval.closed hcl hfl h₀.toEval hcM
  simp only [fixSubst, List.length_singleton, List.range_one, List.reverse_singleton,
    List.map_singleton, substl_lambda] at h₁
  obtain ⟨n₂, hn₂, h₂⟩ := lbevalN_beta_inv hw h₁
  rw [csubst_substl1 hcw _ _ (by simpa using hcm),
    substl_substlK _ _ _ 2 rfl (by simp [hcw, hcm]) (by simpa using hcP),
    substl_case, substl_bvar_of (by simp [hcw, hcm, hcP]) rfl] at h₂
  cases h₂ with
  | @iota _ _ c args m₁ _ cdecl₀ _ br _ m₂ _ g₁ hpp hbr' hlen1 hlen2 g₂ =>
    have e := Test.LBEval.deterministic g₁.toEval hw
    subst e
    obtain ⟨c₀, fts', mdecl, idecl, cdecl, pl, pr, ls, rs, hsig', hlk, hfl₁, hpl, hpr, hls, hrs,
      rfl, hw', hcv, hrel⟩ := vrt_ind_inv hvw
    obtain ⟨-, rfl, rfl⟩ := mkApps_construct_inj hw'
    rw [substlB_eq, List.getElem?_map] at hbr'
    obtain ⟨⟨ns', b⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp hbr'
    obtain ⟨rfl, -⟩ : c = 0 ∧ True := by
      rcases c with _ | c
      · exact ⟨rfl, trivial⟩
      · simp at hb
    simp at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hsig] at hsig'; cases hsig'
    have hnp : mdecl.npars = p.paramCount := ctor_npars hpp mdecl idecl cdecl hlk
    have hprl := hpr.length_eq
    have hdr : (pr ++ rs).drop p.paramCount = rs := by rw [← hnp, ← hpl, hprl]; simp
    have cy : ∀ t ∈ rs, closedn 0 t = true ∧ LBEval fl lenv t t := by
      intro t ht
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ht
      have hc := hcv q ls[q] rs[q] (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hq)
      exact ⟨hc.2.1, hc.2.2.2⟩
    have hyl : rs.length = ns.length := by
      have := hlen2; rw [hdr] at this; exact this
    simp only [iotaRed] at g₂
    rw [hdr] at g₂
    rw [substl_substlK _ _ _ ns.length (by simp [hyl])
      (fun t ht => (cy t (List.mem_reverse.mp ht)).1) (by simp [hcw, hcm, hcP])] at g₂
    have hy := projBranch_val hyl hi cy (by simp [hcw, hcm, hcP]) rfl g₂
    have hfi : p.fieldIdx < ls.length := by omega
    have hx : ls[p.fieldIdx]? = some ls[p.fieldIdx] := List.getElem?_eq_getElem hfi
    have hcx := hcv _ _ _ hx hy
    have hcd : cdecl₀ = cdecl := by
      simp only [ctorIsPropParsDecl, hlk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpp
      exact hpp.2.2.symm
    subst hcd
    refine ⟨ls[p.fieldIdx], .proj hfl hd hpp (by simp; omega) ?_ hcx.2.2.1,
      vrt_mono (hrel _ _ _ _ hfa hx hy) (by omega)⟩
    rw [List.getElem?_append_right (by omega)]
    rw [show p.paramCount + p.fieldIdx - pl.length = p.fieldIdx by omega]
    exact hx
  | iotaSing _ g₁ _ _ _ =>
    have e := Test.LBEval.deterministic g₁.toEval hw
    subst e
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw', _⟩ := vrt_ind_inv hvw
    exact absurd hw'.symm (mkApps_construct_ne_box _)
  | atom h => simp [lbAtom] at h

/-- **Projection against the recursor encoding**, typed, on open terms. -/
theorem ort_projRec (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Γ : List TyC} {p : ProjectionInfo} {nm na : BinderName} {ns : List BinderName} {e m : LBTerm}
    {ps fts : List TyC} {A : TyC} (hsig : T.sig p.indType ps 0 = some fts)
    (hfa : fts[p.fieldIdx]? = some A) (hi : p.fieldIdx < ns.length)
    (hcF : closedn 1 (structFix nm na p.indType p.paramCount ns) = true)
    (hem : ORT fl lenv T Γ (.ind p.indType ps) e m) :
    ORT fl lenv T Γ A (.proj p e)
      (recApps 0 ([projMinor ns.length p.fieldIdx])
        (.app (structFix nm na p.indType p.paramCount ns) (lbLift 1 0 m))) := by
  have hcP : closedn 0 (projMinor ns.length p.fieldIdx) = true := by
    unfold projMinor; rw [closedn_lams]; simp [closedn]; omega
  refine ⟨by simpa [closedn] using hem.1, ?_, fun k σl σr hσ i hi' r hr => ?_⟩
  · simp only [recApps, closedn, Bool.and_eq_true, lbLift_zero]
    refine ⟨⟨TargetLift.closedn_mono _ _ _ hcF (by omega), ?_⟩, TargetLift.closedn_mono _ _ _ hcP (by omega)⟩
    have := TargetLift.closedn_lbLift 1 m Γ.length 0 hem.2.1 (Nat.zero_le _)
    simpa [Nat.add_comm] using this
  obtain ⟨cl, cr⟩ := srt_closed hσ
  have hcM : closedn 0 (substl σr m) = true := inst_closed cr hσ.2.1 hem.2.1
  simp only [recApps, lbLift_zero, substl_app, substl_lambda, substl_closed _ _ hcP] at hr
  rw [show substl1 σr (.app (structFix nm na p.indType p.paramCount ns) (lbLift 1 0 m)) =
      .app (structFix nm na p.indType p.paramCount ns) (lbLift 1 0 (substl σr m)) from by
    show substlK 1 σr (.app _ _) = _
    rw [substlK_app, substlK_closed 1 σr _ hcF, substlK1_lift σr m cr]] at hr
  have hPe : LBEval fl lenv (projMinor ns.length p.fieldIdx) (projMinor ns.length p.fieldIdx) := by
    obtain ⟨n', hn'⟩ : ∃ n', ns.length = n' + 1 := ⟨ns.length - 1, by omega⟩
    unfold projMinor; rw [hn', lams_succ]; exact lbeval_lambda_self _ _
  obtain ⟨n, hn, h⟩ := lbevalN_beta_inv hPe hr
  simp only [csubst, csubst_lift1] at h
  obtain ⟨x, hx, hrel⟩ := crt_projRec hcl hfl hsig hfa hi hcF hcM (hem.2.2 k σl σr hσ) n (by omega) r h
  rw [substl_proj]
  exact ⟨x, hx, vrt_mono hrel (by omega)⟩

end NaturalModel.EraseSim4
