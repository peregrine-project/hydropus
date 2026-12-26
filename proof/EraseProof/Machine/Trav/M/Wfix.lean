import EraseProof.Machine.Trav.M.WfInput
import EraseProof.Machine.Trav.M.AxNoBody
import LcnfProof.PassB5.ErasesWfix

/-!
# Erasures at `.machine` satisfy `LcnfProof.LBEnv.G0.wfix`

`ErasesM.wfix0`: every λ□ term that `ErasesM` relates to a Lean term satisfies the condition `wfix`
on fixpoints; the `.machine` rules (literals, `Nat.zero`, `Nat.succ`, `casesNat`, `natRec`) build no
fixpoint. `wfix0_of_erasesDeclM`: so does the body of an erased declaration.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec (ErasesM ErasesDepsM ErasesAltM ErasesDeclM casesNatT app2K)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open LcnfProof.LBEnv.G0

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EraseProof.EvalEnv}
  {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}

/-- **Every erasure at `.machine` satisfies the relaxed condition `LcnfProof.LBEnv.G0.wfix`**. -/
theorem ErasesM.wfix0 {e : Lean.Expr} {tb : LBTerm} (h : ErasesM E B lps σ Γ Δ e tb) :
    wfix tb = true := by
  refine ErasesM.rec (motive_1 := fun _ _ _ tb _ => wfix tb = true)
    (motive_2 := fun _ _ _ _ br _ => wfix br.2 = true)
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litSmall ?litBig ?litVal ?natZero ?natSucc ?casesNat ?natRec ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro h
  case bvar | fvar | const | fixVar | box | litSmall | natZero => intros; rfl
  case constFix =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih
    simp only [wfix, wfixD, beq_self_eq_true, Bool.true_or, Bool.true_and, Bool.and_true]
    exact wfix_toBvar _ 0 _ ih
  case lam => intro _ _ _ _ _ _ _ _ _ _ _ _ ih; simpa [wfix] using ih
  case letE =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihv ihb
    simp only [wfix, Bool.and_eq_true]
    exact ⟨ihv, ihb⟩
  case app =>
    intro _ _ _ _ _ _ _ _ _ _ ihf iha
    simp only [wfix, Bool.and_eq_true]
    exact ⟨ihf, iha⟩
  case ctor =>
    intro _ _ _ _ _ _ _ as as' _ _ _ _ _ hlen _ ih
    exact wfix_mkApps_of rfl (forall_mem_of_getElem' hlen ih)
  case cases =>
    intro _ iv _ _ _ _ _ maj _ pre alts extra brs _ _ _ _ _ _ _ hlalts _ hlbrs hcf _ hlex _ ihm iha ihe
    refine wfix_mkApps_of ?_ (forall_mem_of_getElem' hlex ihe)
    simp only [wfix, Bool.and_eq_true]
    refine ⟨ihm, ?_⟩
    rw [wfixB_iff]
    refine List.all_eq_true.mpr fun br hbr => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hbr
    have hia : i < alts.length := hlbrs ▸ hi
    have hic : i < iv.ctors.length := hlalts ▸ hia
    obtain ⟨kf, hkf⟩ := Option.isSome_iff_exists.1 (hcf i _ (List.getElem?_eq_getElem hic))
    exact iha i _ _ _ kf (List.getElem?_eq_getElem hic) (List.getElem?_eq_getElem hia)
      (List.getElem?_eq_getElem hi) hkf
  case casesReduced =>
    intro _ _ _ _ _ _ _ alt _ _ _ _ extra extra' _ _ _ _ _ _ _ hlex _ iha ihe
    refine wfix_mkApps_of iha fun a ha => ?_
    rcases List.mem_append.1 ha with ha | ha
    · rw [List.eq_of_mem_replicate ha]; rfl
    · exact forall_mem_of_getElem' hlex ihe a ha
  case eta => intro _ _ _ _ _ _ _ _ _ _ ih; exact ih
  case quotMk =>
    intros; rename_i hlex _ iha ihe
    exact wfix_mkApps_of iha (forall_mem_of_getElem' hlex ihe)
  case quotLift =>
    intros; rename_i hlex _ ihf ihq ihe
    refine wfix_mkApps_of ihf fun x hx => ?_
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ihq
    · exact forall_mem_of_getElem' hlex ihe x hx
  case recLet =>
    intro _ rv _ minors F _ _ _ maj maj' _ _ _ _ _ mins' is' _ _ _ hF _ _ hmins _ hlm _ hli _ _ hle _
      ihmin ihis ihmaj ihext
    refine wfix_mkApps_of ?_ (forall_mem_of_getElem' hle ihext)
    refine wfix_recLets 0 _ _ (fun p hp => ?_) ?_
    · exact forall_mem_of_getElem' hlm ihmin p.1 (List.of_mem_zip hp).1
    · refine wfix_mkApps_of (wfix_of_recFixOf hF) fun a ha => ?_
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
      refine wfix_lbLift _ 0 a₀ ?_
      rcases List.mem_append.1 ha₀ with h | h
      · exact forall_mem_of_getElem' hli ihis a₀ h
      · rw [List.mem_singleton.1 h]; exact ihmaj
  case recFix =>
    intro _ rv _ minors F _ _ _ maj _ _ _ _ _ _ ws _ _ _ _ hF _ _ hmins _ hlw _ hws hli _ _ hle _
      ihmin ihis ihmaj ihext
    refine wfix_mkApps_of ?_ fun a ha => ?_
    · refine wfix_substl _ (fun w hw => ?_) _ (wfix_of_recFixOf hF)
      exact forall_mem_of_getElem' hlw ihmin w (List.mem_reverse.mp hw)
    · rcases List.mem_append.1 ha with ha | ha
      · rcases List.mem_append.1 ha with ha | ha
        · exact forall_mem_of_getElem' hli ihis a ha
        · rw [List.mem_singleton.1 ha]; exact ihmaj
      · exact forall_mem_of_getElem' hle ihext a ha
  case proj => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih; simpa [wfix] using ih
  case litBig => intros; rename_i ih; exact ih
  case litVal =>
    intro _ _ _ k
    unfold enc
    split
    · rfl
    · simp only [limbVal, wfix]
      exact wfix_mkApps_of rfl fun a ha => by
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
        rfl
  case natSucc =>
    intros; rename_i ih
    simp only [app2K, AsmNat.primN, wfix, Bool.and_eq_true]
    exact ⟨⟨trivial, ih⟩, trivial⟩
  case casesNat =>
    intros; rename_i hlen _ ihd ihz ihs ihex
    refine wfix_mkApps_of ?_ (forall_mem_of_getElem' hlen ihex)
    simp only [casesNatT, app2K, AsmNat.primN, wfix, wfixB, Bool.and_eq_true, Bool.and_true]
    exact ⟨ihd, trivial, wfix_lbLift _ _ _ ihs, wfix_lbLift _ _ _ ihz⟩
  case natRec =>
    intros; rename_i hlen _ ih
    exact wfix_mkApps_of rfl (forall_mem_of_getElem' hlen ih)
  case mdata => intros; rename_i ih; exact ih
  case done => intros; rename_i ih; exact ih
  case alam => intros; rename_i ih; exact ih
  case intro => intros; rename_i ih; exact ih

/-- An erased declaration body satisfies the relaxed `wfix`. -/
theorem wfix0_of_erasesDeclM {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {σ : EvalEnv} {ci : ConstantInfo} {cb : ConstantBody} {b : LBTerm}
    (h : ErasesDeclM E B σ ci cb) (hb : cb.cst_body = some b) : LcnfProof.LBEnv.G0.wfix b = true := by
  unfold ErasesDeclM at h
  split at h
  · rw [h] at hb; cases hb
  · rcases h with ⟨-, h⟩ | ⟨-, -, b', h1, h2⟩ | ⟨-, pre, x, b', t, -, h1, -, -, -, h2, -, -⟩
    · rw [h] at hb; cases hb
    · rw [h1] at hb; cases hb
      exact ErasesM.wfix0 h2
    · rw [h1] at hb; cases hb
      simp only [LcnfProof.LBEnv.G0.wfix, LcnfProof.LBEnv.G0.wfixD, beq_self_eq_true, Bool.true_or, Bool.true_and, Bool.and_true]
      exact LcnfProof.LBEnv.G0.wfix_toBvar _ 0 _ (ErasesM.wfix0 h2)

theorem lookupInd_ne_of_lookupConstM {lenv : GlobalDeclarations} {kn : Kername} {cb : ConstantBody}
    {j : Nat} (h : lookupConst lenv kn = some cb) : lookupInd lenv ⟨kn, j⟩ = none := by
  unfold lookupConst at h
  unfold lookupInd
  split at h
  · rename_i k cb' hf
    simp only at hf ⊢
    rw [hf]
  · cases h

/-- **A λ□ environment with the `.machine` invariant satisfies the relaxed `wfix`** (`lenvWfix0_of_stateOK`). -/
theorem lenvWfix0_of_stateOKM {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {σ : EvalEnv} {st : ErasureState} (hok : StateOKM E B σ st) : LcnfProof.LBEnv.G0.LenvWfix st.gdecls := by
  intro kn cb body hl hb
  -- the entry that `lookupConst` finds
  have hl' := hl
  unfold lookupConst at hl'
  split at hl'
  · rename_i k cb' hf
    cases hl'
    have hk0 := _root_.List.find?_some hf
    have hk : k = kn := eq_of_beq hk0
    subst hk
    have hm := List.mem_of_find?_eq_some hf
    rcases hok.entries _ hm with ⟨c, hc⟩ | ⟨T, r, hT, hr⟩
    · obtain ⟨-, ci, cb2, -, -, hl2, hd, -⟩ := hok.registered c _ hc
      rw [hl] at hl2
      cases hl2
      exact wfix0_of_erasesDeclM hd hb
    · exfalso
      obtain ⟨hid, hEI, -⟩ := hok.inductives T r hT
      obtain ⟨iv, hiv, hall⟩ := hEI
      unfold IndIdOf at hid
      rw [hiv] at hid
      simp only [Option.map_eq_some_iff] at hid
      obtain ⟨j, hj, hr1⟩ := hid
      have hne : iv.all ≠ [] := by
        intro h0; rw [h0] at hj; simp at hj
      obtain ⟨n0, hn0⟩ : ∃ n0, iv.all[0]? = some n0 := by
        cases hA : iv.all with
        | nil => exact absurd hA hne
        | cons a _ => exact ⟨a, rfl⟩
      obtain ⟨_, mib, ob, -, hli, -⟩ := hall 0 n0 hn0
      have hkn : blockKername iv = r.1.mutualBlockName := by rw [← hr1]
      rw [hkn, hr] at hli
      rw [lookupInd_ne_of_lookupConstM hl] at hli
      cases hli
  · cases hl'

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

open Steps TravFrame in
/-- **`WfLB.wfix` and `WfLB.lenvWfix` of `erasePureD`'s output at `.machine`**, on the fragment of
`erasePureD_erasesM_fragZ`. -/
theorem erasePureD_wfix_fragZ
    (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls) (hM : MutEnvM E B P decls view cfg Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hm : cfg.nat = .machine) (hF : FragZM decls Q)
    (hC : FragCasesM Q) (hL : FragLetM decls cfg Q)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    {lps : List Name} {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : LBTerm}
    {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv (some tb), inl)) :
    LcnfProof.LBEnv.G0.wfix tb = true ∧ LcnfProof.LBEnv.G0.LenvWfix lenv := by
  obtain ⟨lenv', tb', hp, her, -, -⟩ :=
    erasePureD_erasesM_fragZ hG hdc hM hD hm hF hC hL hsplit hax hsc hcE hQ he hty hrun
  cases hp
  obtain ⟨st, hok, hst⟩ := erasePureD_stateM_of_stepsM (stepsM_ofZ hG hdc hM hD hm hF hC hL hsplit) hG
    (fun _ _ _ hd => (declare_okM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
      hG.sub hM.inj rfl hG.irr hG.phase hG.bn hax StateOKM.empty ⟨_, _, hd⟩).1)
    hsc hcE hQ he hty hrun
  rw [← hst]
  exact ⟨ErasesM.wfix0 her, lenvWfix0_of_stateOKM hok⟩


open Steps TravFrame Pipeline.Spec in
/-- **`erasePureD_erasesM_statement'` on the fragment, every conjunct but three fields of `WfLB`**
(`sat`, `satL`, `noLimbs`): `erasePureD_fragZ_all` with `input`, `wfix`, `lenvWfix`. -/
theorem erasePureD_fragZ_wf
    (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls) (hM : MutEnvM E B P decls view cfg Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hm : cfg.nat = .machine) (hF : FragZM decls Q)
    (hC : FragCasesM Q) (hL : FragLetM decls cfg Q)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hpa : cfg.extern = .preferAxiom)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdec : ∃ iv, findDecl decls ``Decidable = some (.inductInfo iv))
    (hdd : DecDeclM (evalEnvOf view cfg decls)) (hN : NatOpsAxM (evalEnvOf view cfg decls))
    {lps : List Name} {e : Lean.Expr} {p : Program} {inl : List Kername}
    {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesM E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv ∧
      MachineLenv E B (evalEnvOf view cfg decls) lenv ∧ closedn 0 tb = true ∧
      NaturalModel.LBEvalFuel.BodiesClosed lenv ∧ LcnfProof.LBEnv.G0.N.AxNoBody lenv ∧
      LcnfProof.PassB.N.inputCheck lenv tb = true ∧ LcnfProof.LBEnv.G0.wfix tb = true ∧
      LcnfProof.LBEnv.G0.LenvWfix lenv ∧
      LcnfProof.LBEnv.G0.N.AxResOK lenv := by
  obtain ⟨lenv, tb, rfl, her, hdeps, hcl, hml, hc0, hbc, hanb, har⟩ :=
    erasePureD_fragZ_all hG hdc hM hD hm hF hC hL hsplit hax hpa hirr hbd hnpB hdec hdd hN hsc hcE hQ he hty
      hrun
  obtain ⟨hw, hlw⟩ := erasePureD_wfix_fragZ hG hdc hM hD hm hF hC hL hsplit hax hsc hcE hQ he hty hrun
  exact ⟨lenv, tb, rfl, her, hdeps, hcl, hml, hc0, hbc, hanb,
    erasePureD_input_fragZ hG hdc hM hD hm hF hC hL hsplit hax hsc hcE hQ he hty hrun, hw, hlw, har⟩

end

end EraseProof.Machine.Trav.M
