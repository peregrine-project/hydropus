import EraseProof.Machine.Trav.M.Spec
import EraseProof.Relation.Abstract
import EraseProof.Machine.FixSubstM

/-!
# Closing an opened binder at `.machine`

`ErasesM.absN`, `ErasesM.abstract`: abstracting a free variable on both sides keeps the erasure
`ErasesM`, with the cases of the `.machine` rules (`litSmall`, `litBig`, `litVal`, `natZero`,
`natSucc`, `casesNat`, `natRec`). The `lam` and `letE` steps of the `.machine` induction use it.

Counterpart: none in MetaRocq.
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesAltM casesNatT app2K)

namespace EraseProof.Machine.Trav.M

open AbsFV

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

theorem toBvar_casesNatT (x : FVarId) (d : Nat) (nn : BinderName) (a z s : LBTerm) :
    _root_.toBvar x d (casesNatT nn a (lbLift 1 0 z) (lbLift 1 0 s)) =
      casesNatT nn (_root_.toBvar x d a) (lbLift 1 0 (_root_.toBvar x d z))
        (lbLift 1 0 (_root_.toBvar x d s)) := by
  simp [casesNatT, _root_.toBvar, _root_.toBvarAlts, app2K, AsmNat.primN,
    TargetLift.toBvar_lbLift x 1 _ d 0 (Nat.zero_le _)]

/-- Abstracting `x` into the bound variable `d` on both sides keeps the erasure `ErasesM`. -/
theorem ErasesM.absN {σ : EvalEnv} (x : FVarId)
    (hty : ∀ c ci, findDecl σ.decls c = some ci → LBV 0 ci.type ∧ FVarsIn (fun _ => False) ci.type)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {tb : LBTerm} (h : ErasesM E B lps σ Γ Δ e tb) :
    ∀ (d : Nat) (Δ₁ : MLCtx ζ lps.length n), Rel x d Δ Δ₁ → FixRel x Δ Δ₁ →
      closedn d tb = true → ErasesM E B lps σ Γ Δ₁ (absFV x d e) (_root_.toBvar x d tb) := by
  have mem : ∀ {l : List Lean.Expr} {i : Nat} {y : Lean.Expr}, l[i]? = some y → y ∈ l :=
    fun h => List.mem_of_getElem? h
  have gmap : ∀ {d : Nat} {l : List Lean.Expr} {i : Nat} {y : Lean.Expr},
      (l.map (absFV x d))[i]? = some y → ∃ y₀, l[i]? = some y₀ ∧ absFV x d y₀ = y := fun h => by
    simpa only [List.getElem?_map, Option.map_eq_some_iff] using h
  have gmapB : ∀ {d : Nat} {l : List LBTerm} {i : Nat} {y : LBTerm},
      (l.map (_root_.toBvar x d))[i]? = some y → ∃ y₀, l[i]? = some y₀ ∧ _root_.toBvar x d y₀ = y :=
    fun h => by simpa only [List.getElem?_map, Option.map_eq_some_iff] using h
  have spine : ∀ (d : Nat) (c : Name) (us : List Level) (as : List Lean.Expr),
      absFV x d (mkAppN (.const c us) as.toArray) =
        mkAppN (.const c us) (as.map (absFV x d)).toArray := by
    intro d c us as
    rw [mkAppN_toArray, absFV_foldl, ← mkAppN_toArray]; rfl
  refine ErasesM.rec
    (motive_1 := fun Γ Δ e tb _ => ∀ (d : Nat) Δ₁, Rel x d Δ Δ₁ → FixRel x Δ Δ₁ →
      closedn d tb = true → ErasesM E B lps σ Γ Δ₁ (absFV x d e) (_root_.toBvar x d tb))
    (motive_2 := fun Γ Δ k e br _ => ∀ (d : Nat) Δ₁, Rel x d Δ Δ₁ → FixRel x Δ Δ₁ →
      closedn (d + br.1.length) br.2 = true →
      ErasesAltM E B lps σ Γ Δ₁ k (absFV x d e) (br.1, _root_.toBvar x (d + br.1.length) br.2))
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litSmall ?litBig ?litVal ?natZero ?natSucc ?casesNat ?natRec ?quotMk ?quotLift ?recLet ?recFix
    ?mdata ?box ?done ?alam ?intro h
  case bvar =>
    intro _ _ _ i d Δ₁ _ _ hcl
    simp only [closedn, decide_eq_true_eq] at hcl
    simp only [absFV, _root_.toBvar, hcl, ↓reduceIte]
    exact .bvar
  case fvar =>
    intro _ _ _ y d Δ₁ _ _ _
    simp only [absFV, _root_.toBvar]
    split
    · exact .bvar
    · exact .fvar
  case lam =>
    intro _ _ _ _ _ _ _ _ _ hA hAt _ ih d Δ₁ W hN hcl
    simp only [absFV, _root_.toBvar]
    exact .lam (TrM.absN hA W) hAt (ih (d + 1) _ W.pushLam hN.pushLam hcl)
  case letE =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hvt _ _ ihv ihb d Δ₁ W hN hcl
    simp only [closedn, Bool.and_eq_true] at hcl
    simp only [absFV, _root_.toBvar]
    exact .letE (TrM.absN hv W) hvt (ihv d _ W hN hcl.1) (ihb (d + 1) _ (W.cons _) (hN.cons _) hcl.2)
  case app =>
    intro f _ _ _ _ _ _ hns _ _ ihf iha d Δ₁ W hN hcl
    simp only [closedn, Bool.and_eq_true] at hcl
    simp only [absFV, _root_.toBvar]
    refine .app (fun ⟨c, us, hc, hs⟩ => hns ⟨c, us, ?_, hs⟩) (ihf d _ W hN hcl.1) (iha d _ W hN hcl.2)
    rw [absFV_getAppFn] at hc
    exact absFV_eq_const hc
  case const =>
    intro _ _ _ _ _ hat hsa hnr d Δ₁ _ _ _
    simp only [absFV, _root_.toBvar]
    exact .const hat hsa hnr
  case fixVar =>
    intro _ _ _ _ _ y _ hat hT hF d Δ₁ W hN _
    simp only [absFV, _root_.toBvar]
    split
    · rename_i hy
      rw [(fvarId_beq_iff y x).mp hy, hN.1] at hF
      cases hF
    · exact .fixVar hat (TrM.absN hT W) (hN.2 y _ hF)
  case constFix =>
    intro _ _ _ _ _ _ _ _ _ _ hci hdef hcas hat hax hpre hca hp ht hb hcl' hfv _ d Δ₁ _ _ _
    simp only [absFV]
    rw [TargetLift.toBvar_noFVar x _ d (by simp [hasFVar, hasFVarD, hfv x])]
    exact .constFix hci hdef hcas hat hax hpre hca hp ht hb hcl' hfv
  case ctor =>
    intro _ _ _ _ _ _ _ as _ hcv hnn hnp hid hle hlen _ ih d Δ₁ W hN hcl
    rw [closedn_mkApps] at hcl
    rw [spine, toBvar_mkApps]
    have hc0 : ∀ iid i, _root_.toBvar x d (.construct iid i List.nil) = .construct iid i List.nil :=
      fun _ _ => rfl
    rw [hc0]
    refine .ctor hcv hnn hnp hid (by simpa using hle) (by simpa using hlen) fun i a a' ha ha' => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
    obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
    exact ih i a₀ a₀' ha₀ ha₀' d _ W hN (hcl.2 _ (List.mem_of_getElem? ha₀'))
  case cases =>
    intro c iv _ _ _ _ _ maj _ pre alts extra _ _ hco hnn hnr hss hid hpre halts _ hbrs hcf _ hlex _
      ihm iha ihe d Δ₁ W hN hcl
    rw [closedn_mkApps] at hcl
    obtain ⟨hcase, hext⟩ := hcl
    simp only [closedn, Bool.and_eq_true] at hcase
    rw [spine, toBvar_mkApps]
    simp only [List.map_append, List.map_cons, List.map_nil, _root_.toBvar]
    refine .cases hco hnn hnr hss hid (by simpa using hpre) (by simpa using halts)
      (ihm d _ W hN hcase.1) (by simp [toBvarAlts_eq, hbrs]) hcf
      (fun i cn alt br k h1 h2 h3 h4 => ?_) (by simpa using hlex) (fun i a a' ha ha' => ?_)
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap h2
      rw [toBvarAlts_eq, List.getElem?_map, Option.map_eq_some_iff] at h3
      obtain ⟨br₀, hbr₀, rfl⟩ := h3
      exact iha i cn a₀ br₀ k h1 ha₀ hbr₀ h4 d _ W hN (closednB_get hcase.2 hbr₀)
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
      obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihe i a₀ a₀' ha₀ ha₀' d _ W hN (hext _ (List.mem_of_getElem? ha₀'))
  case casesReduced =>
    intro c iv _ _ _ _ _ alt _ _ maj pre extra _ hco hfe hcs hcv hidx hpre _ hlex _ iha ihe
      d Δ₁ W hN hcl
    rw [closedn_mkApps] at hcl
    obtain ⟨halt, hext⟩ := hcl
    rw [spine, toBvar_mkApps]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate]
    have hbox : _root_.toBvar x d .box = .box := rfl
    rw [hbox]
    refine .casesReduced hco hfe hcs hcv hidx (by simpa using hpre) (iha d _ W hN halt)
      (by simpa using hlex) fun i a a' ha ha' => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
    obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
    exact ihe i a₀ a₀' ha₀ ha₀' d _ W hN (hext _ (by simp [List.mem_of_getElem? ha₀']))
  case eta =>
    intro c _ _ _ _ _ _ _ heta _ ih d Δ₁ W hN hcl
    rw [spine]
    exact .eta (etaSpine?_absFV x d (hty c) heta) (ih d _ W hN hcl)
  case proj =>
    intro _ _ _ _ _ _ _ _ _ hss hid hS hsort _ ih d Δ₁ W hN hcl
    simp only [absFV, _root_.toBvar]
    exact .proj hss hid hS hsort (ih d _ W hN hcl)
  case litSmall =>
    intros; rename_i hk _ _ _ _ _
    exact .litSmall hk
  case litBig =>
    intros; rename_i k _ hk _ ih d Δ₁ W hN hcl
    have h1 := ih d _ W hN hcl
    exact .litBig hk h1
  case litVal =>
    intros; rename_i k d Δ₁ _ _ _
    rw [TargetLift.toBvar_noFVar x _ d (Machine.enc_noFVar k x)]
    exact .litVal
  case natZero =>
    intros
    exact .natZero
  case natSucc =>
    intros; rename_i _ ih d Δ₁ W hN hcl
    simp only [app2K, AsmNat.primN, closedn, Bool.and_eq_true] at hcl
    exact .natSucc (ih d _ W hN hcl.1.2)
  case casesNat =>
    intros; rename_i hco hn _ _ _ hlen _ ihd ihz ihs ihex dd Δ₁ W hN hcl
    rw [closedn_mkApps] at hcl
    obtain ⟨hc0, hext⟩ := hcl
    simp only [casesNatT, app2K, AsmNat.primN, closedn, Bool.and_eq_true, closednB, List.length_nil,
      Nat.add_zero] at hc0
    have hd' := hc0.1
    have hs' := TargetLift.closedn_of_lbLift 1 _ dd 0 hc0.2.2.1.1 (Nat.zero_le _)
    have hz' := TargetLift.closedn_of_lbLift 1 _ dd 0 hc0.2.2.2.1 (Nat.zero_le _)
    rw [spine, toBvar_mkApps, toBvar_casesNatT, List.map_append]
    simp only [List.map_cons, List.map_nil]
    exact .casesNat hco hn (ihd dd _ W hN hd') (ihz dd _ W hN hz') (ihs dd _ W hN hs')
      (by simpa using hlen) (fun i a a' ha ha' => by
        obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
        obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
        exact ihex i a₀ a₀' ha₀ ha₀' dd _ W hN (hext _ (List.mem_of_getElem? ha₀')))
  case natRec =>
    intros; rename_i hrv hall hlen _ ih d Δ₁ W hN hcl
    rw [closedn_mkApps] at hcl
    rw [spine, toBvar_mkApps]
    refine .natRec hrv hall (by simpa using hlen) fun i a a' ha ha' => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
    obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
    exact ih i a₀ a₀' ha₀ ha₀' d _ W hN (hcl.2 _ (List.mem_of_getElem? ha₀'))
  case quotMk =>
    intros; rename_i hcq hk _ hlex _ iha ihe d Δ₁ W hN hcl
    rw [closedn_mkApps] at hcl
    obtain ⟨ha, hext⟩ := hcl
    rw [spine, toBvar_mkApps]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine .quotMk hcq hk (iha d _ W hN ha) (by simpa using hlex) fun i a a' ha ha' => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
    obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
    exact ihe i a₀ a₀' ha₀ ha₀' d _ W hN (hext _ (List.mem_of_getElem? ha₀'))
  case quotLift =>
    intros; rename_i hcq hk _ _ hlex _ ihf ihq ihe d Δ₁ W hN hcl
    rw [closedn_mkApps] at hcl
    obtain ⟨hf, hext⟩ := hcl
    rw [spine, toBvar_mkApps]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine .quotLift hcq hk (ihf d _ W hN hf) (ihq d _ W hN (hext _ List.mem_cons_self))
      (by simpa using hlex) fun i a a' ha ha' => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
    obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
    exact ihe i a₀ a₀' ha₀ ha₀' d _ W hN (hext _ (List.mem_cons_of_mem _ (List.mem_of_getElem? ha₀')))
  case recLet =>
    intro c rv us minors F _ _ _ maj maj' ps ms mins is extra mins' is' extra' hcr hnn hF hps hms hmins
      his hlm _ hli _ _ hle _ ihmin ihis ihmaj ihext d Δ₁ W hN hcl
    obtain ⟨hml, -, hFx⟩ := RecLam.RecFixOf.closed hF
    have hz : (mins'.zip minors).length = rv.numMinors := by
      simp only [List.length_zip]; omega
    obtain ⟨cm, ci, cj, ce⟩ := RecLam.closedn_recLetTerm_inv (by omega) hz hcl
    rw [RecLam.toBvar_recLetTerm x d rv.numMinors hz hFx, spine,
      show (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).map (absFV x d) =
        ps.map (absFV x d) ++ ms.map (absFV x d) ++ mins.map (absFV x d) ++ is.map (absFV x d) ++
          [absFV x d maj] ++ extra.map (absFV x d) by simp]
    refine .recLet hcr hnn hF (by simpa using hps) (by simpa using hms) (by simpa using hmins)
      (by simpa using his) (by simpa using hlm) (fun i a a' ha ha' => ?_) (by simpa using hli)
      (fun i a a' ha ha' => ?_) (ihmaj d _ W hN cj) (by simpa using hle) (fun i a a' ha ha' => ?_)
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
      obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihmin i a₀ a₀' ha₀ ha₀' d _ W hN (cm _ (List.mem_of_getElem? ha₀'))
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
      obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihis i a₀ a₀' ha₀ ha₀' d _ W hN (ci _ (List.mem_of_getElem? ha₀'))
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
      obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihext i a₀ a₀' ha₀ ha₀' d _ W hN (ce _ (List.mem_of_getElem? ha₀'))
  case recFix =>
    intro c rv us minors F _ _ _ maj maj' ps ms mins is extra ws is' extra' hcr hnn hF hps hms hmins
      his hlw _ hws hli _ _ hle _ ihmin ihis ihmaj ihext d Δ₁ W hN hcl
    obtain ⟨hml, hFc, hFx⟩ := RecLam.RecFixOf.closed hF
    have hG := RecLam.substl_fix (ws := ws) (by rw [← hlw, hmins]; exact hFc) hFx
      fun w hw => ⟨(hws w hw).1, (hws w hw).2.1⟩
    rw [closedn_mkApps] at hcl
    obtain ⟨-, hargs⟩ := hcl
    rw [toBvar_mkApps, TargetLift.toBvar_noFVar x _ d (hG.2 x), spine,
      show (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).map (absFV x d) =
        ps.map (absFV x d) ++ ms.map (absFV x d) ++ mins.map (absFV x d) ++ is.map (absFV x d) ++
          [absFV x d maj] ++ extra.map (absFV x d) by simp,
      List.map_append, List.map_append, List.map_singleton]
    refine .recFix hcr hnn hF (by simpa using hps) (by simpa using hms) (by simpa using hmins)
      (by simpa using his) (by simpa using hlw) (fun i a a' ha ha' => ?_) hws (by simpa using hli)
      (fun i a a' ha ha' => ?_) (ihmaj d _ W hN (hargs _ (by simp))) (by simpa using hle)
      (fun i a a' ha ha' => ?_)
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
      have h1 := ihmin i a₀ a' ha₀ ha' d _ W hN (TargetLift.closedn_mono _ 0 d
        (hws a' (List.mem_of_getElem? ha')).1 (Nat.zero_le _))
      rwa [TargetLift.toBvar_noFVar x _ d ((hws a' (List.mem_of_getElem? ha')).2.1 x)] at h1
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
      obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihis i a₀ a₀' ha₀ ha₀' d _ W hN (hargs _ (by simp [List.mem_of_getElem? ha₀']))
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
      obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihext i a₀ a₀' ha₀ ha₀' d _ W hN (hargs _ (by simp [List.mem_of_getElem? ha₀']))
  case mdata =>
    intro _ _ _ _ _ _ _ ih d Δ₁ W hN hcl
    exact .mdata (ih d _ W hN hcl)
  case box =>
    intro _ _ _ _ hb d Δ₁ W _ _
    obtain ⟨t, ht, hie⟩ := hb
    exact .box ⟨t, TrM.absN ht W, hie⟩
  case done =>
    intro _ _ _ _ _ _ ih d Δ₁ W hN hcl
    simp only [List.length_nil, Nat.add_zero] at hcl ⊢
    exact .done (ih d _ W hN hcl)
  case alam =>
    intro _ _ _ _ _ _ _ _ _ _ _ hA hAt _ ih d Δ₁ W hN hcl
    have e1 : ∀ l : Nat, d + 1 + l = d + (l + 1) := fun l => by omega
    dsimp only at hcl ih ⊢
    simp only [List.length_cons] at hcl ⊢
    have := ih (d + 1) _ W.pushLam hN.pushLam (by rw [e1]; exact hcl)
    rw [e1] at this
    simp only [absFV]
    exact .lam (TrM.absN hA W) hAt this
  case intro =>
    intro _ _ _ e _ _ _ _ _ _ _ he hty' _ ih d Δ₁ W hN hcl
    have e1 : ∀ l : Nat, d + 1 + l = d + (l + 1) := fun l => by omega
    dsimp only at hcl ih ⊢
    simp only [List.length_cons] at hcl ⊢
    have := ih (d + 1) _ W.pushLam hN.pushLam (by rw [e1]; exact hcl)
    rw [e1] at this
    simp only [absFV, show (0 : Nat) < d + 1 by omega, ↓reduceIte] at this
    rw [show absFV x (d + 1) (e.liftLooseBVars' 0 1) = (absFV x d e).liftLooseBVars' 0 1 from
      absFV_lift x 1 e (Nat.zero_le d)] at this
    exact .intro (TrM.absN he W) hty' this


/-- **Closing a binder at `.machine`**: if the body opened with a fresh free variable erases to a
closed `tb`, the body erases to `abstract x tb` under the locals where the binder is a bound
variable. -/
theorem ErasesM.abstract {P : List ConstantInfo} {σ : EvalEnv} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {x : FVarId} {b : Lean.Expr}
    {tb : LBTerm} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {A : Metalean.Expr ζ lps.length n} (_hx : Δ.findF x = none)
    (hfv : FVarsIn (· ≠ x) b) (hcl : closedn 0 tb = true)
    (h : ErasesM E B lps σ (Γ.snoc A) (Δ.pushLam (some x)) (b.instantiate1' (.fvar x)) tb) :
    ErasesM E B lps σ (Γ.snoc A) (Δ.pushLam none) b (_root_.abstract x tb) := by
  have := ErasesM.absN x (AbsFV.closed_types henv hsub) h 0 _ (AbsFV.Rel.zero x Δ)
    (AbsFV.FixRel.zero x Δ) hcl
  rwa [AbsFV.absFV_inst hfv] at this

end

end EraseProof.Machine.Trav.M
