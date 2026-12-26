import EraseProof.Machine.Deps

/-!
# The `.machine` forms of numbers under lifting and substitution

`natLimbSplit k` is the Lean term that splits a large literal `k` into limbs. It is closed, so
lifting and instantiation leave it unchanged (`natLimbSplit_lift`, `natLimbSplit_inst`).
`casesNatT` is the λ□ form of `Nat.casesOn`; it commutes with the substitution of a closed term
(`csubst_casesNatT`), because its alternatives are lifted under one `let` binder.

Counterpart: MetaRocq's `erases_weakening'` (`erasure/theories/ESubstitution.v:187`) and
`erases_subst0` (`ESubstitution.v:612`) use such facts for the constructs of λ□.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine

/-! ## The `.machine` forms under lifting and substitution -/

theorem natLimbSplit_lift (k c j : Nat) : (natLimbSplit k).liftLooseBVars' c j = natLimbSplit k := by
  rfl

theorem natLimbSplit_inst (k : Nat) (a : Lean.Expr) (d : Nat) :
    (natLimbSplit k).instantiate1' a d = natLimbSplit k := by
  rfl

theorem natLimbSplit_noHead {d k : Nat} : RelInst.NoHead d (natLimbSplit k) := by
  simp [natLimbSplit, RelInst.NoHead, mkApp2, Lean.Expr.getAppFn]

theorem csubst_casesNatT {u : LBTerm} (hu : closedn 0 u = true) (d : Nat) (nn : BinderName)
    (d' z s : LBTerm) :
    csubst u d (casesNatT nn d' (lbLift 1 0 z) (lbLift 1 0 s)) =
      casesNatT nn (csubst u d d') (lbLift 1 0 (csubst u d z)) (lbLift 1 0 (csubst u d s)) := by
  have hz := TargetLift.csubst_lbLift hu 1 z d 0 (Nat.zero_le _)
  have hs := TargetLift.csubst_lbLift hu 1 s d 0 (Nat.zero_le _)
  simp [casesNatT, csubst, RelInst.csubstB_eq, app2K, csubst_primN, hz, hs]

/-! ## Weakening -/

section
open Metalean InstPre RelInst
variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {lps : List Name}

/-- Weakening: inserting locals below the loose indices from `c` on, the fix variables kept,
keeps an erasure whose λ□ term has no loose index from `c` on. Reference: `erases_weakening'`
(`MR E/ESubstitution.v:187`). -/
theorem ErasesM.rename
    (hord : ∀ c {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (o : List Nat), B c = some (.ctor η s k o) →
      MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields)
    {σ : EvalEnv} (hty : ∀ c ci, findDecl σ.decls c = some ci → AbsFV.LBV 0 ci.type)
    {n : Nat} {Γ₁ : Ctx ζ lps.length 0 n} {Δ₁ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {tb : LBTerm} (h : ErasesM E B lps σ Γ₁ Δ₁ e tb) :
    ∀ (m : Nat) (Γ₂ : Ctx ζ lps.length 0 m) (Δ₂ : MLCtx ζ lps.length m) (c j : Nat) (ρ : Ren n m),
      E[Γ₂] ⊢ ok → Thin Γ₁ Γ₂ ρ → MLCtx.Subs c j (fun v => .var (ρ v)) Δ₁ Δ₂ →
      FixSubs (fun v => .var (ρ v)) Δ₁ Δ₂ →
      closedn c tb = true → ErasesM E B lps σ Γ₂ Δ₂ (e.liftLooseBVars' c j) tb := by
  have gmap : ∀ {c j : Nat} {l : List Lean.Expr} {i : Nat} {y : Lean.Expr},
      (l.map (·.liftLooseBVars' c j))[i]? = some y →
        ∃ y₀, l[i]? = some y₀ ∧ y₀.liftLooseBVars' c j = y := fun h => by
    simpa only [List.getElem?_map, Option.map_eq_some_iff] using h
  have rtyp : ∀ {n m : Nat} {Γ₁ : Ctx ζ lps.length 0 n} {Γ₂ : Ctx ζ lps.length 0 m} {ρ : Ren n m}
      {x T : Expr ζ lps.length n}, E[Γ₂] ⊢ ok → Thin Γ₁ Γ₂ ρ → E[Γ₁] ⊢ x : T →
      E[Γ₂] ⊢ x.rename ρ : T.rename ρ := fun hΓ₂ hth hx => by
    have := hx.substitution (substWF_ofThin hΓ₂ hth)
    simpa only [Expr.subst_vars] using this
  refine ErasesM.rec
    (motive_1 := fun {n} Γ₁ Δ₁ e tb _ => ∀ (m : Nat) (Γ₂ : Ctx ζ lps.length 0 m)
      (Δ₂ : MLCtx ζ lps.length m) (c j : Nat) (ρ : Ren n m),
      E[Γ₂] ⊢ ok → Thin Γ₁ Γ₂ ρ → MLCtx.Subs c j (fun v => .var (ρ v)) Δ₁ Δ₂ →
      FixSubs (fun v => .var (ρ v)) Δ₁ Δ₂ →
      closedn c tb = true → ErasesM E B lps σ Γ₂ Δ₂ (e.liftLooseBVars' c j) tb)
    (motive_2 := fun {n} Γ₁ Δ₁ k e br _ => ∀ (m : Nat) (Γ₂ : Ctx ζ lps.length 0 m)
      (Δ₂ : MLCtx ζ lps.length m) (c j : Nat) (ρ : Ren n m),
      E[Γ₂] ⊢ ok → Thin Γ₁ Γ₂ ρ → MLCtx.Subs c j (fun v => .var (ρ v)) Δ₁ Δ₂ →
      FixSubs (fun v => .var (ρ v)) Δ₁ Δ₂ →
      closedn (c + br.1.length) br.2 = true →
      ErasesAltM E B lps σ Γ₂ Δ₂ k (e.liftLooseBVars' c j) br)
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litSmall ?litBig ?litVal ?natZero ?natSucc ?casesNat ?natRec ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro h
  case bvar =>
    intro _ _ _ i m Γ₂ Δ₂ c j ρ _ _ _ _ hcl
    simp only [closedn, decide_eq_true_eq] at hcl
    simp only [Expr.liftLooseBVars', hcl, ↓reduceIte]
    exact .bvar
  case fvar => intro _ _ _ y m Γ₂ Δ₂ c j ρ _ _ _ _ _; exact .fvar
  case lam =>
    intro _ _ _ _ _ _ _ _ _ hA hAt _ ih m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF hcl
    have hAt' := hAt.substitution (substWF_ofThin hΓ₂ hth)
    rw [Expr.subst_vars] at hAt'
    obtain ⟨_, hAt''⟩ := hAt'
    simp only [Expr.liftLooseBVars']
    refine .lam (TrM.rename hord hΓ₂ W hA hAt'') ⟨_, hAt''⟩ ?_
    have W' := W.pushLam
    rw [vars_lift] at W'
    have WF' := WF.pushLam
    rw [vars_lift] at WF'
    exact ih _ _ _ (c + 1) j ρ.lift (.snoc hΓ₂ ⟨_, hAt''⟩) (hth.lift _) W' WF' hcl
  case letE =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hvt _ _ ihv ihb m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF hcl
    simp only [closedn, Bool.and_eq_true] at hcl
    obtain ⟨T, hvT⟩ := hvt
    have hvT' := rtyp hΓ₂ hth hvT
    simp only [Expr.liftLooseBVars']
    have hb := ihb _ _ _ (c + 1) j ρ hΓ₂ hth (W.cons _) (WF.cons _ _) hcl.2
    rw [Expr.subst_vars] at hb
    exact .letE (TrM.rename hord hΓ₂ W hv hvT') ⟨_, hvT'⟩ (ihv _ _ _ c j ρ hΓ₂ hth W WF hcl.1) hb
  case app =>
    intro f _ _ _ _ _ _ hns _ _ ihf iha m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF hcl
    simp only [closedn, Bool.and_eq_true] at hcl
    simp only [Expr.liftLooseBVars']
    refine .app (fun ⟨c', us, hc, hs⟩ => hns ⟨c', us, ?_, hs⟩) (ihf _ _ _ c j ρ hΓ₂ hth W WF hcl.1)
      (iha _ _ _ c j ρ hΓ₂ hth W WF hcl.2)
    rw [liftLooseBVars'_getAppFn] at hc
    exact liftLooseBVars'_eq_const hc
  case const =>
    intro _ _ _ _ _ hat hsa hnr m Γ₂ Δ₂ c j ρ _ _ _ _ _
    exact .const hat hsa hnr
  case fixVar =>
    intro _ _ _ _ _ _ _ hat hT hF m Γ₂ Δ₂ c j ρ _ _ _ WF _
    exact .fixVar hat (TrM.const_subst hT _) (WF _ _ hF)
  case constFix =>
    intro _ _ _ _ _ _ _ _ _ _ hci hdef hcas hat hax hpre hca hp ht hb hcl' hfv _ m Γ₂ Δ₂ c j ρ
      _ _ _ _ _
    exact .constFix hci hdef hcas hat hax hpre hca hp ht hb hcl' hfv
  case ctor =>
    intro _ _ _ _ _ _ _ as _ hcv hnN hnp hid hle hlen _ ih m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF hcl
    rw [AbsFV.closedn_mkApps] at hcl
    rw [lift_spine]
    refine .ctor hcv hnN hnp hid (by simpa using hle) (by simpa using hlen) fun i a a' ha ha' => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
    exact ih i a₀ a' ha₀ ha' _ _ _ c j ρ hΓ₂ hth W WF (hcl.2 _ (List.mem_of_getElem? ha'))
  case cases =>
    intro c iv _ _ _ _ _ maj _ pre alts extra _ _ hco hnN hnr hss hid hpre halts _ hbrs hcf _ hlex _
      ihm iha ihe m Γ₂ Δ₂ c' j ρ hΓ₂ hth W WF hcl
    rw [AbsFV.closedn_mkApps] at hcl
    obtain ⟨hcase, hext⟩ := hcl
    simp only [closedn, Bool.and_eq_true] at hcase
    rw [lift_spine]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine .cases hco hnN hnr hss hid (by simpa using hpre) (by simpa using halts)
      (ihm _ _ _ c' j ρ hΓ₂ hth W WF hcase.1) (by simpa using hbrs) hcf
      (fun i cn alt br k h1 h2 h3 h4 => ?_) (by simpa using hlex) (fun i a a' ha ha' => ?_)
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap h2
      exact iha i cn a₀ br k h1 ha₀ h3 h4 _ _ _ c' j ρ hΓ₂ hth W WF (AbsFV.closednB_get hcase.2 h3)
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
      exact ihe i a₀ a' ha₀ ha' _ _ _ c' j ρ hΓ₂ hth W WF (hext _ (List.mem_of_getElem? ha'))
  case casesReduced =>
    intro c iv _ _ _ _ _ alt _ _ maj pre extra _ hco hfe hcs hcv hidx hpre _ hlex _ iha ihe
      m Γ₂ Δ₂ c' j ρ hΓ₂ hth W WF hcl
    rw [AbsFV.closedn_mkApps] at hcl
    obtain ⟨halt, hext⟩ := hcl
    rw [lift_spine]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine .casesReduced hco hfe hcs hcv hidx (by simpa using hpre)
      (iha _ _ _ c' j ρ hΓ₂ hth W WF halt) (by simpa using hlex) fun i a a' ha ha' => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
    exact ihe i a₀ a' ha₀ ha' _ _ _ c' j ρ hΓ₂ hth W WF
      (hext _ (by simp [List.mem_of_getElem? ha']))
  case eta =>
    intro c _ _ _ _ _ _ _ heta _ ih m Γ₂ Δ₂ c' j ρ hΓ₂ hth W WF hcl
    rw [lift_spine]
    exact .eta (etaSpine?_lift c' j (hty c) heta) (ih _ _ _ c' j ρ hΓ₂ hth W WF hcl)
  case proj =>
    intro _ _ _ _ _ _ _ _ _ hss hid hS hsort _ ih m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF hcl
    exact .proj hss hid hS hsort (ih _ _ _ c j ρ hΓ₂ hth W WF hcl)
  case litSmall => intro _ _ _ _ hk m Γ₂ Δ₂ c j ρ _ _ _ _ _; exact .litSmall hk
  case litBig =>
    intro _ _ _ _ _ hk _ ih m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF hcl
    have h := ih _ _ _ c j ρ hΓ₂ hth W WF hcl
    rw [natLimbSplit_lift] at h
    exact .litBig hk h
  case litVal => intro _ _ _ _ m Γ₂ Δ₂ c j ρ _ _ _ _ _; exact .litVal
  case natZero => intro _ _ _ _ m Γ₂ Δ₂ c j ρ _ _ _ _ _; exact .natZero
  case natSucc =>
    intro _ _ _ _ _ _ _ ih m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF hcl
    simp only [app2K, closedn, Bool.and_eq_true] at hcl
    exact .natSucc (ih _ _ _ c j ρ hΓ₂ hth W WF hcl.1.2)
  case casesNat =>
    intros; rename_i hco hnat _ _ _ hlex _ ihd ihz ihs ihe m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF hcl
    rw [AbsFV.closedn_mkApps] at hcl
    obtain ⟨hcase, hext⟩ := hcl
    simp only [casesNatT, app2K, closedn, closednB, Bool.and_eq_true, List.length_nil,
      Nat.add_zero] at hcase
    rw [lift_spine]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine .casesNat hco hnat (ihd _ _ _ c j ρ hΓ₂ hth W WF hcase.1)
      (ihz _ _ _ c j ρ hΓ₂ hth W WF (TargetLift.closedn_of_lbLift 1 _ c 0 hcase.2.2.2.1 (Nat.zero_le _)))
      (ihs _ _ _ c j ρ hΓ₂ hth W WF (TargetLift.closedn_of_lbLift 1 _ c 0 hcase.2.2.1.1 (Nat.zero_le _)))
      (by simpa using hlex) fun i a a' ha ha' => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
    exact ihe i a₀ a' ha₀ ha' _ _ _ c j ρ hΓ₂ hth W WF (hext _ (List.mem_of_getElem? ha'))
  case natRec =>
    intro _ _ _ _ _ _ as _ hcr hall hlen _ ih m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF hcl
    rw [AbsFV.closedn_mkApps] at hcl
    rw [lift_spine]
    refine .natRec hcr hall (by simpa using hlen) fun i a a' ha ha' => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
    exact ih i a₀ a' ha₀ ha' _ _ _ c j ρ hΓ₂ hth W WF (hcl.2 _ (List.mem_of_getElem? ha'))
  case quotMk =>
    intros; rename_i hcq hk _ hlex _ iha ihe m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF hcl
    rw [AbsFV.closedn_mkApps] at hcl
    obtain ⟨ha, hext⟩ := hcl
    rw [lift_spine]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine .quotMk hcq hk (iha _ _ _ c j ρ hΓ₂ hth W WF ha) (by simpa using hlex)
      fun i a a' ha ha' => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
    exact ihe i a₀ a' ha₀ ha' _ _ _ c j ρ hΓ₂ hth W WF (hext _ (List.mem_of_getElem? ha'))
  case quotLift =>
    intros; rename_i hcq hk _ _ hlex _ ihf ihq ihe m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF hcl
    rw [AbsFV.closedn_mkApps] at hcl
    obtain ⟨hf, hext⟩ := hcl
    rw [lift_spine]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine .quotLift hcq hk (ihf _ _ _ c j ρ hΓ₂ hth W WF hf)
      (ihq _ _ _ c j ρ hΓ₂ hth W WF (hext _ List.mem_cons_self)) (by simpa using hlex)
      fun i a a' ha ha' => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := gmap ha
    exact ihe i a₀ a' ha₀ ha' _ _ _ c j ρ hΓ₂ hth W WF
      (hext _ (List.mem_cons_of_mem _ (List.mem_of_getElem? ha')))
  case recLet =>
    intro _ rv _ minors F _ _ _ maj maj' ps ms mins is extra mins' is' extra' hcr hnN hF hps hms hmins
      his hlm _ hli _ _ hle _ ihmin ihis ihmaj ihext m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF hcl
    obtain ⟨hml, -, -⟩ := RecLam.RecFixOf.closed hF
    have hz : (mins'.zip minors).length = rv.numMinors := by
      simp only [List.length_zip]; omega
    obtain ⟨cm, ci, cj, ce⟩ := RecLam.closedn_recLetTerm_inv (by omega) hz hcl
    rw [lift_spine, show (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).map (·.liftLooseBVars' c j) =
      ps.map (·.liftLooseBVars' c j) ++ ms.map (·.liftLooseBVars' c j) ++
        mins.map (·.liftLooseBVars' c j) ++ is.map (·.liftLooseBVars' c j) ++
          [maj.liftLooseBVars' c j] ++ extra.map (·.liftLooseBVars' c j) by simp]
    refine .recLet hcr hnN hF (by simpa using hps) (by simpa using hms) (by simpa using hmins)
      (by simpa using his) (by simpa using hlm) (fun i x x' hx hx' => ?_) (by simpa using hli)
      (fun i x x' hx hx' => ?_) (ihmaj _ _ _ c j ρ hΓ₂ hth W WF cj) (by simpa using hle)
      (fun i x x' hx hx' => ?_)
    · obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
      exact ihmin i x₀ x' hx₀ hx' _ _ _ c j ρ hΓ₂ hth W WF (cm _ (List.mem_of_getElem? hx'))
    · obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
      exact ihis i x₀ x' hx₀ hx' _ _ _ c j ρ hΓ₂ hth W WF (ci _ (List.mem_of_getElem? hx'))
    · obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
      exact ihext i x₀ x' hx₀ hx' _ _ _ c j ρ hΓ₂ hth W WF (ce _ (List.mem_of_getElem? hx'))
  case recFix =>
    intro _ rv _ minors F _ _ _ maj maj' ps ms mins is extra ws is' extra' hcr hnN hF hps hms hmins
      his hlw _ hws hli _ _ hle _ ihmin ihis ihmaj ihext m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF hcl
    rw [AbsFV.closedn_mkApps] at hcl
    obtain ⟨-, hargs⟩ := hcl
    rw [lift_spine, show (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).map (·.liftLooseBVars' c j) =
      ps.map (·.liftLooseBVars' c j) ++ ms.map (·.liftLooseBVars' c j) ++
        mins.map (·.liftLooseBVars' c j) ++ is.map (·.liftLooseBVars' c j) ++
          [maj.liftLooseBVars' c j] ++ extra.map (·.liftLooseBVars' c j) by simp]
    refine .recFix hcr hnN hF (by simpa using hps) (by simpa using hms) (by simpa using hmins)
      (by simpa using his) (by simpa using hlw) (fun i x x' hx hx' => ?_) hws (by simpa using hli)
      (fun i x x' hx hx' => ?_) (ihmaj _ _ _ c j ρ hΓ₂ hth W WF (hargs _ (by simp)))
      (by simpa using hle) (fun i x x' hx hx' => ?_)
    · obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
      exact ihmin i x₀ x' hx₀ hx' _ _ _ c j ρ hΓ₂ hth W WF (TargetLift.closedn_mono _ 0 c
        (hws x' (List.mem_of_getElem? hx')).1 (Nat.zero_le _))
    · obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
      exact ihis i x₀ x' hx₀ hx' _ _ _ c j ρ hΓ₂ hth W WF
        (hargs _ (by simp [List.mem_of_getElem? hx']))
    · obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
      exact ihext i x₀ x' hx₀ hx' _ _ _ c j ρ hΓ₂ hth W WF
        (hargs _ (by simp [List.mem_of_getElem? hx']))
  case mdata =>
    intro _ _ _ _ _ _ _ ih m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF hcl
    exact .mdata (ih _ _ _ c j ρ hΓ₂ hth W WF hcl)
  case box =>
    intro _ _ _ _ hb m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF _
    obtain ⟨t, ht, hie⟩ := hb
    have hie' := IsErasable.subst (substWF_ofThin hΓ₂ hth) hie
    rw [Expr.subst_vars] at hie'
    obtain ⟨T, hT, hA⟩ := hie'
    exact .box ⟨_, TrM.rename hord hΓ₂ W ht hT, T, hT, hA⟩
  case done =>
    intro _ _ _ _ _ _ ih m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF hcl
    simp only [List.length_nil, Nat.add_zero] at hcl
    exact .done (ih _ _ _ c j ρ hΓ₂ hth W WF hcl)
  case alam =>
    intro _ _ _ _ _ _ _ _ _ _ _ hA hAt _ ih m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF hcl
    have hAt' := hAt.substitution (substWF_ofThin hΓ₂ hth)
    rw [Expr.subst_vars] at hAt'
    obtain ⟨_, hAt''⟩ := hAt'
    simp only [Expr.liftLooseBVars']
    refine .lam (TrM.rename hord hΓ₂ W hA hAt'') ⟨_, hAt''⟩ ?_
    have W' := W.pushLam
    rw [vars_lift] at W'
    have WF' := WF.pushLam
    rw [vars_lift] at WF'
    dsimp only at hcl ⊢
    simp only [List.length_cons] at hcl
    exact ih _ _ _ (c + 1) j ρ.lift (.snoc hΓ₂ ⟨_, hAt''⟩) (hth.lift _) W' WF'
      (by rw [Nat.add_assoc, Nat.add_comm 1]; exact hcl)
  case intro =>
    intro _ _ _ e _ _ _ _ _ _ _ he hty' _ ih m Γ₂ Δ₂ c j ρ hΓ₂ hth W WF hcl
    have hty'' := rtyp hΓ₂ hth hty'
    simp only [← Expr.subst_vars, Expr.subst, vars_lift] at hty''
    simp only [Expr.subst_vars] at hty''
    have W' := W.pushLam
    rw [vars_lift] at W'
    have WF' := WF.pushLam
    rw [vars_lift] at WF'
    dsimp only at hcl ⊢
    simp only [List.length_cons] at hcl
    obtain ⟨_, hfa⟩ := hty''.regular
    obtain ⟨_, _, hA', -, -⟩ := hfa.forallE_ty_inv
    refine .intro (TrM.rename hord hΓ₂ W he hty'') hty'' ?_
    have := ih _ _ _ (c + 1) j ρ.lift (.snoc hΓ₂ ⟨_, hA'⟩) (hth.lift _) W' WF'
      (by rw [Nat.add_assoc, Nat.add_comm 1]; exact hcl)
    simp only [Expr.liftLooseBVars', show 0 < c + 1 by omega, ↓reduceIte] at this
    rwa [lift_comm e (c := 0) (s := c) (m := 1) (k := j) (Nat.zero_le c)] at this

end

/-! ## Substitution -/

section
open Metalean InstPre RelInst
variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {lps : List Name}

/-- The value's erasure under one more λ-bound local. -/
theorem ErasesM.wkLam
    (hord : ∀ c {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (o : List Nat), B c = some (.ctor η s k o) →
      MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields)
    {σ : EvalEnv} (hty : ∀ c ci, findDecl σ.decls c = some ci → AbsFV.LBV 0 ci.type)
    {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {A : Expr ζ lps.length n}
    {a : Lean.Expr} {a' : LBTerm} {d : Nat} (hΓA : E[Γ.snoc A] ⊢ ok) (hcl : closedn 0 a' = true)
    (h : ErasesM E B lps σ Γ Δ (a.liftLooseBVars' 0 d) a') :
    ErasesM E B lps σ (Γ.snoc A) (Δ.pushLam none) (a.liftLooseBVars' 0 (d + 1)) a' := by
  have := ErasesM.rename hord hty h _ _ _ 0 1 Fin.castSucc hΓA (thin_snoc Γ A)
    (MLCtx.Subs.bv Δ) (FixSubs.bv Δ) hcl
  rwa [liftLooseBVars'_succ] at this

/-- The value's erasure under one more `let`-bound local. -/
theorem ErasesM.wkLet
    (hord : ∀ c {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (o : List Nat), B c = some (.ctor η s k o) →
      MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields)
    {σ : EvalEnv} (hty : ∀ c ci, findDecl σ.decls c = some ci → AbsFV.LBV 0 ci.type)
    {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (w : Expr ζ lps.length n)
    {a : Lean.Expr} {a' : LBTerm} {d : Nat} (hΓ : E[Γ] ⊢ ok) (hcl : closedn 0 a' = true)
    (h : ErasesM E B lps σ Γ Δ (a.liftLooseBVars' 0 d) a') :
    ErasesM E B lps σ Γ ((none, .vlet w) :: Δ) (a.liftLooseBVars' 0 (d + 1)) a' := by
  have := ErasesM.rename hord hty h _ _ _ 0 1 Ren.id hΓ (Thin.id Γ) (MLCtx.Subs.lt Δ w)
    (FixSubs.lt Δ w) hcl
  rwa [liftLooseBVars'_succ] at this

/-- Substitution at the bound variable `d`, generalised, under locals without fix variables (so
that no constant is erased to a fix variable, `Erases.fixVar`, whose local the substitution would
only preserve up to conversion, `MLCtx.InstA`). -/
theorem ErasesM.instG (hE : EnvWF E)
    (hord : ∀ c {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (o : List Nat), B c = some (.ctor η s k o) →
      MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields)
    {σ : EvalEnv} (hty : ∀ c ci, findDecl σ.decls c = some ci → AbsFV.LBV 0 ci.type)
    {a : Lean.Expr} {a' : LBTerm} (hcl : closedn 0 a' = true) :
    (∀ (n₁ : Nat) (Γ₁ : Ctx ζ lps.length 0 n₁) (Δ₁ : MLCtx ζ lps.length n₁) (b : Lean.Expr)
      (tb : LBTerm), ErasesM E B lps σ Γ₁ Δ₁ b tb →
      ∀ (n₂ : Nat) (Γ₂ : Ctx ζ lps.length 0 n₂) (Δ₂ : MLCtx ζ lps.length n₂) (d : Nat)
        (ς : Subst ζ lps.length n₁ n₂), (∀ y, Δ₁.findFix y = none) → E[Γ₂] ⊢ ok → E[Γ₂] ⊢ ς ⊣ Γ₁ →
        MLCtx.InstA E B lps a d ς Δ₁ Δ₂ →
        ErasesM E B lps σ Γ₂ Δ₂ (a.liftLooseBVars' 0 d) a' → HeadInv σ E a Γ₁ Δ₁ d b →
        ErasesM E B lps σ Γ₂ Δ₂ (b.instantiate1' a d) (csubst a' d tb)) ∧
    (∀ (n₁ : Nat) (Γ₁ : Ctx ζ lps.length 0 n₁) (Δ₁ : MLCtx ζ lps.length n₁) (k : Nat)
      (b : Lean.Expr) (br : List BinderName × LBTerm), ErasesAltM E B lps σ Γ₁ Δ₁ k b br →
      ∀ (n₂ : Nat) (Γ₂ : Ctx ζ lps.length 0 n₂) (Δ₂ : MLCtx ζ lps.length n₂) (d : Nat)
        (ς : Subst ζ lps.length n₁ n₂), (∀ y, Δ₁.findFix y = none) → E[Γ₂] ⊢ ok → E[Γ₂] ⊢ ς ⊣ Γ₁ →
        MLCtx.InstA E B lps a d ς Δ₁ Δ₂ →
        ErasesM E B lps σ Γ₂ Δ₂ (a.liftLooseBVars' 0 d) a' → HeadInv σ E a Γ₁ Δ₁ d b →
        ErasesAltM E B lps σ Γ₂ Δ₂ k (b.instantiate1' a d)
          (br.1, csubst a' (d + br.1.length) br.2)) := by
  have gmap : ∀ {d : Nat} {l : List Lean.Expr} {i : Nat} {y : Lean.Expr},
      (l.map (·.instantiate1' a d))[i]? = some y →
        ∃ y₀, l[i]? = some y₀ ∧ y₀.instantiate1' a d = y := fun h => by
    simpa only [List.getElem?_map, Option.map_eq_some_iff] using h
  have gmapB : ∀ {d : Nat} {l : List LBTerm} {i : Nat} {y : LBTerm},
      (l.map (csubst a' d))[i]? = some y → ∃ y₀, l[i]? = some y₀ ∧ csubst a' d y₀ = y :=
    fun h => by simpa only [List.getElem?_map, Option.map_eq_some_iff] using h
  have spineHI : ∀ {n₁ : Nat} {Γ₁ : Ctx ζ lps.length 0 n₁} {Δ₁ : MLCtx ζ lps.length n₁}
      {d : Nat} {c : Name} {us : List Level} {as : List Lean.Expr},
      HeadInv σ E a Γ₁ Δ₁ d (mkAppN (.const c us) as.toArray) → ∀ x ∈ as, HeadInv σ E a Γ₁ Δ₁ d x :=
    fun hi x hx hs => let ⟨h1, h2, h3⟩ := hi hs; ⟨h1, NoHead.spine.mp h2 x hx, h3⟩
  refine ⟨@ErasesM.rec ζ E B lps σ (fun {n₁} Γ₁ Δ₁ b tb _ => ∀ (n₂ : Nat) (Γ₂ : Ctx ζ lps.length 0 n₂)
      (Δ₂ : MLCtx ζ lps.length n₂) (d : Nat) (ς : Subst ζ lps.length n₁ n₂),
      (∀ y, Δ₁.findFix y = none) → E[Γ₂] ⊢ ok → E[Γ₂] ⊢ ς ⊣ Γ₁ → MLCtx.InstA E B lps a d ς Δ₁ Δ₂ →
      ErasesM E B lps σ Γ₂ Δ₂ (a.liftLooseBVars' 0 d) a' → HeadInv σ E a Γ₁ Δ₁ d b →
      ErasesM E B lps σ Γ₂ Δ₂ (b.instantiate1' a d) (csubst a' d tb))
    (fun {n₁} Γ₁ Δ₁ k b br _ => ∀ (n₂ : Nat) (Γ₂ : Ctx ζ lps.length 0 n₂)
      (Δ₂ : MLCtx ζ lps.length n₂) (d : Nat) (ς : Subst ζ lps.length n₁ n₂),
      (∀ y, Δ₁.findFix y = none) → E[Γ₂] ⊢ ok → E[Γ₂] ⊢ ς ⊣ Γ₁ → MLCtx.InstA E B lps a d ς Δ₁ Δ₂ →
      ErasesM E B lps σ Γ₂ Δ₂ (a.liftLooseBVars' 0 d) a' → HeadInv σ E a Γ₁ Δ₁ d b →
      ErasesAltM E B lps σ Γ₂ Δ₂ k (b.instantiate1' a d) (br.1, csubst a' (d + br.1.length) br.2))
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litSmall ?litBig ?litVal ?natZero ?natSucc ?casesNat ?natRec ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro,
    @ErasesAltM.rec ζ E B lps σ (fun {n₁} Γ₁ Δ₁ b tb _ => ∀ (n₂ : Nat) (Γ₂ : Ctx ζ lps.length 0 n₂)
      (Δ₂ : MLCtx ζ lps.length n₂) (d : Nat) (ς : Subst ζ lps.length n₁ n₂),
      (∀ y, Δ₁.findFix y = none) → E[Γ₂] ⊢ ok → E[Γ₂] ⊢ ς ⊣ Γ₁ → MLCtx.InstA E B lps a d ς Δ₁ Δ₂ →
      ErasesM E B lps σ Γ₂ Δ₂ (a.liftLooseBVars' 0 d) a' → HeadInv σ E a Γ₁ Δ₁ d b →
      ErasesM E B lps σ Γ₂ Δ₂ (b.instantiate1' a d) (csubst a' d tb))
    (fun {n₁} Γ₁ Δ₁ k b br _ => ∀ (n₂ : Nat) (Γ₂ : Ctx ζ lps.length 0 n₂)
      (Δ₂ : MLCtx ζ lps.length n₂) (d : Nat) (ς : Subst ζ lps.length n₁ n₂),
      (∀ y, Δ₁.findFix y = none) → E[Γ₂] ⊢ ok → E[Γ₂] ⊢ ς ⊣ Γ₁ → MLCtx.InstA E B lps a d ς Δ₁ Δ₂ →
      ErasesM E B lps σ Γ₂ Δ₂ (a.liftLooseBVars' 0 d) a' → HeadInv σ E a Γ₁ Δ₁ d b →
      ErasesAltM E B lps σ Γ₂ Δ₂ k (b.instantiate1' a d) (br.1, csubst a' (d + br.1.length) br.2))
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litSmall ?litBig ?litVal ?natZero ?natSucc ?casesNat ?natRec ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro⟩
  case bvar =>
    intro _ _ _ i n₂ Γ₂ Δ₂ d ς _ _ _ _ Ea _
    simp only [Lean.Expr.instantiate1', csubst]
    by_cases h₁ : i < d
    · simp only [h₁, ↓reduceIte, show d ≠ i by omega, show ¬ d < i by omega]; exact .bvar
    · by_cases h₂ : i = d
      · subst h₂; simp only [h₁, ↓reduceIte]; exact Ea
      · simp only [h₁, h₂, ↓reduceIte, show d ≠ i by omega, show d < i by omega]; exact .bvar
  case fvar => intro _ _ _ y _ _ _ _ _ _ _ _ _ _ _; exact .fvar
  case lam =>
    intro _ Γ₁ _ _ _ _ _ _ _ hA hAt _ ih n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    obtain ⟨u, hAu⟩ := hAt
    obtain ⟨A'', hA'', -, hd⟩ := TrM.instA hE hord hΓ₂ hς W hA hAu
    have hAt'' : E[Γ₂] ⊢ A'' typ := ⟨u, hd.right⟩
    have hς' := SubstWF.snocConv (TypeEq.ofDefEq hd) (SubstWF.lift ⟨u, hAu⟩ hς)
    simp only [Lean.Expr.instantiate1', csubst]
    refine .lam hA'' hAt'' (ih _ _ _ (d + 1) _ (noFV_pushLam hN) (.snoc hΓ₂ hAt'') hς' W.pushLam
      (ErasesM.wkLam hord hty (.snoc hΓ₂ hAt'') hcl Ea) fun hs => ?_)
    obtain ⟨hΓ₁, hn, hd₀, hfd, hhb⟩ := hi hs
    exact ⟨.snoc hΓ₁ ⟨u, hAu⟩, hn, hd₀.wk,
      by simp [MLCtx.pushLam, MLCtx.findB, MLCtx.findB_map_wk, hfd], hhb.wk hΓ₁⟩
  case letE =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hvt _ _ ihv ihb n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    obtain ⟨T, hvT⟩ := hvt
    obtain ⟨v'', hv'', hcv, hd⟩ := TrM.instA hE hord hΓ₂ hς W hv hvT
    simp only [Lean.Expr.instantiate1', csubst]
    refine .letE hv'' ⟨_, hd.right⟩
      (ihv _ _ _ d ς hN hΓ₂ hς W Ea fun hs => let ⟨h1, h2, h3⟩ := hi hs; ⟨h1, h2.1, h3⟩)
      (ihb _ _ _ (d + 1) ς (noFV_cons hN _) hΓ₂ hς (W.cons hcv)
        (ErasesM.wkLet hord hty _ hΓ₂ hcl Ea) fun hs => ?_)
    obtain ⟨hΓ₁, hn, hd₀, hfd, hhb⟩ := hi hs
    exact ⟨hΓ₁, hn.2, hd₀, by simpa [MLCtx.findB] using hfd, hhb⟩
  case app =>
    intro f _ _ _ _ _ _ hns _ _ ihf iha n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    simp only [Lean.Expr.instantiate1', csubst]
    refine .app (fun ⟨c, us, hc, hs⟩ => ?_)
      (ihf _ _ _ d ς hN hΓ₂ hς W Ea fun hs => let ⟨h1, h2, h3⟩ := hi hs; ⟨h1, h2.2.1, h3⟩)
      (iha _ _ _ d ς hN hΓ₂ hς W Ea fun hs => let ⟨h1, h2, h3⟩ := hi hs; ⟨h1, h2.2.2, h3⟩)
    by_cases hfd : f.getAppFn = .bvar d
    · rw [inst_getAppFn_bvar hfd, liftLooseBVars'_getAppFn] at hc
      have hsa : SpecialSpine σ a := ⟨c, us, liftLooseBVars'_eq_const hc, hs⟩
      exact (hi hsa).2.1.1 hfd
    · exact hns ⟨c, us, inst_getAppFn_const hfd hc, hs⟩
  case const =>
    intro _ _ _ _ _ hat hsa hnr _ _ _ _ _ _ _ _ _ _ _
    exact .const hat hsa hnr
  case fixVar =>
    intro _ _ _ _ _ _ _ _ _ hF _ _ _ _ _ hN _ _ _ _ _
    rw [hN] at hF
    cases hF
  case constFix =>
    intro _ _ _ _ _ _ _ _ _ _ hci hdef hcas hat hax hpre hca hp ht hb hcl' hfv _ _ _ _ d
      _ _ _ _ _ _ _
    rw [TargetSubst.csubst_closedn a' _ 0 d
      (by simpa [closedn, closednD] using hcl') (Nat.zero_le _)]
    exact .constFix hci hdef hcas hat hax hpre hca hp ht hb hcl' hfv
  case ctor =>
    intro _ _ _ _ _ _ _ as _ hcv hnN hnp hid hle hlen _ ih n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    rw [inst_spine, csubst_mkApps]
    have hc0 : ∀ iid i, csubst a' d (.construct iid i List.nil) = .construct iid i List.nil :=
      fun _ _ => by simp [csubst, csubstL]
    rw [hc0]
    refine .ctor hcv hnN hnp hid (by simpa using hle) (by simpa using hlen) fun i x x' hx hx' => ?_
    obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
    obtain ⟨x₀', hx₀', rfl⟩ := gmapB hx'
    exact ih i x₀ x₀' hx₀ hx₀' _ _ _ d ς hN hΓ₂ hς W Ea
      (spineHI hi x₀ (List.mem_of_getElem? hx₀))
  case cases =>
    intro c iv _ _ _ _ _ maj _ pre alts extra _ _ hco hnN hnr hss hid hpre halts _ hbrs hcf _ hlex _
      ihm iha ihe n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    have hi' := spineHI hi
    rw [inst_spine, csubst_mkApps]
    simp only [List.map_append, List.map_cons, List.map_nil, csubst]
    refine .cases hco hnN hnr hss hid (by simpa using hpre) (by simpa using halts)
      (ihm _ _ _ d ς hN hΓ₂ hς W Ea (hi' maj (by simp)))
      (by simp [csubstB_eq, hbrs]) hcf
      (fun i cn alt br k h1 h2 h3 h4 => ?_) (by simpa using hlex) (fun i x x' hx hx' => ?_)
    · obtain ⟨a₀, ha₀, rfl⟩ := gmap h2
      rw [csubstB_eq, List.getElem?_map, Option.map_eq_some_iff] at h3
      obtain ⟨br₀, hbr₀, rfl⟩ := h3
      exact iha i cn a₀ br₀ k h1 ha₀ hbr₀ h4 _ _ _ d ς hN hΓ₂ hς W Ea
        (hi' a₀ (by simp [List.mem_of_getElem? ha₀]))
    · obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
      obtain ⟨x₀', hx₀', rfl⟩ := gmapB hx'
      exact ihe i x₀ x₀' hx₀ hx₀' _ _ _ d ς hN hΓ₂ hς W Ea
        (hi' x₀ (by simp [List.mem_of_getElem? hx₀]))
  case casesReduced =>
    intro c iv _ _ _ _ _ alt _ _ maj pre extra _ hco hfe hcs hcv hidx hpre _ hlex _ iha ihe
      n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    have hi' := spineHI hi
    rw [inst_spine, csubst_mkApps]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate]
    have hbox : csubst a' d .box = .box := rfl
    rw [hbox]
    refine .casesReduced hco hfe hcs hcv hidx (by simpa using hpre)
      (iha _ _ _ d ς hN hΓ₂ hς W Ea (hi' alt (by simp))) (by simpa using hlex)
      fun i x x' hx hx' => ?_
    obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
    obtain ⟨x₀', hx₀', rfl⟩ := gmapB hx'
    exact ihe i x₀ x₀' hx₀ hx₀' _ _ _ d ς hN hΓ₂ hς W Ea
      (hi' x₀ (by simp [List.mem_of_getElem? hx₀]))
  case eta =>
    intro c _ _ _ _ _ _ _ heta _ ih n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    rw [inst_spine]
    refine .eta (etaSpine?_inst a d (hty c) heta) (ih _ _ _ d ς hN hΓ₂ hς W Ea fun hs => ?_)
    obtain ⟨h1, h2, h3⟩ := hi hs
    exact ⟨h1, NoHead.etaSpine heta (NoHead.spine.mp h2), h3⟩
  case proj =>
    intro _ _ _ _ _ _ _ _ _ hss hid hS hsort _ ih n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    simp only [Lean.Expr.instantiate1', csubst]
    exact .proj hss hid hS hsort (ih _ _ _ d ς hN hΓ₂ hς W Ea hi)
  case litSmall => intro _ _ _ _ hk _ _ _ _ _ _ _ _ _ _ _; exact .litSmall hk
  case litBig =>
    intro _ _ _ _ _ hk _ ih n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    have h := ih _ _ _ d ς hN hΓ₂ hς W Ea (fun hs => let ⟨h1, _, h3⟩ := hi hs; ⟨h1, natLimbSplit_noHead, h3⟩)
    rw [natLimbSplit_inst] at h
    exact .litBig hk h
  case litVal =>
    intro _ _ _ k _ _ _ d _ _ _ _ _ _ _
    rw [TargetSubst.csubst_closedn a' _ 0 d (enc_closed0 k) (Nat.zero_le _)]
    exact .litVal
  case natZero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact .natZero
  case natSucc =>
    intro _ _ _ _ _ _ _ ih n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    simp only [Lean.Expr.instantiate1', app2K, csubst, csubst_primN]
    exact .natSucc (ih _ _ _ d ς hN hΓ₂ hς W Ea fun hs => let ⟨h1, h2, h3⟩ := hi hs; ⟨h1, h2.2.2, h3⟩)
  case casesNat =>
    intros; rename_i hco hnat _ _ _ hlex _ ihd ihz ihs ihe n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    have hi' := spineHI hi
    rw [inst_spine, csubst_mkApps]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [csubst_casesNatT hcl]
    refine .casesNat hco hnat (ihd _ _ _ d ς hN hΓ₂ hς W Ea (hi' _ (by simp)))
      (ihz _ _ _ d ς hN hΓ₂ hς W Ea (hi' _ (by simp)))
      (ihs _ _ _ d ς hN hΓ₂ hς W Ea (hi' _ (by simp))) (by simpa using hlex)
      fun i x x' hx hx' => ?_
    obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
    obtain ⟨x₀', hx₀', rfl⟩ := gmapB hx'
    exact ihe i x₀ x₀' hx₀ hx₀' _ _ _ d ς hN hΓ₂ hς W Ea
      (hi' x₀ (by simp [List.mem_of_getElem? hx₀]))
  case natRec =>
    intro _ _ _ _ _ _ as _ hcr hall hlen _ ih n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    rw [inst_spine, csubst_mkApps]
    have hc0 : csubst a' d (.const (toKername ``Nat.rec)) = .const (toKername ``Nat.rec) := rfl
    rw [hc0]
    refine .natRec hcr hall (by simpa using hlen) fun i x x' hx hx' => ?_
    obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
    obtain ⟨x₀', hx₀', rfl⟩ := gmapB hx'
    exact ih i x₀ x₀' hx₀ hx₀' _ _ _ d ς hN hΓ₂ hς W Ea
      (spineHI hi x₀ (List.mem_of_getElem? hx₀))
  case quotMk =>
    intros; rename_i hcq hk _ hlex _ iha ihe n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    have hi' := spineHI hi
    rw [inst_spine, csubst_mkApps]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine .quotMk hcq hk (iha _ _ _ d ς hN hΓ₂ hς W Ea (hi' _ (by simp))) (by simpa using hlex)
      fun i x x' hx hx' => ?_
    obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
    obtain ⟨x₀', hx₀', rfl⟩ := gmapB hx'
    exact ihe i x₀ x₀' hx₀ hx₀' _ _ _ d ς hN hΓ₂ hς W Ea
      (hi' x₀ (by simp [List.mem_of_getElem? hx₀]))
  case quotLift =>
    intros; rename_i hcq hk _ _ hlex _ ihf ihq ihe n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    have hi' := spineHI hi
    rw [inst_spine, csubst_mkApps]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine .quotLift hcq hk (ihf _ _ _ d ς hN hΓ₂ hς W Ea (hi' _ (by simp)))
      (ihq _ _ _ d ς hN hΓ₂ hς W Ea (hi' _ (by simp))) (by simpa using hlex) fun i x x' hx hx' => ?_
    obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
    obtain ⟨x₀', hx₀', rfl⟩ := gmapB hx'
    exact ihe i x₀ x₀' hx₀ hx₀' _ _ _ d ς hN hΓ₂ hς W Ea
      (hi' x₀ (by simp [List.mem_of_getElem? hx₀]))
  case recLet =>
    intro _ rv _ minors F _ _ _ maj maj' ps ms mins is extra mins' is' extra' hcr hnN hF hps hms hmins
      his hlm _ hli _ _ hle _ ihmin ihis ihmaj ihext n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    have hi' := spineHI hi
    obtain ⟨hml, hFc, -⟩ := RecLam.RecFixOf.closed hF
    have hz : (mins'.zip minors).length = rv.numMinors := by
      simp only [List.length_zip]; omega
    rw [RecLam.csubst_recLetTerm hcl d rv.numMinors hz hFc, inst_spine,
      show (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).map (·.instantiate1' a d) =
        ps.map (·.instantiate1' a d) ++ ms.map (·.instantiate1' a d) ++
          mins.map (·.instantiate1' a d) ++ is.map (·.instantiate1' a d) ++
            [maj.instantiate1' a d] ++ extra.map (·.instantiate1' a d) by simp]
    refine .recLet hcr hnN hF (by simpa using hps) (by simpa using hms) (by simpa using hmins)
      (by simpa using his) (by simpa using hlm) (fun i x x' hx hx' => ?_) (by simpa using hli)
      (fun i x x' hx hx' => ?_) (ihmaj _ _ _ d ς hN hΓ₂ hς W Ea (hi' maj (by simp)))
      (by simpa using hle) (fun i x x' hx hx' => ?_)
    · obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
      obtain ⟨x₀', hx₀', rfl⟩ := gmapB hx'
      exact ihmin i x₀ x₀' hx₀ hx₀' _ _ _ d ς hN hΓ₂ hς W Ea
        (hi' x₀ (by simp [List.mem_of_getElem? hx₀]))
    · obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
      obtain ⟨x₀', hx₀', rfl⟩ := gmapB hx'
      exact ihis i x₀ x₀' hx₀ hx₀' _ _ _ d ς hN hΓ₂ hς W Ea
        (hi' x₀ (by simp [List.mem_of_getElem? hx₀]))
    · obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
      obtain ⟨x₀', hx₀', rfl⟩ := gmapB hx'
      exact ihext i x₀ x₀' hx₀ hx₀' _ _ _ d ς hN hΓ₂ hς W Ea
        (hi' x₀ (by simp [List.mem_of_getElem? hx₀]))
  case recFix =>
    intro _ rv _ minors F _ _ _ maj maj' ps ms mins is extra ws is' extra' hcr hnN hF hps hms hmins
      his hlw _ hws hli _ _ hle _ ihmin ihis ihmaj ihext n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    have hi' := spineHI hi
    obtain ⟨hml, hFc, hFx⟩ := RecLam.RecFixOf.closed hF
    have hG := RecLam.substl_fix (ws := ws) (by rw [← hlw, hmins]; exact hFc) hFx
      fun w hw => ⟨(hws w hw).1, (hws w hw).2.1⟩
    rw [csubst_mkApps, TargetSubst.csubst_closedn a' _ 0 d hG.1 (Nat.zero_le _), inst_spine,
      show (ps ++ ms ++ mins ++ is ++ [maj] ++ extra).map (·.instantiate1' a d) =
        ps.map (·.instantiate1' a d) ++ ms.map (·.instantiate1' a d) ++
          mins.map (·.instantiate1' a d) ++ is.map (·.instantiate1' a d) ++
            [maj.instantiate1' a d] ++ extra.map (·.instantiate1' a d) by simp,
      List.map_append, List.map_append, List.map_singleton]
    refine .recFix hcr hnN hF (by simpa using hps) (by simpa using hms) (by simpa using hmins)
      (by simpa using his) (by simpa using hlw) (fun i x x' hx hx' => ?_) hws (by simpa using hli)
      (fun i x x' hx hx' => ?_) (ihmaj _ _ _ d ς hN hΓ₂ hς W Ea (hi' maj (by simp)))
      (by simpa using hle) (fun i x x' hx hx' => ?_)
    · obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
      have h1 := ihmin i x₀ x' hx₀ hx' _ _ _ d ς hN hΓ₂ hς W Ea
        (hi' x₀ (by simp [List.mem_of_getElem? hx₀]))
      rwa [TargetSubst.csubst_closedn a' x' 0 d (hws x' (List.mem_of_getElem? hx')).1
        (Nat.zero_le _)] at h1
    · obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
      obtain ⟨x₀', hx₀', rfl⟩ := gmapB hx'
      exact ihis i x₀ x₀' hx₀ hx₀' _ _ _ d ς hN hΓ₂ hς W Ea
        (hi' x₀ (by simp [List.mem_of_getElem? hx₀]))
    · obtain ⟨x₀, hx₀, rfl⟩ := gmap hx
      obtain ⟨x₀', hx₀', rfl⟩ := gmapB hx'
      exact ihext i x₀ x₀' hx₀ hx₀' _ _ _ d ς hN hΓ₂ hς W Ea
        (hi' x₀ (by simp [List.mem_of_getElem? hx₀]))
  case mdata =>
    intro _ _ _ _ _ _ _ ih n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    exact .mdata (ih _ _ _ d ς hN hΓ₂ hς W Ea hi)
  case box =>
    intro _ _ _ _ hb n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W _ _
    obtain ⟨t, ht, T, htT, hA⟩ := hb
    obtain ⟨t'', ht'', -, hd⟩ := TrM.instA hE hord hΓ₂ hς W ht htT
    exact .box ⟨t'', ht'', IsErasable.of_defeq hd (erasableTy_subst hς hA)⟩
  case done =>
    intro _ _ _ _ _ _ ih n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    exact .done (ih _ _ _ d ς hN hΓ₂ hς W Ea hi)
  case alam =>
    intro _ _ _ _ _ _ _ _ _ _ _ hA hAt _ ih n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    obtain ⟨u, hAu⟩ := hAt
    obtain ⟨A'', hA'', -, hd⟩ := TrM.instA hE hord hΓ₂ hς W hA hAu
    have hAt'' : E[Γ₂] ⊢ A'' typ := ⟨u, hd.right⟩
    have hς' := SubstWF.snocConv (TypeEq.ofDefEq hd) (SubstWF.lift ⟨u, hAu⟩ hς)
    simp only [Lean.Expr.instantiate1', List.length_cons]
    have := ih _ _ _ (d + 1) _ (noFV_pushLam hN) (.snoc hΓ₂ hAt'') hς' W.pushLam
      (ErasesM.wkLam hord hty (.snoc hΓ₂ hAt'') hcl Ea) fun hs => by
        obtain ⟨hΓ₁, hn, hd₀, hfd, hhb⟩ := hi hs
        exact ⟨.snoc hΓ₁ ⟨u, hAu⟩, hn, hd₀.wk,
          by simp [MLCtx.pushLam, MLCtx.findB, MLCtx.findB_map_wk, hfd], hhb.wk hΓ₁⟩
    rw [show d + 1 + _ = d + (_ + 1) from Nat.add_right_comm _ _ _] at this
    exact .lam hA'' hAt'' this
  case intro =>
    intro _ _ _ e _ _ _ _ _ _ _ he hty' _ ih n₂ Γ₂ Δ₂ d ς hN hΓ₂ hς W Ea hi
    obtain ⟨e'', he'', -, hd⟩ := TrM.instA hE hord hΓ₂ hς W he hty'
    obtain ⟨_, hfa⟩ := hty'.regular
    obtain ⟨_, _, hA', -, -⟩ := hfa.forallE_ty_inv
    have hT := hd.right
    simp only [Expr.subst] at hT
    have hA's := IsType.substitution ⟨_, hA'⟩ hς
    refine .intro he'' hT ?_
    have := ih _ _ _ (d + 1) _ (noFV_pushLam hN) (.snoc hΓ₂ hA's) (SubstWF.lift ⟨_, hA'⟩ hς) W.pushLam
      (ErasesM.wkLam hord hty (.snoc hΓ₂ hA's) hcl Ea) fun hs => by
        obtain ⟨hΓ₁, hn, hd₀, hfd, hhb⟩ := hi hs
        refine ⟨.snoc hΓ₁ ⟨_, hA'⟩, ⟨fun hfn => ?_, ?_, trivial⟩, hd₀.wk,
          by simp [MLCtx.pushLam, MLCtx.findB, MLCtx.findB_map_wk, hfd], hhb.wk hΓ₁⟩
        · rw [liftLooseBVars'_getAppFn] at hfn
          have hfn' : e.getAppFn = .bvar d := by
            generalize e.getAppFn = g at hfn
            cases g <;> simp only [Lean.Expr.liftLooseBVars', Lean.Expr.bvar.injEq,
              reduceCtorEq] at hfn
            split_ifs at hfn <;> (congr 1; omega)
          cases e with
          | bvar i =>
            simp only [Lean.Expr.getAppFn, Lean.Expr.bvar.injEq] at hfn'
            subst hfn'
            have := PreTr.bvar_inv (PreTr.ofTrM he)
            rw [hfd] at this
            cases this
            exact HB.false hE hΓ₁ hhb hty'
          | app f x => exact hn.1 hfn'
          | _ => simp [Lean.Expr.getAppFn] at hfn'
        · exact NoHead.lift (c := 0) (k := 1) (Nat.zero_le d) hn
    simp only [Lean.Expr.instantiate1', show 0 < d + 1 by omega, ↓reduceIte,
      List.length_cons] at this ⊢
    rw [lift_inst_below a e (s := 0) (k := 1) (Nat.zero_le d),
      show d + 1 + _ = d + (_ + 1) from Nat.add_right_comm _ _ _] at this
    exact this


/-- The premises of the generalised substitution at depth `0`, for a λ-bound variable. -/
theorem inst_setupM {P : List ConstantInfo} {σ : EvalEnv} {n : Nat}
    {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {a b : Lean.Expr} {a' : LBTerm}
    {b₀ : Expr ζ lps.length (n + 1)} {a₀ : Expr ζ lps.length n}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hsub : SubEnv σ.decls P)
    {A : Expr ζ lps.length n} {T : Expr ζ lps.length (n + 1)} (hval : SrcValue σ a)
    (htb : TrM E B lps (Γ.snoc A) (Δ.pushLam none) b b₀) (hbT : E[Γ.snoc A] ⊢ b₀ : T)
    (ha : ErasesM E B lps σ Γ Δ a a') (hta : TrM E B lps Γ Δ a a₀) (hA : E[Γ] ⊢ a₀ : A) :
    E[Γ] ⊢ Subst.id.extend a₀ ⊣ Γ.snoc A ∧
      MLCtx.InstA E B lps a 0 (Subst.id.extend a₀) (Δ.pushLam none) Δ ∧
      ErasesM E B lps σ Γ Δ (a.liftLooseBVars' 0 0) a' ∧
      HeadInv σ E a (Γ.snoc A) (Δ.pushLam none) 0 b := by
  have hord := henv.metaOrderOK
  obtain ⟨u, hAu⟩ := hA.regular
  have hΓA : E[Γ.snoc A] ⊢ ok := .snoc hΓ ⟨u, hAu⟩
  have W : MLCtx.InstA E B lps a 0 (Subst.id.extend a₀) (Δ.pushLam none) Δ := by
    constructor
    · intro i t ht
      cases i with
      | zero =>
        simp only [MLCtx.pushLam, MLCtx.findB, MLDecl.denote, Option.some.injEq] at ht
        subst ht
        refine ⟨by omega, fun _ => ⟨a₀, ?_, ?_⟩, by omega⟩
        · rw [liftLooseBVars'_zero]; exact PreTr.ofTrM hta
        · simp only [Expr.subst, Subst.extend_last]; exact fun {_ _} => .refl
      | succ i =>
        simp only [MLCtx.pushLam, MLCtx.findB, MLCtx.findB_map_wk, Option.map_eq_some_iff] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        refine ⟨by omega, by omega, fun _ => ⟨u, by simpa using hu, ?_⟩⟩
        rw [Expr.wk_subst_extend, Expr.subst_id]
        exact fun {_ _} => .refl
    · intro x t ht
      simp only [MLCtx.pushLam, MLCtx.findF, MLCtx.findF_map_wk, Option.map_eq_some_iff] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      refine ⟨u, hu, ?_⟩
      rw [Expr.wk_subst_extend, Expr.subst_id]
      exact fun {_ _} => .refl
  have hς : E[Γ] ⊢ Subst.id.extend a₀ ⊣ Γ.snoc A :=
    SubstEq.extend (by simpa using hA) (SubstWF.id hΓ)
  have Ea : ErasesM E B lps σ Γ Δ (a.liftLooseBVars' 0 0) a' := by
    rw [liftLooseBVars'_zero]; exact ha
  have hfd : (Δ.pushLam none).findB 0 = some (.var (Fin.last n)) := by
    simp [MLCtx.pushLam, MLCtx.findB, MLDecl.denote]
  refine ⟨hς, W, Ea, fun hs => ?_⟩
  have hhb := HB.var_of_node hΓ hΓA hA (node_of_value henv hsub hval hs hta)
  refine ⟨hΓA, ?_, _, hfd, hhb⟩
  exact PreTr.noHead hE hord (PreTr.ofTrM htb) (ρ := Ren.id) hfd hΓA
    (by rw [Expr.rename_id]; exact hhb) ⟨_, by rw [Expr.rename_id]; exact hbT⟩

/-- Substitution of a typed source value for the innermost bound variable of a typed body, under
locals without fix variables: the erasure of the instantiated body is the closed substitution of
the value's erasure into the body's erasure. Reference: `erases_subst0` (`MR E/ESubstitution.v:612`), with `wf_ext`,
`wf_local` and the typings of the body and the value as `henv`, `hsub`, `hE`, `hΓ` and the
typed translations. -/
theorem ErasesM.inst {P : List ConstantInfo} {σ : EvalEnv} {n : Nat}
    {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {a b : Lean.Expr} {b' a' : LBTerm}
    {b₀ : Expr ζ lps.length (n + 1)} {a₀ : Expr ζ lps.length n}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hsub : SubEnv σ.decls P)
    {A : Expr ζ lps.length n} {T : Expr ζ lps.length (n + 1)} (hval : SrcValue σ a)
    (hb : ErasesM E B lps σ (Γ.snoc A) (Δ.pushLam none) b b')
    (htb : TrM E B lps (Γ.snoc A) (Δ.pushLam none) b b₀) (hbT : E[Γ.snoc A] ⊢ b₀ : T)
    (ha : ErasesM E B lps σ Γ Δ a a')
    (hta : TrM E B lps Γ Δ a a₀) (hA : E[Γ] ⊢ a₀ : A) (hcl : closedn 0 a' = true)
    (hΔ : ∀ y, Δ.findFix y = none) :
    ErasesM E B lps σ Γ Δ (b.instantiate1' a) (csubst a' 0 b') := by
  have hty : ∀ c ci, findDecl σ.decls c = some ci → AbsFV.LBV 0 ci.type :=
    fun c ci h => (AbsFV.closed_types henv hsub c ci h).1
  obtain ⟨hς, W, Ea, hi⟩ := inst_setupM henv hE hΓ hsub hval htb hbT ha hta hA
  exact (ErasesM.instG hE henv.metaOrderOK hty hcl).1 _ _ _ _ _ hb _ _ _ 0 _ (noFV_pushLam hΔ) hΓ hς
    W Ea hi

/-- Substitution of a typed source value into a `casesOn` alternative erased under its field
binders, under locals without fix variables: the branch's body is substituted below the field
binders (the step of `iotaRed`, `MR E/EGlobalEnv.v:281 iota_red`, `substl`). Reference:
`erases_subst0` (`MR E/ESubstitution.v:612`) on the branches of `MR E/Extract.v:111 erases_tCase`.
-/
theorem ErasesAltM.inst {P : List ConstantInfo} {σ : EvalEnv} {n k : Nat}
    {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {a b : Lean.Expr} {a' t : LBTerm}
    {ns : List BinderName} {b₀ : Expr ζ lps.length (n + 1)} {a₀ : Expr ζ lps.length n}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hsub : SubEnv σ.decls P)
    {A : Expr ζ lps.length n} {T : Expr ζ lps.length (n + 1)} (hval : SrcValue σ a)
    (hb : ErasesAltM E B lps σ (Γ.snoc A) (Δ.pushLam none) k b (ns, t))
    (htb : TrM E B lps (Γ.snoc A) (Δ.pushLam none) b b₀) (hbT : E[Γ.snoc A] ⊢ b₀ : T)
    (ha : ErasesM E B lps σ Γ Δ a a')
    (hta : TrM E B lps Γ Δ a a₀) (hA : E[Γ] ⊢ a₀ : A) (hcl : closedn 0 a' = true)
    (hΔ : ∀ y, Δ.findFix y = none) :
    ErasesAltM E B lps σ Γ Δ k (b.instantiate1' a) (ns, csubst a' ns.length t) := by
  have hty : ∀ c ci, findDecl σ.decls c = some ci → AbsFV.LBV 0 ci.type :=
    fun c ci h => (AbsFV.closed_types henv hsub c ci h).1
  obtain ⟨hς, W, Ea, hi⟩ := inst_setupM henv hE hΓ hsub hval htb hbT ha hta hA
  have := (ErasesM.instG hE henv.metaOrderOK hty hcl).2 _ _ _ _ _ _ hb _ _ _ 0 _ (noFV_pushLam hΔ)
    hΓ hς W Ea hi
  simpa using this

end

end EraseProof.Machine
