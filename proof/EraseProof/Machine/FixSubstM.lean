import EraseProof.Machine.Inst
import EraseProof.Relation.FixSubst

/-!
# Free variables in the λ□ terms of the `.machine` rules

`enc m` is the λ□ encoding of the number `m`; it has no free variable (`enc_noFVar`). `toBvar x k`
replaces the free variable `x` by the bound variable `k`. It does not change a primitive number
(`toBvar_primN`), and on the case analysis `casesNatT` of a number it acts on the major and on the two
branches (`toBvar_casesNatT`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open EraseProof.FixSubst

namespace EraseProof.Machine

theorem enc_noFVar (m : Nat) (x : FVarId) : hasFVar x (enc m) = false := by
  unfold enc
  split
  · rfl
  · simp only [limbVal, hasFVar]
    rcases Bool.eq_false_or_eq_true (hasFVar x (mkApps (.bvar 0) ((limbs m).map primN))) with h | h
    · rcases RecLam.hasFVar_mkApps h with h | ⟨b, hb, h⟩
      · cases h
      · obtain ⟨d, -, rfl⟩ := List.mem_map.mp hb
        cases h
    · exact h

theorem toBvar_primN (x : FVarId) (k m : Nat) : _root_.toBvar x k (primN m) = primN m := rfl

theorem toBvar_casesNatT (x : FVarId) (k : Nat) (nn : BinderName) (d z s : LBTerm) :
    _root_.toBvar x k (casesNatT nn d (lbLift 1 0 z) (lbLift 1 0 s)) =
      casesNatT nn (_root_.toBvar x k d) (lbLift 1 0 (_root_.toBvar x k z))
        (lbLift 1 0 (_root_.toBvar x k s)) := by
  have hz := TargetLift.toBvar_lbLift x 1 z k 0 (Nat.zero_le _)
  have hs := TargetLift.toBvar_lbLift x 1 s k 0 (Nat.zero_le _)
  simp [casesNatT, _root_.toBvar, _root_.toBvarAlts, app2K, toBvar_primN, hz, hs]

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

theorem ErasesM.fixSubstE {σ : EvalEnv} {F : LBTerm} {x : FVarId} {c₀ : Name}
    {us₀ : List Level} {kind : Metalean.ConstKind} {nl : Nat}
    {ηx : Metalean.Head ζ (.const kind nl)} {lsx : Fin nl → Metalean.Level lps.length}
    (hF : closedn 0 F = true)
    (hty : ∀ c ci, findDecl σ.decls c = some ci → FVarsIn (fun _ => False) ci.type)
    (hinj : ∀ {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n) (c : Name)
      (us : List Level), TrM E B lps Γ Δ (.const c us) (.const ηx lsx) → c = c₀)
    (hc : ∀ {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n),
      ErasesM E B lps σ Γ Δ (.const c₀ us₀) F)
    (hk0 : c₀ ≠ ``Nat.add ∧ c₀ ≠ ``Nat.shiftLeft)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {r : LBTerm} (h : ErasesM E B lps σ Γ Δ e r) :
    ∀ (k : Nat) (Δ₀ : MLCtx ζ lps.length n), Δ.findFix x = some (.const ηx lsx) →
      MLCtx.Drop x Δ Δ₀ → FVarsIn (· ≠ x) e → ConstAtE c₀ us₀ e → closedn k r = true →
      ErasesM E B lps σ Γ Δ₀ e (csubst F k (_root_.toBvar x k r)) := by
  have pushX : ∀ {n : Nat} {Δ : MLCtx ζ lps.length n}, Δ.findFix x = some (.const ηx lsx) →
      (Δ.pushLam none).findFix x = some (.const ηx lsx) := by
    intro _ _ h
    simp [MLCtx.pushLam, MLCtx.findFix, MLCtx.findFix_map_wk, h, Metalean.Expr.wk,
      Metalean.Expr.wkFrom, Metalean.Expr.rename]
  have spineF : ∀ {c : Name} {us : List Level} {as : List Lean.Expr},
      FVarsIn (· ≠ x) (mkAppN (.const c us) as.toArray) → ∀ a ∈ as, FVarsIn (· ≠ x) a := by
    intro _ _ _ h
    rw [mkAppN_toArray, FVarsIn_foldl] at h
    exact h.2
  have spineQ : ∀ {c : Name} {us : List Level} {as : List Lean.Expr},
      ConstAtE c₀ us₀ (mkAppN (.const c us) as.toArray) → ∀ a ∈ as, ConstAtE c₀ us₀ a := by
    intro _ _ _ h
    rw [mkAppN_toArray, ConstAtE_foldl] at h
    exact h.2
  have gmapB : ∀ {k : Nat} {l : List LBTerm} {i : Nat} {y : LBTerm},
      (l.map fun a => csubst F k (_root_.toBvar x k a))[i]? = some y →
        ∃ y₀, l[i]? = some y₀ ∧ csubst F k (_root_.toBvar x k y₀) = y :=
    fun h => by simpa only [List.getElem?_map, Option.map_eq_some_iff] using h
  have mem : ∀ {l : List Lean.Expr} {i : Nat} {y : Lean.Expr}, l[i]? = some y → y ∈ l :=
    fun h => List.mem_of_getElem? h
  refine ErasesM.rec
    (motive_1 := fun Γ Δ e r _ => ∀ (k : Nat) Δ₀, Δ.findFix x = some (.const ηx lsx) →
      MLCtx.Drop x Δ Δ₀ → FVarsIn (· ≠ x) e → ConstAtE c₀ us₀ e → closedn k r = true →
      ErasesM E B lps σ Γ Δ₀ e (csubst F k (_root_.toBvar x k r)))
    (motive_2 := fun Γ Δ m e br _ => ∀ (k : Nat) Δ₀, Δ.findFix x = some (.const ηx lsx) →
      MLCtx.Drop x Δ Δ₀ → FVarsIn (· ≠ x) e → ConstAtE c₀ us₀ e →
      closedn (k + br.1.length) br.2 = true →
      ErasesAltM E B lps σ Γ Δ₀ m e
        (br.1, csubst F (k + br.1.length) (_root_.toBvar x (k + br.1.length) br.2)))
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litSmall ?litBig ?litVal ?natZero ?natSucc ?casesNat ?natRec ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro h
  case bvar =>
    intro _ _ _ i k _ _ _ _ _ hcl
    simp only [closedn, decide_eq_true_eq] at hcl
    simp only [_root_.toBvar, csubst, show k ≠ i by omega, show ¬ k < i by omega, ↓reduceIte]
    exact .bvar
  case fvar =>
    intro _ _ _ y k _ _ _ he _ _
    have hy : (y == x) = false := by
      rcases Bool.eq_false_or_eq_true (y == x) with h' | h'
      · exact absurd ((fvarId_beq_iff y x).mp h') he
      · exact h'
    simp only [_root_.toBvar, hy, Bool.false_eq_true, ↓reduceIte, csubst]
    exact .fvar
  case lam =>
    intro _ _ _ _ _ _ _ _ _ hA hAt _ ih k _ hx W he hq hcl
    simp only [_root_.toBvar, csubst]
    exact .lam (TrM.dropF hA W he.1) hAt (ih (k + 1) _ (pushX hx) W.pushLam he.2 hq hcl)
  case letE =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hvt _ _ ihv ihb k _ hx W he hq hcl
    simp only [closedn, Bool.and_eq_true] at hcl
    simp only [_root_.toBvar, csubst]
    exact .letE (TrM.dropF hv W he.2.1) hvt (ihv k _ hx W he.2.1 hq.1 hcl.1)
      (ihb (k + 1) _ hx (W.cons _) he.2.2 hq.2 hcl.2)
  case app =>
    intro _ _ _ _ _ _ _ hns _ _ ihf iha k _ hx W he hq hcl
    simp only [closedn, Bool.and_eq_true] at hcl
    simp only [_root_.toBvar, csubst]
    exact .app hns (ihf k _ hx W he.1 hq.1 hcl.1) (iha k _ hx W he.2 hq.2 hcl.2)
  case const =>
    intro _ _ _ _ _ hat hsa hnr _ _ _ _ _ _ _
    exact .const hat hsa hnr
  case fixVar =>
    intro _ c _ _ us y _ hat hT hF k _ hx W _ hq _
    have hT' := TrM.dropF hT W trivial
    by_cases hy : y = x
    · subst hy
      rw [hx] at hF
      cases hF
      have hyy : (y == y) = true := (fvarId_beq_iff y y).mpr rfl
      simp only [_root_.toBvar, hyy, ↓reduceIte, csubst]
      obtain rfl := hinj _ _ c us hT'
      rw [hq rfl]
      exact hc _ _
    · have hyx : (y == x) = false := by
        rcases Bool.eq_false_or_eq_true (y == x) with h' | h'
        · exact absurd ((fvarId_beq_iff y x).mp h') hy
        · exact h'
      simp only [_root_.toBvar, hyx, Bool.false_eq_true, ↓reduceIte, csubst]
      exact .fixVar hat hT' (W.2.2 y _ hy hF)
  case constFix =>
    intro _ _ _ _ _ _ _ _ _ _ hci hdef hcas hat hax hpre hca hp ht hb hcl' hfv _ k _ _ _ _ _ _
    rw [sub_closed k (by simpa [closedn, closednD] using hcl')
      (by simp [hasFVar, hasFVarD, hfv x])]
    exact .constFix hci hdef hcas hat hax hpre hca hp ht hb hcl' hfv
  case ctor =>
    intro _ _ _ _ _ _ _ as _ hcv hnN hnp hid hle hlen _ ih k _ hx W he hq hcl
    rw [AbsFV.closedn_mkApps] at hcl
    rw [sub_mkApps]
    refine .ctor hcv hnN hnp hid hle (by simpa using hlen) fun i a a' ha ha' => ?_
    obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
    exact ih i a a₀' ha ha₀' k _ hx W (spineF he a (mem ha)) (spineQ hq a (mem ha))
      (hcl.2 _ (List.mem_of_getElem? ha₀'))
  case cases =>
    intro c iv _ _ _ _ _ maj _ pre alts extra _ _ hco hnN hnr hss hid hpre halts _ hbrs hcf _ hlex _
      ihm iha ihe k _ hx W he hq hcl
    have he' := spineF he
    have hq' := spineQ hq
    rw [AbsFV.closedn_mkApps] at hcl
    obtain ⟨hcase, hext⟩ := hcl
    simp only [closedn, Bool.and_eq_true] at hcase
    rw [sub_mkApps]
    simp only [_root_.toBvar, csubst, sub_alts]
    refine .cases hco hnN hnr hss hid hpre halts (ihm k _ hx W (he' maj (by simp))
      (hq' maj (by simp)) hcase.1)
      (by simp [hbrs]) hcf (fun i cn alt br m h1 h2 h3 h4 => ?_) (by simpa using hlex)
      (fun i a a' ha ha' => ?_)
    · rw [List.getElem?_map, Option.map_eq_some_iff] at h3
      obtain ⟨br₀, hbr₀, rfl⟩ := h3
      exact iha i cn alt br₀ m h1 h2 hbr₀ h4 k _ hx W (he' alt (by simp [mem h2]))
        (hq' alt (by simp [mem h2]))
        (AbsFV.closednB_get hcase.2 hbr₀)
    · obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihe i a a₀' ha ha₀' k _ hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
        (hext _ (List.mem_of_getElem? ha₀'))
  case casesReduced =>
    intro c iv _ _ _ _ _ alt _ _ maj pre extra _ hco hfe hcs hcv hidx hpre _ hlex _ iha ihe
      k _ hx W he hq hcl
    have he' := spineF he
    have hq' := spineQ hq
    rw [AbsFV.closedn_mkApps] at hcl
    obtain ⟨halt, hext⟩ := hcl
    rw [sub_mkApps]
    simp only [List.map_append, List.map_replicate]
    have hbox : csubst F k (_root_.toBvar x k .box) = .box := rfl
    rw [hbox]
    refine .casesReduced hco hfe hcs hcv hidx hpre (iha k _ hx W (he' alt (by simp))
      (hq' alt (by simp)) halt)
      (by simpa using hlex) fun i a a' ha ha' => ?_
    obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
    exact ihe i a a₀' ha ha₀' k _ hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
      (hext _ (by simp [List.mem_of_getElem? ha₀']))
  case eta =>
    intro c _ _ _ _ _ _ _ heta _ ih k _ hx W he hq hcl
    exact .eta heta (ih k _ hx W (FVarsIn_etaSpine (hty c) heta (spineF he))
      (ConstAtE_etaSpine heta hq) hcl)
  case proj =>
    intro _ _ _ _ _ _ _ _ _ hss hid hS hsort _ ih k _ hx W he hq hcl
    simp only [_root_.toBvar, csubst]
    exact .proj hss hid hS hsort (ih k _ hx W he hq hcl)
  case litSmall => intro _ _ _ _ hk _ _ _ _ _ _ _; exact .litSmall hk
  case litBig =>
    intro _ _ _ _ _ hk _ ih k _ hx W _ _ hcl
    exact .litBig hk (ih k _ hx W (by simp [natLimbSplit, mkApp2, FVarsIn])
      (by simp [natLimbSplit, mkApp2, ConstAtE, Ne.symm hk0.1, Ne.symm hk0.2]) hcl)
  case litVal =>
    intro _ _ _ m k _ _ _ _ _ _
    rw [sub_closed k (enc_closed0 m) (enc_noFVar m x)]
    exact .litVal
  case natZero => intro _ _ _ _ _ _ _ _ _ _ _; exact .natZero
  case natSucc =>
    intro _ _ _ _ _ _ _ ih k _ hx W he hq hcl
    simp only [app2K, closedn, Bool.and_eq_true] at hcl
    simp only [app2K, _root_.toBvar, csubst, csubst_primN, toBvar_primN]
    exact .natSucc (ih k _ hx W he.2 hq.2 hcl.1.2)
  case casesNat =>
    intros; rename_i hco hnat _ _ _ hlex _ ihd ihz ihs ihe k _ hx W he hq hcl
    have he' := spineF he
    have hq' := spineQ hq
    rw [AbsFV.closedn_mkApps] at hcl
    obtain ⟨hcase, hext⟩ := hcl
    simp only [casesNatT, app2K, closedn, closednB, Bool.and_eq_true, List.length_nil,
      Nat.add_zero] at hcase
    rw [sub_mkApps, toBvar_casesNatT, csubst_casesNatT hF]
    refine .casesNat hco hnat (ihd k _ hx W (he' _ (by simp)) (hq' _ (by simp)) hcase.1)
      (ihz k _ hx W (he' _ (by simp)) (hq' _ (by simp))
        (TargetLift.closedn_of_lbLift 1 _ k 0 hcase.2.2.2.1 (Nat.zero_le _)))
      (ihs k _ hx W (he' _ (by simp)) (hq' _ (by simp))
        (TargetLift.closedn_of_lbLift 1 _ k 0 hcase.2.2.1.1 (Nat.zero_le _)))
      (by simpa using hlex) fun i a a' ha ha' => ?_
    obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
    exact ihe i a a₀' ha ha₀' k _ hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
      (hext _ (List.mem_of_getElem? ha₀'))
  case natRec =>
    intro _ _ _ _ _ _ as _ hcr hall hlen _ ih k _ hx W he hq hcl
    have he' := spineF he
    have hq' := spineQ hq
    rw [AbsFV.closedn_mkApps] at hcl
    rw [sub_mkApps]
    have hc0 : csubst F k (_root_.toBvar x k (.const (toKername ``Nat.rec))) =
      .const (toKername ``Nat.rec) := rfl
    rw [hc0]
    refine .natRec hcr hall (by simpa using hlen) fun i a a' ha ha' => ?_
    obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
    exact ih i a a₀' ha ha₀' k _ hx W (he' a (mem ha)) (hq' a (mem ha))
      (hcl.2 _ (List.mem_of_getElem? ha₀'))
  case quotMk =>
    intros; rename_i hcq hk _ hlex _ iha ihe k _ hx W he hq hcl
    have he' := spineF he
    have hq' := spineQ hq
    rw [AbsFV.closedn_mkApps] at hcl
    obtain ⟨ha, hext⟩ := hcl
    rw [sub_mkApps]
    refine .quotMk hcq hk (iha k _ hx W (he' _ (by simp)) (hq' _ (by simp)) ha)
      (by simpa using hlex)
      fun i a a' ha ha' => ?_
    obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
    exact ihe i a a₀' ha ha₀' k _ hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
      (hext _ (List.mem_of_getElem? ha₀'))
  case quotLift =>
    intros; rename_i hcq hk _ _ hlex _ ihf ihq ihe k _ hx W he hq hcl
    have he' := spineF he
    have hq' := spineQ hq
    rw [AbsFV.closedn_mkApps] at hcl
    obtain ⟨hf, hext⟩ := hcl
    rw [sub_mkApps, List.map_cons]
    refine .quotLift hcq hk (ihf k _ hx W (he' _ (by simp)) (hq' _ (by simp)) hf)
      (ihq k _ hx W (he' _ (by simp)) (hq' _ (by simp)) (hext _ List.mem_cons_self))
        (by simpa using hlex)
      fun i a a' ha ha' => ?_
    obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
    exact ihe i a a₀' ha ha₀' k _ hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
      (hext _ (List.mem_cons_of_mem _ (List.mem_of_getElem? ha₀')))
  case recLet =>
    intro c rv us minors F' _ _ _ maj maj' ps ms mins is extra mins' is' extra' hcr hnN hF' hps hms
      hmins his hlm _ hli _ _ hle _ ihmin ihis ihmaj ihext k _ hx W he hq hcl
    have he' := spineF he
    have hq' := spineQ hq
    obtain ⟨hml, hFc, hFx⟩ := RecLam.RecFixOf.closed hF'
    have hz : (mins'.zip minors).length = rv.numMinors := by
      simp only [List.length_zip]; omega
    obtain ⟨cm, ci, cj, ce⟩ := RecLam.closedn_recLetTerm_inv (by omega) hz hcl
    rw [RecLam.toBvar_recLetTerm x k rv.numMinors hz hFx,
      RecLam.csubst_recLetTerm hF k rv.numMinors (by simpa using hz) hFc]
    simp only [List.map_map]
    refine .recLet hcr hnN hF' hps hms hmins his (by simpa using hlm) (fun i a a' ha ha' => ?_)
      (by simpa using hli) (fun i a a' ha ha' => ?_)
      (ihmaj k _ hx W (he' _ (by simp)) (hq' _ (by simp)) cj) (by simpa using hle)
        (fun i a a' ha ha' => ?_)
    · obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihmin i a a₀' ha ha₀' k _ hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
        (cm _ (List.mem_of_getElem? ha₀'))
    · obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihis i a a₀' ha ha₀' k _ hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
        (ci _ (List.mem_of_getElem? ha₀'))
    · obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihext i a a₀' ha ha₀' k _ hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
        (ce _ (List.mem_of_getElem? ha₀'))
  case recFix =>
    intro c rv us minors F' _ _ _ maj maj' ps ms mins is extra ws is' extra' hcr hnN hF' hps hms
      hmins his hlw _ hws hli _ _ hle _ ihmin ihis ihmaj ihext k _ hx W he hq hcl
    have he' := spineF he
    have hq' := spineQ hq
    obtain ⟨hml, hFc, hFx⟩ := RecLam.RecFixOf.closed hF'
    have hG := RecLam.substl_fix (ws := ws) (by rw [← hlw, hmins]; exact hFc) hFx
      fun w hw => ⟨(hws w hw).1, (hws w hw).2.1⟩
    rw [AbsFV.closedn_mkApps] at hcl
    obtain ⟨-, hargs⟩ := hcl
    rw [sub_mkApps, sub_closed k hG.1 (hG.2 x), List.map_append, List.map_append,
      List.map_singleton]
    refine .recFix hcr hnN hF' hps hms hmins his hlw (fun i a a' ha ha' => ?_) hws
      (by simpa using hli) (fun i a a' ha ha' => ?_)
      (ihmaj k _ hx W (he' _ (by simp)) (hq' _ (by simp)) (hargs _ (by simp))) (by simpa using hle)
      (fun i a a' ha ha' => ?_)
    · have h1 := ihmin i a a' ha ha' k _ hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
        (TargetLift.closedn_mono _ 0 k (hws a' (List.mem_of_getElem? ha')).1 (Nat.zero_le _))
      rwa [sub_closed k (hws a' (List.mem_of_getElem? ha')).1
        ((hws a' (List.mem_of_getElem? ha')).2.1 x)] at h1
    · obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihis i a a₀' ha ha₀' k _ hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
        (hargs _ (by simp [List.mem_of_getElem? ha₀']))
    · obtain ⟨a₀', ha₀', rfl⟩ := gmapB ha'
      exact ihext i a a₀' ha ha₀' k _ hx W (he' a (by simp [mem ha])) (hq' a (by simp [mem ha]))
        (hargs _ (by simp [List.mem_of_getElem? ha₀']))
  case mdata =>
    intro _ _ _ _ _ _ _ ih k _ hx W he hq hcl
    exact .mdata (ih k _ hx W he hq hcl)
  case box =>
    intro _ _ _ _ hb k _ _ W he _ _
    obtain ⟨t, ht, hie⟩ := hb
    exact .box ⟨t, TrM.dropF ht W he, hie⟩
  case done =>
    intro _ _ _ _ _ _ ih k _ hx W he hq hcl
    simp only [List.length_nil, Nat.add_zero] at hcl ⊢
    exact .done (ih k _ hx W he hq hcl)
  case alam =>
    intro _ _ _ _ _ _ _ _ _ _ _ hA hAt _ ih k _ hx W he hq hcl
    have e1 : ∀ l : Nat, k + 1 + l = k + (l + 1) := fun l => by omega
    dsimp only at hcl ih ⊢
    simp only [List.length_cons] at hcl ⊢
    have := ih (k + 1) _ (pushX hx) W.pushLam he.2 hq (by rw [e1]; exact hcl)
    rw [e1] at this
    exact .lam (TrM.dropF hA W he.1) hAt this
  case intro =>
    intro _ _ _ _ _ _ _ _ _ _ _ he' hty' _ ih k _ hx W he hq hcl
    have e1 : ∀ l : Nat, k + 1 + l = k + (l + 1) := fun l => by omega
    dsimp only at hcl ih ⊢
    simp only [List.length_cons] at hcl ⊢
    have := ih (k + 1) _ (pushX hx) W.pushLam ⟨FVarsIn_lift he, trivial⟩
      ⟨ConstAtE_lift hq, trivial⟩ (by rw [e1]; exact hcl)
    rw [e1] at this
    exact .intro (TrM.dropF he' W he) hty' this


/-- `Erases.fixSubstE` for a term that mentions `c₀` only at the levels `us₀` (`ConstAt`): the
body of `Erases.constFix` at the constant's levels, whose recursive calls are at those levels.
Reference: `erases_subst0` (`MR E/ESubstitution.v:612`), for the unfolding of `tFix`. -/
theorem ErasesM.fixSubst {σ : EvalEnv} {F : LBTerm} {x : FVarId} {c₀ : Name}
    {us₀ : List Level} {kind : Metalean.ConstKind} {nl : Nat}
    {ηx : Metalean.Head ζ (.const kind nl)} {lsx : Fin nl → Metalean.Level lps.length}
    (hF : closedn 0 F = true)
    (hty : ∀ c ci, findDecl σ.decls c = some ci → FVarsIn (fun _ => False) ci.type)
    (hinj : ∀ {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n) (c : Name)
      (us : List Level), TrM E B lps Γ Δ (.const c us) (.const ηx lsx) → c = c₀)
    (hc : ∀ {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n),
      ErasesM E B lps σ Γ Δ (.const c₀ us₀) F)
    (hk0 : c₀ ≠ ``Nat.add ∧ c₀ ≠ ``Nat.shiftLeft)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ Δ₀ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {r : LBTerm} {k : Nat} (h : ErasesM E B lps σ Γ Δ e r)
    (hx : Δ.findFix x = some (.const ηx lsx)) (W : MLCtx.Drop x Δ Δ₀) (he : FVarsIn (· ≠ x) e)
    (hq : ConstAt c₀ us₀ e) (hcl : closedn k r = true) :
    ErasesM E B lps σ Γ Δ₀ e (csubst F k (_root_.toBvar x k r)) :=
  ErasesM.fixSubstE hF hty hinj hc hk0 h k Δ₀ hx W he (ConstAtE.of_constAt hq) hcl
end

end EraseProof.Machine
