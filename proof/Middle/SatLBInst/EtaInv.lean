import Middle.SatLBInst.Eta

/-!
# Inversions of `ER` at values

The shapes of the terms related by `ER` to the values of `LBEvalS RNatS`: a value that is not a
realised-axiom spine is related only by the congruence (`ER.lambda_inv`, `ER.spine_inv`, …); a
spine `c v₁ … vⱼ` of a realised axiom is related to a spine `c w₁ … wⱼ` or to a realiser
`etaP c [w₁ … wⱼ] (k+1)` (`ER.constApps_inv`), provided the target is not a β-redex at a prefix of
its spine (`nr`; every strict value has it, `evalS_nr`). `ER` keeps the decoding of numbers
(`ER.decS_eq`) and relates an encoding `enc n` only to itself (`ER.enc_inv`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS encLit? decS natOpOf)
open AsmNat (isRAxApp)

namespace Middle.SatLBInst

variable {lenv lenv' : GlobalDeclarations}

/-! ## Heads -/

theorem mkApps_snoc (f : LBTerm) : ∀ (as : List LBTerm) (a : LBTerm),
    mkApps f (as ++ [a]) = .app (mkApps f as) a := by
  intro as
  induction as generalizing f with
  | nil => intro a; rfl
  | cons b bs ih => intro a; exact ih (.app f b) a

theorem headOf_mkApps_const {c : Kername} : ∀ {vs : List LBTerm},
    headOf (mkApps (.const c) vs) = .const c := headOf_mkApps

theorem eta_head {t : LBTerm} {c : Kername} {vs : List LBTerm} (he : t = mkApps (.const c) vs) :
    headOf t = .const c := by
  rw [he]; exact headOf_mkApps_const

theorem etaP_succ_lam (c : Kername) (ws : List LBTerm) (k : Nat) :
    ∃ b, etaP c ws (k + 1) = .lambda .anon b := ⟨_, etaP_succ c ws k⟩

/-! ## Inversions -/

theorem ER.box_inv {x : LBTerm} (h : ER lenv lenv' .box x) : x = .box := by
  cases h with
  | box => rfl
  | eta he => cases eta_head he

theorem ER.prim_inv {p : PrimVal} {x : LBTerm} (h : ER lenv lenv' (.prim p) x) : x = .prim p := by
  cases h with
  | prim => rfl
  | eta he => cases eta_head he

theorem ER.lambda_inv {na : BinderName} {b x : LBTerm} (h : ER lenv lenv' (.lambda na b) x) :
    ∃ b', x = .lambda na b' ∧ ER lenv lenv' b b' := by
  cases h with
  | lambda hb => exact ⟨_, rfl, hb⟩
  | eta he => cases eta_head he

theorem ER.fix_inv {ds : List (@FixDef LBTerm)} {i : Nat} {x : LBTerm}
    (h : ER lenv lenv' (.fix ds i) x) : ∃ ds', x = .fix ds' i ∧ ERD lenv lenv' ds ds' := by
  cases h with
  | fix hd => exact ⟨_, rfl, hd⟩
  | eta he => cases eta_head he

theorem ER.ctor0_inv {ind : InductiveId} {c : Nat} {x : LBTerm}
    (h : ER lenv lenv' (.construct ind c []) x) : x = .construct ind c [] := by
  cases h with
  | construct hl => cases hl; rfl
  | eta he => cases eta_head he

/-- A spine whose head is not a constant is related only by the congruence. -/
theorem ER.spine_inv {h : LBTerm} (hh : ∀ c, headOf h ≠ .const c) :
    ∀ (as : List LBTerm) {x : LBTerm}, ER lenv lenv' (mkApps h as) x →
      ∃ h' as', x = mkApps h' as' ∧ ER lenv lenv' h h' ∧ ERL lenv lenv' as as' := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro x hx; exact ⟨x, [], rfl, hx, .nil⟩
  | append_singleton init a ih =>
    intro x hx
    rw [mkApps_snoc] at hx
    cases hx with
    | app hf ha =>
      obtain ⟨h', as', rfl, hh', has⟩ := ih hf
      exact ⟨h', as' ++ [_], by rw [mkApps_snoc], hh', has.append (.cons ha .nil)⟩
    | eta he =>
      have := eta_head he
      simp only [EraseProof.mkApps, headOf] at this
      rw [headOf_mkApps] at this
      exact absurd this (hh _)

theorem ER.fixApps_inv {mfix : List (@FixDef LBTerm)} {idx : Nat} {as : List LBTerm} {x : LBTerm}
    (h : ER lenv lenv' (mkApps (.fix mfix idx) as) x) :
    ∃ mfix' as', x = mkApps (.fix mfix' idx) as' ∧ ERD lenv lenv' mfix mfix' ∧
      ERL lenv lenv' as as' := by
  obtain ⟨h', as', rfl, hh, has⟩ := ER.spine_inv (by simp [headOf]) as h
  obtain ⟨ds', rfl, hd⟩ := hh.fix_inv
  exact ⟨ds', as', rfl, hd, has⟩

theorem ER.ctorApps_inv {ind : InductiveId} {c : Nat} {as : List LBTerm} {x : LBTerm}
    (h : ER lenv lenv' (mkApps (.construct ind c []) as) x) :
    ∃ as', x = mkApps (.construct ind c []) as' ∧ ERL lenv lenv' as as' := by
  obtain ⟨h', as', rfl, hh, has⟩ := ER.spine_inv (by simp [headOf]) as h
  rw [hh.ctor0_inv]
  exact ⟨as', rfl, has⟩

/-! ## No β-redex along the spine -/

/-- No prefix of the application spine is a β-redex. -/
def nr : LBTerm → Bool
  | .app f _ => !isLambdaT f && nr f
  | _ => true

theorem nr_mkApps : ∀ (as : List LBTerm) {h : LBTerm}, isLambdaT h = false → nr h = true →
    nr (mkApps h as) = true
  | [], _, _, hn => hn
  | a :: as, h, hl, hn => by
    simp only [EraseProof.mkApps]
    exact nr_mkApps as rfl (by simp [nr, hl, hn])

theorem nr_toLB (r : AsmNat.NatRes) : nr r.toLB = true := by
  cases r with
  | nat n => simp only [AsmNat.NatRes.toLB, AsmNat.enc]; split <;> rfl
  | bool b => rfl
  | dec b => rfl

/-- **Strict values have no β-redex along their spine.** -/
theorem evalS_nr {L : GlobalDeclarations} {t v : LBTerm}
    (h : LBEvalS RNatS defaultFlags L t v) : nr v = true := by
  induction h with
  | box => rfl
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue =>
    rw [← mkApps_snoc]
    exact nr_mkApps _ rfl rfl
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projProp => rfl
  | construct =>
    rw [← mkApps_snoc]
    exact nr_mkApps _ rfl rfl
  | appCong _ hf _ ihf _ =>
    simp only [Bool.or_eq_false_iff] at hf
    simp [nr, hf.1.1.1.1.1, ihf]
  | prim => rfl
  | atom ha =>
    rename_i t
    cases t <;> first | rfl | simp [lbAtom] at ha
  | axConst => rfl
  | axPartial => exact nr_mkApps _ rfl rfl
  | axFull _ _ hc _ _ hg =>
    obtain ⟨op, xs, -, rfl⟩ := Middle.LBoxNat.rNatS_res hc hg
    exact nr_toLB _

/-- **A realised-axiom spine** is related to a spine of the same axiom or to a realiser, when the
target has no β-redex along its spine. -/
theorem ER.constApps_inv {c : Kername} :
    ∀ (vs : List LBTerm) {x : LBTerm}, ER lenv lenv' (mkApps (.const c) vs) x → nr x = true →
      (∃ ws, x = mkApps (.const c) ws ∧ ERL lenv lenv' vs ws) ∨
      (∃ ar g ws k, x = etaP c ws (k + 1) ∧ lookupConst lenv c = some ⟨none⟩ ∧
        RNatS c = some (ar, g) ∧ ERL lenv lenv' vs ws ∧ ws.length + (k + 1) = ar ∧
        (∀ v ∈ vs, closedn 0 v = true) ∧ (∀ w ∈ ws, closedn 0 w = true) ∧
        (∀ v ∈ vs, LBEvalS RNatS defaultFlags lenv v v) ∧
        (∀ w ∈ ws, LBEvalS RNatS defaultFlags lenv' w w)) := by
  intro vs
  induction vs using List.reverseRecOn with
  | nil =>
    intro x hx _
    cases hx with
    | const => exact .inl ⟨[], rfl, .nil⟩
    | eta he hl hR hvw hlen hvs hws hvv hww =>
      obtain ⟨rfl, rfl⟩ := AsmNat.mkApps_const_inj (vs := []) he
      exact .inr ⟨_, _, _, _, rfl, hl, hR, hvw, hlen, hvs, hws, hvv, hww⟩
  | append_singleton init a ih =>
    intro x hx hn
    rw [mkApps_snoc] at hx
    cases hx with
    | app hf ha =>
      rename_i X a'
      simp only [nr, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hn
      rcases ih hf hn.2 with ⟨ws, rfl, hws⟩ | ⟨ar, g, ws, k, rfl, -⟩
      · exact .inl ⟨ws ++ [a'], by rw [mkApps_snoc], hws.append (.cons ha .nil)⟩
      · simp [etaP_succ, isLambdaT] at hn
    | eta he hl hR hvw hlen hvs hws hvv hww =>
      rw [← mkApps_snoc] at he
      obtain ⟨rfl, rfl⟩ := AsmNat.mkApps_const_inj he
      exact .inr ⟨_, _, _, _, rfl, hl, hR, hvw, hlen, hvs, hws, hvv, hww⟩

/-! ## Numbers -/

theorem spine_constApps {c : Kername} : ∀ (vs : List LBTerm),
    AsmNat.spine (mkApps (.const c) vs) = none := by
  intro vs
  induction vs using List.reverseRecOn with
  | nil => rfl
  | append_singleton init a ih =>
    rw [mkApps_snoc]
    simp [EraseProof.mkApps, AsmNat.spine, ih]

theorem primVal_constApps {c : Kername} : ∀ (vs : List LBTerm),
    AsmNat.primVal? (mkApps (.const c) vs) = none := by
  intro vs
  induction vs using List.reverseRecOn with
  | nil => rfl
  | append_singleton init a ih =>
    rw [mkApps_snoc]
    rfl

theorem ER.primVal_eq {a a' : LBTerm} (h : ER lenv lenv' a a') :
    AsmNat.primVal? a' = AsmNat.primVal? a := by
  cases h with
  | eta he =>
    rw [he, primVal_constApps, etaP_succ]; rfl
  | _ => rfl

theorem ER.spine_eq : ∀ {b b' : LBTerm}, ER lenv lenv' b b' → AsmNat.spine b' = AsmNat.spine b
  | _, _, .app hf ha => by
    simp only [AsmNat.spine, ER.spine_eq hf, ha.primVal_eq]
  | _, _, .eta he _ _ _ _ _ _ _ _ => by
    rw [he, spine_constApps, etaP_succ]; rfl
  | _, _, .box => rfl
  | _, _, .bvar _ => rfl
  | _, _, .fvar _ => rfl
  | _, _, .lambda _ => rfl
  | _, _, .letIn _ _ => rfl
  | _, _, .const _ => rfl
  | _, _, .construct _ => rfl
  | _, _, .case _ _ => rfl
  | _, _, .proj _ => rfl
  | _, _, .fix _ => rfl
  | _, _, .prim _ => rfl

theorem ER.eq_of_spine : ∀ {b b' : LBTerm}, ER lenv lenv' b b' → ∀ {ds : List Nat},
    AsmNat.spine b = some ds → b' = b
  | _, _, .app hf ha, ds, hs => by
    simp only [AsmNat.spine] at hs
    split at hs
    · rename_i ds₀ d hsf hpa
      cases ha with
      | prim p => rw [ER.eq_of_spine hf hsf]
      | eta he => rw [he, primVal_constApps] at hpa; cases hpa
      | _ => simp [AsmNat.primVal?] at hpa
    · cases hs
  | _, _, .eta he _ _ _ _ _ _ _ _, ds, hs => by
    rw [he, spine_constApps] at hs; cases hs
  | _, _, .box, _, _ => rfl
  | _, _, .bvar _, _, _ => rfl
  | _, _, .fvar _, _, _ => rfl
  | _, _, .lambda _, _, hs => by simp [AsmNat.spine] at hs
  | _, _, .letIn _ _, _, hs => by simp [AsmNat.spine] at hs
  | _, _, .const _, _, _ => rfl
  | _, _, .construct _, _, hs => by simp [AsmNat.spine] at hs
  | _, _, .case _ _, _, hs => by simp [AsmNat.spine] at hs
  | _, _, .proj _, _, hs => by simp [AsmNat.spine] at hs
  | _, _, .fix _, _, hs => by simp [AsmNat.spine] at hs
  | _, _, .prim _, _, _ => rfl

theorem decS_constApps {c : Kername} : ∀ (vs : List LBTerm),
    decS (mkApps (.const c) vs) = none := by
  intro vs
  induction vs using List.reverseRecOn with
  | nil => rfl
  | append_singleton init a ih => rw [mkApps_snoc]; rfl

/-- **`ER` keeps the decoding of numbers.** -/
theorem ER.decS_eq {w w' : LBTerm} (h : ER lenv lenv' w w') : decS w' = decS w := by
  cases h with
  | lambda hb => exact Middle.LBoxNat.encLit_of_spine hb.spine_eq
  | eta he => rw [he, decS_constApps, etaP_succ]; rfl
  | _ => rfl

theorem ERL.mapM_decS_eq : ∀ {ws ws' : List LBTerm}, ERL lenv lenv' ws ws' →
    ws'.mapM decS = ws.mapM decS
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hw hws => by
    simp only [List.mapM_cons, hw.decS_eq, hws.mapM_decS_eq]

/-- **`RNatS` gives the same result on related arguments.** -/
theorem rNatS_er {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm}
    (hc : RNatS c = some (ar, g)) {ws ws' : List LBTerm} (h : ERL lenv lenv' ws ws') :
    g ws' = g ws := by
  obtain ⟨op, -, -, rfl⟩ := Middle.LBoxNat.rNatS_op hc
  simp only [LcnfProof.PassB.N.gS, ← h.length, h.mapM_decS_eq]

/-- An encoding is related only to itself. -/
theorem ER.enc_inv {n : Nat} {x : LBTerm} (h : ER lenv lenv' (AsmNat.enc n) x) :
    x = AsmNat.enc n := by
  revert h
  simp only [AsmNat.enc]
  split
  · exact ER.prim_inv
  · intro h
    simp only [AsmNat.limbVal] at h ⊢
    obtain ⟨b', rfl, hb⟩ := h.lambda_inv
    rw [hb.eq_of_spine (ds := AsmNat.limbs n) (by
      rw [AsmNat.spine_mkApps _ _ (fun d hd => AsmNat.limbs_lt hd)]; rfl)]

/-! ## The flags of `appCong` -/

/-- The heads of related terms whose source is not a realised-axiom spine. -/
theorem er_head : ∀ {x y : LBTerm}, ER lenv lenv' x y → isRAxApp RNatS lenv x = false →
    isFixApp y = isFixApp x ∧ isConstructApp y = isConstructApp x ∧ isPrimApp y = isPrimApp x ∧
      ∀ c, headOf y = .const c ↔ headOf x = .const c
  | _, _, .app hf _, hx => by have h := er_head hf hx; exact h
  | _, _, .eta he hl hR _ _ _ _ _ _, hx => by
    rw [he, AsmNat.isRAxApp_mkApps hl hR] at hx; cases hx
  | _, _, .box, _ => ⟨rfl, rfl, rfl, fun _ => Iff.rfl⟩
  | _, _, .bvar _, _ => ⟨rfl, rfl, rfl, fun _ => Iff.rfl⟩
  | _, _, .fvar _, _ => ⟨rfl, rfl, rfl, fun _ => Iff.rfl⟩
  | _, _, .lambda _, _ => ⟨rfl, rfl, rfl, fun _ => by simp [headOf]⟩
  | _, _, .letIn _ _, _ => ⟨rfl, rfl, rfl, fun _ => by simp [headOf]⟩
  | _, _, .const _, _ => ⟨rfl, rfl, rfl, fun _ => Iff.rfl⟩
  | _, _, .construct _, _ => ⟨rfl, rfl, rfl, fun _ => by simp [headOf]⟩
  | _, _, .case _ _, _ => ⟨rfl, rfl, rfl, fun _ => by simp [headOf]⟩
  | _, _, .proj _, _ => ⟨rfl, rfl, rfl, fun _ => by simp [headOf]⟩
  | _, _, .fix _, _ => ⟨rfl, rfl, rfl, fun _ => by simp [headOf]⟩
  | _, _, .prim _, _ => ⟨rfl, rfl, rfl, fun _ => Iff.rfl⟩

theorem er_top {x y : LBTerm} (h : ER lenv lenv' x y) (hx : isRAxApp RNatS lenv x = false) :
    isLambdaT y = isLambdaT x ∧ isBoxT y = isBoxT x := by
  cases h with
  | eta he hl hR => rw [he, AsmNat.isRAxApp_mkApps hl hR] at hx; cases hx
  | _ => exact ⟨rfl, rfl⟩

/-- **The side condition of `appCong`** holds at a related value. -/
theorem er_flags (hA : Middle.LBoxNat.AxSame lenv lenv') {x y : LBTerm} (h : ER lenv lenv' x y)
    (hx : (isLambdaT x || (if defaultFlags.with_guarded_fix then isFixApp x else isFixT x) ||
      isBoxT x || isConstructApp x || isPrimApp x || isRAxApp RNatS lenv x) = false) :
    (isLambdaT y || (if defaultFlags.with_guarded_fix then isFixApp y else isFixT y) ||
      isBoxT y || isConstructApp y || isPrimApp y || isRAxApp RNatS lenv' y) = false := by
  simp only [Bool.or_eq_false_iff] at hx ⊢
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hx
  obtain ⟨e2, e4, e5, e6⟩ := er_head h h6
  obtain ⟨e1, e3⟩ := er_top h h6
  have e7 := Middle.LBoxNat.isRAxApp_congr (R := RNatS) hA e6
  simp only [defaultFlags, if_true] at h2 ⊢
  rw [e1, e2, e3, e4, e5, e7]
  exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

end Middle.SatLBInst
