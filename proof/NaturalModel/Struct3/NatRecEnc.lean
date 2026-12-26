import NaturalModel.Struct3.EmitNVL
import NaturalModel.RealElim
import NaturalModel.Struct3.AnonNames
import NaturalModel.Struct3.ListPropRun

open Metalean.OldSet


set_option autoImplicit false

/-!
# The shipped eraser's recursor encoding against `recGPI`, for `Nat`

The eraser erases `Nat.rec motive z s maj` to the minor premises let-bound around the λ□ fixpoint
`recFix` of `Nat`'s block applied to the major premise (`Test/NVLRun.lean`: `fixL`, `eL`); the
erasure `erS` gives `recGPI iidN` applied to the major premise and the minor premises. For closed values
`z`, `s` of the minor premises and every numeral:

* `FF z s`: `fixL` with the let-bound minors substituted (`fixL_shape`, `fixG_subst`);
* `FF_numX`: a value of `FF z s` applied to `numX iidN k` is a value of
  `recGPI iidN (numX iidN k) z s` (by induction on `k`, with the inversions of `fix`, `β` and `case`
  and the congruence of evaluation in the argument of an application, `ev_app_arg`);
* `natRec_emitted`: a value of `let zero := z₀; let succ := s₀; fixL (numX iidN k)` (the term
  the eraser emits) is a value of `recGPI iidN (numX iidN k) z₀ s₀`.

So the bridge `EmitSim` holds for the whole family `Nat.rec (motive := …) z s k`, `k : Nat`, at
the level of the recursor encoding.
-/

namespace NaturalModel.Struct3.NatRecEnc

open EraseProof
open NaturalModel.SetModel.Real (RParams Final Ev fix_app_inv ev_fix_inv)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.LitStruct
open NaturalModel.Struct3.EmitNVL (ρL gNL)
open EraseProof.Test.NVL (iidN fixL)

/-! ## Inversions and a congruence -/

variable {ρ : RParams}

/-- The argument of an application enters only through its value. -/
theorem ev_app_arg {f a b r : LBTerm} (hab : ∀ w, Ev ρ a w → Ev ρ b w) (h : Ev ρ (.app f a) r) :
    Ev ρ (.app f b) r := by
  unfold Ev at h hab ⊢
  cases h with
  | box hf ha => exact .box hf (hab _ ha)
  | beta hf ha hr => exact .beta hf (hab _ ha) hr
  | fix hg hf ha hu hr => exact .fix hg hf (hab _ ha) hu hr
  | fixValue hg hf ha hu hlt => exact .fixValue hg hf (hab _ ha) hu hlt
  | fix' hg hf hu ha hr => exact .fix' hg hf hu (hab _ ha) hr
  | construct hfl hl hf hlt ha => exact .construct hfl hl hf hlt (hab _ ha)
  | appCong hf hc ha => exact .appCong hf hc (hab _ ha)
  | atom ha => simp [lbAtom] at ha

/-- The function of an application enters only through its value. -/
theorem ev_app_fun {f g a r : LBTerm} (hfg : ∀ w, Ev ρ f w → Ev ρ g w) (h : Ev ρ (.app f a) r) :
    Ev ρ (.app g a) r := by
  unfold Ev at h hfg ⊢
  cases h with
  | box hf ha => exact .box (hfg _ hf) ha
  | beta hf ha hr => exact .beta (hfg _ hf) ha hr
  | fix hg hf ha hu hr => exact .fix hg (hfg _ hf) ha hu hr
  | fixValue hg hf ha hu hlt => exact .fixValue hg (hfg _ hf) ha hu hlt
  | fix' hg hf hu ha hr => exact .fix' hg (hfg _ hf) hu ha hr
  | construct hfl hl hf hlt ha => exact .construct hfl hl (hfg _ hf) hlt ha
  | appCong hf hc ha => exact .appCong (hfg _ hf) hc ha
  | atom ha => simp [lbAtom] at ha

theorem letIn_inv {na : BinderName} {b0 b1 r : LBTerm} (h : Ev ρ (.letIn na b0 b1) r) :
    ∃ v, Ev ρ b0 v ∧ Ev ρ (csubst v 0 b1) r := by
  unfold Ev at h ⊢
  cases h with
  | zeta h0 h1 => exact ⟨_, h0, h1⟩
  | atom ha => simp [lbAtom] at ha

theorem lambda_self {na : BinderName} {b w : LBTerm} (h : Ev ρ (.lambda na b) w) :
    w = .lambda na b := by
  unfold Ev at h
  cases h with
  | atom _ => rfl

theorem isLambdaT_mkApps : ∀ (args : List LBTerm) (h : LBTerm), isLambdaT h = false →
    isLambdaT (mkApps h args) = false
  | [], _, hh => hh
  | a :: as, h, _ => isLambdaT_mkApps as (.app h a) rfl

theorem mkApps_ne_lambda {na : BinderName} {b h : LBTerm} {args : List LBTerm}
    (hh : isLambdaT h = false) : mkApps h args ≠ .lambda na b := by
  intro e
  have := isLambdaT_mkApps args h hh
  rw [e] at this
  simp [isLambdaT] at this

theorem lambda_inv {na : BinderName} {b a r : LBTerm} (h : Ev ρ (.app (.lambda na b) a) r) :
    ∃ v, Ev ρ a v ∧ Ev ρ (csubst v 0 b) r := by
  have hs := fun w (hw : Ev ρ (.lambda na b) w) => lambda_self hw
  unfold Ev at h ⊢
  cases h with
  | box hf _ => cases hs _ hf
  | beta hf ha hr =>
    cases hs _ hf
    exact ⟨_, ha, hr⟩
  | fix _ hf _ _ _ =>
    exact absurd (hs _ hf) (mkApps_ne_lambda rfl)
  | fixValue _ hf _ _ _ =>
    exact absurd (hs _ hf) (mkApps_ne_lambda rfl)
  | fix' _ hf _ _ _ => cases hs _ hf
  | construct _ _ hf _ _ =>
    exact absurd (hs _ hf) (mkApps_ne_lambda rfl)
  | appCong hf hc _ =>
    cases hs _ hf
    simp [isLambdaT] at hc
  | atom ha => simp [lbAtom] at ha

theorem case_ctor_inv (hfl : ρ.fl.with_constructor_as_block = false) {iid : InductiveId} {c : Nat}
    {args : List LBTerm} {brs : List (List BinderName × LBTerm)} {r : LBTerm}
    (hd : Final ρ (mkApps (.construct iid c List.nil) args))
    (h : Ev ρ (.case (iid, 0) (mkApps (.construct iid c List.nil) args) brs) r) :
    ∃ br, brs[c]? = some br ∧ Ev ρ (iotaRed 0 args br) r := by
  unfold Ev at h
  cases h with
  | iota _ hdisc _ hbr _ _ hr =>
    have e := hd.2 _ hdisc
    obtain ⟨-, rfl, rfl⟩ := Test.LBEval.mkApps_construct_inj e
    exact ⟨_, hbr, hr⟩
  | iotaBlock hfl' _ _ _ _ _ _ => rw [hfl] at hfl'; cases hfl'
  | iotaSing _ hdisc _ _ _ =>
    have e := hd.2 _ hdisc
    obtain ⟨-, hh⟩ := NaturalModel.SetModel.Real.mkApps_eq_of_notApp
      (t := .box) (fun _ _ h => LBTerm.noConfusion h) _ _ e.symm
    cases hh
  | atom ha => simp [lbAtom] at ha

/-! ## The fixpoint with the minor premises substituted -/

theorem fixL_shape : ∃ (nm tn nn : BinderName), fixL = .fix (⟨nm, .lambda tn (.case (iidN, 0) (.bvar 0)
      ((List.nil, .bvar 3) :: (nn :: List.nil,
        .app (.app (.bvar 3) (.bvar 0)) (.app (.bvar 2) (.bvar 0))) :: List.nil)), 0⟩ :: List.nil) 0 :=
  ⟨_, _, _, rfl⟩

section F

variable (nm tn nn : BinderName)

/-- The shape of `fixL`, open in the let-bound minor premises (`bvar 3` and `bvar 3` under the
field binder). -/
def fixG : LBTerm := .fix (⟨nm, .lambda tn (.case (iidN, 0) (.bvar 0)
      ((List.nil, .bvar 3) :: (nn :: List.nil,
        .app (.app (.bvar 3) (.bvar 0)) (.app (.bvar 2) (.bvar 0))) :: List.nil)), 0⟩ :: List.nil) 0

/-- `fixL` with the minor premises `z`, `s` substituted. -/
def FF (z s : LBTerm) : LBTerm := .fix (⟨nm, .lambda tn (.case (iidN, 0) (.bvar 0)
      ((List.nil, z) :: (nn :: List.nil,
        .app (.app s (.bvar 0)) (.app (.bvar 2) (.bvar 0))) :: List.nil)), 0⟩ :: List.nil) 0

/-- The unfolding of `FF z s`. -/
def FFfn (z s : LBTerm) : LBTerm := .lambda tn (.case (iidN, 0) (.bvar 0)
      ((List.nil, z) :: (nn :: List.nil,
        .app (.app s (.bvar 0)) (.app (FF nm tn nn z s) (.bvar 0))) :: List.nil))

variable {nm tn nn} {z s : LBTerm} (hz : closedn 0 z = true) (hs : closedn 0 s = true)
include hz

theorem fixG_subst : csubst s 0 (csubst z 1 (fixG nm tn nn)) = FF nm tn nn z s := by
  simp only [fixG, FF, csubst, csubstD, csubstB, List.length_cons, List.length_nil]
  simp [csubst, TargetSubst.csubst_closedn s z 0 _ hz (Nat.zero_le _)]

include hs

theorem FF_closed : closedn 0 (FF nm tn nn z s) = true := by
  simp only [FF, closedn, closednD, closednB, List.length_cons, List.length_nil, Bool.and_eq_true]
  refine ⟨⟨?_, ?_, ?_⟩, trivial⟩
  · rfl
  · exact TargetLift.closedn_mono z 0 _ hz (Nat.zero_le _)
  · refine ⟨⟨⟨TargetLift.closedn_mono s 0 _ hs (Nat.zero_le _), rfl⟩, rfl, rfl⟩, trivial⟩

theorem FF_unfold : cunfoldFix (⟨nm, .lambda tn (.case (iidN, 0) (.bvar 0)
      ((List.nil, z) :: (nn :: List.nil,
        .app (.app s (.bvar 0)) (.app (.bvar 2) (.bvar 0))) :: List.nil)), 0⟩ :: List.nil) 0 =
    some (0, FFfn nm tn nn z s) := by
  simp only [cunfoldFix, fixSubst, substl, List.length_cons, List.length_nil]
  simp [csubst, csubstB, TargetSubst.csubst_closedn _ z 0 _ hz (Nat.zero_le _),
    TargetSubst.csubst_closedn _ s 0 _ hs (Nat.zero_le _), FFfn, FF]

end F

/-! ## The two encodings on numerals -/

section main

variable {nm tn nn : BinderName} {z s : LBTerm} (hz : closedn 0 z = true) (hs : closedn 0 s = true)
  (hzv : Ev ρ z z) (hsv : Ev ρ s s) (hg : ρ.fl.with_guarded_fix = true)
  (hfl : ρ.fl.with_constructor_as_block = false)
  [hρ : GEnvC ρ iidN 2 (fun c => (fun _ => 0) c + c.val)]
include hz hs hzv hsv hg hfl

/-- **The eraser's recursor fixpoint and `recGPI` agree on numerals**: every value of
`FF z s (numX iidN k)` is a value of `recGPI iidN (numX iidN k) z s`. -/
theorem FF_numX : ∀ (k : Nat) (r : LBTerm), Ev ρ (.app (FF nm tn nn z s) (numX iidN k)) r →
    Ev ρ (mkApps (.app (recNat iidN) (numX iidN k)) (z :: s :: List.nil)) r := by
  have hxs : ∀ i, Ev ρ ((![z, s] : Fin 2 → LBTerm) i) ((![z, s] : Fin 2 → LBTerm) i) := by
    intro i; fin_cases i; exacts [hzv, hsv]
  have hvc : ∀ i, closedn 0 ((![z, s] : Fin 2 → LBTerm) i) = true := by
    intro i; fin_cases i; exacts [hz, hs]
  have hFc := FF_closed (nm := nm) (tn := tn) (nn := nn) hz hs
  intro k
  induction k with
  | zero =>
    intro r h
    obtain ⟨av, hav, hr⟩ := fix_app_inv ρ hg (FF_unfold hz hs) h
    obtain rfl := ((numX_final (ρ := ρ) 0).2 _ hav)
    obtain ⟨v, hv, hr⟩ := lambda_inv hr
    obtain rfl := ((numX_final (ρ := ρ) 0).2 _ hv)
    simp only [csubst, csubstB, TargetSubst.csubst_closedn _ z 0 _ hz (Nat.zero_le _),
      TargetSubst.csubst_closedn _ s 0 _ hs (Nat.zero_le _),
      TargetSubst.csubst_closedn _ _ 0 _ hFc (Nat.zero_le _)] at hr
    obtain ⟨br, hbr, hr⟩ := case_ctor_inv (args := List.nil) hfl (numX_final 0) hr
    simp at hbr
    subst hbr
    exact ev_recNat_zero (iid := iidN) ![z, s] ![z, s] hxs hvc hxs (by simpa [iotaRed, substl] using hr)
  | succ k ih =>
    intro r h
    obtain ⟨av, hav, hr⟩ := fix_app_inv ρ hg (FF_unfold hz hs) h
    obtain rfl := ((numX_final (ρ := ρ) (k + 1)).2 _ hav)
    obtain ⟨v, hv, hr⟩ := lambda_inv hr
    obtain rfl := ((numX_final (ρ := ρ) (k + 1)).2 _ hv)
    simp only [csubst, csubstB, TargetSubst.csubst_closedn _ z 0 _ hz (Nat.zero_le _),
      TargetSubst.csubst_closedn _ s 0 _ hs (Nat.zero_le _),
      TargetSubst.csubst_closedn _ _ 0 _ hFc (Nat.zero_le _)] at hr
    obtain ⟨br, hbr, hr⟩ := case_ctor_inv (args := numX iidN k :: List.nil) hfl (numX_final (k + 1)) hr
    simp at hbr
    subst hbr
    simp only [iotaRed, substl, List.drop_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.foldl_cons, List.foldl_nil, csubst, TargetSubst.csubst_closedn _ s 0 _ hs (Nat.zero_le _),
      TargetSubst.csubst_closedn _ _ 0 _ hFc (Nat.zero_le _)] at hr
    have hr' := ev_app_arg ih hr
    exact ev_recNat_succ (iid := iidN) k ![z, s] ![z, s] hxs hvc hxs hr'

end main

/-! ## The emitted term -/

section emitted

variable {z0 s0 z s : LBTerm} (hz0 : Ev ρ z0 z) (hs0 : Ev ρ s0 s) (hs0c : closedn 0 s0 = true)
  (hz : closedn 0 z = true) (hs : closedn 0 s = true) (hzv : Ev ρ z z) (hsv : Ev ρ s s)
  (hg : ρ.fl.with_guarded_fix = true) (hfl : ρ.fl.with_constructor_as_block = false)
  [hρ : GEnvC ρ iidN 2 (fun c => (fun _ => 0) c + c.val)]
include hz0 hs0 hs0c hz hs hzv hsv hg hfl

/-- **The recursor encoding of the eraser against `recGPI`, for `Nat`**: every value of the
emitted term `let zero := z₀; let succ := s₀; fixL (numX iidN k)` is a value of
`recGPI iidN (numX iidN k) z₀ s₀`, for the closed minor premises `z₀`, `s₀` with values `z`, `s`. -/
theorem natRec_emitted (na₁ na₂ : BinderName) (k : Nat) (r : LBTerm)
    (h : Ev ρ (.letIn na₁ z0 (.letIn na₂ s0 (.app fixL (numX iidN k)))) r) :
    Ev ρ (mkApps (.app (recNat iidN) (numX iidN k)) (z0 :: s0 :: List.nil)) r := by
  obtain ⟨nm, tn, nn, hL⟩ := fixL_shape
  obtain ⟨v, hv, h⟩ := letIn_inv h
  obtain rfl := Test.LBEval.deterministic hv hz0
  simp only [csubst, TargetSubst.csubst_closedn _ s0 0 _ hs0c (Nat.zero_le _),
    TargetSubst.csubst_closedn _ _ 0 _ (numX_closed iidN k 0) (Nat.zero_le _)] at h
  obtain ⟨v', hv', h⟩ := letIn_inv h
  obtain rfl := Test.LBEval.deterministic hv' hs0
  simp only [csubst, TargetSubst.csubst_closedn _ _ 0 _ (numX_closed iidN k 0) (Nat.zero_le _)] at h
  rw [hL, ← fixG] at h
  rw [show csubst v' 0 (csubst v 1 (fixG nm tn nn)) = FF nm tn nn v v' from fixG_subst hz] at h
  have h1 := FF_numX hz hs hzv hsv hg hfl k r h
  -- the minor premises as terms
  have h2 : Ev ρ (.app (.app (.app (recNat iidN) (numX iidN k)) v) s0) r :=
    ev_app_arg (fun w hw => by obtain rfl := Test.LBEval.deterministic hw hsv; exact hs0) h1
  exact ev_app_fun (fun w hw => ev_app_arg (fun w' hw' => by
    obtain rfl := Test.LBEval.deterministic hw' hzv; exact hz0) hw) h2

end emitted

/-! ## The family of `NVL` programs with the literal `k` -/

section family

open NaturalModel.Struct3 (erS pfL pfL_ok erSS_eq boxIf_of_not)
open NaturalModel.Struct3.EmitNVL (EpL ρL)
open NaturalModel.Struct3.Emitted (EmitSim)
open EraseProof.Test.NVL (EN ζN ηNN ηBN mvN minsE minSM minSL natL wfN)
open EraseProof.Test.NV1 (iidB)

/-- The program the eraser emits for the `NVL` term with the literal `k` in place of `2` (`eL = eLk 2`). -/
def eLk (k : Nat) : LBTerm :=
  .letIn (Erasure.binderNameOf `zero) (.construct iidB 1 List.nil)
    (.letIn (Erasure.binderNameOf `succ) minSL (.app fixL (natL k)))

theorem eL_eq : EraseProof.Test.NVL.eL = eLk 2 := rfl

/-- The translation of the `NVL` term with the literal `k` (`tE = tEk 2`). -/
def tEk (k : Nat) : Metalean.Expr ζN 0 0 :=
  .recr ηNN 0 Fin.elim0 (.succ .zero) Fin.elim0 (fun _ => mvN) minsE Fin.elim0 (natLitM ηNN k)

theorem tE_eq : EraseProof.Test.NVL.tE = tEk 2 := rfl

theorem erS_minsE : (List.flatten (List.ofFn fun s => List.ofFn fun c =>
    erS EpL (pfL EN) Metalean.Ctx.nil (minsE s c))) =
      LBTerm.construct iidB 1 List.nil :: LBTerm.lambda .anon (.lambda .anon (.bvar 0)) :: List.nil := by
  have f0 : NaturalModel.Struct3.InFrag (minsE 0 0) := ⟨fun f => f.elim0, fun f => f.elim0⟩
  have f1 : NaturalModel.Struct3.InFrag (minsE 0 1) := trivial
  have h0 : erS EpL (pfL EN) Metalean.Ctx.nil (minsE 0 0) = .construct iidB 1 List.nil := by
    rw [← erSS_eq EpL (pfL EN) _ .nil f0]; rfl
  have h1 : erS EpL (pfL EN) Metalean.Ctx.nil (minsE 0 1) = .lambda .anon (.lambda .anon (.bvar 0)) := by
    rw [← erSS_eq EpL (pfL EN) _ .nil f1]; rfl
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue]
  simp only [List.flatten_cons, List.flatten_nil, List.nil_append, List.append_nil]
  show [erS EpL (pfL EN) Metalean.Ctx.nil (minsE 0 0), erS EpL (pfL EN) Metalean.Ctx.nil (minsE 0 1)] = _
  rw [h0, h1]

end family

section familyRun

open NaturalModel.Struct3 (erS pfL pfL_ok erSS_eq boxIf_of_not InFrag Uses Allow)
open NaturalModel.Struct3.EmitNVL (EpL ρL bEnvL lokL asmL HL natL_eq)
open EraseProof.Test.NVL (EN ζN ηNN ηBN mvN minsE minSM minSL natL wfN hnN)
open EraseProof.Test.NV1 (iidB mB mT)
open Metalean (Ctx Expr)

theorem pfL_tEk (k : Nat) : pfL EN Ctx.nil (tEk k) = false := rfl

theorem hlevN : Metalean.Level.eval NaturalModel.Struct3.ν0
    ((EN.get ηNN).block.level{(![] : Fin 0 → Metalean.Level 0)} : Metalean.Level 0) ≠ 0 := by
  rw [hnN]; decide

/-- The erasure of the translated term with the literal `k`. -/
theorem erS_tEk (k : Nat) : erS EpL (pfL EN) Ctx.nil (tEk k) =
    mkApps (.app (recNat iidN) (numX iidN k))
      (LBTerm.construct iidB 1 List.nil :: LBTerm.lambda .anon (.lambda .anon (.bvar 0)) :: List.nil) := by
  rw [tEk, NaturalModel.Struct3.erS]
  change NaturalModel.Struct3.boxIf (pfL EN) Ctx.nil (tEk k) _ = _
  rw [boxIf_of_not (pfL_tEk k), erS_minsE,
    erS_natLitM (Ep := EpL) (iid := iidN) (fun _ _ _ => rfl) Ctx.nil
      (fun k => pf_natLitM (pfL_ok wfN) hlevN .nil k)]
  rfl

theorem an_numX : ∀ k, Anon.an (numX iidN k) = numX iidN k
  | 0 => rfl
  | k + 1 => by
    show LBTerm.app (Anon.an (.construct iidN 1 List.nil)) (Anon.an (numX iidN k)) = _
    rw [an_numX k]; rfl

/-- **The bridge for the family of `NVL` programs**: every value of the term the eraser emits for
`Nat.rec (motive := fun _ => B) B.t (fun n ih => ih) k` (in the shape `eLk k`) is, up to binder
names, a value of `erS` of its translation, for every `k`. -/
theorem nvl_family (k : Nat) (r : LBTerm) (h : Ev ρL (eLk k) r) :
    Ev ρL (erS EpL (pfL EN) Ctx.nil (tEk k)) (Anon.an r) := by
  have hz0 : Ev ρL (.construct iidB 1 List.nil) (.construct iidB 1 List.nil) := .atom rfl
  have hs0 : Ev ρL minSL minSL := .atom rfl
  have hk : natL k = numX iidN k := natL_eq k
  unfold eLk at h
  rw [hk] at h
  have := gNL
  have h1 := natRec_emitted (ρ := ρL) hz0 hs0 rfl rfl rfl hz0 hs0 rfl rfl _ _ k r h
  have h2 := Anon.an_eval (lenv := ρL.lenv) rfl h1
  rw [erS_tEk]
  rw [Anon.an_mkApps] at h2
  have e1 : Anon.an (.app (recNat iidN) (numX iidN k)) = .app (recNat iidN) (numX iidN k) := by
    show LBTerm.app (Anon.an (recNat iidN)) (Anon.an (numX iidN k)) = _
    rw [an_numX]; rfl
  rw [e1] at h2
  exact h2

end familyRun

/-! ## `vdecide` for the family -/

section familyVD

open NaturalModel.Struct3 (erS pfL pfL_ok InFrag Uses Allow)
open NaturalModel.Struct3.EmitNVL (EpL ρL bEnvL lokL asmL HL HSL)
open NaturalModel.Struct3.SK.NS (EBN ζBN hbBN hnBN wfBN mvNB minsBN mvNB_beta mvNB_typed hTBN0
  minTyBN_defeq ihB_typed)
open EraseProof.Test.NVL (EN ζN ηNN ηBN mN mZ mS recAllowedN)
open EraseProof.Test.NV1 (iidB mB mT typed_of_eq)
open NaturalModel.Struct3.NatK (caseFnType_zeroG caseFnType_succG motiveType_G)
open Metalean (Ctx Expr Defeq)

theorem natLitM_typedBN (k : Nat) : EBN[.nil] ⊢ (natLitM ηNN k : Expr ζBN 0 0) : mN ηNN :=
  EraseProof.OracleInfer.natLitM_typed (E := EBN) (lps := List.nil) ηNN k

/-- The typing of the translated term with the literal `k` (`tBN_typed` with `k` in
place of `2`). -/
theorem tEk_typed (k : Nat) : EN[.nil] ⊢ tEk k : mB ηBN := by
  have h := Defeq.recrDF (E := EBN) (Γ := .nil) (η := ηNN) (s := 0) (ls := Fin.elim0)
    (l := .succ .zero) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms₁ := fun _ => mvNB)
    (ms₂ := fun _ => mvNB) (mins₁ := minsBN) (mins₂ := minsBN) (is₁ := Fin.elim0)
    (is₂ := Fin.elim0) (maj₁ := natLitM ηNN k) (maj₂ := natLitM ηNN k) (recAllowedN hnBN)
    (fun p => Fin.elim0 p) ?_ ?_ (fun i => Fin.elim0 i) (natLitM_typedBN k) ?_
  · have h' := typed_of_eq h (T' := .app mvNB (natLitM ηNN k)) (by
      simp only [Metalean.Inductive.motiveResult, Expr.apps_zero])
    exact .defeqDF (mvNB_beta (natLitM_typedBN k)) h'
  · intro s; obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [motiveType_G hnBN]; exact mvNB_typed
  · intro s c; obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain ⟨c, hc⟩ := c
    rcases c with _ | _ | c
    · show EBN[.nil] ⊢ mT ηBN :
        (EBN.get ηNN).block.caseFnType ηNN Fin.elim0 Fin.elim0 (fun _ => mvNB) 0 0
      rw [caseFnType_zeroG hnBN]
      exact .defeqDF (mvNB_beta (EraseProof.Test.NVL.mZ_typed hnBN)).symm hTBN0
    · show EBN[.nil] ⊢ NaturalModel.Struct3.SK.NS.ihB :
        (EBN.get ηNN).block.caseFnType ηNN Fin.elim0 Fin.elim0 (fun _ => mvNB) 0 1
      rw [caseFnType_succG hnBN]
      refine typed_of_eq (.defeqDF minTyBN_defeq.symm ihB_typed) ?_
      simp [mvNB, mN, mB, mS, Expr.wk, Expr.wkFrom, Expr.rename, funext_iff, Fin.forall_fin_one]
    · exact absurd hc (by simp)
  · exact .appDF (EraseProof.Test.NVL.mN_typed hnBN) .sortDF mvNB_typed (natLitM_typedBN k) .sortDF

theorem natLitM_frag : ∀ k, InFrag (natLitM ηNN k : Expr ζN 0 0)
  | 0 => ⟨fun f => f.elim0, fun f => f.elim0⟩
  | k + 1 => ⟨fun f => f.elim0, fun f => by fin_cases f; exact natLitM_frag k⟩

theorem tEk_frag (k : Nat) : InFrag (tEk k) := by
  refine ⟨fun s c => ?_, natLitM_frag k⟩
  obtain rfl : s = 0 := Subsingleton.elim _ _
  match c with
  | ⟨0, _⟩ => exact ⟨fun f => f.elim0, fun f => f.elim0⟩
  | ⟨1, _⟩ => exact trivial

/-- Every head allowed. -/
def AN : Allow ζN := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩

universe u
variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **The meta-theorem for the program the eraser emits, for every literal**: a run of
`eLk k` (the term the eraser emits for `Nat.rec (motive := fun _ => B) B.t (fun n ih => ih) k`)
to `B.t` gives `⟦tEk k⟧ = ⟦B.t⟧`, through `nvl_family` (no run of `erS`). -/
theorem vdecide_nvl_family (k : Nat) (hev : Ev ρL (eLk k) (.construct iidB 1 List.nil)) :
    Metalean.StructSemantics.den EN (NaturalModel.Struct3.BlockKB.MR hm hi ρL) (HL hm hi)
        NaturalModel.Struct3.ν0 Ctx.nil (tEk k) Fin.elim0 =
      Metalean.StructSemantics.den EN (NaturalModel.Struct3.BlockKB.MR hm hi ρL) (HL hm hi)
        NaturalModel.Struct3.ν0 Ctx.nil (mT ηBN) Fin.elim0 :=
  Multi.vdecide_asm hm hi lokL bEnvL (asmL hm hi) AN (pfL_ok wfBN) (tEk_typed k) (tEk_frag k)
    (ListProp.uses_all _ AN (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρL wfBN (HSL hm hi) hbBN
      (Multi.wL_B hm hi lokL _ _) (fun _ _ _ _ _ _ => rfl))
    (nvl_family k _ hev)

end familyVD

end NaturalModel.Struct3.NatRecEnc
