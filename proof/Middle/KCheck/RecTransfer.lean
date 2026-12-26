import Middle.FrontProg.Closed.BRel
import EraseProof.Test.LBEval
import Middle.Shrink.Eval

/-!
# The unary `Nat.rec` as a constant and as the eraser's inline fixpoint

At `nat := .peano` the eraser inlines an application `Nat.rec motive z s t` as the fixpoint `fixU`
under two `let`s that bind the minor premises (`recFix`); at `nat := .machine` it keeps the λ□
constant `Nat.rec` with the body `natRecMachineBody`. The relation `NRB` relates the inline form to
the binary application (`NRB.recLet`). The simulation relates the binary application first to the
unary application of a constant `Nat.rec` whose body is `uRecBody` (a unary environment that
declares it), and `recLet_transfer` moves the unary run from that application to the inline form:
both evaluate to the same value.

The proof inverts the run of `Nat.rec □ z s t` (`spineR`: the partial applications are fixpoint
values; the fourth argument unfolds the fixpoint), and then, by induction on the value of the major
premise (`caseR`), replaces each recursive call `Nat.rec □ zv sv p` by the inline fixpoint applied
to `p` (`LBEval.app_arg`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift EraseProof.Test

namespace Middle.KCheck

open Middle.FrontProg Middle.FrontProg.Closed

variable {LP : GlobalDeclarations}

local notation "Ev" => LBEval defaultFlags LP

/-! ## Inversions of the unary evaluation of applications -/

theorem headOf_mkApps_fix {mfix : List (@FixDef LBTerm)} {i : Nat} (as : List LBTerm) :
    headOf (mkApps (.fix mfix i) as) = .fix mfix i := by
  rw [headOf_mkApps]; rfl

/-- An application whose function evaluates to a λ: the β-rule. -/
theorem inv_app_lam {G a v : LBTerm} {na : BinderName} {b : LBTerm} (hG : Ev G (.lambda na b))
    (h : Ev (.app G a) v) : ∃ a', Ev a a' ∧ Ev (csubst a' 0 b) v := by
  cases h with
  | box h1 _ => cases LBEval.deterministic hG h1
  | beta h1 h2 h3 =>
    cases LBEval.deterministic hG h1
    exact ⟨_, h2, h3⟩
  | fix _ h1 _ _ _ =>
    have := congrArg headOf (LBEval.deterministic hG h1)
    rw [headOf_mkApps_fix] at this; cases this
  | fixValue _ h1 _ _ _ =>
    have := congrArg headOf (LBEval.deterministic hG h1)
    rw [headOf_mkApps_fix] at this; cases this
  | fix' hf _ _ _ _ => cases hf
  | construct _ _ h1 _ _ =>
    have := congrArg headOf (LBEval.deterministic hG h1)
    rw [headOf_mkApps] at this; cases this
  | atom ha => simp [lbAtom] at ha
  | appCong h1 hs _ =>
    cases LBEval.deterministic hG h1
    simp [isLambdaT] at hs

/-- An application whose function evaluates to a fixpoint spine with fewer arguments than the
recursive argument's position: a fixpoint value. -/
theorem inv_app_fixValue {G a v : LBTerm} {mfix : List (@FixDef LBTerm)} {i narg : Nat}
    {fn : LBTerm} {argsv : List LBTerm} (hG : Ev G (mkApps (.fix mfix i) argsv))
    (hu : cunfoldFix mfix i = some (narg, fn)) (hlt : argsv.length < narg)
    (h : Ev (.app G a) v) : ∃ av, Ev a av ∧ v = .app (mkApps (.fix mfix i) argsv) av := by
  cases h with
  | box h1 _ =>
    have := congrArg headOf (LBEval.deterministic hG h1)
    rw [headOf_mkApps_fix] at this; cases this
  | beta h1 _ _ =>
    have := congrArg headOf (LBEval.deterministic hG h1)
    rw [headOf_mkApps_fix] at this; cases this
  | fix _ h1 _ hu' _ =>
    obtain ⟨rfl, rfl, rfl⟩ := LBEval.mkApps_fix_inj (LBEval.deterministic hG h1)
    rw [hu] at hu'; cases hu'; omega
  | fixValue _ h1 h2 _ _ =>
    obtain ⟨rfl, rfl, rfl⟩ := LBEval.mkApps_fix_inj (LBEval.deterministic hG h1)
    exact ⟨_, h2, rfl⟩
  | fix' hf _ _ _ _ => cases hf
  | construct _ _ h1 _ _ =>
    have := congrArg headOf (LBEval.deterministic hG h1)
    rw [headOf_mkApps_fix, headOf_mkApps] at this; cases this
  | atom ha => simp [lbAtom] at ha
  | appCong h1 hs _ =>
    cases LBEval.deterministic hG h1
    simp [defaultFlags, isFixApp, headOf_mkApps_fix, isFixT] at hs

/-- An application whose function evaluates to a fixpoint spine with as many arguments as the
recursive argument's position: the fixpoint unfolds. -/
theorem inv_app_fix {G a v : LBTerm} {mfix : List (@FixDef LBTerm)} {i : Nat}
    {fn : LBTerm} {argsv : List LBTerm} (hG : Ev G (mkApps (.fix mfix i) argsv))
    (hu : cunfoldFix mfix i = some (argsv.length, fn))
    (h : Ev (.app G a) v) : ∃ av, Ev a av ∧ Ev (.app (mkApps fn argsv) av) v := by
  cases h with
  | box h1 _ =>
    have := congrArg headOf (LBEval.deterministic hG h1)
    rw [headOf_mkApps_fix] at this; cases this
  | beta h1 _ _ =>
    have := congrArg headOf (LBEval.deterministic hG h1)
    rw [headOf_mkApps_fix] at this; cases this
  | fix _ h1 h2 hu' h3 =>
    obtain ⟨rfl, rfl, rfl⟩ := LBEval.mkApps_fix_inj (LBEval.deterministic hG h1)
    rw [hu] at hu'; cases hu'
    exact ⟨_, h2, h3⟩
  | fixValue _ h1 _ hu' hlt =>
    obtain ⟨rfl, rfl, rfl⟩ := LBEval.mkApps_fix_inj (LBEval.deterministic hG h1)
    rw [hu] at hu'; cases hu'; omega
  | fix' hf _ _ _ _ => cases hf
  | construct _ _ h1 _ _ =>
    have := congrArg headOf (LBEval.deterministic hG h1)
    rw [headOf_mkApps_fix, headOf_mkApps] at this; cases this
  | atom ha => simp [lbAtom] at ha
  | appCong h1 hs _ =>
    cases LBEval.deterministic hG h1
    simp [defaultFlags, isFixApp, headOf_mkApps_fix, isFixT] at hs

/-- **The argument of an application may be replaced by a term with the same value.** -/
theorem LBEval.app_arg {f a a' r v : LBTerm} (h : Ev (.app f a) v) (ha : Ev a r) (ha' : Ev a' r) :
    Ev (.app f a') v := by
  cases h with
  | box h1 h2 => cases LBEval.deterministic ha h2; exact .box h1 ha'
  | beta h1 h2 h3 => cases LBEval.deterministic ha h2; exact .beta h1 ha' h3
  | fix hg h1 h2 hu h3 => cases LBEval.deterministic ha h2; exact .fix hg h1 ha' hu h3
  | fixValue hg h1 h2 hu hlt => cases LBEval.deterministic ha h2; exact .fixValue hg h1 ha' hu hlt
  | fix' hf _ _ _ _ => cases hf
  | construct hb hl h1 hlt h2 => cases LBEval.deterministic ha h2; exact .construct hb hl h1 hlt ha'
  | atom ha => simp [lbAtom] at ha
  | appCong h1 hs h2 => cases LBEval.deterministic ha h2; exact .appCong h1 hs ha'

/-! ## The constant `Nat.rec` and its partial applications -/

/-- The definitions of `uRecBody`. -/
def uRecDefs : List (@FixDef LBTerm) := match uRecBody with
  | .fix ds _ => ds
  | _ => List.nil

theorem uRecBody_eq : uRecBody = .fix uRecDefs 0 := rfl

/-- The body of `Nat.rec` after the unfolding of the fixpoint. -/
def uRecFn : LBTerm := substl (fixSubst uRecDefs) (match uRecDefs with
  | List.cons d _ => d.body
  | List.nil => .box)

theorem cunfold_uRec : cunfoldFix uRecDefs 0 = some (3, uRecFn) := rfl

theorem uRecBody_atom : Ev uRecBody uRecBody := .atom rfl

/-- **The partial applications of `Nat.rec`** are fixpoint values of `uRecBody`. -/
theorem spineR (hR : lookupConst LP natRecK = some ⟨some uRecBody⟩) :
    ∀ (as : List LBTerm), as.length ≤ 3 → ∀ {X : LBTerm}, Ev (mkApps (.const natRecK) as) X →
      ∃ avs, List.Forall₂ Ev as avs ∧ X = mkApps uRecBody avs := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro _ X h
    cases h with
    | delta hl hb h1 =>
      rw [hR] at hl; cases hl; cases hb
      exact ⟨List.nil, .nil, LBEval.deterministic h1 uRecBody_atom⟩
    | atom ha => simp [mkApps, lbAtom] at ha
  | append_singleton init a ih =>
    intro hl X h
    rw [Middle.mkApps_snoc'] at h
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    -- the function part
    have hfun : ∃ Y, Ev (mkApps (.const natRecK) init) Y := by
      cases h with
      | box h1 _ => exact ⟨_, h1⟩
      | beta h1 _ _ => exact ⟨_, h1⟩
      | fix _ h1 _ _ _ => exact ⟨_, h1⟩
      | fixValue _ h1 _ _ _ => exact ⟨_, h1⟩
      | fix' _ h1 _ _ _ => exact ⟨_, h1⟩
      | construct _ _ h1 _ _ => exact ⟨_, h1⟩
      | atom ha => simp [lbAtom] at ha
      | appCong h1 _ _ => exact ⟨_, h1⟩
    obtain ⟨Y, hY⟩ := hfun
    obtain ⟨avs, hfa, rfl⟩ := ih (by omega) hY
    rw [uRecBody_eq] at hY
    have hlen := hfa.length_eq
    obtain ⟨av, hav, rfl⟩ := inv_app_fixValue hY cunfold_uRec (by omega) h
    exact ⟨avs ++ List.cons av List.nil, List.rel_append hfa (.cons hav .nil), by
      rw [uRecBody_eq, Middle.mkApps_snoc']⟩

/-! ## The inline fixpoint -/

/-- The eraser's inline fixpoint with the values `zv`, `sv` of the minor premises substituted. -/
def fixUV (nr nt nn : BinderName) (zv sv : LBTerm) : LBTerm :=
  csubst sv 0 (csubst zv 1 (fixU nr nt nn))

/-- An application evaluates its argument. -/
theorem LBEval.app_argEval {f a v : LBTerm} (h : Ev (.app f a) v) : ∃ r, Ev a r := by
  cases h with
  | box _ h2 => exact ⟨_, h2⟩
  | beta _ h2 _ => exact ⟨_, h2⟩
  | fix _ _ h2 _ _ => exact ⟨_, h2⟩
  | fixValue _ _ h2 _ _ => exact ⟨_, h2⟩
  | fix' _ _ _ h2 _ => exact ⟨_, h2⟩
  | construct _ _ _ _ h2 => exact ⟨_, h2⟩
  | appCong _ _ h2 => exact ⟨_, h2⟩
  | atom ha => simp [lbAtom] at ha

variable (nr nt nn : BinderName) {zv sv : LBTerm}

theorem csubst_closed0 {a t : LBTerm} (k : Nat) (h : closedn 0 t = true) : csubst a k t = t :=
  csubst_closedn a t 0 k h (Nat.zero_le _)

/-- The argument of a constructor value is a value. -/
theorem ctor_arg_val {ind : InductiveId} {c : Nat} {a : LBTerm}
    (hl : (lookupCtor LP ind c).isSome = true)
    (h : Ev (.app (.construct ind c List.nil) a) (.app (.construct ind c List.nil) a)) : Ev a a := by
  have hC : ∀ {X}, Ev (.construct ind c List.nil) X → X = .construct ind c List.nil := fun hX =>
    LBEval.deterministic hX (.atom (by simp [lbAtom, defaultFlags, hl]))
  generalize hx : LBTerm.app (.construct ind c List.nil) a = x at h
  have hx' := hx
  conv at h => lhs; rw [← hx']
  cases h with
  | box h1 _ => cases hx
  | beta h1 _ _ => cases hC h1
  | fix _ h1 _ _ _ =>
    have := congrArg headOf (hC h1); rw [headOf_mkApps_fix] at this; cases this
  | fixValue _ h1 _ _ _ =>
    have := congrArg headOf (hC h1); rw [headOf_mkApps_fix] at this; cases this
  | fix' hf _ _ _ _ => cases hf
  | construct _ _ h1 _ h2 =>
    have e := hC h1
    simp only [LBTerm.app.injEq] at hx
    obtain ⟨e1, rfl⟩ := hx
    rw [e1] at e
    exact h2
  | appCong h1 hs _ =>
    cases hC h1
    simp [isConstructApp, headOf] at hs
  | atom ha => simp [lbAtom] at ha

/-- The case of `Nat.rec`'s body at the value `tv`, with the recursive call `call`. -/
def caseR (zv sv tv : LBTerm) (nb : BinderName) (call : LBTerm) : LBTerm :=
  .case (natIndP, 0) tv (List.cons (List.nil, zv) (List.cons (List.cons nb List.nil,
    .app (.app sv (.bvar 0)) call) List.nil))

theorem uRecFn_eval (hcz : closedn 0 zv = true) (hcs : closedn 0 sv = true) (hzv : Ev zv zv)
    (hsv : Ev sv sv) :
    Ev (mkApps uRecFn (List.cons .box (List.cons zv (List.cons sv List.nil))))
      (.lambda (.named "n") (caseR zv sv (.bvar 0) (.named "p")
        (.app (.app (.app (.app uRecBody .box) zv) sv) (.bvar 0)))) := by
  have ez : ∀ a k, csubst a k zv = zv := fun a k => csubst_closed0 k hcz
  have es : ∀ a k, csubst a k sv = sv := fun a k => csubst_closed0 k hcs
  refine .beta (.beta (.beta (.atom rfl) (.atom rfl) (.atom rfl)) hzv (.atom rfl)) hsv ?_
  simp [csubst, csubstB, ez, es, caseR, uRecBody_eq]
  exact .atom rfl

theorem fixUV_eq (hcz : closedn 0 zv = true) (hcs : closedn 0 sv = true) :
    fixUV nr nt nn zv sv = .fix (List.cons (FixDef.mk nr (.lambda nt (caseR zv sv (.bvar 0) nn
      (.app (.bvar 2) (.bvar 0)))) 0) List.nil) 0 := by
  have ez : ∀ a k, csubst a k zv = zv := fun a k => csubst_closed0 k hcz
  simp [fixUV, fixU, caseR, csubst, csubstB, csubstD, ez]

/-- **One unfolding of `Nat.rec` against one unfolding of the inline fixpoint**, by induction on
the value of the major premise. -/
theorem recApp (hZ : ∃ cb, ctorIsPropParsDecl LP natIndP 0 = some (false, 0, cb) ∧ cb.nargs = 0)
    (hS : ∃ cb, ctorIsPropParsDecl LP natIndP 1 = some (false, 0, cb) ∧ cb.nargs = 1)
    (hcz : closedn 0 zv = true) (hcs : closedn 0 sv = true) (hzv : Ev zv zv) (hsv : Ev sv sv) :
    ∀ (tv : LBTerm), Ev tv tv → closedn 0 tv = true → ∀ {v : LBTerm},
      Ev (.app (mkApps uRecFn (List.cons .box (List.cons zv (List.cons sv List.nil)))) tv) v →
      Ev (.app (fixUV nr nt nn zv sv) tv) v := by
  have ez : ∀ a k, csubst a k zv = zv := fun a k => csubst_closed0 k hcz
  have es : ∀ a k, csubst a k sv = sv := fun a k => csubst_closed0 k hcs
  intro tv
  induction hsz : sizeOf tv using Nat.strong_induction_on generalizing tv with
  | _ n ih =>
  intro htv hct v h
  have et : ∀ a k, csubst a k tv = tv := fun a k => csubst_closed0 k hct
  have eu : ∀ a k, csubst a k uRecBody = uRecBody := fun a k => csubst_closed0 k uRecBody_closed
  obtain ⟨tv', htv', hcase⟩ := inv_app_lam (uRecFn_eval hcz hcs hzv hsv) h
  cases LBEval.deterministic htv htv'
  simp [caseR, csubst, csubstB, ez, es, et, eu] at hcase
  -- the right run up to the case
  rw [fixUV_eq nr nt nn hcz hcs]
  refine .fix rfl (argsv := List.nil) (.atom rfl) htv rfl (.beta (.atom rfl) htv ?_)
  simp [caseR, csubst, csubstB, csubstD, ez, es, et, substl, fixSubst]
  cases hcase with
  | iota hb hd hcpd hbr hl hl2 hred =>
    rename_i c args cdecl br
    have etv := LBEval.deterministic htv hd
    rcases c with _ | _ | c
    · obtain ⟨cb, hcb, hn⟩ := hZ
      rw [hcb] at hcpd; cases hcpd
      have : args = List.nil := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      simp at hbr; subst hbr
      refine .iota rfl hd hcb rfl (by simp [hn]) rfl ?_
      simpa [iotaRed, substl] using hred
    · obtain ⟨cb, hcb, hn⟩ := hS
      rw [hcb] at hcpd; cases hcpd
      obtain ⟨pv, rfl⟩ : ∃ pv, args = List.cons pv List.nil := by
        rcases args with _ | ⟨pv, _ | _⟩ <;> simp at hl ⊢ <;> omega
      simp at hbr; subst hbr
      simp [iotaRed, substl, csubst, es, eu, ez] at hred
      obtain ⟨r, hr⟩ := LBEval.app_argEval hred
      have hG : Ev (.app (.app (.app uRecBody .box) zv) sv)
          (mkApps (.fix uRecDefs 0) (List.cons .box (List.cons zv (List.cons sv List.nil)))) :=
        .fixValue (argsv := List.cons .box (List.cons zv List.nil)) rfl
          (.fixValue (argsv := List.cons .box List.nil) rfl
            (.fixValue rfl (argsv := List.nil) (.atom rfl) (.atom rfl)
          cunfold_uRec (by simp)) hzv cunfold_uRec (by simp)) hsv cunfold_uRec (by simp)
      obtain ⟨pv', hpv', hr2⟩ := inv_app_fix hG cunfold_uRec hr
      simp only [mkApps] at etv
      have hlk : (lookupCtor LP natIndP 1).isSome = true := by
        simp only [ctorIsPropParsDecl, Option.map_eq_some_iff] at hcb
        obtain ⟨x, hx, -⟩ := hcb
        simp [hx]
      have hpvv : Ev pv pv := ctor_arg_val hlk (etv ▸ htv)
      cases LBEval.deterministic hpvv hpv'
      have hcpv : closedn 0 pv = true := by
        rw [etv] at hct; simp [closedn] at hct; exact hct.2
      have hlt : sizeOf pv < n := by
        rw [← hsz, etv]; simp
      have hr3 := ih _ hlt pv rfl hpvv hcpv hr2
      rw [fixUV_eq nr nt nn hcz hcs] at hr3
      refine .iota rfl hd hcb rfl (by simp [hn]) rfl ?_
      simp [iotaRed, substl, csubst, csubstB, csubstD, es, ez]
      simp [caseR] at hr3
      exact LBEval.app_arg hred hr hr3
    · simp at hbr
  | iotaBlock hb => cases hb
  | iotaSing _ _ _ hbrs => simp at hbrs
  | atom ha => simp [lbAtom] at ha

theorem fixUV_closed (hcz : closedn 0 zv = true) (hcs : closedn 0 sv = true) :
    closedn 0 (fixUV nr nt nn zv sv) = true :=
  closedn_csubst hcs _ 0 0 (closedn_csubst hcz _ 1 1 (fixU_closed nr nt nn) (le_refl _)) (le_refl _)

/-- **The unary `Nat.rec` applied to □, the minor premises and the major premise, and the eraser's
inline fixpoint under the `let`s of the minor premises, have the same value.** -/
theorem recLet_transfer (hR : lookupConst LP natRecK = some ⟨some uRecBody⟩)
    (hBC : Middle.BodiesClosed LP)
    (hZ : ∃ cb, ctorIsPropParsDecl LP natIndP 0 = some (false, 0, cb) ∧ cb.nargs = 0)
    (hS : ∃ cb, ctorIsPropParsDecl LP natIndP 1 = some (false, 0, cb) ∧ cb.nargs = 1)
    {z s t v : LBTerm} {na nb : BinderName} (hcz : closedn 0 z = true) (hcs : closedn 0 s = true)
    (hct : closedn 0 t = true)
    (h : Ev (.app (.app (.app (.app (.const natRecK) .box) z) s) t) v) :
    Ev (.letIn na z (.letIn nb (lbLift 1 0 s) (.app (fixU nr nt nn) (lbLift 2 0 t)))) v := by
  have hfun : ∃ Y, Ev (.app (.app (.app (.const natRecK) .box) z) s) Y := by
    cases h with
    | box h1 _ => exact ⟨_, h1⟩
    | beta h1 _ _ => exact ⟨_, h1⟩
    | fix _ h1 _ _ _ => exact ⟨_, h1⟩
    | fixValue _ h1 _ _ _ => exact ⟨_, h1⟩
    | fix' _ h1 _ _ _ => exact ⟨_, h1⟩
    | construct _ _ h1 _ _ => exact ⟨_, h1⟩
    | appCong h1 _ _ => exact ⟨_, h1⟩
    | atom ha => simp [lbAtom] at ha
  obtain ⟨Y, hY⟩ := hfun
  obtain ⟨avs, hfa, rfl⟩ := spineR hR (List.cons .box (List.cons z (List.cons s List.nil)))
    (by simp) (X := Y) hY
  rcases hfa with _ | ⟨hb, _ | ⟨hz, _ | ⟨hs, hnil⟩⟩⟩
  cases hnil
  cases LBEval.deterministic hb (.atom rfl : Ev LBTerm.box LBTerm.box)
  rw [uRecBody_eq] at hY
  obtain ⟨tv, htv, hrun⟩ := inv_app_fix hY cunfold_uRec h
  rename_i zv sv
  have hczv := Middle.eval_closed hBC hz hcz
  have hcsv := Middle.eval_closed hBC hs hcs
  have hctv := Middle.eval_closed hBC htv hct
  have hfix := recApp nr nt nn hZ hS hczv hcsv hz.idem hs.idem tv htv.idem hctv hrun
  rw [lbLift_closedn 1 s 0 hcs, lbLift_closedn 2 t 0 hct]
  refine .zeta hz ?_
  simp only [csubst, csubst_closed0 _ hcs, csubst_closed0 _ hct]
  refine .zeta hs ?_
  simp only [csubst, csubst_closed0 _ hct]
  exact LBEval.app_arg hfix htv.idem htv

end Middle.KCheck
