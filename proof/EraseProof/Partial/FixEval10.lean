import EraseProof.Partial.DeltaSpine10

/-!
# The λ□ side of `deltaRec`: the fixpoint's unfolding under a spine

The erasure of a δ-recursive constant by the `constFix` rule is the λ□ fixpoint
`F = fix [⟨fixDefName c, toBvar x 0 b, 0⟩] 0` with recursive-argument index `0`; the `deltaRec`
run of the constant applied to its arguments is matched on the λ□ side by the unfolding of `F` at
its first argument (MetaRocq's `eval_fix` with `cunfold_fix`). These lemmas let a simulation of the
unfolded spine be read as one of the fixpoint's spine:

* `lbEval_app_arg10`: a run of an application evaluates the argument to a value `a'` and runs the
  application to `a'` to the same result (the argument's value evaluates to itself,
  `RecEval.LBEval.self`);
* `lbEval_app_head10`, `lbEval_mkApps_head10`: a head that runs to every value the other head runs
  to may replace it under an application spine;
* `lbEval_app_argTerm10`, `lbEval_mkApps_argTerms10`: terms that evaluate to the arguments'
  values may replace them;
* `lbEval_fix0_unfold10`, `lbEval_mkApps_fix0_10`: at a fixpoint with recursive-argument index
  `0`, the application of its unfolding (`cunfoldFix`) runs to what the application of the
  fixpoint runs to, also under further arguments.

Counterpart: MetaRocq's `eval_fix` (`MR E/EWcbvEval.v:171`), `cunfold_fix` and the
`eval_mkApps` congruences (`MR E/EWcbvEvalInd.v`).
-/

open Lean Erasure

namespace EraseProof.Partial

section
variable {L : GlobalDeclarations}

/-- **A run of an application through the argument's value**. -/
theorem lbEval_app_arg10 {f a w : LBTerm} (h : LBEval defaultFlags L (.app f a) w) :
    ∃ a', LBEval defaultFlags L a a' ∧ LBEval defaultFlags L (.app f a') w := by
  generalize hx : LBTerm.app f a = x at h
  cases h with
  | box hf ha => cases hx; exact ⟨_, ha, .box hf (RecEval.LBEval.self ha)⟩
  | beta hf ha hb => cases hx; exact ⟨_, ha, .beta hf (RecEval.LBEval.self ha) hb⟩
  | fix hfl hf ha hu hr => cases hx; exact ⟨_, ha, .fix hfl hf (RecEval.LBEval.self ha) hu hr⟩
  | fixValue hfl hf ha hu hlt =>
    cases hx; exact ⟨_, ha, .fixValue hfl hf (RecEval.LBEval.self ha) hu hlt⟩
  | fix' hfl => cases hfl
  | construct hfl hl hf hlt ha =>
    cases hx; exact ⟨_, ha, .construct hfl hl hf hlt (RecEval.LBEval.self ha)⟩
  | appCong hf hn ha => cases hx; exact ⟨_, ha, .appCong hf hn (RecEval.LBEval.self ha)⟩
  | atom hat => subst hx; simp [lbAtom] at hat
  | _ => cases hx

/-- **A head that runs to every value of another head replaces it in an application.** -/
theorem lbEval_app_head10 {h₁ h₂ a r : LBTerm}
    (hh : ∀ w, LBEval defaultFlags L h₁ w → LBEval defaultFlags L h₂ w)
    (h : LBEval defaultFlags L (.app h₁ a) r) : LBEval defaultFlags L (.app h₂ a) r := by
  generalize hx : LBTerm.app h₁ a = x at h
  cases h with
  | box hf ha => cases hx; exact .box (hh _ hf) ha
  | beta hf ha hb => cases hx; exact .beta (hh _ hf) ha hb
  | fix hfl hf ha hu hr => cases hx; exact .fix hfl (hh _ hf) ha hu hr
  | fixValue hfl hf ha hu hlt => cases hx; exact .fixValue hfl (hh _ hf) ha hu hlt
  | fix' hfl => cases hfl
  | construct hfl hl hf hlt ha => cases hx; exact .construct hfl hl (hh _ hf) hlt ha
  | appCong hf hn ha => cases hx; exact .appCong (hh _ hf) hn ha
  | atom hat => subst hx; simp [lbAtom] at hat
  | _ => cases hx

/-- **Head replacement under an application spine.** -/
theorem lbEval_mkApps_head10 :
    ∀ (args : List LBTerm) {h₁ h₂ r : LBTerm},
      (∀ w, LBEval defaultFlags L h₁ w → LBEval defaultFlags L h₂ w) →
      LBEval defaultFlags L (mkApps h₁ args) r → LBEval defaultFlags L (mkApps h₂ args) r
  | [], _, _, _, hh, h => hh _ h
  | _ :: args, _, _, _, hh, h =>
    lbEval_mkApps_head10 args (fun _ hw => lbEval_app_head10 hh hw) h

/-- **The fixpoint at recursive-argument index `0` runs as its unfolding**: an application of the
unfolding (`cunfoldFix`) runs to what the application of the fixpoint runs to. -/
theorem lbEval_fix0_unfold10 {defs : List (@FixDef LBTerm)} {fn a r : LBTerm}
    (hu : cunfoldFix defs 0 = some (0, fn)) (h : LBEval defaultFlags L (.app fn a) r) :
    LBEval defaultFlags L (.app (.fix defs 0) a) r := by
  obtain ⟨a', ha, hr⟩ := lbEval_app_arg10 h
  exact .fix (mfix := defs) (argsv := []) rfl (.atom rfl) ha hu hr

/-- **The unfolding under further arguments.** -/
theorem lbEval_mkApps_fix0_10 {defs : List (@FixDef LBTerm)} {fn a r : LBTerm}
    (hu : cunfoldFix defs 0 = some (0, fn)) (args : List LBTerm)
    (h : LBEval defaultFlags L (mkApps (.app fn a) args) r) :
    LBEval defaultFlags L (mkApps (.app (.fix defs 0) a) args) r :=
  lbEval_mkApps_head10 args (fun _ hw => lbEval_fix0_unfold10 hu hw) h

/-- **An argument that evaluates to the value in an application may replace it.** -/
theorem lbEval_app_argTerm10 {f a v r : LBTerm} (ha : LBEval defaultFlags L a v)
    (h : LBEval defaultFlags L (.app f v) r) : LBEval defaultFlags L (.app f a) r := by
  have hfx := RecEval.LBEval.fixed ha
  generalize hx : LBTerm.app f v = x at h
  cases h with
  | box hf _ => cases hx; exact .box hf ha
  | beta hf hv hb => cases hx; rw [hfx _ _ hv] at hb; exact .beta hf ha hb
  | fix hfl hf hv hu hr => cases hx; rw [hfx _ _ hv] at hr; exact .fix hfl hf ha hu hr
  | fixValue hfl hf hv hu hlt =>
    cases hx; rw [hfx _ _ hv]; exact .fixValue hfl hf ha hu hlt
  | fix' hfl => cases hfl
  | construct hfl hl hf hlt hv => cases hx; rw [hfx _ _ hv]; exact .construct hfl hl hf hlt ha
  | appCong hf hn hv => cases hx; rw [hfx _ _ hv]; exact .appCong hf hn ha
  | atom hat => subst hx; simp [lbAtom] at hat
  | _ => cases hx

/-- **Arguments that evaluate to the values of a spine may replace them.** -/
theorem lbEval_mkApps_argTerms10 {args vals : List LBTerm}
    (hall : List.Forall₂ (LBEval defaultFlags L) args vals) :
    ∀ {h r : LBTerm}, LBEval defaultFlags L (mkApps h vals) r →
      LBEval defaultFlags L (mkApps h args) r := by
  induction hall with
  | nil => exact id
  | @cons a v args vals ha _ ih =>
    intro h r hr
    show LBEval defaultFlags L (mkApps (.app h a) args) r
    exact lbEval_mkApps_head10 args (fun _ hw => lbEval_app_argTerm10 ha hw)
      (ih (h := .app h v) hr)

/-- The unfolding of the fixpoint of the `constFix` rule: its body with the fixpoint substituted
for the fix variable's index. -/
theorem cunfoldFix_constFix10 (nm : BinderName) (body : LBTerm) :
    cunfoldFix [⟨nm, body, 0⟩] 0 =
      some (0, csubst (.fix [⟨nm, body, 0⟩] 0) 0 body) := by
  simp [cunfoldFix, fixSubst, substl]

end

end EraseProof.Partial
