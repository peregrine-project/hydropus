import LcnfProof.LBEnv.GuardedRepr
import LcnfProof.LBEnv.FirstOrder

/-!
# Pass A from the guarded semantics

`lbox_env_correct_guarded`: a closed λ□ term that evaluates in `LBEval defaultFlags` (the flags of
the erasure theorems: guarded fixpoints) to `v` evaluates in λ□env from the empty environment to a
value `rv` with `ReprG rv v`, provided every fixpoint definition of the term and of the constant
bodies begins with at least `principalArgIdx + 1` λs (`wfix`, `LenvWfix`). For first-order `v`,
`rv` is the same tree (`lbox_env_correct_guarded_fo`). For pass A, the condition `wfix` takes
the place of a step from guarded to unguarded evaluation.

The induction is that of `Correct.lean` (`wcbv_sim`), with the companion statement for an
application spine (`SG`): the guarded rule `fix` has the premise `app (mkApps fn argsv) av ⇓ res`,
the unfolded body applied to all the arguments the fixpoint received. `app_both` reduces every rule
whose conclusion is an application to the application of the value of the head to the value of
the argument (`step`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.LBEvalFuel

namespace LcnfProof.LBEnv

/-- The simulation for a guarded evaluation `t ⇓ v`. -/
def PG (lenv : GlobalDeclarations) (t v : LBTerm) : Prop :=
  ∀ (ρ : List EVal) (ts : List LBTerm) (e : LBTerm), List.Forall₂ ReprG ρ ts →
    closedn ρ.length e = true → wfix e = true → t = substl ts e →
    ∃ rv, EvalEnv lenv ρ e rv ∧ ReprG rv v

/-- The simulation for a guarded evaluation of an application spine `mkApps s tas ⇓ v` to
represented arguments: the head `s = substl ts e` evaluates in `ρ` to a value whose application
to the values `ws` of the arguments represents `v`. -/
def SG (lenv : GlobalDeclarations) (t v : LBTerm) : Prop :=
  ∀ (ρ : List EVal) (ts : List LBTerm) (e : LBTerm) (ws : List EVal) (tas : List LBTerm),
    List.Forall₂ ReprG ρ ts → closedn ρ.length e = true → wfix e = true →
    List.Forall₂ ReprG ws tas → tas ≠ [] → t = mkApps (substl ts e) tas →
    ∃ vf rv, EvalEnv lenv ρ e vf ∧ ApplyChain lenv vf ws rv ∧ ReprG rv v

theorem flagG_block {P : Prop} (h : defaultFlags.with_constructor_as_block = true) : P :=
  absurd h (by simp [defaultFlags])

theorem flagG_unguard {P : Prop} (h : defaultFlags.with_guarded_fix = false) : P :=
  absurd h (by simp [defaultFlags])

theorem bvar_caseG {lenv : GlobalDeclarations} {ρ : List EVal} {ts : List LBTerm} {i : Nat}
    {t v : LBTerm} (hr : List.Forall₂ ReprG ρ ts) (hc : closedn ρ.length (.bvar i) = true)
    (hev : LBEval defaultFlags lenv t v) (heq : t = substl ts (.bvar i)) :
    ∃ rv, EvalEnv lenv ρ (.bvar i) rv ∧ ReprG rv v := by
  simp only [closedn, decide_eq_true_eq] at hc
  obtain ⟨w, hw⟩ : ∃ w, ρ[i]? = some w := ⟨ρ[i], List.getElem?_eq_getElem hc⟩
  obtain ⟨u, hu, hwu⟩ := forall₂_getElem? hr hw
  rw [substl_bvar ts i u (allClosed_of_reprG hr) hu] at heq
  subst heq
  rw [hwu.final _ hev]
  exact ⟨w, .bvar hw, hwu⟩

theorem list_nil_or_snoc {α : Type} (l : List α) : l = [] ∨ ∃ L b, l = L ++ [b] := by
  rcases l.eq_nil_or_concat with h | ⟨L, b, h⟩
  · exact .inl h
  · exact .inr ⟨L, b, by rw [h, List.concat_eq_append]⟩

theorem LamPrefix.succ_cases {k : Nat} {body B : LBTerm} {na : BinderName}
    (h : LamPrefix (k + 1) body na B) : ∃ x b, body = .lambda x b ∧ LamPrefix k b na B := by
  cases h with
  | succ h' => exact ⟨_, _, rfl, h'⟩

theorem LamPrefix.zero_cases {body B : LBTerm} {na : BinderName}
    (h : LamPrefix 0 body na B) : body = .lambda na B := by
  cases h; rfl

theorem forall₂_snoc_inv {α β : Type} {R : α → β → Prop} {b : β} :
    ∀ {bs : List β} {as : List α}, List.Forall₂ R as (bs ++ [b]) →
      ∃ as' a, as = as' ++ [a] ∧ List.Forall₂ R as' bs ∧ R a b
  | [], _, .cons h .nil => ⟨[], _, rfl, .nil, h⟩
  | _ :: _, _, .cons h hs => by
    obtain ⟨as', a, rfl, h1, h2⟩ := forall₂_snoc_inv hs
    exact ⟨_ :: as', a, rfl, .cons h h1, h2⟩

/-- A rule whose conclusion is an application `app F a ⇓ res`, with the premises `F ⇓ f'` and
`a ⇓ a'`, reduced to the application of the values (`step`). -/
theorem app_both {lenv : GlobalDeclarations} {F a f' a' res : LBTerm}
    (hder : LBEval defaultFlags lenv (.app F a) res) (ha : LBEval defaultFlags lenv a a')
    (ihF : PG lenv F f' ∧ SG lenv F f') (iha : PG lenv a a')
    (step : ∀ rF wa, ReprG rF f' → ReprG wa a' → ∃ rv, ApplyV lenv rF wa rv ∧ ReprG rv res) :
    PG lenv (.app F a) res ∧ SG lenv (.app F a) res := by
  refine ⟨fun ρ ts e hr hc hw heq => ?_, fun ρ ts e ws tas hr hc hw hws hne heq => ?_⟩
  · cases e with
    | bvar i => exact bvar_caseG hr hc hder heq
    | app ef ea =>
      substl_shape at heq
      injection heq with h1 h2
      simp only [closedn, Bool.and_eq_true] at hc
      simp only [wfix, Bool.and_eq_true] at hw
      obtain ⟨rF, d1, r1⟩ := ihF.1 ρ ts ef hr hc.1 hw.1 h1
      obtain ⟨wa, d2, r2⟩ := iha ρ ts ea hr hc.2 hw.2 h2
      obtain ⟨rv, ap, r⟩ := step rF wa r1 r2
      exact ⟨rv, .app d1 d2 ap, r⟩
    | _ => substl_shape at heq; cases heq
  · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
    · exact absurd h hne
    obtain ⟨ws', wa, rfl, hws', hwa⟩ := forall₂_snoc_inv hws
    rw [mkApps_append_single] at heq
    injection heq with h1 h2
    subst h2
    have ha' := hwa.final _ ha
    subst ha'
    obtain ⟨vf, rF, d1, ch, r1⟩ : ∃ vf rF, EvalEnv lenv ρ e vf ∧ ApplyChain lenv vf ws' rF ∧
        ReprG rF f' := by
      rcases list_nil_or_snoc tas' with h' | ⟨tas'', ta', rfl⟩
      · subst h'
        cases hws'
        obtain ⟨rF, d1, r1⟩ := ihF.1 ρ ts e hr hc hw h1
        exact ⟨rF, rF, d1, .nil, r1⟩
      · exact ihF.2 ρ ts e ws' _ hr hc hw hws' (by simp) h1
    obtain ⟨rv, ap, r⟩ := step rF wa r1 hwa
    exact ⟨vf, rv, d1, ch.snoc ap, r⟩

/-! ## The application steps -/

theorem apply_betaG {lenv : GlobalDeclarations} {vf wa : EVal} {na : BinderName}
    {b a' res : LBTerm} (hf : ReprG vf (.lambda na b)) (ha : ReprG wa a')
    (ih : PG lenv (csubst a' 0 b) res) : ∃ rv, ApplyV lenv vf wa rv ∧ ReprG rv res := by
  obtain ⟨ρ', ts', b0, rfl, hr', hb0, hw0, rfl⟩ := hf.inv_lambda
  have hg : AllClosed [a'] := fun t ht => by
    rw [List.mem_singleton.mp ht]; exact ha.closed
  obtain ⟨rv, d, r⟩ := ih (wa :: ρ') (a' :: ts') b0 (.cons ha hr') (by simpa using hb0) hw0
    (substl_substlAt hg ts' b0 (allClosed_of_reprG hr'))
  exact ⟨rv, .clos d, r⟩

theorem fixEnv_reprG {ρ : List EVal} {ts : List LBTerm} {mfix : List (@FixDef LBTerm)}
    (hr : List.Forall₂ ReprG ρ ts) (hd : closednD (ρ.length + mfix.length) mfix = true)
    (hw : wfixD mfix = true) :
    List.Forall₂ ReprG (fixEnv mfix ρ) (fixSubst (substlAtD mfix.length ts mfix) ++ ts) := by
  unfold fixEnv fixSubst
  rw [length_substlAtD]
  exact forall₂_append (forall₂_map_same fun i _ => ReprG.cfix hr hd hw) hr

theorem allClosed_fixSubstG {ρ : List EVal} {ts : List LBTerm} {mfix : List (@FixDef LBTerm)}
    (hr : List.Forall₂ ReprG ρ ts) (hd : closednD (ρ.length + mfix.length) mfix = true)
    (hw : wfixD mfix = true) : AllClosed (fixSubst (substlAtD mfix.length ts mfix)) := by
  intro t ht
  unfold fixSubst at ht
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact (ReprG.cfix (idx := i) hr hd hw).closed

/-- The unfolding of a represented fixpoint: the definition, its unfolded body as a substitution
instance of the stored body under `fixEnv`. -/
theorem unfold_fixG {ρ' : List EVal} {ts' : List LBTerm} {mfix0 : List (@FixDef LBTerm)}
    {idx narg : Nat} {fn : LBTerm} (hr' : List.Forall₂ ReprG ρ' ts')
    (hd : closednD (ρ'.length + mfix0.length) mfix0 = true) (hwD : wfixD mfix0 = true)
    (hcu : cunfoldFix (substlAtD mfix0.length ts' mfix0) idx = some (narg, fn)) :
    ∃ d0, mfix0[idx]? = some d0 ∧ narg = d0.principalArgIdx ∧
      fn = substl (fixSubst (substlAtD mfix0.length ts' mfix0) ++ ts') d0.body ∧
      closedn (fixEnv mfix0 ρ').length d0.body = true ∧ wfix d0.body = true ∧
      lamsAtLeast d0.principalArgIdx d0.body = true := by
  unfold cunfoldFix at hcu
  cases hget : (substlAtD mfix0.length ts' mfix0)[idx]? with
  | none => simp [hget] at hcu
  | some d =>
    simp only [hget, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu
    obtain ⟨rfl, rfl⟩ := hcu
    obtain ⟨d0, hd0, hpr, hbody⟩ := getElem?_substlAtD hget
    have hfs := allClosed_fixSubstG hr' hd hwD
    have hlen : (fixSubst (substlAtD mfix0.length ts' mfix0)).length = mfix0.length := by
      simp [fixSubst, length_substlAtD]
    refine ⟨d0, hd0, hpr, ?_, ?_, (wfixD_get hwD hd0).2, (wfixD_get hwD hd0).1⟩
    · rw [hbody]
      have := substl_substlAt hfs ts' d0.body (allClosed_of_reprG hr')
      rw [hlen] at this
      exact this
    · rw [length_fixEnv, Nat.add_comm]
      exact closednD_get hd hd0

theorem apply_fixG {lenv : GlobalDeclarations} {vf wa : EVal} {mfix : List (@FixDef LBTerm)}
    {idx : Nat} {argsv : List LBTerm} {fn av res : LBTerm}
    (hf : ReprG vf (mkApps (.fix mfix idx) argsv)) (ha : ReprG wa av)
    (hcu : cunfoldFix mfix idx = some (argsv.length, fn))
    (ih : SG lenv (.app (mkApps fn argsv) av) res) :
    ∃ rv, ApplyV lenv vf wa rv ∧ ReprG rv res := by
  obtain ⟨ρ', ts', mfix0, hr', hd, hwD, rfl, hcase⟩ := hf.inv_fixApp
  obtain ⟨d0, hd0, hnarg, hfn, hcl, hwb, _⟩ := unfold_fixG hr' hd hwD hcu
  subst hfn
  rcases hcase with ⟨rfl, rfl⟩ | ⟨d0', ws, na, B, hd0', hlp, hpos, _, hws, rfl⟩
  · obtain ⟨vf', rv, d1, ch, r⟩ := ih (fixEnv mfix0 ρ') _ d0.body [wa] [av]
      (fixEnv_reprG hr' hd hwD) hcl hwb (.cons ha .nil) (by simp) rfl
    cases ch with
    | cons ap ch' =>
      cases ch'
      exact ⟨rv, .cfix hd0 d1 ap, r⟩
  · rw [hd0] at hd0'
    cases hd0'
    obtain ⟨vf', rv, d1, ch, r⟩ := ih (fixEnv mfix0 ρ') _ d0.body (ws ++ [wa]) (argsv ++ [av])
      (fixEnv_reprG hr' hd hwD) hcl hwb (forall₂_append hws (.cons ha .nil)) (by simp)
      (by rw [mkApps_append_single])
    obtain ⟨r1, ch1, ap⟩ := ch.split
    obtain ⟨k, hk⟩ : ∃ k, ws.length = k + 1 := ⟨ws.length - 1, by omega⟩
    have hlp2 := hlp
    rw [hk] at hlp2
    obtain ⟨x, b, hbody, hlp'⟩ := hlp2.succ_cases
    rw [hbody] at d1 hlp
    rw [d1.inv_lambda] at ch1
    have hne : ws ≠ [] := by intro h; rw [h] at hpos; simp at hpos
    have := chainLam ws (fixEnv mfix0 ρ') x b r1 hne hlp ch1
    rw [this] at ap
    exact ⟨rv, ap, r⟩

theorem apply_fixValueG {lenv : GlobalDeclarations} {vf wa : EVal}
    {mfix : List (@FixDef LBTerm)} {idx narg : Nat} {argsv : List LBTerm} {fn av : LBTerm}
    (hf : ReprG vf (mkApps (.fix mfix idx) argsv)) (ha : ReprG wa av)
    (hcu : cunfoldFix mfix idx = some (narg, fn)) (hlt : argsv.length < narg) :
    ∃ rv, ApplyV lenv vf wa rv ∧ ReprG rv (.app (mkApps (.fix mfix idx) argsv) av) := by
  obtain ⟨ρ', ts', mfix0, hr', hd, hwD, rfl, hcase⟩ := hf.inv_fixApp
  obtain ⟨d0, hd0, hnarg, _, _, _, hlams⟩ := unfold_fixG hr' hd hwD hcu
  subst hnarg
  rcases hcase with ⟨rfl, rfl⟩ | ⟨d0', ws, na, B, hd0', hlp, hpos, _, hws, rfl⟩
  · obtain ⟨na', B', hlp1⟩ := lamPrefix_of
      (lamsAtLeast_mono hlams (j := 1) (by simp at hlt; omega))
    obtain ⟨x, b, hbody, hlp0⟩ := hlp1.succ_cases
    have hb := hlp0.zero_cases
    subst hb
    have hlp1' : LamPrefix [wa].length d0.body na' B' := by rw [hbody]; exact .succ .zero
    refine ⟨_, .cfix hd0 (by rw [hbody]; exact .lambda) (.clos .lambda), ?_⟩
    exact ReprG.fixApp (ws := [wa]) (as := [av]) hr' hd hwD hd0 hlp1' (by simp)
      (by simp at hlt ⊢; omega) (.cons ha .nil)
  · rw [hd0] at hd0'
    cases hd0'
    have hk : ws.length = argsv.length := forall₂_length hws
    obtain ⟨na', B', hlp'⟩ := lamPrefix_of
      (lamsAtLeast_mono hlams (j := ws.length + 1) (by omega))
    have hB := hlp.succ_inv hlp'
    subst hB
    refine ⟨_, .clos .lambda, ?_⟩
    have e1 : wa :: (ws.reverse ++ fixEnv mfix0 ρ') = (ws ++ [wa]).reverse ++ fixEnv mfix0 ρ' := by
      simp
    rw [e1, ← mkApps_append_single]
    exact ReprG.fixApp hr' hd hwD hd0 (by simpa using hlp') (by simp) (by simp; omega)
      (forall₂_append hws (.cons ha .nil))

theorem apply_ctorG {lenv : GlobalDeclarations} {vf wa : EVal} {ind : InductiveId} {c : Nat}
    {args : List LBTerm} {a' : LBTerm} {mdecl : MutualInductiveBody} {idecl : OneInductiveBody}
    {cdecl : ConstructorBody} (hl : lookupCtor lenv ind c = some (mdecl, idecl, cdecl))
    (hlen : args.length < mdecl.npars + cdecl.nargs)
    (hf : ReprG vf (mkApps (.construct ind c []) args)) (ha : ReprG wa a') :
    ∃ rv, ApplyV lenv vf wa rv ∧ ReprG rv (.app (mkApps (.construct ind c []) args) a') := by
  obtain ⟨vs, rfl, hvs⟩ := hf.inv_ctor
  refine ⟨_, .con hl (by rw [forall₂_length hvs]; exact hlen), ?_⟩
  rw [← mkApps_append_single]
  exact .con (forall₂_append hvs (.cons ha .nil))

/-! ## The simulation -/

/-- `wcbv_sim` for the guarded semantics, with its companion `SG` for application spines. -/
theorem simG {lenv : GlobalDeclarations} (hcl : BodiesClosedL lenv) (hwl : LenvWfix lenv)
    {t v : LBTerm} (h : LBEval defaultFlags lenv t v) : PG lenv t v ∧ SG lenv t v := by
  induction h using LBEval.ind with
  | box h₁ h₂ ih₁ ih₂ =>
    exact app_both (.box h₁ h₂) h₂ ih₁ ih₂.1 fun rF wa r1 _ => by
      rw [r1.inv_box]; exact ⟨.box, .box, .box⟩
  | beta h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
    exact app_both (.beta h₁ h₂ h₃) h₂ ih₁ ih₂.1 fun rF wa r1 r2 => apply_betaG r1 r2 ih₃.1
  | zeta h₁ h₂ ih₁ ih₂ =>
    refine ⟨fun ρ ts e hr hc hw heq => ?_, fun ρ ts e ws tas hr hc hw hws hne heq => ?_⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hc (.zeta h₁ h₂) heq
      | letIn na eb0 eb1 =>
        substl_shape at heq
        injection heq with _ h1 h2
        subst h2
        simp only [closedn, Bool.and_eq_true] at hc
        simp only [wfix, Bool.and_eq_true] at hw
        obtain ⟨rv0, d0, r0⟩ := ih₁.1 ρ ts eb0 hr hc.1 hw.1 h1
        have hg : AllClosed [_] := fun t ht => by
          rw [List.mem_singleton.mp ht]; exact r0.closed
        obtain ⟨rv, d, r⟩ := ih₂.1 (rv0 :: ρ) (_ :: ts) eb1 (.cons r0 hr) (by simpa using hc.2)
          hw.2 (substl_substlAt hg ts eb1 (allClosed_of_reprG hr))
        exact ⟨rv, .letIn d0 d, r⟩
      | _ => substl_shape at heq; cases heq
    · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
      · exact absurd h hne
      · rw [mkApps_append_single] at heq; cases heq
  | iota h₀ h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    refine ⟨fun ρ ts e hr hc hw heq => ?_, fun ρ ts e ws tas hr hc hw hws hne heq => ?_⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hc (.iota h₀ h₁ h₂ h₃ h₄ h₅ h₆) heq
      | case ip ed ebrs =>
        substl_shape at heq
        injection heq with hip hd hbrs
        subst hip hbrs
        simp only [closedn, Bool.and_eq_true] at hc
        simp only [wfix, Bool.and_eq_true] at hw
        obtain ⟨rv1, d1, r1⟩ := ih₁.1 ρ ts ed hr hc.1 hw.1 hd
        obtain ⟨vs, rfl, hvs⟩ := r1.inv_ctor
        rw [List.getElem?_map, Option.map_eq_some_iff] at h₃
        obtain ⟨ebr, hebr, rfl⟩ := h₃
        rename_i discr ind c args pars cdecl res
        have hvl : vs.length = args.length := forall₂_length hvs
        have hcl' : closedn ((List.drop pars vs).reverse ++ ρ).length ebr.2 = true := by
          rw [List.length_append, List.length_reverse, List.length_drop, hvl, ← List.length_drop,
            h₅, Nat.add_comm]
          exact closednB_get' hc.2 hebr
        have hargs := allClosed_of_reprG hvs
        have hgl : (List.drop pars args).reverse.length = ebr.1.length := by
          rw [List.length_reverse]; exact h₅
        obtain ⟨rv, d2, r2⟩ := ih₂.1 _ _ ebr.2
          (forall₂_append (forall₂_reverse (forall₂_drop _ hvs)) hr) hcl' (wfixB_get hw.2 hebr)
          (by
            unfold iotaRed
            rw [← hgl]
            exact substl_substlAt (allClosed_reverse_drop hargs _) ts ebr.2 (allClosed_of_reprG hr))
        exact ⟨rv, .caseCon d1 h₂ hebr (by rw [hvl]; exact h₄)
          (by rw [List.length_drop, hvl, ← List.length_drop]; exact h₅) d2, r2⟩
      | _ => substl_shape at heq; cases heq
    · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
      · exact absurd h hne
      · rw [mkApps_append_single] at heq; cases heq
  | iotaBlock h₀ => exact flagG_block h₀
  | iotaSing h₀ h₁ h₂ h₃ h₄ ih₁ ih₂ =>
    refine ⟨fun ρ ts e hr hc hw heq => ?_, fun ρ ts e ws tas hr hc hw hws hne heq => ?_⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hc (.iotaSing h₀ h₁ h₂ h₃ h₄) heq
      | case ip ed ebrs =>
        substl_shape at heq
        injection heq with hip hd hbrs
        subst hip
        simp only [closedn, Bool.and_eq_true] at hc
        simp only [wfix, Bool.and_eq_true] at hw
        obtain ⟨rv1, d1, r1⟩ := ih₁.1 ρ ts ed hr hc.1 hw.1 hd
        rw [r1.inv_box] at d1
        rw [hbrs] at h₃
        match ebrs, h₃, hc, hw with
        | [(n', ef)], h₃, hc, hw =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h₃
          obtain ⟨rfl, rfl⟩ := h₃
          simp only [closednB, Bool.and_true] at hc
          simp only [wfixB, Bool.and_true] at hw
          obtain ⟨rv, d2, r2⟩ := ih₂.1 (List.replicate n'.length .box ++ ρ)
            (List.replicate n'.length .box ++ ts) ef
            (forall₂_append (forall₂_replicate ReprG.box _) hr)
            (by simpa [Nat.add_comm] using hc.2) hw.2
            (by
              have := substl_substlAt (allClosed_replicate n'.length) ts ef (allClosed_of_reprG hr)
              rw [List.length_replicate] at this
              exact this)
          exact ⟨rv, .caseBox d1 h₂ rfl d2, r2⟩
      | _ => substl_shape at heq; cases heq
    · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
      · exact absurd h hne
      · rw [mkApps_append_single] at heq; cases heq
  | fix h₁ h₂ h₃ h₄ h₅ ih₂ ih₃ ih₅ =>
    exact app_both (.fix h₁ h₂ h₃ h₄ h₅) h₃ ih₂ ih₃.1 fun rF wa r1 r2 =>
      apply_fixG r1 r2 h₄ ih₅.2
  | fixValue h₁ h₂ h₃ h₄ h₅ ih₂ ih₃ =>
    exact app_both (.fixValue h₁ h₂ h₃ h₄ h₅) h₃ ih₂ ih₃.1 fun rF wa r1 r2 =>
      apply_fixValueG r1 r2 h₄ h₅
  | fix' h₀ => exact flagG_unguard h₀
  | delta h₁ h₂ h₃ ih =>
    refine ⟨fun ρ ts e hr hc hw heq => ?_, fun ρ ts e ws tas hr hc hw hws hne heq => ?_⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hc (.delta h₁ h₂ h₃) heq
      | const kn =>
        substl_shape at heq
        cases heq
        obtain ⟨rv, d, r⟩ := ih.1 [] [] _ .nil (hcl _ _ _ h₁ h₂) (hwl _ _ _ h₁ h₂) rfl
        exact ⟨rv, .const h₁ h₂ d, r⟩
      | _ => substl_shape at heq; cases heq
    · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
      · exact absurd h hne
      · rw [mkApps_append_single] at heq; cases heq
  | proj h₀ h₁ h₂ h₃ h₄ h₅ ih₁ _ =>
    refine ⟨fun ρ ts e hr hc hw heq => ?_, fun ρ ts e ws tas hr hc hw hws hne heq => ?_⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hc (.proj h₀ h₁ h₂ h₃ h₄ h₅) heq
      | proj p' ed =>
        substl_shape at heq
        injection heq with hp hd
        subst hp
        simp only [closedn] at hc
        simp only [wfix] at hw
        obtain ⟨rv1, d1, r1⟩ := ih₁.1 ρ ts ed hr hc hw hd
        obtain ⟨vs, rfl, hvs⟩ := r1.inv_ctor
        obtain ⟨w, hw', hwa⟩ := forall₂_getElem?_right hvs h₄
        rw [hwa.final _ h₅]
        exact ⟨w, .projCon d1 h₂ (by rw [forall₂_length hvs]; exact h₃) hw', hwa⟩
      | _ => substl_shape at heq; cases heq
    · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
      · exact absurd h hne
      · rw [mkApps_append_single] at heq; cases heq
  | projBlock h₀ => exact flagG_block h₀
  | projProp h₀ h₁ h₂ ih₁ =>
    refine ⟨fun ρ ts e hr hc hw heq => ?_, fun ρ ts e ws tas hr hc hw hws hne heq => ?_⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hc (.projProp h₀ h₁ h₂) heq
      | proj p' ed =>
        substl_shape at heq
        injection heq with hp hd
        subst hp
        simp only [closedn] at hc
        simp only [wfix] at hw
        obtain ⟨rv1, d1, r1⟩ := ih₁.1 ρ ts ed hr hc hw hd
        rw [r1.inv_box] at d1
        exact ⟨.box, .projBox d1 h₂, .box⟩
      | _ => substl_shape at heq; cases heq
    · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
      · exact absurd h hne
      · rw [mkApps_append_single] at heq; cases heq
  | construct h₀ h₁ h₂ h₃ h₄ ih₁ ih₂ =>
    exact app_both (.construct h₀ h₁ h₂ h₃ h₄) h₄ ih₁ ih₂.1 fun rF wa r1 r2 =>
      apply_ctorG h₁ h₃ r1 r2
  | constructBlock h₀ => exact flagG_block h₀
  | appCong h₁ h₂ h₃ ih₁ ih₃ =>
    exact app_both (.appCong h₁ h₂ h₃) h₃ ih₁ ih₃.1 fun rF wa r1 _ => by
      rw [r1.not_appCong] at h₂; cases h₂
  | prim =>
    refine ⟨fun ρ ts e hr hc hw heq => ?_, fun ρ ts e ws tas hr hc hw hws hne heq => ?_⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hc .prim heq
      | prim p' =>
        substl_shape at heq
        cases heq
        exact ⟨_, .prim, .prim _⟩
      | _ => substl_shape at heq; cases heq
    · rcases list_nil_or_snoc tas with h | ⟨tas', ta, rfl⟩
      · exact absurd h hne
      · rw [mkApps_append_single] at heq; cases heq
  | atom h =>
    refine ⟨fun ρ ts e hr hc hw heq => ?_, fun ρ ts e ws tas hr hc hw hws hne heq => ?_⟩
    · cases e with
      | bvar i => exact bvar_caseG hr hc (.atom h) heq
      | box => exact ⟨.box, .box, by substl_shape at heq; subst heq; exact .box⟩
      | lambda na b0 =>
        substl_shape at heq
        subst heq
        simp only [closedn] at hc
        simp only [wfix] at hw
        exact ⟨_, .lambda, .clos hr (by rw [forall₂_length hr] at hc ⊢; exact hc) hw⟩
      | fix mfix0 idx =>
        substl_shape at heq
        subst heq
        simp only [closedn] at hc
        simp only [wfix] at hw
        exact ⟨_, .fix, .cfix hr hc hw⟩
      | construct ind c args0 =>
        substl_shape at heq
        subst heq
        cases args0 with
        | nil =>
          simp only [lbAtom, defaultFlags, List.map_nil, Bool.not_false, Bool.true_and] at h
          exact ⟨_, .construct h, .con .nil⟩
        | cons _ _ => simp [lbAtom] at h
      | _ => substl_shape at heq; subst heq; simp [lbAtom] at h
    · rcases list_nil_or_snoc tas with h' | ⟨tas', ta, rfl⟩
      · exact absurd h' hne
      · rw [mkApps_append_single] at heq; subst heq; simp [lbAtom] at h

/-- Pass A from the guarded semantics of the erasure theorems: a closed term whose fixpoints have
enough λs, evaluating in `LBEval defaultFlags` to `v`, evaluates in λ□env from the empty
environment to a value representing `v`. -/
theorem lbox_env_correct_guarded {lenv : GlobalDeclarations} (hcl : BodiesClosedL lenv)
    (hwl : LenvWfix lenv) {t v : LBTerm} (h : LBEval defaultFlags lenv t v)
    (hc : closedn 0 t = true) (hw : wfix t = true) :
    ∃ rv, EvalEnv lenv [] t rv ∧ ReprG rv v :=
  (simG hcl hwl h).1 [] [] t .nil hc hw rfl

/-- `LenvWfix`, decided. -/
def lenvWfixB (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun e => match e.2 with
    | .constantDecl cb => match cb.cst_body with
      | some b => wfix b
      | none => true
    | .inductiveDecl _ => true

theorem lenvWfix_of_B {lenv : GlobalDeclarations} (h : lenvWfixB lenv = true) : LenvWfix lenv := by
  intro kn cb b hl hb
  unfold lookupConst at hl
  split at hl
  · rename_i k cb' hf
    cases hl
    have hm := List.mem_of_find?_eq_some hf
    have := List.all_eq_true.mp h _ hm
    simpa [hb] using this
  · cases hl

/-! ## First-order results -/

/-- On a first-order term, `ReprG` is `Repr`. -/
theorem ReprG.repr_fo {v : EVal} {t : LBTerm} (h : ReprG v t) (ht : FOTerm t) : Repr v t := by
  induction h using ReprG.ind with
  | box => exact .box
  | prim p => exact .prim p
  | clos => exact absurd ht FOTerm.not_lambda
  | cfix => exact absurd ht FOTerm.not_fix
  | fixApp =>
    exfalso
    rename_i ρ ts mfix idx d ws as na B _ _ _ _ _ _ _ _ _ _
    generalize e : mkApps (.fix (substlAtD mfix.length ts mfix) idx) as = t at ht
    cases ht with
    | box => exact mkApps_fix_ne (by simp [headOf]) e
    | prim => exact mkApps_fix_ne (by simp [headOf]) e
    | ctor => exact mkApps_fix_ne (by rw [headOf_mkApps]; simp [headOf]) e
  | con h₁ ih =>
    have hargs := ht.inv_ctor
    refine .con ?_
    clear h₁ ht
    induction ih with
    | nil => exact .nil
    | cons hx _ ihl =>
      obtain ⟨_, hm⟩ := hx
      exact .cons (hm (hargs _ List.mem_cons_self))
        (ihl fun a ha => hargs a (List.mem_cons_of_mem _ ha))

/-- Pass A from the guarded semantics, first-order results: the same tree, determined by `v`. -/
theorem lbox_env_correct_guarded_fo {lenv : GlobalDeclarations} (hcl : BodiesClosedL lenv)
    (hwl : LenvWfix lenv) {t v : LBTerm} (h : LBEval defaultFlags lenv t v)
    (hc : closedn 0 t = true) (hw : wfix t = true) (hv : FOTerm v) :
    ∃ rv, EvalEnv lenv [] t rv ∧ FOVal rv ∧ rbE rv = v ∧ ∀ rv', Repr rv' v → rv' = rv := by
  obtain ⟨rv, d, r⟩ := lbox_env_correct_guarded hcl hwl h hc hw
  have r' := r.repr_fo hv
  exact ⟨rv, d, r'.fo hv, r'.eq_rbE.symm, fun rv' r'' => r''.fo_unique r' hv⟩

end LcnfProof.LBEnv
