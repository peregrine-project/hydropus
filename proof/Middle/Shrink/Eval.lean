import Middle.Shrink.Sim
import NaturalModel.EraseSim2.Closed
import EraseProof.Simulation.RecEval

/-!
# Lemmas for the forward simulation of the shrink relation

* `HSame v v'`: two terms have the same head shape (λ, fixpoint, `□`, constructor or primitive
  application).
* Applications of fixpoints and constructors are neither λs nor, for constructors, `□`.
* `sim_lambda_inv`: the terms that `Sim` relates to a λ.
* `BodiesClosed lenv`: the bodies of the constants of `lenv` are closed.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2

namespace Middle

/-- The head-shape predicates that the rule `appCong` reads. -/
def HSame (v v' : LBTerm) : Prop :=
  isLambdaT v = isLambdaT v' ∧ isFixApp v = isFixApp v' ∧ isFixT v = isFixT v' ∧
    isBoxT v = isBoxT v' ∧ isConstructApp v = isConstructApp v' ∧ isPrimApp v = isPrimApp v'

theorem HSame.refl (v : LBTerm) : HSame v v := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem HSame.app {f f' a a' : LBTerm} (h : HSame f f') : HSame (.app f a) (.app f' a') := by
  obtain ⟨_, h2, _, _, h5, h6⟩ := h
  simp only [isFixApp, isConstructApp, isPrimApp] at h2 h5 h6
  refine ⟨rfl, ?_, rfl, rfl, ?_, ?_⟩ <;> simp only [isFixApp, isConstructApp, isPrimApp, headOf] <;>
    assumption

theorem HSame.mkApps_fix {mfix mfix' : List (@FixDef LBTerm)} {idx : Nat} {as as' : List LBTerm}
    {a a' : LBTerm} :
    HSame (.app (mkApps (.fix mfix idx) as) a) (.app (mkApps (.fix mfix' idx) as') a') := by
  refine ⟨rfl, ?_, rfl, rfl, ?_, ?_⟩ <;>
    simp only [isFixApp, isConstructApp, isPrimApp, isFixT, headOf, headOf_mkApps]

theorem HSame.mkApps_ctor {ind : InductiveId} {c : Nat} {as as' : List LBTerm} {a a' : LBTerm} :
    HSame (.app (mkApps (.construct ind c []) as) a) (.app (mkApps (.construct ind c []) as') a') := by
  refine ⟨rfl, ?_, rfl, rfl, ?_, ?_⟩ <;>
    simp only [isFixApp, isConstructApp, isPrimApp, isFixT, headOf, headOf_mkApps]

/-- The target environment: every constant body of `lenv` has a related body in `lenv'`, and the
inductive declarations agree. -/
structure EnvSim (lenv lenv' : GlobalDeclarations) : Prop where
  const : ∀ c cb b, lookupConst lenv c = some cb → cb.cst_body = some b →
    ∃ cb' b', lookupConst lenv' c = some cb' ∧ cb'.cst_body = some b' ∧ Sim lenv b b'
  ind : ∀ i, lookupInd lenv' i = lookupInd lenv i

variable {lenv lenv' : GlobalDeclarations}

theorem EnvSim.ctor (hE : EnvSim lenv lenv') (i : InductiveId) (c : Nat) :
    lookupCtor lenv' i c = lookupCtor lenv i c := by
  simp only [lookupCtor, hE.ind i]

theorem EnvSim.ctorIsPropParsDecl (hE : EnvSim lenv lenv') (i : InductiveId) (c : Nat) :
    EraseProof.ctorIsPropParsDecl lenv' i c = EraseProof.ctorIsPropParsDecl lenv i c := by
  simp only [EraseProof.ctorIsPropParsDecl, hE.ctor i c]

theorem EnvSim.indIsPropAndPars (hE : EnvSim lenv lenv') (i : InductiveId) :
    EraseProof.indIsPropAndPars lenv' i = EraseProof.indIsPropAndPars lenv i := by
  simp only [EraseProof.indIsPropAndPars, hE.ind i]

theorem EnvSim.lbAtom (hE : EnvSim lenv lenv') (fl : WcbvFlags) (t : LBTerm) :
    EraseProof.lbAtom fl lenv' t = EraseProof.lbAtom fl lenv t := by
  cases t <;> simp only [EraseProof.lbAtom]
  rename_i ind c args
  cases args <;> simp only [hE.ctor]

/-! ## Inversions of evaluation -/

section
variable {lenv : GlobalDeclarations}

theorem eval_lambda {na : BinderName} {b v : LBTerm}
    (h : LBEval defaultFlags lenv (.lambda na b) v) : v = .lambda na b := by
  cases h; rfl

theorem eval_fixT {ds : List (@FixDef LBTerm)} {i : Nat} {v : LBTerm}
    (h : LBEval defaultFlags lenv (.fix ds i) v) : v = .fix ds i := by
  cases h; rfl

theorem eval_boxT {v : LBTerm} (h : LBEval defaultFlags lenv .box v) : v = .box := by
  cases h; rfl

theorem eval_primT {p : PrimVal} {v : LBTerm} (h : LBEval defaultFlags lenv (.prim p) v) :
    v = .prim p := by
  cases h <;> rfl

theorem eval_ctor0 {ind : InductiveId} {c : Nat} {v : LBTerm}
    (h : LBEval defaultFlags lenv (.construct ind c []) v) : v = .construct ind c [] := by
  cases h with
  | constructBlock h₁ => cases h₁
  | atom => rfl

theorem eval_synVal {t v : LBTerm} (hs : IsSynVal t = true) (h : LBEval defaultFlags lenv t v) :
    v = t := by
  cases t with
  | box => exact eval_boxT h
  | lambda => exact eval_lambda h
  | fix => exact eval_fixT h
  | prim => exact eval_primT h
  | construct ind c args =>
    cases args with
    | nil => exact eval_ctor0 h
    | cons => simp [IsSynVal] at hs
  | _ => simp [IsSynVal] at hs

end

theorem headOf_eq_lambda {t : LBTerm} {na : BinderName} {b : LBTerm} (h : t = .lambda na b) :
    headOf t = .lambda na b := by subst h; rfl

theorem mkApps_fix_ne_lambda {mfix : List (@FixDef LBTerm)} {idx : Nat} {as : List LBTerm}
    {na : BinderName} {b : LBTerm} : mkApps (.fix mfix idx) as ≠ .lambda na b := by
  intro h
  have := headOf_eq_lambda h
  rw [headOf_mkApps] at this
  cases this

theorem mkApps_ctor_ne_lambda {ind : InductiveId} {c : Nat} {as : List LBTerm}
    {na : BinderName} {b : LBTerm} : mkApps (.construct ind c []) as ≠ .lambda na b := by
  intro h
  have := headOf_eq_lambda h
  rw [headOf_mkApps] at this
  cases this

theorem mkApps_ctor_ne_box {ind : InductiveId} {c : Nat} {as : List LBTerm} :
    mkApps (.construct ind c []) as ≠ .box := by
  intro h
  have := congrArg headOf h
  rw [headOf_mkApps] at this
  cases this

theorem mkApps_app_isApp : ∀ (as : List LBTerm) (f a : LBTerm),
    ∃ f' a', mkApps (.app f a) as = .app f' a'
  | [], f, a => ⟨f, a, rfl⟩
  | b :: as, f, a => mkApps_app_isApp as (.app f a) b

theorem mkApps_eq_ctor0 {ind ind' : InductiveId} {c c' : Nat} :
    ∀ {as : List LBTerm}, mkApps (.construct ind c []) as = .construct ind' c' [] →
      as = [] ∧ ind = ind' ∧ c = c'
  | [], h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | a :: as, h => by
    obtain ⟨f', a', e⟩ := mkApps_app_isApp as (.construct ind c []) a
    simp only [mkApps] at h
    rw [e] at h
    cases h

theorem mkApps_snoc' : ∀ (t : LBTerm) (l : List LBTerm) (x : LBTerm),
    mkApps t (l ++ [x]) = .app (mkApps t l) x
  | _, [], _ => rfl
  | t, a :: l, x => mkApps_snoc' (.app t a) l x

/-! ## Inversions of `Sim` -/

theorem sim_box_inv {x : LBTerm} (h : Sim lenv .box x) : x = .box := by cases h; rfl

theorem sim_prim_inv {p : PrimVal} {x : LBTerm} (h : Sim lenv (.prim p) x) : x = .prim p := by
  cases h; rfl

theorem sim_lambda_inv {na : BinderName} {b x : LBTerm} (h : Sim lenv (.lambda na b) x) :
    ∃ b', x = .lambda na b' ∧ Sim lenv b b' := by
  cases h with | lambda hb => exact ⟨_, rfl, hb⟩

theorem sim_fix_inv {ds : List (@FixDef LBTerm)} {i : Nat} {x : LBTerm}
    (h : Sim lenv (.fix ds i) x) : ∃ ds', x = .fix ds' i ∧ SimD lenv ds ds' := by
  cases h with | fix hd => exact ⟨_, rfl, hd⟩

theorem sim_ctor0_inv {ind : InductiveId} {c : Nat} {x : LBTerm}
    (h : Sim lenv (.construct ind c []) x) : x = .construct ind c [] := by
  cases h with | construct hl => cases hl; rfl

/-- Inversion on a spine whose head is not a λ. -/
theorem sim_mkApps_inv {h : LBTerm} (hh : ∀ x, Sim lenv h x → ∀ na b, headOf x ≠ .lambda na b) :
    ∀ (as : List LBTerm) {x : LBTerm}, Sim lenv (mkApps h as) x →
      ∃ h' as', x = mkApps h' as' ∧ Sim lenv h h' ∧ SimL lenv as as' := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro x hx; exact ⟨x, [], rfl, hx, .nil⟩
  | append_singleton init a ih =>
    intro x hx
    rw [mkApps_snoc'] at hx
    generalize eg : mkApps h init = g at hx
    cases hx with
    | app hf ha =>
      subst eg
      obtain ⟨h', as', rfl, hh', hs⟩ := ih hf
      exact ⟨h', as' ++ [_], by rw [mkApps_snoc'], hh', hs.append (.cons ha .nil)⟩
    | betaLet hf _ =>
      exfalso
      subst eg
      obtain ⟨h', as', e, hh', -⟩ := ih hf
      have := headOf_eq_lambda e.symm
      rw [headOf_mkApps] at this
      exact hh _ hh' _ _ this
    | betaSubst hf _ _ =>
      exfalso
      subst eg
      obtain ⟨h', as', e, hh', -⟩ := ih hf
      have := headOf_eq_lambda e.symm
      rw [headOf_mkApps] at this
      exact hh _ hh' _ _ this

theorem sim_fixApps_inv {mfix : List (@FixDef LBTerm)} {idx : Nat} {as : List LBTerm} {x : LBTerm}
    (h : Sim lenv (mkApps (.fix mfix idx) as) x) :
    ∃ mfix' as', x = mkApps (.fix mfix' idx) as' ∧ SimD lenv mfix mfix' ∧ SimL lenv as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := sim_mkApps_inv
    (fun x hx _ _ e => by obtain ⟨_, rfl, -⟩ := sim_fix_inv hx; cases e) as h
  obtain ⟨ds', rfl, hd⟩ := sim_fix_inv hh
  exact ⟨ds', as', rfl, hd, hs⟩

theorem sim_ctorApps_inv {ind : InductiveId} {c : Nat} {as : List LBTerm} {x : LBTerm}
    (h : Sim lenv (mkApps (.construct ind c []) as) x) :
    ∃ as', x = mkApps (.construct ind c []) as' ∧ SimL lenv as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := sim_mkApps_inv
    (fun x hx _ _ e => by rw [sim_ctor0_inv hx] at e; cases e) as h
  rw [sim_ctor0_inv hh]
  exact ⟨as', rfl, hs⟩

/-! ## Fixpoint unfolding -/

theorem simL_fixSubst {mfix mfix' : List (@FixDef LBTerm)} (hd : SimD lenv mfix mfix') :
    ∀ l : List Nat, SimL lenv (l.map fun i => LBTerm.fix mfix i) (l.map fun i => LBTerm.fix mfix' i)
  | [] => .nil
  | _ :: l => .cons (.fix hd) (simL_fixSubst hd l)

theorem cunfoldFix_sim {mfix mfix' : List (@FixDef LBTerm)} {idx n : Nat} {fn : LBTerm}
    (hd : SimD lenv mfix mfix') (hc : closednD (0 + mfix.length) mfix = true)
    (h : cunfoldFix mfix idx = some (n, fn)) :
    ∃ fn', cunfoldFix mfix' idx = some (n, fn') ∧ Sim lenv fn fn' := by
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hdi, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨b', hb', hs⟩ := hd.get hdi
  have hc' : closednD (0 + mfix'.length) mfix' = true := by
    rw [← SimD.length hd]; exact SimD.closedn hd _ hc
  refine ⟨substl (fixSubst mfix') b', by simp [cunfoldFix, hb'], ?_⟩
  refine Sim.substl ?_ ?_ ?_ ?_ hs
  · simp only [fixSubst, ← SimD.length hd]; exact simL_fixSubst hd _
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc'
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    exact .inl rfl

theorem simL_replicate_box (n : Nat) :
    SimL lenv (List.replicate n LBTerm.box) (List.replicate n LBTerm.box) := SimL.refl _

/-! ## Closedness of results -/

/-- The bodies of the constants are closed. -/
def BodiesClosed (lenv : GlobalDeclarations) : Prop :=
  ∀ kn decl body, lookupConst lenv kn = some decl → decl.cst_body = some body →
    closedn 0 body = true

/-- The value of a closed term is closed (as `NaturalModel.EraseSim2.LBEval.closed`, from closed
bodies only). -/
theorem eval_closed {lenv : GlobalDeclarations} (hcl : BodiesClosed lenv)
    {t v : LBTerm} (h : LBEval defaultFlags lenv t v) : closedn 0 t = true → closedn 0 v = true := by
  induction h using LBEval.ind with
  | box => intro _; rfl
  | beta _ _ _ ih₁ ih₂ ih₃ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hf := ih₁ hc.1
    have ha := ih₂ hc.2
    exact ih₃ (closedn_csubst ha _ 0 0 hf (Nat.le_refl _))
  | zeta _ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    exact ih₂ (closedn_csubst (ih₁ hc.1) _ 0 0 hc.2 (Nat.le_refl _))
  | iota _ _ _ h₄ _ h₆ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hd := cl_mkApps.mp (ih₁ hc.1)
    apply ih₂
    apply closedn_substl
    · intro t ht
      exact hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
    · rw [List.length_reverse, h₆, Nat.zero_add]
      simpa using cl_getB hc.2 h₄
  | iotaBlock h₁ => intro _; cases h₁
  | iotaSing _ _ _ h₄ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    subst h₄
    apply ih₂
    apply closedn_substl _ _ _ (cl_replicate_box _)
    simpa using cl_getB (c := 0) hc.2 rfl
  | fix _ _ _ h₄ _ ih₁ ih₂ ih₃ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hf := cl_mkApps.mp (ih₁ hc.1)
    have hfn := cl_cunfoldFix hf.1 h₄
    apply ih₃
    simp only [closedn, Bool.and_eq_true]
    exact ⟨cl_mkApps.mpr ⟨hfn, hf.2⟩, ih₂ hc.2⟩
  | fixValue _ _ _ _ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc ⊢
    exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | fix' _ _ h₃ _ _ ih₁ ih₂ ih₃ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    apply ih₃
    simp only [closedn, Bool.and_eq_true]
    exact ⟨cl_cunfoldFix (ih₁ hc.1) h₃, ih₂ hc.2⟩
  | delta h₁ h₂ _ ih => intro _; exact ih (hcl _ _ _ h₁ h₂)
  | proj _ _ _ _ h₅ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn] at hc
    exact ih₂ ((cl_mkApps.mp (ih₁ hc)).2 _ (List.mem_of_getElem? h₅))
  | projBlock h₁ => intro _; cases h₁
  | projProp => intro _; rfl
  | construct _ _ _ _ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc ⊢
    exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | constructBlock h₁ => intro _; cases h₁
  | appCong _ _ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc ⊢
    exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | prim => intro h; exact h
  | atom => intro h; exact h


/-! ## The simulation -/

/-- **Forward simulation of `Sim`.** In an environment of closed bodies, a closed term related by
`Sim` to `t'` evaluates to `v` only if `t'` evaluates, in a target environment related by
`EnvSim`, to a value related to `v` with the same head shape. -/
theorem sim_eval (hcl : BodiesClosed lenv) (hE : EnvSim lenv lenv') {t v : LBTerm}
    (h : LBEval defaultFlags lenv t v) : closedn 0 t = true → ∀ {t' : LBTerm}, Sim lenv t t' →
      ∃ v', LBEval defaultFlags lenv' t' v' ∧ Sim lenv v v' ∧ HSame v v' := by
  induction h using LBEval.ind with
  | box h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf ha =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      obtain ⟨a'', ea, -, -⟩ := ih₂ hc.2 ha
      rw [sim_box_inv sf] at ef
      exact ⟨.box, .box ef ea, .box, HSame.refl _⟩
    | betaLet hf _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [eval_lambda ef] at sf
      cases sim_box_inv sf
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [eval_lambda ef] at sf
      cases sim_box_inv sf
  | beta h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hac := eval_closed hcl h₂ hc.2
    have hfc := eval_closed hcl h₁ hc.1
    simp only [closedn] at hfc
    have hbc := closedn_csubst hac _ 0 0 hfc (Nat.le_refl _)
    cases hs with
    | app hf ha =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      obtain ⟨b'', rfl, sb⟩ := sim_lambda_inv sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha
      have ha''c := Sim.closedn sa 0 hac
      obtain ⟨r, er, sr, hr⟩ := ih₃ hbc (Sim.csubst hac ha''c (.inr (RecEval.LBEval.fixed ea)) sa sb 0)
      exact ⟨r, .beta ef ea er, sr, hr⟩
    | betaLet hf ha =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [eval_lambda ef] at sf
      obtain ⟨b'', e, hb⟩ := sim_lambda_inv sf
      cases e
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha
      have ha''c := Sim.closedn sa 0 hac
      obtain ⟨r, er, sr, hr⟩ := ih₃ hbc (Sim.csubst hac ha''c (.inr (RecEval.LBEval.fixed ea)) sa hb 0)
      exact ⟨r, .zeta ea er, sr, hr⟩
    | @betaSubst _ _ _ _ x hf ha hv =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [eval_lambda ef] at sf
      obtain ⟨b'', e, hb⟩ := sim_lambda_inv sf
      cases e
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha
      have hxc : closedn 0 x = true := Sim.closedn ha 0 hc.2
      have hfx : IsSynVal x = true ∨ LBFixed x := by
        rcases hv with h | ⟨i, rfl⟩ | ⟨-, h⟩
        · exact .inl h
        · simp [closedn] at hxc
        · exact .inr h
      have e : a'' = x := by
        rcases hfx with h | h
        · exact eval_synVal h ea
        · exact h _ _ ea
      rw [e] at sa
      rw [subst_closed hxc]
      exact ih₃ hbc (Sim.csubst hac hxc hfx sa hb 0)
  | zeta h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hbc := eval_closed hcl h₁ hc.1
    have hsc := closedn_csubst hbc _ 0 0 hc.2 (Nat.le_refl _)
    cases hs with
    | letIn hb hc' =>
      obtain ⟨b'', eb, sb, -⟩ := ih₁ hc.1 hb
      have hb''c := Sim.closedn sb 0 hbc
      obtain ⟨r, er, sr, hr⟩ := ih₂ hsc (Sim.csubst hbc hb''c (.inr (RecEval.LBEval.fixed eb)) sb hc' 0)
      exact ⟨r, .zeta eb er, sr, hr⟩
    | @letSubst _ _ v' _ c' hv hb hc' =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hb
      have hv'c : closedn 0 v' = true := Sim.closedn hb 0 hc.1
      have hfx : IsSynVal v' = true ∨ LBFixed v' := by
        rcases hv with h | ⟨i, rfl⟩ | ⟨-, h⟩
        · exact .inl h
        · simp [closedn] at hv'c
        · exact .inr h
      have e : v'' = v' := by
        rcases hfx with h | h
        · exact eval_synVal h ev
        · exact h _ _ ev
      rw [e] at sv
      rw [subst_closed hv'c]
      exact ih₂ hsc (Sim.csubst hbc hv'c hfx sv hc' 0)
    | letDead hn hc' =>
      rw [csubst_noOcc _ .box _ 0 hn] at ih₂ hsc
      exact ih₂ hsc (Sim.csubst rfl rfl (.inl rfl) .box hc' 0)
  | @iota discr ind c args pars cdecl brs br res h₁ h₂ h₃ h₄ h₅ h₆ h₇ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hdc := eval_closed hcl h₂ hc.1
    have hd := cl_mkApps.mp hdc
    have hic : closedn 0 (iotaRed pars args br) = true := by
      apply closedn_substl
      · intro t ht
        exact hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
      · rw [List.length_reverse, h₆, Nat.zero_add]
        simpa using cl_getB hc.2 h₄
    cases hs with
    | case hd' hbs =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      obtain ⟨as', rfl, sas⟩ := sim_ctorApps_inv sv
      obtain ⟨b', hb', sb'⟩ := hbs.get h₄
      have hd'' := cl_mkApps.mp (Sim.closedn sv 0 hdc)
      have hsi : Sim lenv (iotaRed pars args br) (iotaRed pars as' (br.1, b')) :=
        Sim.substl (sas.drop _).reverse
          (fun t ht => hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht)))
          (fun t ht => hd''.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht)))
          (fun t ht => .inr (RecEval.LBEval.fixed (RecEval.construct_args_self ev rfl t
            (List.mem_of_mem_drop (List.mem_reverse.mp ht))))) sb'
      obtain ⟨r, er, sr, hr⟩ := ih₂ hic hsi
      refine ⟨r, .iota h₁ ev (by rw [hE.ctorIsPropParsDecl]; exact h₃) hb'
        (by rw [← SimL.length sas]; exact h₅) (by rw [← SimL.length (sas.drop _)]; exact h₆) er,
        sr, hr⟩
    | caseCtor hd' hbs hbr =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      rw [eval_ctor0 ev] at sv
      obtain ⟨as', e, sas⟩ := sim_ctorApps_inv sv
      obtain ⟨rfl, -, rfl⟩ := mkApps_eq_ctor0 e.symm
      cases sas
      obtain ⟨b'', hb'', sb⟩ := hbs.get h₄
      rw [hbr] at hb''
      simp only [Option.some.injEq, Prod.mk.injEq] at hb''
      obtain ⟨-, rfl⟩ := hb''
      have e2 : iotaRed pars [] br = br.2 := by simp [iotaRed, substl]
      rw [e2] at ih₂ hic
      exact ih₂ hic sb
  | iotaBlock h₁ => cases h₁
  | @iotaSing discr ind pars brs n f res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    subst h₄
    simp only [closedn, Bool.and_eq_true] at hc
    have hsc : closedn 0 (substl (List.replicate n.length .box) f) = true := by
      apply closedn_substl _ _ _ (cl_replicate_box _)
      simpa using cl_getB (c := 0) hc.2 rfl
    cases hs with
    | case hd' hbs =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      rw [sim_box_inv sv] at ev
      cases hbs with
      | cons hb hnil =>
        cases hnil
        obtain ⟨r, er, sr, hr⟩ := ih₂ hsc (Sim.substl (simL_replicate_box _)
          (cl_replicate_box _) (cl_replicate_box _)
          (fun t ht => by rw [List.eq_of_mem_replicate ht]; exact .inl rfl) hb)
        exact ⟨r, .iotaSing h₁ ev (by rw [hE.indIsPropAndPars]; exact h₃) rfl er, sr, hr⟩
    | caseCtor hd' =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      rw [eval_ctor0 ev] at sv
      cases sim_box_inv sv
  | @fix f mfix idx argsv a av fn res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ ih₃ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hfc := eval_closed hcl h₂ hc.1
    have hf := cl_mkApps.mp hfc
    have hfn := cl_cunfoldFix hf.1 h₄
    have hac := eval_closed hcl h₃ hc.2
    have h5c : closedn 0 (.app (mkApps fn argsv) av) = true := by
      simp only [closedn, Bool.and_eq_true]
      exact ⟨cl_mkApps.mpr ⟨hfn, hf.2⟩, hac⟩
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨mfix', as', rfl, sd, sas⟩ := sim_fixApps_inv sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      have hfx := hf.1
      simp only [closedn] at hfx
      obtain ⟨fn', hfn', sfn⟩ := cunfoldFix_sim sd hfx h₄
      obtain ⟨r, er, sr, hr⟩ := ih₃ h5c (.app (Sim.mkApps sas sfn) sa)
      rw [SimL.length sas] at hfn'
      exact ⟨r, .fix h₁ ef ea hfn' er, sr, hr⟩
    | betaLet hf _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [eval_lambda ef] at sf
      obtain ⟨_, _, e, -, -⟩ := sim_fixApps_inv sf
      exact absurd e.symm mkApps_fix_ne_lambda
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [eval_lambda ef] at sf
      obtain ⟨_, _, e, -, -⟩ := sim_fixApps_inv sf
      exact absurd e.symm mkApps_fix_ne_lambda
  | fixValue h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hfc := eval_closed hcl h₂ hc.1
    have hf := cl_mkApps.mp hfc
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨mfix', as', rfl, sd, sas⟩ := sim_fixApps_inv sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      have hfx := hf.1
      simp only [closedn] at hfx
      obtain ⟨fn', hfn', -⟩ := cunfoldFix_sim sd hfx h₄
      exact ⟨_, .fixValue h₁ ef ea hfn' (by rw [← SimL.length sas]; exact h₅),
        .app (Sim.mkApps sas (.fix sd)) sa, HSame.mkApps_fix⟩
    | betaLet hf _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [eval_lambda ef] at sf
      obtain ⟨_, _, e, -, -⟩ := sim_fixApps_inv sf
      exact absurd e.symm mkApps_fix_ne_lambda
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [eval_lambda ef] at sf
      obtain ⟨_, _, e, -, -⟩ := sim_fixApps_inv sf
      exact absurd e.symm mkApps_fix_ne_lambda
  | fix' h₁ => cases h₁
  | delta h₁ h₂ h₃ ih =>
    intro hc t' hs
    have hbc := hcl _ _ _ h₁ h₂
    cases hs with
    | const =>
      obtain ⟨cb', b', hl', hb', sb⟩ := hE.const _ _ _ h₁ h₂
      obtain ⟨r, er, sr, hr⟩ := ih hbc sb
      exact ⟨r, .delta hl' hb' er, sr, hr⟩
    | inline hl hb sb _ =>
      rw [h₁] at hl
      cases hl
      rw [h₂] at hb
      cases hb
      exact ih hbc sb
  | proj h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn] at hc
    have hdc := eval_closed hcl h₂ hc
    have hac := (cl_mkApps.mp hdc).2 _ (List.mem_of_getElem? h₅)
    cases hs with
    | proj hd' =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd'
      obtain ⟨as', rfl, sas⟩ := sim_ctorApps_inv sv
      obtain ⟨a', ha', sa⟩ := sas.get h₅
      obtain ⟨r, er, sr, hr⟩ := ih₂ hac sa
      exact ⟨r, .proj h₁ ev (by rw [hE.ctorIsPropParsDecl]; exact h₃)
        (by rw [← SimL.length sas]; exact h₄) ha' er, sr, hr⟩
  | projBlock h₁ => cases h₁
  | projProp h₁ h₂ h₃ ih₁ =>
    intro hc t' hs
    simp only [closedn] at hc
    cases hs with
    | proj hd' =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd'
      rw [sim_box_inv sv] at ev
      exact ⟨.box, .projProp h₁ ev (by rw [hE.indIsPropAndPars]; exact h₃), .box, HSame.refl _⟩
  | construct h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨as', rfl, sas⟩ := sim_ctorApps_inv sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      exact ⟨_, .construct h₁ (by rw [hE.ctor]; exact h₂) ef (by rw [← SimL.length sas]; exact h₄) ea,
        .app (Sim.mkApps sas (.construct .nil)) sa, HSame.mkApps_ctor⟩
    | betaLet hf _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [eval_lambda ef] at sf
      obtain ⟨_, e, -⟩ := sim_ctorApps_inv sf
      exact absurd e.symm mkApps_ctor_ne_lambda
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [eval_lambda ef] at sf
      obtain ⟨_, e, -⟩ := sim_ctorApps_inv sf
      exact absurd e.symm mkApps_ctor_ne_lambda
  | constructBlock h₁ => cases h₁
  | @appCong f f' a a' h₁ h₂ h₃ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, hsf⟩ := ih₁ hc.1 hf'
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsf
      rw [e1, e2, e3, e4, e5, e6] at h₂
      exact ⟨_, .appCong ef h₂ ea, .app sf sa, HSame.app ⟨e1, e2, e3, e4, e5, e6⟩⟩
    | betaLet hf _ =>
      obtain ⟨f'', ef, -, hsf⟩ := ih₁ hc.1 hf
      rw [eval_lambda ef] at hsf
      have e1 : isLambdaT f' = true := hsf.1
      rw [e1] at h₂
      simp at h₂
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, -, hsf⟩ := ih₁ hc.1 hf
      rw [eval_lambda ef] at hsf
      have e1 : isLambdaT f' = true := hsf.1
      rw [e1] at h₂
      simp at h₂
  | prim =>
    intro _ t' hs
    rw [sim_prim_inv hs]
    exact ⟨_, .prim, .prim _, HSame.refl _⟩
  | atom ha =>
    rename_i t
    intro _ t' hs
    cases t with
    | box => rw [sim_box_inv hs]; exact ⟨_, .atom rfl, .box, HSame.refl _⟩
    | lambda na b =>
      obtain ⟨b', rfl, sb⟩ := sim_lambda_inv hs
      exact ⟨_, .atom rfl, .lambda sb, HSame.refl _⟩
    | fix ds i =>
      obtain ⟨ds', rfl, sd⟩ := sim_fix_inv hs
      exact ⟨_, .atom rfl, .fix sd, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    | construct ind c args =>
      cases args with
      | nil =>
        rw [sim_ctor0_inv hs]
        exact ⟨_, .atom (by rw [hE.lbAtom]; exact ha), .construct .nil, HSame.refl _⟩
      | cons => simp [lbAtom] at ha
    | _ => simp [lbAtom] at ha

end Middle
