import LcnfProof.LBEnv.Repr
import NaturalModel.LBEvalFuel.MachineCompleteBase

/-!
# Lemmas on the simultaneous substitution of closed terms

Lemmas for the comparison of λ□ evaluation by substitution with evaluation in an environment
(`LcnfProof/PassBN/GuardedD.lean`), where a term `e` in an environment that denotes the closed terms
`ts` stands for `substl ts e`.

* `BodiesClosedL lenv`: the bodies of the constants of `lenv` are closed.
* `substl_box'`, …, `substl_fix'`: `substl ts` of a term, for each shape of the term except a bound
  variable. The tactic `substl_shape` rewrites with them.
* Lemmas on lists: pointwise relations of two maps, closedness of the lists of arguments that ι
  substitutes, and the length and the entries of the environments of a fixpoint.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.LBEvalFuel

namespace LcnfProof.LBEnv

/-- The bodies of the constants of `lenv` are closed (implied by `LenvClosed`). -/
def BodiesClosedL (lenv : GlobalDeclarations) : Prop :=
  ∀ kn decl body, lookupConst lenv kn = some decl → decl.cst_body = some body →
    closedn 0 body = true

theorem LenvClosed.bodiesClosedL {lenv : GlobalDeclarations} (h : LenvClosed lenv) :
    BodiesClosedL lenv :=
  fun kn decl body h1 h2 => (h kn decl body h1 h2).1

/-- The simulation for an evaluation `t ⇓ v`: every open term `e` whose substitution instance by
the terms `ts` represented by `ρ` is `t` evaluates in `ρ` to a value representing `v`. -/
def PStmt (lenv : GlobalDeclarations) (t v : LBTerm) : Prop :=
  ∀ (ρ : List EVal) (ts : List LBTerm) (e : LBTerm), List.Forall₂ Repr ρ ts →
    closedn ρ.length e = true → t = substl ts e →
    ∃ rv, EvalEnv lenv ρ e rv ∧ Repr rv v

/-- The simulation for an evaluation `app s ta ⇓ v` of an application to a represented
argument: the head `s = substl ts e` evaluates in `ρ` to a value whose application to the value
`wa` of the argument represents `v`. -/
def AStmt (lenv : GlobalDeclarations) (t v : LBTerm) : Prop :=
  ∀ (ρ : List EVal) (ts : List LBTerm) (e : LBTerm) (wa : EVal) (ta : LBTerm),
    List.Forall₂ Repr ρ ts → closedn ρ.length e = true → Repr wa ta →
    t = .app (substl ts e) ta →
    ∃ vf rv, EvalEnv lenv ρ e vf ∧ ApplyV lenv vf wa rv ∧ Repr rv v

/-! ## Substitution instances by shape -/

section Shapes
variable (ts : List LBTerm)

theorem substl_box' : substl ts .box = .box := substlAt_box 0 ts
theorem substl_prim' (p : PrimVal) : substl ts (.prim p) = .prim p := substlAt_prim 0 p ts
theorem substl_fvar' (x : FVarId) : substl ts (.fvar x) = .fvar x := substlAt_fvar 0 x ts
theorem substl_const' (kn : Kername) : substl ts (.const kn) = .const kn := substlAt_const 0 kn ts
theorem substl_lambda' (na : BinderName) (b : LBTerm) :
    substl ts (.lambda na b) = .lambda na (substlAt 1 ts b) := substlAt_lambda 0 na ts b
theorem substl_letIn' (na : BinderName) (b0 b1 : LBTerm) :
    substl ts (.letIn na b0 b1) = .letIn na (substl ts b0) (substlAt 1 ts b1) :=
  substlAt_letIn 0 na ts b0 b1
theorem substl_app' (u v : LBTerm) : substl ts (.app u v) = .app (substl ts u) (substl ts v) :=
  substlAt_app 0 ts u v
theorem substl_proj' (p : ProjectionInfo) (u : LBTerm) :
    substl ts (.proj p u) = .proj p (substl ts u) := substlAt_proj 0 p ts u
theorem substl_construct' (ind : InductiveId) (c : Nat) (args : List LBTerm) :
    substl ts (.construct ind c args) = .construct ind c (args.map (substlAt 0 ts)) :=
  substlAt_construct 0 ind c ts args
theorem substl_case' (ip : InductiveId × Nat) (d : LBTerm) (brs : List (List BinderName × LBTerm)) :
    substl ts (.case ip d brs) =
      .case ip (substl ts d) (brs.map fun br => (br.1, substlAt br.1.length ts br.2)) := by
  rw [substl_eq_substlAt, substlAt_case]; simp [substl_eq_substlAt]
theorem substl_fix' (defs : List (@FixDef LBTerm)) (i : Nat) :
    substl ts (.fix defs i) = .fix (substlAtD defs.length ts defs) i := by
  rw [substl_eq_substlAt, substlAt_fix, Nat.zero_add]

end Shapes

/-- The rewrite rules of `substl` by the shape of the term, all but `bvar`. -/
macro "substl_shape" " at " h:ident : tactic =>
  `(tactic| simp only [substl_box', substl_prim', substl_fvar', substl_const', substl_lambda',
      substl_letIn', substl_app', substl_proj', substl_construct', substl_case', substl_fix']
      at $h:ident)

/-! ## The variable case -/

theorem bvar_case {lenv : GlobalDeclarations} {ρ : List EVal} {ts : List LBTerm} {i : Nat}
    {t v : LBTerm} (hr : List.Forall₂ Repr ρ ts) (hc : closedn ρ.length (.bvar i) = true)
    (hev : LBEval unguardedFlags lenv t v) (heq : t = substl ts (.bvar i)) :
    ∃ rv, EvalEnv lenv ρ (.bvar i) rv ∧ Repr rv v := by
  simp only [closedn, decide_eq_true_eq] at hc
  obtain ⟨w, hw⟩ : ∃ w, ρ[i]? = some w := ⟨ρ[i], List.getElem?_eq_getElem hc⟩
  obtain ⟨u, hu, hwu⟩ := forall₂_getElem? hr hw
  rw [substl_bvar ts i u (allClosed_of_repr hr) hu] at heq
  subst heq
  rw [hwu.final _ hev]
  exact ⟨w, .bvar hw, hwu⟩

/-! ## Lemmas on lists -/

theorem forall₂_map_same {α β γ : Type} {R : β → γ → Prop} {f : α → β} {g : α → γ} :
    ∀ {l : List α}, (∀ x ∈ l, R (f x) (g x)) → List.Forall₂ R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: _, h => .cons (h x List.mem_cons_self)
      (forall₂_map_same fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem allClosed_reverse_drop {ts : List LBTerm} (h : AllClosed ts) (n : Nat) :
    AllClosed (ts.drop n).reverse := fun t ht =>
  h t (List.mem_of_mem_drop (List.mem_reverse.mp ht))

theorem allClosed_replicate (n : Nat) : AllClosed (List.replicate n LBTerm.box) := fun t ht => by
  rw [(List.mem_replicate.mp ht).2]; rfl

theorem length_fixEnv (mfix : List (@FixDef LBTerm)) (ρ : List EVal) :
    (fixEnv mfix ρ).length = mfix.length + ρ.length := by
  simp [fixEnv]

theorem fixEnv_repr {ρ : List EVal} {ts : List LBTerm} {mfix : List (@FixDef LBTerm)}
    (hr : List.Forall₂ Repr ρ ts) (hd : closednD (ρ.length + mfix.length) mfix = true) :
    List.Forall₂ Repr (fixEnv mfix ρ) (fixSubst (substlAtD mfix.length ts mfix) ++ ts) := by
  unfold fixEnv fixSubst
  rw [length_substlAtD]
  exact forall₂_append (forall₂_map_same fun i _ => Repr.cfix hr hd) hr

theorem allClosed_fixSubst {ρ : List EVal} {ts : List LBTerm} {mfix : List (@FixDef LBTerm)}
    (hr : List.Forall₂ Repr ρ ts) (hd : closednD (ρ.length + mfix.length) mfix = true) :
    AllClosed (fixSubst (substlAtD mfix.length ts mfix)) := by
  intro t ht
  unfold fixSubst at ht
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact (Repr.cfix (idx := i) hr hd).closed

theorem getElem?_substlAtD {k : Nat} {ts : List LBTerm} {mfix : List (@FixDef LBTerm)} {i : Nat}
    {d : @FixDef LBTerm} (h : (substlAtD k ts mfix)[i]? = some d) :
    ∃ d0, mfix[i]? = some d0 ∧ d.principalArgIdx = d0.principalArgIdx ∧
      d.body = substlAt k ts d0.body := by
  unfold substlAtD at h
  rw [List.getElem?_map] at h
  cases h0 : mfix[i]? with
  | none => simp [h0] at h
  | some d0 =>
    simp only [h0, Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨d0, rfl, rfl, rfl⟩

/-! ## The cases of the application rules -/

theorem apply_beta {lenv : GlobalDeclarations} {vf wa : EVal} {na : BinderName} {b a' res : LBTerm}
    (hf : Repr vf (.lambda na b)) (ha : Repr wa a') (ih : PStmt lenv (csubst a' 0 b) res) :
    ∃ rv, ApplyV lenv vf wa rv ∧ Repr rv res := by
  obtain ⟨ρ', ts', b0, rfl, hr', hb0, rfl⟩ := hf.inv_lambda
  have hts' := allClosed_of_repr hr'
  have hg : AllClosed [a'] := fun t ht => by
    rw [List.mem_singleton.mp ht]; exact ha.closed
  obtain ⟨rv, d, r⟩ := ih (wa :: ρ') (a' :: ts') b0 (.cons ha hr') (by simpa using hb0)
    (substl_substlAt hg ts' b0 hts')
  exact ⟨rv, .clos d, r⟩

theorem apply_fix {lenv : GlobalDeclarations} {vf wa : EVal} {mfix : List (@FixDef LBTerm)}
    {idx narg : Nat} {fn av res : LBTerm} (hf : Repr vf (.fix mfix idx)) (ha : Repr wa av)
    (hcu : cunfoldFix mfix idx = some (narg, fn)) (ih : AStmt lenv (.app fn av) res) :
    ∃ rv, ApplyV lenv vf wa rv ∧ Repr rv res := by
  obtain ⟨ρ', ts', mfix0, rfl, hr', hd, rfl⟩ := hf.inv_fix
  unfold cunfoldFix at hcu
  cases hget : (substlAtD mfix0.length ts' mfix0)[idx]? with
  | none => simp [hget] at hcu
  | some d =>
    simp only [hget, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu
    obtain ⟨_, rfl⟩ := hcu
    obtain ⟨d0, hd0, _, hbody⟩ := getElem?_substlAtD hget
    have hfs := allClosed_fixSubst hr' hd
    have hlen : (fixSubst (substlAtD mfix0.length ts' mfix0)).length = mfix0.length := by
      simp [fixSubst, length_substlAtD]
    have heq : substl (fixSubst (substlAtD mfix0.length ts' mfix0)) d.body =
        substl (fixSubst (substlAtD mfix0.length ts' mfix0) ++ ts') d0.body := by
      rw [hbody]
      have := substl_substlAt hfs ts' d0.body (allClosed_of_repr hr')
      rw [hlen] at this
      exact this
    have hcl : closedn (fixEnv mfix0 ρ').length d0.body = true := by
      rw [length_fixEnv, Nat.add_comm]
      exact closednD_get hd hd0
    obtain ⟨vfn, rv, d1, ap, r⟩ := ih (fixEnv mfix0 ρ') _ d0.body wa av (fixEnv_repr hr' hd) hcl ha
      (by rw [heq])
    exact ⟨rv, .cfix hd0 d1 ap, r⟩

theorem apply_ctor {lenv : GlobalDeclarations} {vf wa : EVal} {ind : InductiveId} {c : Nat}
    {args : List LBTerm} {a' : LBTerm} {mdecl : MutualInductiveBody} {idecl : OneInductiveBody}
    {cdecl : ConstructorBody} (hl : lookupCtor lenv ind c = some (mdecl, idecl, cdecl))
    (hlen : args.length < mdecl.npars + cdecl.nargs)
    (hf : Repr vf (mkApps (.construct ind c []) args)) (ha : Repr wa a') :
    ∃ rv, ApplyV lenv vf wa rv ∧ Repr rv (.app (mkApps (.construct ind c []) args) a') := by
  obtain ⟨vs, rfl, hvs⟩ := hf.inv_ctor
  refine ⟨_, .con hl (by rw [forall₂_length hvs]; exact hlen), ?_⟩
  rw [← mkApps_append_single]
  exact .con (forall₂_append hvs (.cons ha .nil))

/-! ## The simulation -/

theorem flag_block {P : Prop} (h : unguardedFlags.with_constructor_as_block = true) : P :=
  absurd h (by simp [unguardedFlags])

theorem flag_guard {P : Prop} (h : unguardedFlags.with_guarded_fix = true) : P :=
  absurd h (by simp [unguardedFlags])

/-- `wcbv_sim`: the simulation of the substitution evaluation by the environment evaluation, with
its companion `AStmt` for applications. -/
theorem sim {lenv : GlobalDeclarations} (hcl : BodiesClosedL lenv) {t v : LBTerm}
    (h : LBEval unguardedFlags lenv t v) : PStmt lenv t v ∧ AStmt lenv t v := by
  induction h using LBEval.ind with
  | box h₁ h₂ ih₁ ih₂ =>
    refine ⟨fun ρ ts e hr hc heq => ?_, fun ρ ts e wa ta hr hc hwa heq => ?_⟩
    · cases e with
      | bvar i => exact bvar_case hr hc (.box h₁ h₂) heq
      | app ef ea =>
        substl_shape at heq
        injection heq with h1 h2
        simp only [closedn, Bool.and_eq_true] at hc
        obtain ⟨rv1, d1, r1⟩ := ih₁.1 ρ ts ef hr hc.1 h1
        obtain ⟨rv2, d2, _⟩ := ih₂.1 ρ ts ea hr hc.2 h2
        rw [r1.inv_box] at d1
        exact ⟨.box, .app d1 d2 .box, .box⟩
      | _ => substl_shape at heq; cases heq
    · injection heq with h1 _
      obtain ⟨rv1, d1, r1⟩ := ih₁.1 ρ ts e hr hc h1
      rw [r1.inv_box] at d1
      exact ⟨.box, .box, d1, .box, .box⟩
  | beta h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
    refine ⟨fun ρ ts e hr hc heq => ?_, fun ρ ts e wa ta hr hc hwa heq => ?_⟩
    · cases e with
      | bvar i => exact bvar_case hr hc (.beta h₁ h₂ h₃) heq
      | app ef ea =>
        substl_shape at heq
        injection heq with h1 h2
        simp only [closedn, Bool.and_eq_true] at hc
        obtain ⟨rv1, d1, r1⟩ := ih₁.1 ρ ts ef hr hc.1 h1
        obtain ⟨rv2, d2, r2⟩ := ih₂.1 ρ ts ea hr hc.2 h2
        obtain ⟨rv, ap, r⟩ := apply_beta r1 r2 ih₃.1
        exact ⟨rv, .app d1 d2 ap, r⟩
      | _ => substl_shape at heq; cases heq
    · injection heq with h1 h2
      subst h2
      obtain ⟨rv1, d1, r1⟩ := ih₁.1 ρ ts e hr hc h1
      have ha := hwa.final _ h₂
      subst ha
      obtain ⟨rv, ap, r⟩ := apply_beta r1 hwa ih₃.1
      exact ⟨rv1, rv, d1, ap, r⟩
  | zeta h₁ h₂ ih₁ ih₂ =>
    refine ⟨fun ρ ts e hr hc heq => ?_, fun ρ ts e wa ta hr hc hwa heq => by cases heq⟩
    cases e with
    | bvar i => exact bvar_case hr hc (.zeta h₁ h₂) heq
    | letIn na eb0 eb1 =>
      substl_shape at heq
      injection heq with _ h1 h2
      subst h2
      simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨rv0, d0, r0⟩ := ih₁.1 ρ ts eb0 hr hc.1 h1
      have hg : AllClosed [_] := fun t ht => by
        rw [List.mem_singleton.mp ht]; exact r0.closed
      obtain ⟨rv, d, r⟩ := ih₂.1 (rv0 :: ρ) (_ :: ts) eb1 (.cons r0 hr) (by simpa using hc.2)
        (substl_substlAt hg ts eb1 (allClosed_of_repr hr))
      exact ⟨rv, .letIn d0 d, r⟩
    | _ => substl_shape at heq; cases heq
  | iota h₀ h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    refine ⟨fun ρ ts e hr hc heq => ?_, fun ρ ts e wa ta hr hc hwa heq => by cases heq⟩
    cases e with
    | bvar i => exact bvar_case hr hc (.iota h₀ h₁ h₂ h₃ h₄ h₅ h₆) heq
    | case ip ed ebrs =>
      substl_shape at heq
      injection heq with hip hd hbrs
      subst hip hbrs
      simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨rv1, d1, r1⟩ := ih₁.1 ρ ts ed hr hc.1 hd
      obtain ⟨vs, rfl, hvs⟩ := r1.inv_ctor
      rw [List.getElem?_map, Option.map_eq_some_iff] at h₃
      obtain ⟨ebr, hebr, rfl⟩ := h₃
      rename_i discr ind c args pars cdecl res
      · have hvl : vs.length = _ := forall₂_length hvs
        have hcl' : closedn ((List.drop pars vs).reverse ++ ρ).length ebr.2 = true := by
          rw [List.length_append, List.length_reverse, List.length_drop, hvl, ← List.length_drop,
            h₅, Nat.add_comm]
          exact closednB_get' hc.2 hebr
        have hargs := allClosed_of_repr hvs
        have hgl : (List.drop pars args).reverse.length = ebr.1.length := by
          rw [List.length_reverse]; exact h₅
        obtain ⟨rv, d2, r2⟩ := ih₂.1 _ _ ebr.2
          (forall₂_append (forall₂_reverse (forall₂_drop _ hvs)) hr) hcl'
          (by
            unfold iotaRed
            rw [← hgl]
            exact substl_substlAt (allClosed_reverse_drop hargs _) ts ebr.2 (allClosed_of_repr hr))
        exact ⟨rv, .caseCon d1 h₂ hebr (by rw [hvl]; exact h₄)
          (by rw [List.length_drop, hvl, ← List.length_drop]; exact h₅) d2, r2⟩
    | _ => substl_shape at heq; cases heq
  | iotaBlock h₀ => exact flag_block h₀
  | iotaSing h₀ h₁ h₂ h₃ h₄ ih₁ ih₂ =>
    refine ⟨fun ρ ts e hr hc heq => ?_, fun ρ ts e wa ta hr hc hwa heq => by cases heq⟩
    cases e with
    | bvar i => exact bvar_case hr hc (.iotaSing h₀ h₁ h₂ h₃ h₄) heq
    | case ip ed ebrs =>
      substl_shape at heq
      injection heq with hip hd hbrs
      subst hip
      simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨rv1, d1, r1⟩ := ih₁.1 ρ ts ed hr hc.1 hd
      rw [r1.inv_box] at d1
      rw [hbrs] at h₃
      match ebrs, h₃, hc with
      | [(n', ef)], h₃, hc =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h₃
        obtain ⟨rfl, rfl⟩ := h₃
        simp only [closednB, Bool.and_true] at hc
        obtain ⟨rv, d2, r2⟩ := ih₂.1 (List.replicate n'.length .box ++ ρ)
          (List.replicate n'.length .box ++ ts) ef
          (forall₂_append (forall₂_replicate Repr.box _) hr)
          (by simpa [Nat.add_comm] using hc.2)
          (by
            have := substl_substlAt (allClosed_replicate n'.length) ts ef (allClosed_of_repr hr)
            rw [List.length_replicate] at this
            exact this)
        exact ⟨rv, .caseBox d1 h₂ rfl d2, r2⟩
    | _ => substl_shape at heq; cases heq
  | fix h₀ => exact flag_guard h₀
  | fixValue h₀ => exact flag_guard h₀
  | fix' h₀ h₁ h₂ h₃ h₄ ih₁ ih₃ ih₄ =>
    refine ⟨fun ρ ts e hr hc heq => ?_, fun ρ ts e wa ta hr hc hwa heq => ?_⟩
    · cases e with
      | bvar i => exact bvar_case hr hc (.fix' h₀ h₁ h₂ h₃ h₄) heq
      | app ef ea =>
        substl_shape at heq
        injection heq with h1 h2
        simp only [closedn, Bool.and_eq_true] at hc
        obtain ⟨rv1, d1, r1⟩ := ih₁.1 ρ ts ef hr hc.1 h1
        obtain ⟨rv2, d2, r2⟩ := ih₃.1 ρ ts ea hr hc.2 h2
        obtain ⟨rv, ap, r⟩ := apply_fix r1 r2 h₂ ih₄.2
        exact ⟨rv, .app d1 d2 ap, r⟩
      | _ => substl_shape at heq; cases heq
    · injection heq with h1 h2
      subst h2
      obtain ⟨rv1, d1, r1⟩ := ih₁.1 ρ ts e hr hc h1
      have ha := hwa.final _ h₃
      subst ha
      obtain ⟨rv, ap, r⟩ := apply_fix r1 hwa h₂ ih₄.2
      exact ⟨rv1, rv, d1, ap, r⟩
  | delta h₁ h₂ h₃ ih =>
    refine ⟨fun ρ ts e hr hc heq => ?_, fun ρ ts e wa ta hr hc hwa heq => by cases heq⟩
    cases e with
    | bvar i => exact bvar_case hr hc (.delta h₁ h₂ h₃) heq
    | const kn =>
      substl_shape at heq
      cases heq
      obtain ⟨rv, d, r⟩ := ih.1 [] [] _ .nil (hcl _ _ _ h₁ h₂) rfl
      exact ⟨rv, .const h₁ h₂ d, r⟩
    | _ => substl_shape at heq; cases heq
  | proj h₀ h₁ h₂ h₃ h₄ h₅ ih₁ _ =>
    refine ⟨fun ρ ts e hr hc heq => ?_, fun ρ ts e wa ta hr hc hwa heq => by cases heq⟩
    cases e with
    | bvar i => exact bvar_case hr hc (.proj h₀ h₁ h₂ h₃ h₄ h₅) heq
    | proj p' ed =>
      substl_shape at heq
      injection heq with hp hd
      subst hp
      simp only [closedn] at hc
      obtain ⟨rv1, d1, r1⟩ := ih₁.1 ρ ts ed hr hc hd
      obtain ⟨vs, rfl, hvs⟩ := r1.inv_ctor
      obtain ⟨w, hw, hwa⟩ := forall₂_getElem?_right hvs h₄
      rw [hwa.final _ h₅]
      exact ⟨w, .projCon d1 h₂ (by rw [forall₂_length hvs]; exact h₃) hw, hwa⟩
    | _ => substl_shape at heq; cases heq
  | projBlock h₀ => exact flag_block h₀
  | projProp h₀ h₁ h₂ ih₁ =>
    refine ⟨fun ρ ts e hr hc heq => ?_, fun ρ ts e wa ta hr hc hwa heq => by cases heq⟩
    cases e with
    | bvar i => exact bvar_case hr hc (.projProp h₀ h₁ h₂) heq
    | proj p' ed =>
      substl_shape at heq
      injection heq with hp hd
      subst hp
      simp only [closedn] at hc
      obtain ⟨rv1, d1, r1⟩ := ih₁.1 ρ ts ed hr hc hd
      rw [r1.inv_box] at d1
      exact ⟨.box, .projBox d1 h₂, .box⟩
    | _ => substl_shape at heq; cases heq
  | construct h₀ h₁ h₂ h₃ h₄ ih₁ ih₂ =>
    refine ⟨fun ρ ts e hr hc heq => ?_, fun ρ ts e wa ta hr hc hwa heq => ?_⟩
    · cases e with
      | bvar i => exact bvar_case hr hc (.construct h₀ h₁ h₂ h₃ h₄) heq
      | app ef ea =>
        substl_shape at heq
        injection heq with h1 h2
        simp only [closedn, Bool.and_eq_true] at hc
        obtain ⟨rv1, d1, r1⟩ := ih₁.1 ρ ts ef hr hc.1 h1
        obtain ⟨rv2, d2, r2⟩ := ih₂.1 ρ ts ea hr hc.2 h2
        obtain ⟨rv, ap, r⟩ := apply_ctor h₁ h₃ r1 r2
        exact ⟨rv, .app d1 d2 ap, r⟩
      | _ => substl_shape at heq; cases heq
    · injection heq with h1 h2
      subst h2
      obtain ⟨rv1, d1, r1⟩ := ih₁.1 ρ ts e hr hc h1
      have ha := hwa.final _ h₄
      subst ha
      obtain ⟨rv, ap, r⟩ := apply_ctor h₁ h₃ r1 hwa
      exact ⟨rv1, rv, d1, ap, r⟩
  | constructBlock h₀ => exact flag_block h₀
  | appCong h₁ h₂ h₃ ih₁ _ =>
    refine ⟨fun ρ ts e hr hc heq => ?_, fun ρ ts e wa ta hr hc hwa heq => ?_⟩
    · cases e with
      | bvar i => exact bvar_case hr hc (.appCong h₁ h₂ h₃) heq
      | app ef ea =>
        substl_shape at heq
        injection heq with h1 _
        simp only [closedn, Bool.and_eq_true] at hc
        obtain ⟨_, _, r1⟩ := ih₁.1 ρ ts ef hr hc.1 h1
        rw [r1.not_appCong] at h₂
        cases h₂
      | _ => substl_shape at heq; cases heq
    · injection heq with h1 _
      obtain ⟨_, _, r1⟩ := ih₁.1 ρ ts e hr hc h1
      rw [r1.not_appCong] at h₂
      cases h₂
  | prim =>
    refine ⟨fun ρ ts e hr hc heq => ?_, fun ρ ts e wa ta hr hc hwa heq => by cases heq⟩
    cases e with
    | bvar i => exact bvar_case hr hc .prim heq
    | prim p' =>
      substl_shape at heq
      cases heq
      exact ⟨_, .prim, .prim _⟩
    | _ => substl_shape at heq; cases heq
  | atom h =>
    rename_i t0
    refine ⟨fun ρ ts e hr hc heq => ?_, fun ρ ts e wa ta hr hc hwa heq => ?_⟩
    · cases e with
      | bvar i => exact bvar_case hr hc (.atom h) heq
      | box => exact ⟨.box, .box, by substl_shape at heq; subst heq; exact .box⟩
      | lambda na b0 =>
        substl_shape at heq
        subst heq
        simp only [closedn] at hc
        exact ⟨_, .lambda, .clos hr (by rw [forall₂_length hr] at hc ⊢; exact hc)⟩
      | fix mfix0 idx =>
        substl_shape at heq
        subst heq
        simp only [closedn] at hc
        exact ⟨_, .fix, .cfix hr hc⟩
      | construct ind c args0 =>
        substl_shape at heq
        subst heq
        cases args0 with
        | nil =>
          simp only [lbAtom, unguardedFlags, List.map_nil, Bool.not_false, Bool.true_and] at h
          exact ⟨_, .construct h, .con .nil⟩
        | cons _ _ => simp [lbAtom] at h
      | _ => substl_shape at heq; subst heq; simp [lbAtom] at h
    · subst heq; simp [lbAtom] at h

/-- Pass A is correct: a closed λ□ term evaluating (unguarded) to `v` evaluates in λ□env from the
empty environment to a value representing `v`. -/
theorem lbox_env_correct {lenv : GlobalDeclarations} (hcl : BodiesClosedL lenv) {t v : LBTerm}
    (h : LBEval unguardedFlags lenv t v) (hc : closedn 0 t = true) :
    ∃ rv, EvalEnv lenv [] t rv ∧ Repr rv v :=
  (sim hcl h).1 [] [] t .nil hc rfl

/-- The same for the program semantics `EvalProg` (pass A is the identity on terms). -/
theorem passA_correct {lenv : GlobalDeclarations} (hcl : LenvClosed lenv) {t v : LBTerm}
    (h : LBEval unguardedFlags lenv t v) (hc : closedn 0 t = true) :
    ∃ rv, EvalProg lenv t rv ∧ Repr rv v :=
  lbox_env_correct (LenvClosed.bodiesClosedL hcl) h hc

end LcnfProof.LBEnv
