import EraseProof.Machine.Iota.SimMA6

/-!
# Terms without a short spine of the recursor of `Nat`

`ShortNRk σ k e`: `e` is a spine of a recursor of `Nat` that stays short (below the recursor's arity,
`specialArity`) after `k` more arguments. `NoSNR σ e`: no subterm of `e` in an evaluated position
(an argument, a λ body, a `let` value or body, a projected or annotated term, or `e` itself) is a
short such spine; the binder types and Π-types are not inspected (they are never evaluated). The
rule `SrcEvalMA.eta` at the recursor of `Nat` (the field `etaNatRec`, false under
`ErasesM`) applies only to such a spine, so it does not occur in an evaluation of a term
with `NoSNR` in an environment whose bodies have it (`NoSNREnv`).

This file: the closure of `NoSNR` under lifting, instantiation, universe instantiation, spines,
η-expansion and head β-steps. Counterpart: none (MetaRocq evaluates no short spines; Lean's eraser
η-expands every short spine before erasure, `withAppEtaToMinArity`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine

variable {σ : EvalEnv}

/-- `e` is a spine of a recursor of `Nat` with fewer than its arity minus `k` arguments. -/
def ShortNRk (σ : EvalEnv) (k : Nat) (e : Lean.Expr) : Prop :=
  ∃ c us rv, e.getAppFn = .const c us ∧ findDecl σ.decls c = some (.recInfo rv) ∧
    rv.all = [``Nat] ∧
    e.getAppNumArgs + k < rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1

/-- No short spine of the recursor of `Nat` below the head of `e` in an evaluated position. -/
def NoSNRH (σ : EvalEnv) : Lean.Expr → Prop
  | .app f a => NoSNRH σ f ∧ NoSNRH σ a ∧ ¬ ShortNRk σ 0 a
  | .lam _ _ b _ => NoSNRH σ b ∧ ¬ ShortNRk σ 0 b
  | .letE _ _ v b _ => (NoSNRH σ v ∧ ¬ ShortNRk σ 0 v) ∧ (NoSNRH σ b ∧ ¬ ShortNRk σ 0 b)
  | .proj _ _ e => NoSNRH σ e ∧ ¬ ShortNRk σ 0 e
  | .mdata _ e => NoSNRH σ e ∧ ¬ ShortNRk σ 0 e
  | _ => True

/-- **No short spine of the recursor of `Nat` in an evaluated position of `e`.** -/
def NoSNR (σ : EvalEnv) (e : Lean.Expr) : Prop := NoSNRH σ e ∧ ¬ ShortNRk σ 0 e

/-! ## Spines -/

theorem shortNRk_app {k : Nat} {f a : Lean.Expr} :
    ShortNRk σ k (.app f a) ↔ ShortNRk σ (k + 1) f := by
  unfold ShortNRk
  simp only [Lean.Expr.getAppFn, SrcDefeq.getAppNumArgs_app]
  constructor
  · rintro ⟨c, us, rv, h1, h2, h3, h4⟩; exact ⟨c, us, rv, h1, h2, h3, by omega⟩
  · rintro ⟨c, us, rv, h1, h2, h3, h4⟩; exact ⟨c, us, rv, h1, h2, h3, by omega⟩

theorem shortNRk_mono {k k' : Nat} {e : Lean.Expr} (h : ShortNRk σ k e) (hk : k' ≤ k) :
    ShortNRk σ k' e := by
  obtain ⟨c, us, rv, h1, h2, h3, h4⟩ := h
  exact ⟨c, us, rv, h1, h2, h3, by omega⟩

/-- A term that is no application and no constant is no spine of a recursor. -/
theorem not_shortNRk_of {k : Nat} {e : Lean.Expr} (h : ∀ c us, e.getAppFn ≠ .const c us) :
    ¬ ShortNRk σ k e := fun ⟨c, us, _, h1, _⟩ => h c us h1

theorem shortNRk_mkAppN {k : Nat} :
    ∀ (as : List Lean.Expr) (h : Lean.Expr),
      ShortNRk σ k (mkAppN h as.toArray) ↔ ShortNRk σ (k + as.length) h
  | [], h => by simp [mkAppN]
  | a :: as, h => by
    rw [SimIota.mkAppN_cons, shortNRk_mkAppN as, shortNRk_app, List.length_cons]
    constructor
    · intro hh; exact shortNRk_mono hh (by omega)
    · intro hh; exact shortNRk_mono hh (by omega)

theorem noSNRH_mkAppN :
    ∀ (as : List Lean.Expr) (h : Lean.Expr),
      NoSNRH σ (mkAppN h as.toArray) ↔ NoSNRH σ h ∧ ∀ a ∈ as, NoSNR σ a
  | [], h => by simp [mkAppN]
  | a :: as, h => by
    rw [SimIota.mkAppN_cons, noSNRH_mkAppN as]
    simp only [NoSNRH, NoSNR, List.mem_cons, forall_eq_or_imp]
    tauto

/-- A spine of a non-short head stays non-short. -/
theorem not_shortNR_mkAppN {h : Lean.Expr} (hh : ¬ ShortNRk σ 0 h) (as : List Lean.Expr) :
    ¬ ShortNRk σ 0 (mkAppN h as.toArray) := by
  rw [shortNRk_mkAppN]
  exact fun hs => hh (shortNRk_mono hs (Nat.zero_le _))

/-- A spine of a term with `NoSNR` and arguments with `NoSNR` has `NoSNR`. -/
theorem noSNR_mkAppN {h : Lean.Expr} (hh : NoSNR σ h) {as : List Lean.Expr}
    (has : ∀ a ∈ as, NoSNR σ a) : NoSNR σ (mkAppN h as.toArray) :=
  ⟨(noSNRH_mkAppN as h).2 ⟨hh.1, has⟩, not_shortNR_mkAppN hh.2 as⟩

/-- The arguments of a spine with `NoSNRH` have `NoSNR`. -/
theorem noSNR_args {h : Lean.Expr} {as : List Lean.Expr} (hh : NoSNRH σ (mkAppN h as.toArray)) :
    ∀ a ∈ as, NoSNR σ a :=
  ((noSNRH_mkAppN as h).1 hh).2

/-- A constant spine of a constant other than a recursor of `Nat` is never short. -/
theorem not_shortNR_const {c : Name} {us : List Level} {k : Nat}
    (hc : ∀ rv, findDecl σ.decls c = some (.recInfo rv) → rv.all ≠ [``Nat]) (as : List Lean.Expr) :
    ¬ ShortNRk σ k (mkAppN (.const c us) as.toArray) := by
  rintro ⟨c', us', rv, h1, h2, h3, -⟩
  rw [SrcDefeq.getAppFn_mkAppN_const] at h1
  cases h1
  exact hc rv h2 h3

/-! ## Lifting -/

theorem shortNRk_lift {k : Nat} :
    ∀ (e : Lean.Expr) (s d : Nat), ShortNRk σ k (e.liftLooseBVars' s d) ↔ ShortNRk σ k e
  | .app f a, s, d => by
    simp only [Lean.Expr.liftLooseBVars']
    rw [shortNRk_app, shortNRk_app, shortNRk_lift f]
  | .bvar i, s, d => by
    simp only [Lean.Expr.liftLooseBVars']
    exact ⟨fun h => absurd h (not_shortNRk_of fun _ _ h => by cases h),
      fun h => absurd h (not_shortNRk_of fun _ _ h => by cases h)⟩
  | .const c us, s, d => by simp only [Lean.Expr.liftLooseBVars']
  | .sort _, s, d => by simp only [Lean.Expr.liftLooseBVars']
  | .fvar _, s, d => by simp only [Lean.Expr.liftLooseBVars']
  | .mvar _, s, d => by simp only [Lean.Expr.liftLooseBVars']
  | .lit _, s, d => by simp only [Lean.Expr.liftLooseBVars']
  | .mdata m e, s, d => by
    simp only [Lean.Expr.liftLooseBVars']
    exact ⟨fun h => absurd h (not_shortNRk_of fun _ _ h => by cases h),
      fun h => absurd h (not_shortNRk_of fun _ _ h => by cases h)⟩
  | .proj n i e, s, d => by
    simp only [Lean.Expr.liftLooseBVars']
    exact ⟨fun h => absurd h (not_shortNRk_of fun _ _ h => by cases h),
      fun h => absurd h (not_shortNRk_of fun _ _ h => by cases h)⟩
  | .lam n t b bi, s, d => by
    simp only [Lean.Expr.liftLooseBVars']
    exact ⟨fun h => absurd h (not_shortNRk_of fun _ _ h => by cases h),
      fun h => absurd h (not_shortNRk_of fun _ _ h => by cases h)⟩
  | .forallE n t b bi, s, d => by
    simp only [Lean.Expr.liftLooseBVars']
    exact ⟨fun h => absurd h (not_shortNRk_of fun _ _ h => by cases h),
      fun h => absurd h (not_shortNRk_of fun _ _ h => by cases h)⟩
  | .letE n t v b bi, s, d => by
    simp only [Lean.Expr.liftLooseBVars']
    exact ⟨fun h => absurd h (not_shortNRk_of fun _ _ h => by cases h),
      fun h => absurd h (not_shortNRk_of fun _ _ h => by cases h)⟩

theorem noSNRH_lift : ∀ (e : Lean.Expr) (s d : Nat), NoSNRH σ e → NoSNRH σ (e.liftLooseBVars' s d)
  | .app f a, s, d, h => by
    simp only [Lean.Expr.liftLooseBVars', NoSNRH] at h ⊢
    exact ⟨noSNRH_lift f s d h.1, noSNRH_lift a s d h.2.1, by rw [shortNRk_lift]; exact h.2.2⟩
  | .lam n t b bi, s, d, h => by
    simp only [Lean.Expr.liftLooseBVars', NoSNRH] at h ⊢
    exact ⟨noSNRH_lift b _ d h.1, by rw [shortNRk_lift]; exact h.2⟩
  | .letE n t v b bi, s, d, h => by
    simp only [Lean.Expr.liftLooseBVars', NoSNRH] at h ⊢
    exact ⟨⟨noSNRH_lift v _ d h.1.1, by rw [shortNRk_lift]; exact h.1.2⟩,
      ⟨noSNRH_lift b _ d h.2.1, by rw [shortNRk_lift]; exact h.2.2⟩⟩
  | .proj n i e, s, d, h => by
    simp only [Lean.Expr.liftLooseBVars', NoSNRH] at h ⊢
    exact ⟨noSNRH_lift e _ d h.1, by rw [shortNRk_lift]; exact h.2⟩
  | .mdata m e, s, d, h => by
    simp only [Lean.Expr.liftLooseBVars', NoSNRH] at h ⊢
    exact ⟨noSNRH_lift e _ d h.1, by rw [shortNRk_lift]; exact h.2⟩
  | .bvar _, _, _, _ => by simp [Lean.Expr.liftLooseBVars', NoSNRH]
  | .const .., _, _, _ => by simp [Lean.Expr.liftLooseBVars', NoSNRH]
  | .sort _, _, _, _ => by simp [Lean.Expr.liftLooseBVars', NoSNRH]
  | .fvar _, _, _, _ => by simp [Lean.Expr.liftLooseBVars', NoSNRH]
  | .mvar _, _, _, _ => by simp [Lean.Expr.liftLooseBVars', NoSNRH]
  | .lit _, _, _, _ => by simp [Lean.Expr.liftLooseBVars', NoSNRH]
  | .forallE .., _, _, _ => by simp [Lean.Expr.liftLooseBVars', NoSNRH]

theorem noSNR_lift {e : Lean.Expr} (h : NoSNR σ e) (s d : Nat) :
    NoSNR σ (e.liftLooseBVars' s d) :=
  ⟨noSNRH_lift e s d h.1, by rw [shortNRk_lift]; exact h.2⟩

/-! ## Instantiation -/

theorem shortNRk_inst {a : Lean.Expr} :
    ∀ (b : Lean.Expr) (k d : Nat), ShortNRk σ k (b.instantiate1' a d) →
      ShortNRk σ k b ∨ ShortNRk σ 0 a
  | .app f x, k, d, h => by
    simp only [Lean.Expr.instantiate1'] at h
    rw [shortNRk_app] at h ⊢
    exact shortNRk_inst f (k + 1) d h
  | .bvar i, k, d, h => by
    simp only [Lean.Expr.instantiate1'] at h
    split at h
    · exact absurd h (not_shortNRk_of fun _ _ h => by cases h)
    split at h
    · rw [shortNRk_lift] at h
      exact .inr (shortNRk_mono h (Nat.zero_le _))
    · exact absurd h (not_shortNRk_of fun _ _ h => by cases h)
  | .const c us, k, d, h => by simp only [Lean.Expr.instantiate1'] at h; exact .inl h
  | .sort _, k, d, h => by simp only [Lean.Expr.instantiate1'] at h; exact .inl h
  | .fvar _, k, d, h => by simp only [Lean.Expr.instantiate1'] at h; exact .inl h
  | .mvar _, k, d, h => by simp only [Lean.Expr.instantiate1'] at h; exact .inl h
  | .lit _, k, d, h => by simp only [Lean.Expr.instantiate1'] at h; exact .inl h
  | .mdata m e, k, d, h => by
    simp only [Lean.Expr.instantiate1'] at h
    exact absurd h (not_shortNRk_of fun _ _ h => by cases h)
  | .proj n i e, k, d, h => by
    simp only [Lean.Expr.instantiate1'] at h
    exact absurd h (not_shortNRk_of fun _ _ h => by cases h)
  | .lam n t b bi, k, d, h => by
    simp only [Lean.Expr.instantiate1'] at h
    exact absurd h (not_shortNRk_of fun _ _ h => by cases h)
  | .forallE n t b bi, k, d, h => by
    simp only [Lean.Expr.instantiate1'] at h
    exact absurd h (not_shortNRk_of fun _ _ h => by cases h)
  | .letE n t v b bi, k, d, h => by
    simp only [Lean.Expr.instantiate1'] at h
    exact absurd h (not_shortNRk_of fun _ _ h => by cases h)

theorem not_shortNR_inst {a b : Lean.Expr} (hb : ¬ ShortNRk σ 0 b) (ha : ¬ ShortNRk σ 0 a)
    (d : Nat) : ¬ ShortNRk σ 0 (b.instantiate1' a d) :=
  fun h => (shortNRk_inst b 0 d h).elim hb ha

theorem noSNRH_inst {a : Lean.Expr} (ha : NoSNR σ a) :
    ∀ (b : Lean.Expr) (d : Nat), NoSNRH σ b → NoSNRH σ (b.instantiate1' a d)
  | .app f x, d, h => by
    simp only [Lean.Expr.instantiate1', NoSNRH] at h ⊢
    exact ⟨noSNRH_inst ha f d h.1, noSNRH_inst ha x d h.2.1, not_shortNR_inst h.2.2 ha.2 d⟩
  | .lam n t b bi, d, h => by
    simp only [Lean.Expr.instantiate1', NoSNRH] at h ⊢
    exact ⟨noSNRH_inst ha b _ h.1, not_shortNR_inst h.2 ha.2 _⟩
  | .letE n t v b bi, d, h => by
    simp only [Lean.Expr.instantiate1', NoSNRH] at h ⊢
    exact ⟨⟨noSNRH_inst ha v _ h.1.1, not_shortNR_inst h.1.2 ha.2 _⟩,
      ⟨noSNRH_inst ha b _ h.2.1, not_shortNR_inst h.2.2 ha.2 _⟩⟩
  | .proj n i e, d, h => by
    simp only [Lean.Expr.instantiate1', NoSNRH] at h ⊢
    exact ⟨noSNRH_inst ha e _ h.1, not_shortNR_inst h.2 ha.2 _⟩
  | .mdata m e, d, h => by
    simp only [Lean.Expr.instantiate1', NoSNRH] at h ⊢
    exact ⟨noSNRH_inst ha e _ h.1, not_shortNR_inst h.2 ha.2 _⟩
  | .bvar i, d, _ => by
    simp only [Lean.Expr.instantiate1']
    split
    · simp [NoSNRH]
    split
    · exact noSNRH_lift a 0 d ha.1
    · simp [NoSNRH]
  | .const .., _, _ => by simp [Lean.Expr.instantiate1', NoSNRH]
  | .sort _, _, _ => by simp [Lean.Expr.instantiate1', NoSNRH]
  | .fvar _, _, _ => by simp [Lean.Expr.instantiate1', NoSNRH]
  | .mvar _, _, _ => by simp [Lean.Expr.instantiate1', NoSNRH]
  | .lit _, _, _ => by simp [Lean.Expr.instantiate1', NoSNRH]
  | .forallE .., _, _ => by simp [Lean.Expr.instantiate1', NoSNRH]

/-- **Instantiation keeps `NoSNR`.** -/
theorem noSNR_inst {a b : Lean.Expr} (hb : NoSNR σ b) (ha : NoSNR σ a) :
    NoSNR σ (b.instantiate1' a) :=
  ⟨noSNRH_inst ha b 0 hb.1, not_shortNR_inst hb.2 ha.2 0⟩

/-! ## Universe instantiation -/

theorem shortNRk_instLevels {ps : List Name} {us : List Level} {k : Nat} :
    ∀ e : Lean.Expr, ShortNRk σ k (Pure.instLevels ps us e) → ShortNRk σ k e
  | .app f x, h => by
    simp only [Pure.instLevels] at h
    rw [shortNRk_app] at h ⊢
    exact shortNRk_instLevels f h
  | .const c ls, h => by
    simp only [Pure.instLevels] at h
    obtain ⟨c', us', rv, h1, h2, h3, h4⟩ := h
    cases h1
    exact ⟨c, ls, rv, rfl, h2, h3, h4⟩
  | .sort _, h => absurd h (not_shortNRk_of fun _ _ h => by cases h)
  | .lam .., h => absurd h (not_shortNRk_of fun _ _ h => by cases h)
  | .forallE .., h => absurd h (not_shortNRk_of fun _ _ h => by cases h)
  | .letE .., h => absurd h (not_shortNRk_of fun _ _ h => by cases h)
  | .mdata .., h => absurd h (not_shortNRk_of fun _ _ h => by cases h)
  | .proj .., h => absurd h (not_shortNRk_of fun _ _ h => by cases h)
  | .bvar _, h => absurd h (not_shortNRk_of fun _ _ h => by cases h)
  | .fvar _, h => absurd h (not_shortNRk_of fun _ _ h => by cases h)
  | .mvar _, h => absurd h (not_shortNRk_of fun _ _ h => by cases h)
  | .lit _, h => absurd h (not_shortNRk_of fun _ _ h => by cases h)

theorem noSNRH_instLevels {ps : List Name} {us : List Level} :
    ∀ e : Lean.Expr, NoSNRH σ e → NoSNRH σ (Pure.instLevels ps us e)
  | .app f x, h => by
    simp only [Pure.instLevels, NoSNRH] at h ⊢
    exact ⟨noSNRH_instLevels f h.1, noSNRH_instLevels x h.2.1,
      fun h' => h.2.2 (shortNRk_instLevels x h')⟩
  | .lam n t b bi, h => by
    simp only [Pure.instLevels, NoSNRH] at h ⊢
    exact ⟨noSNRH_instLevels b h.1, fun h' => h.2 (shortNRk_instLevels b h')⟩
  | .letE n t v b nd, h => by
    simp only [Pure.instLevels, NoSNRH] at h ⊢
    exact ⟨⟨noSNRH_instLevels v h.1.1, fun h' => h.1.2 (shortNRk_instLevels v h')⟩,
      ⟨noSNRH_instLevels b h.2.1, fun h' => h.2.2 (shortNRk_instLevels b h')⟩⟩
  | .proj n i e, h => by
    simp only [Pure.instLevels, NoSNRH] at h ⊢
    exact ⟨noSNRH_instLevels e h.1, fun h' => h.2 (shortNRk_instLevels e h')⟩
  | .mdata m e, h => by
    simp only [Pure.instLevels, NoSNRH] at h ⊢
    exact ⟨noSNRH_instLevels e h.1, fun h' => h.2 (shortNRk_instLevels e h')⟩
  | .bvar _, _ => by simp [Pure.instLevels, NoSNRH]
  | .const .., _ => by simp [Pure.instLevels, NoSNRH]
  | .sort _, _ => by simp [Pure.instLevels, NoSNRH]
  | .fvar _, _ => by simp [Pure.instLevels, NoSNRH]
  | .mvar _, _ => by simp [Pure.instLevels, NoSNRH]
  | .lit _, _ => by simp [Pure.instLevels, NoSNRH]
  | .forallE .., _ => by simp [Pure.instLevels, NoSNRH]

theorem noSNR_instLevels {ps : List Name} {us : List Level} {e : Lean.Expr} (h : NoSNR σ e) :
    NoSNR σ (Pure.instLevels ps us e) :=
  ⟨noSNRH_instLevels e h.1, fun h' => h.2 (shortNRk_instLevels e h')⟩

/-! ## η-expansion -/

theorem noSNR_lamsOf : ∀ (n : Nat) (ty body e : Lean.Expr), lamsOf n ty body = some e →
    NoSNR σ body → NoSNR σ e
  | 0, _, _, _, h, hb => by simp [lamsOf] at h; subst h; exact hb
  | n + 1, .forallE x d b bi, body, e, h, hb => by
    simp only [lamsOf, Option.map_eq_some_iff] at h
    obtain ⟨e₀, h₀, rfl⟩ := h
    have := noSNR_lamsOf n b body e₀ h₀ hb
    exact ⟨⟨this.1, this.2⟩, not_shortNRk_of fun _ _ h => by cases h⟩
  | _ + 1, .bvar _, _, _, h, _ => by simp [lamsOf] at h
  | _ + 1, .fvar _, _, _, h, _ => by simp [lamsOf] at h
  | _ + 1, .mvar _, _, _, h, _ => by simp [lamsOf] at h
  | _ + 1, .sort _, _, _, h, _ => by simp [lamsOf] at h
  | _ + 1, .const .., _, _, h, _ => by simp [lamsOf] at h
  | _ + 1, .app .., _, _, h, _ => by simp [lamsOf] at h
  | _ + 1, .lam .., _, _, h, _ => by simp [lamsOf] at h
  | _ + 1, .letE .., _, _, h, _ => by simp [lamsOf] at h
  | _ + 1, .lit _, _, _, h, _ => by simp [lamsOf] at h
  | _ + 1, .mdata .., _, _, h, _ => by simp [lamsOf] at h
  | _ + 1, .proj .., _, _, h, _ => by simp [lamsOf] at h

/-- **The η-expansion of a spine with `NoSNR` arguments has `NoSNR`.** -/
theorem noSNR_etaSpine {c : Name} {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr}
    (h : σ.etaSpine? c us as = some e') (has : ∀ a ∈ as, NoSNR σ a) : NoSNR σ e' := by
  unfold EvalEnv.etaSpine? at h
  split at h
  · rename_i ci ar hci har
    split at h
    · rename_i hlt
      obtain ⟨ty, -, hl⟩ := Option.bind_eq_some_iff.mp h
      refine noSNR_lamsOf _ _ _ _ hl ⟨?_, ?_⟩
      · rw [noSNRH_mkAppN]
        refine ⟨trivial, fun a ha => ?_⟩
        rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
          exact noSNR_lift (has a₀ ha₀) _ _
        · obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
          exact ⟨trivial, not_shortNRk_of fun _ _ h => by cases h⟩
      · rintro ⟨c', us', rv, h1, h2, h3, h4⟩
        rw [SrcDefeq.getAppFn_mkAppN_const] at h1
        cases h1
        rw [SrcDefeq.getAppNumArgs_mkAppN_const] at h4
        have har' : specialArity σ c = some (rv.numParams + rv.numMotives + rv.numMinors +
            rv.numIndices + 1) := by unfold specialArity; rw [h2]
        rw [har'] at har
        cases har
        simp at h4
        omega
    · cases h
  · cases h

end EraseProof.Machine
