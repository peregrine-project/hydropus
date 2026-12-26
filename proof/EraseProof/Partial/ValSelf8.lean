import EraseProof.Partial.Static8

/-!
# The results of runs are values

`ValOK8 v`: `v` runs to itself, is no spine of a saturating head with at most its arity of
arguments unless it blocks application congruence (a constructor, `casesOn` or `Quot.mk` spine, a
λ, a sort, a Π-type, a literal), and the arguments of a constructor spine `v` are again `ValOK8`.
`srcEvalD_valOK8`: every result of a run with rule instances is `ValOK8`, given that the rule's
results are (`hrs`). With it a value is its own static term (`StaticOfC8 v v` with empty
substitutions), and the components of a constructor value run to themselves, which the case
`casesReduced` and the case of `quotLift` at a quotient of a proposition use.

Counterpart: MetaRocq's `eval_to_value` and `value_final` (`MR E/EWcbvEval.v`).
-/

open Lean Erasure

namespace EraseProof.Partial

variable {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop}

/-- **A value**: it runs to itself, is no unblocked short spine, and the arguments of a
constructor spine and the element of a `Quot.mk` spine are values. Counterpart: MetaRocq's `value` (`MR E/EWcbvEval.v`). -/
inductive ValOK8 (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop)
    (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) : Lean.Expr → Prop
  | mk {v : Lean.Expr} : SrcEvalD Rule σ C v v → (¬ ShortSpine σ v ∨ BlocksCong σ v) →
      (∀ (c : Name) (us : List Level) (cv : ConstructorVal) (args : List Lean.Expr),
        v = mkAppN (.const c us) args.toArray → findDecl σ.decls c = some (.ctorInfo cv) →
        ∀ a ∈ args, ValOK8 Rule σ C a) →
      (∀ (c : Name) (us : List Level) (qv : QuotVal) (α r a : Lean.Expr),
        v = mkAppN (.const c us) [α, r, a].toArray → findDecl σ.decls c = some (.quotInfo qv) →
        qv.kind = .ctor → ValOK8 Rule σ C a) → ValOK8 Rule σ C v

/-- The η-expansion of a short spine is a λ. -/
theorem etaSpine?_lam8 {c : Name} {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr}
    (h : σ.etaSpine? c us as = some e') : ∃ n d b bi, e' = .lam n d b bi := by
  obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt h
  unfold EvalEnv.etaSpine? at h
  rw [har] at h
  split at h
  · rename_i ar' _ har'
    cases har'
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨ty, -, hl⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨k, hk⟩ : ∃ k, ar - as.length = k + 1 := ⟨ar - as.length - 1, by omega⟩
    rw [hk] at hl
    cases ty with
    | forallE n d b bi =>
      obtain ⟨e₁, -, rfl⟩ := Option.map_eq_some_iff.1 hl
      exact ⟨_, _, _, _, rfl⟩
    | _ => simp [lamsOf] at hl
  · cases h

/-- An atom constant has no arity. -/
theorem specialArity_atom8 {c : Name} (h : σ.isAtom c = true) : specialArity σ c = none := by
  unfold EvalEnv.isAtom at h
  split at h
  · rename_i ci hci
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨-, hcs⟩, hown⟩, -⟩ := h
    unfold specialArity
    rw [hci]
    cases ci with
    | ctorInfo _ => simp [OwnRules] at hown
    | recInfo _ => simp [OwnRules] at hown
    | quotInfo q =>
      cases hq : q.kind <;> simp [OwnRules, hq] at hown
      simp [quotEvalArity, hq]
    | _ => simp [hcs]
  · cases h

/-- A term that is no constant spine is no `Quot.mk` spine. -/
theorem ne_quot_spine8 {v : Lean.Expr} (hv : ∀ c us, v.getAppFn ≠ .const c us) :
    ∀ (c : Name) (us : List Level) (qv : QuotVal) (α r a : Lean.Expr),
      v = mkAppN (.const c us) [α, r, a].toArray → findDecl σ.decls c = some (.quotInfo qv) →
      qv.kind = .ctor → ValOK8 Rule σ C a := by
  intro c us qv α r a h
  exact absurd (h ▸ SrcDefeq.getAppFn_mkAppN_const c us _) (hv c us)

/-- A term that is no constant spine is no spine of a constructor. -/
theorem ne_ctor_spine8 {v : Lean.Expr} (hv : ∀ c us, v.getAppFn ≠ .const c us) :
    ∀ (c : Name) (us : List Level) (cv : ConstructorVal) (args : List Lean.Expr),
      v = mkAppN (.const c us) args.toArray → findDecl σ.decls c = some (.ctorInfo cv) →
      ∀ a ∈ args, ValOK8 Rule σ C a := by
  intro c us cv args h
  exact absurd (h ▸ SrcDefeq.getAppFn_mkAppN_const c us args) (hv c us)

/-- **Every result of a run is a value** (MetaRocq's `eval_to_value`), when the rule's results
are. -/
theorem srcEvalD_valOK8
    (hrs : ∀ e v prems, Rule e v prems → (∀ p ∈ prems, SrcEvalD Rule σ C p.1 p.2) →
      ValOK8 Rule σ C v)
    {e v : Lean.Expr} (h : SrcEvalD Rule σ C e v) : ValOK8 Rule σ C v := by
  induction h with
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | delta _ _ ih => exact ih
  | deltaRec _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | casesIota _ _ _ _ _ _ _ _ ih => exact ih
  | casesLitZero _ _ _ _ _ _ _ _ ih => exact ih
  | casesLitSucc _ _ _ _ _ _ _ _ ih => exact ih
  | casesProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | quotLift _ _ _ _ _ _ _ _ _ ih => exact ih
  | recIota => assumption
  | recIotaMut => assumption
  | recIotaNested => assumption
  | mdata _ ih => exact ih
  | head hr hp _ => exact hrs _ _ _ hr hp
  | constAtom ha =>
    refine .mk (.constAtom ha) (.inl fun ⟨c', us', ar, hfn, har, _⟩ => ?_) ?_ ?_
    · cases hfn
      rw [specialArity_atom8 ha] at har
      cases har
    · intro c' us' cv args h hc
      rename_i c us
      have h' := congrArg Lean.Expr.getAppFn h
      rw [SrcDefeq.getAppFn_mkAppN_const] at h'
      cases h'
      obtain rfl : args = [] := by
        rw [mkAppN_eq_foldl] at h
        cases args using List.reverseRecOn with
        | nil => rfl
        | append_singleton l x _ =>
          rw [List.foldl_append] at h
          cases h
      intro a ha; cases ha
    · intro c' us' qv α r a h
      rw [mkAppN_eq_foldl] at h
      cases h
  | eta he =>
    obtain ⟨n, d, b, bi, rfl⟩ := etaSpine?_lam8 he
    exact .mk (.atom trivial) (.inr trivial) (ne_ctor_spine8 fun _ _ h => by cases h)
      (ne_quot_spine8 fun _ _ h => by cases h)
  | lit =>
    exact .mk .lit (.inr trivial) (ne_ctor_spine8 fun _ _ h => by cases h)
      (ne_quot_spine8 fun _ _ h => by cases h)
  | atom ha =>
    rename_i e
    have hfn : ∀ c us, e.getAppFn ≠ .const c us := fun c us h => by
      cases e <;> simp [SrcAtom, Lean.Expr.getAppFn] at ha h
    refine .mk (.atom ha) ?_ (ne_ctor_spine8 hfn) (ne_quot_spine8 hfn)
    cases e <;> simp [SrcAtom] at ha <;> exact .inr trivial
  | ctor hc hlen hlen' _ ih =>
    rename_i c cv us as vs _
    have hself : ∀ (i : Nat) (w : Lean.Expr), vs[i]? = some w → ValOK8 Rule σ C w := by
      intro i w hw
      have hi := (List.getElem?_eq_some_iff.mp hw).1
      obtain ⟨x, hx⟩ : ∃ x, as[i]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact ih i x w hx hw
    refine .mk (.ctor hc (by omega) rfl fun i a w h1 h2 => ?_) (.inr ?_) ?_ ?_
    · rw [h1] at h2
      cases h2
      obtain ⟨hr, -, -, -⟩ := hself i a h1
      exact hr
    · exact SrcDefeq.blocksCong_ctor (SrcDefeq.getAppFn_mkAppN_const c us vs) hc
    · intro c' us' cv' args h _ a ha
      rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at h
      obtain ⟨-, -, rfl⟩ := foldl_app_const_inj h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact hself i _ (List.getElem?_eq_getElem hi)
    · intro c' us' qv α r a h hq _
      rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at h
      obtain ⟨rfl, -, -⟩ := foldl_app_const_inj h
      rw [hc] at hq
      cases hq
  | quotMk hc hk _ ih =>
    have ih' := ih
    obtain ⟨hr, -, -, -⟩ := ih
    refine .mk (.quotMk hc hk hr) (.inr ?_) ?_ ?_
    · exact SrcDefeq.blocksCong_quot (SrcDefeq.getAppFn_mkAppN_const _ _ _) hc hk
    · intro c' us' cv' args h hc'
      rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at h
      obtain ⟨rfl, -, -⟩ := foldl_app_const_inj h
      rw [hc] at hc'
      cases hc'
    · intro c' us' qv' α' r' a'' h _ _
      rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at h
      obtain ⟨-, -, hl⟩ := foldl_app_const_inj h
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨-, -, rfl⟩ := hl
      exact ih'
  | proj _ hcv hfi ih =>
    obtain ⟨Cn, us, cv, ps, hC, -, -, -, -, rfl⟩ := hcv
    obtain ⟨-, -, h3, -⟩ := ih
    exact h3 Cn us cv (ps ++ _) rfl hC _ (List.mem_append_right _ (List.mem_of_getElem? hfi))
  | projProp hp _ hn ih =>
    obtain ⟨hr, -, -, -⟩ := ih
    refine .mk (.projProp hp hr hn) (.inl fun ⟨c, us, ar, hfn, _⟩ => by cases hfn)
      (ne_ctor_spine8 fun _ _ h => by cases h) (ne_quot_spine8 fun _ _ h => by cases h)
  | appCong hns _ hnb _ ihf iha =>
    rename_i f a f' a' _ _
    obtain ⟨hf1, hf2, -, -⟩ := ihf
    obtain ⟨ha1, -, -, -⟩ := iha
    have hnsf : ¬ ShortSpine σ f' := hf2.resolve_right hnb
    have hnsv : ¬ ShortSpine σ (.app f' a') := fun ⟨c, us, ar, hfn, har, hle⟩ => by
      refine hnsf ⟨c, us, ar, hfn, har, ?_⟩
      rw [SrcDefeq.getAppNumArgs_app] at hle
      omega
    refine .mk (.appCong hnsv hf1 hnb ha1) (.inl hnsv) ?_ ?_
    · intro c us cv args h hc
      have hfn : (Lean.Expr.app f' a').getAppFn = .const c us := by
        rw [h]; exact SrcDefeq.getAppFn_mkAppN_const c us args
      exact absurd (SrcDefeq.blocksCong_ctor (e := f') hfn hc) hnb
    · intro c us qv α r a h hq hk
      have hfn : (Lean.Expr.app f' a').getAppFn = .const c us := by
        rw [h]; exact SrcDefeq.getAppFn_mkAppN_const c us _
      exact absurd (SrcDefeq.blocksCong_quot (e := f') hfn hq hk) hnb

/-- **A value is its own static term** (`StaticOfC8` with empty substitutions). -/
theorem staticOfC8_self8 {v : Lean.Expr} (h : ValOK8 Rule σ C v) : StaticOfC8 Rule σ C v v := by
  obtain ⟨hr, -, -, -⟩ := h
  exact StaticOfC8.mk (γs := []) (γ := []) (e := v) hr rfl (fun _ _ _ h => by cases h)
    (fun _ _ _ h => by cases h)

/-- **The fields of a constructor value are values**, each its own static term. -/
theorem ctorValue_fields_static8
    (hrs : ∀ e v prems, Rule e v prems → (∀ p ∈ prems, SrcEvalD Rule σ C p.1 p.2) →
      ValOK8 Rule σ C v)
    {e m : Lean.Expr} {S : Name} {j : Nat} {fs : List Lean.Expr}
    (hrun : SrcEvalD Rule σ C e m) (hcv : CtorValue σ S m j fs) :
    ∀ a ∈ fs, ValOK8 Rule σ C a ∧ StaticOfC8 Rule σ C a a := by
  obtain ⟨Cn, us, cv, ps, hC, -, -, -, -, rfl⟩ := hcv
  obtain ⟨-, -, h3, -⟩ := srcEvalD_valOK8 hrs hrun
  intro a ha
  have hv := h3 Cn us cv (ps ++ fs) rfl hC a (List.mem_append_right _ ha)
  exact ⟨hv, staticOfC8_self8 hv⟩

/-- **The element of a `Quot.mk` value is a value**, its own static term. -/
theorem quotMk_elem_static8
    (hrs : ∀ e v prems, Rule e v prems → (∀ p ∈ prems, SrcEvalD Rule σ C p.1 p.2) →
      ValOK8 Rule σ C v)
    {e : Lean.Expr} {c : Name} {us : List Level} {qv : QuotVal} {α r a : Lean.Expr}
    (hrun : SrcEvalD Rule σ C e (mkAppN (.const c us) [α, r, a].toArray))
    (hc : findDecl σ.decls c = some (.quotInfo qv)) (hk : qv.kind = .ctor) :
    ValOK8 Rule σ C a ∧ StaticOfC8 Rule σ C a a := by
  obtain ⟨-, -, -, h4⟩ := srcEvalD_valOK8 hrs hrun
  have hv := h4 c us qv α r a rfl hc hk
  exact ⟨hv, staticOfC8_self8 hv⟩

end EraseProof.Partial
