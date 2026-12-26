import EraseProof.Partial.ValSelf8
import EraseProof.Partial.AppOther9

/-!
# The constant heads of values

`ValHead9 σ v`: if `v` is a constant spine `mkAppN (.const c us) as`, then `c` is a constructor
and `as` has exactly its arity (and its arguments are again `ValHead9`), or `c` is `Quot.mk` with
its three arguments, or `c` has no saturating arity and a compiled pre-definition only at an atom.
`srcEvalDC_valHead9`: every result of a costed run is `ValHead9`, given that the head rule's
results are when its premises' results are (`RuleValHead9`). No rule of the source evaluation
produces a spine of a `casesOn`, recursor, `Quot.lift` or δ-recursive constant (their results are the results of a premise), a constructor
or `Quot.mk` spine is produced at its arity only (`ctor`, `quotMk`; `appCong` is blocked at them),
and `appCong` keeps the head of the function's value.

Counterpart: MetaRocq's `value` (`MR P/PCUICWcbvEval.v`: a value is an atom, a λ, a fully applied
constructor or a stuck fixpoint application, `value_app`), and `eval_to_value`.
-/

open Lean Erasure

namespace EraseProof.Partial

/-- The shape of a value's constant head `c` with the arguments `as`. -/
def HeadShape9 (σ : EvalEnv) (c : Name) (as : List Lean.Expr) : Prop :=
  (∃ cv, findDecl σ.decls c = some (.ctorInfo cv) ∧ as.length = cv.numParams + cv.numFields) ∨
  (∃ qv, findDecl σ.decls c = some (.quotInfo qv) ∧ qv.kind = .ctor ∧ as.length = 3) ∨
  (specialArity σ c = none ∧
    ∀ ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → σ.isAtom c = true)

/-- **The constant head of a value** (see the module docstring). -/
inductive ValHead9 (σ : EvalEnv) : Lean.Expr → Prop
  | mk {v : Lean.Expr} :
      (∀ (c : Name) (us : List Level) (as : List Lean.Expr),
        v = mkAppN (.const c us) as.toArray → HeadShape9 σ c as) →
      (∀ (c : Name) (us : List Level) (cv : ConstructorVal) (as : List Lean.Expr),
        v = mkAppN (.const c us) as.toArray → findDecl σ.decls c = some (.ctorInfo cv) →
        ∀ a ∈ as, ValHead9 σ a) →
      ValHead9 σ v

/-- The head rule's results are `ValHead9` when its premises' results are. -/
def RuleValHead9 (σ : EvalEnv) (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) :
    Prop :=
  ∀ e v prems, Rule e v prems → (∀ p ∈ prems, ValHead9 σ p.2) → ValHead9 σ v

section
variable {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop}

/-- A term that is no constant spine is `ValHead9`. -/
theorem valHead9_of_not_spine {v : Lean.Expr} (hv : ∀ c us, v.getAppFn ≠ .const c us) :
    ValHead9 σ v :=
  .mk (fun c us as h => absurd (h ▸ SrcDefeq.getAppFn_mkAppN_const c us as) (hv c us))
    (fun c us _ as h => absurd (h ▸ SrcDefeq.getAppFn_mkAppN_const c us as) (hv c us))

/-- **Every result of a costed run is `ValHead9`**, given that the head rule's results are. -/
theorem srcEvalDC_valHead9 (hR : RuleValHead9 σ Rule) {m : Nat} {e v : Lean.Expr}
    (h : SrcEvalDC Rule σ C m e v) : ValHead9 σ v := by
  induction h with
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | delta _ _ ih => exact ih
  | deltaRec => rename_i ih; exact ih
  | head hr _ ih => exact hR _ _ _ hr ih
  | casesIota => rename_i ih; exact ih
  | casesLitZero => rename_i ih; exact ih
  | casesLitSucc => rename_i ih; exact ih
  | casesProof => rename_i ih; exact ih
  | quotLift => rename_i ih; exact ih
  | recIota => rename_i ih; exact ih
  | recIotaMut => rename_i ih; exact ih
  | recIotaNested => rename_i ih; exact ih
  | mdata _ ih => exact ih
  | lit => exact valHead9_of_not_spine fun _ _ h => by cases h
  | projProp => exact valHead9_of_not_spine fun _ _ h => by cases h
  | atom ha =>
    rename_i e
    exact valHead9_of_not_spine fun c us h' => by
      cases e <;> simp [SrcAtom, Lean.Expr.getAppFn] at ha h'
  | eta he =>
    obtain ⟨x, A, b, bi, rfl⟩ := etaSpine?_lam8 he
    exact valHead9_of_not_spine fun _ _ h => by cases h
  | @constAtom c us hat =>
    refine .mk (fun c' us' as h => ?_) (fun c' us' cv as h => ?_)
    · obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const h.symm
      exact .inr (.inr ⟨specialArity_atom8 hat, fun _ _ _ _ => hat⟩)
    · obtain ⟨rfl, -, -⟩ := SrcDefeq.spine_const h.symm
      simp
  | proj _ hcv hfs ih =>
    obtain ⟨C', us', cv, ps, hC, -, -, -, -, rfl⟩ := hcv
    obtain ⟨-, hargs⟩ := ih
    exact hargs _ _ _ _ rfl hC _ (List.mem_append_right _ (List.mem_of_getElem? hfs))
  | ctor hc hl hlv _ ih =>
    refine .mk (fun c' us' as h => ?_) (fun c' us' cv' as h hc' => ?_)
    · obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj h
      exact .inl ⟨_, hc, by omega⟩
    · obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj h
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ih i _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hi)
  | quotMk hc hk _ _ =>
    refine .mk (fun c' us' as h => ?_) (fun c' us' cv' as h hc' => ?_)
    · obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj h
      exact .inr (.inl ⟨_, hc, hk, rfl⟩)
    · obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj h
      rw [hc] at hc'
      cases hc'
  | appCong _ _ hb _ ihf _ =>
    obtain ⟨hshape, -⟩ := ihf
    refine .mk (fun c us as h => ?_) (fun c us cv as h hc => ?_)
    · obtain ⟨bs, rfl, rfl⟩ := SrcDefeq.spine_app h.symm
      rcases hshape c us bs rfl with ⟨cv, hc, -⟩ | ⟨qv, hq, hk, -⟩ | h3
      · exact absurd (SrcDefeq.blocksCong_ctor (SrcDefeq.getAppFn_mkAppN_const c us bs) hc) hb
      · exact absurd (SrcDefeq.blocksCong_quot (SrcDefeq.getAppFn_mkAppN_const c us bs) hq hk) hb
      · exact .inr (.inr h3)
    · obtain ⟨bs, rfl, rfl⟩ := SrcDefeq.spine_app h.symm
      exact absurd (SrcDefeq.blocksCong_ctor (SrcDefeq.getAppFn_mkAppN_const c us bs) hc) hb

end

end EraseProof.Partial
