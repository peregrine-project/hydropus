import EraseProof.Partial.ValHead9

/-!
# Applications at a bound-variable head

`instL_bvar_head9`: when the head of `f` is a bound variable and the head of the iterated instance
`instL γ f` (closed entries) is a constant `c`, some entry `x` of `γ` has the head `c` and at most
as many arguments as the instance. The other lemmas are the facts about heads and argument counts
under instantiation that it uses.

Counterpart: none (MetaRocq's application case has no saturating heads).
-/

open Lean Erasure

namespace EraseProof.Partial

/-! ## Heads and argument counts under instantiation -/

/-- Instantiation does not remove arguments. -/
theorem inst_numArgs_ge9 {a : Lean.Expr} {d : Nat} :
    ∀ (g : Lean.Expr), g.getAppNumArgs ≤ (g.instantiate1' a d).getAppNumArgs
  | .app f x => by
    simp only [Lean.Expr.instantiate1', SrcDefeq.getAppNumArgs_app]
    have := inst_numArgs_ge9 (a := a) (d := d) f
    omega
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const .. | .lam .. | .forallE .. | .letE ..
  | .lit _ | .mdata .. | .proj .. => Nat.zero_le _

/-- At the instantiated variable's head the instance's head is the substituted term's head and
its arguments are both lists. -/
theorem inst_bvar_head9 {a : Lean.Expr} {d : Nat} :
    ∀ {g : Lean.Expr}, g.getAppFn = .bvar d →
      (g.instantiate1' a d).getAppFn = (a.liftLooseBVars' 0 d).getAppFn ∧
      (g.instantiate1' a d).getAppNumArgs =
        g.getAppNumArgs + (a.liftLooseBVars' 0 d).getAppNumArgs
  | .app f x, h => by
    simp only [Lean.Expr.getAppFn] at h
    obtain ⟨h1, h2⟩ := inst_bvar_head9 (a := a) h
    simp only [Lean.Expr.instantiate1', Lean.Expr.getAppFn, SrcDefeq.getAppNumArgs_app]
    exact ⟨h1, by omega⟩
  | .bvar j, h => by
    simp only [Lean.Expr.getAppFn, Lean.Expr.bvar.injEq] at h
    subst h
    simp [Lean.Expr.instantiate1', Lean.Expr.getAppNumArgs]
    rfl
  | .fvar _, h | .mvar _, h | .sort _, h | .const .., h | .lam .., h | .forallE .., h
  | .letE .., h | .lit _, h | .mdata .., h | .proj .., h => by simp [Lean.Expr.getAppFn] at h

/-- Above the instantiated variable the head is the next lower variable. -/
theorem inst_bvar_succ_head9 {a : Lean.Expr} {k : Nat} :
    ∀ {g : Lean.Expr}, g.getAppFn = .bvar (k + 1) →
      (g.instantiate1' a 0).getAppFn = .bvar k ∧
      (g.instantiate1' a 0).getAppNumArgs = g.getAppNumArgs
  | .app f x, h => by
    simp only [Lean.Expr.getAppFn] at h
    obtain ⟨h1, h2⟩ := inst_bvar_succ_head9 (a := a) h
    simp only [Lean.Expr.instantiate1', Lean.Expr.getAppFn, SrcDefeq.getAppNumArgs_app]
    exact ⟨h1, by omega⟩
  | .bvar j, h => by
    simp only [Lean.Expr.getAppFn, Lean.Expr.bvar.injEq] at h
    subst h
    simp [Lean.Expr.instantiate1', Lean.Expr.getAppNumArgs, Lean.Expr.getAppFn]
    rfl
  | .fvar _, h | .mvar _, h | .sort _, h | .const .., h | .lam .., h | .forallE .., h
  | .letE .., h | .lit _, h | .mdata .., h | .proj .., h => by simp [Lean.Expr.getAppFn] at h

/-- A closed term has no bound-variable head. -/
theorem closed_getAppFn_ne_bvar9 {x : Lean.Expr} (hx : ClosedE6 x) (j : Nat) :
    x.getAppFn ≠ .bvar j := by
  intro h
  have h1 := (inst_bvar_head9 (a := .sort .zero) h).1
  rw [hx.1] at h1
  rw [h] at h1
  simp [Lean.Expr.liftLooseBVars', Lean.Expr.getAppFn] at h1

/-- Iterated instantiation does not remove arguments. -/
theorem instL_numArgs_ge9 : ∀ (γ : List Lean.Expr) (g : Lean.Expr),
    g.getAppNumArgs ≤ (instL γ g).getAppNumArgs
  | [], _ => le_refl _
  | x :: γ, g => (inst_numArgs_ge9 g).trans (instL_numArgs_ge9 γ (g.instantiate1' x 0))

/-- **The entry at a bound-variable head**: when `f` has a bound-variable head and the iterated
instance by closed entries has a constant head `c`, an entry of `γ` has the head `c` and at most
the instance's number of arguments. -/
theorem instL_bvar_head9 {c : Name} {us : List Level} :
    ∀ (γ : List Lean.Expr) {f : Lean.Expr} {i : Nat}, (∀ x ∈ γ, ClosedE6 x) →
      f.getAppFn = .bvar i → (instL γ f).getAppFn = .const c us →
      ∃ x ∈ γ, x.getAppFn = .const c us ∧ x.getAppNumArgs ≤ (instL γ f).getAppNumArgs := by
  intro γ
  induction γ with
  | nil => intro f i _ hf h; simp [instL, hf] at h
  | cons x γ ih =>
    intro f i hcl hf h
    have h' : (instL γ (f.instantiate1' x 0)).getAppFn = .const c us := h
    have hx := hcl x List.mem_cons_self
    cases i with
    | zero =>
      obtain ⟨hh, hn⟩ := inst_bvar_head9 (a := x) hf
      rw [liftLooseBVars'_zero] at hh hn
      rcases instL_getAppFn_const9 γ h' with h1 | ⟨j, h1⟩
      · refine ⟨x, List.mem_cons_self, hh ▸ h1, ?_⟩
        have := instL_numArgs_ge9 γ (f.instantiate1' x 0)
        change _ ≤ (instL γ (f.instantiate1' x 0)).getAppNumArgs
        omega
      · exact absurd (hh ▸ h1) (closed_getAppFn_ne_bvar9 hx j)
    | succ k =>
      obtain ⟨hh, -⟩ := inst_bvar_succ_head9 (a := x) hf
      obtain ⟨y, hy, h2⟩ := ih (fun y hy => hcl y (List.mem_cons_of_mem _ hy)) hh h'
      exact ⟨y, List.mem_cons_of_mem _ hy, h2⟩


/-! ## `AppSpineBVarNC9` from the heads of values -/

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- The value entries of `EnvRelC7` are closed and `ValHead9`. -/
theorem envRelC7_valHead9 (hR : RuleValHead9 σ Rule) {k : Nat} {γs γ : List Lean.Expr}
    {γb : List LBTerm} (h : EnvRelC7 E B lps Rule σ C L k γs γ γb) :
    ∀ x ∈ γ, ClosedE6 x ∧ ValHead9 σ x := by
  obtain ⟨h1, h2, h3⟩ := h
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨hst, -, hcl, -⟩ := h3 i γs[i] γ[i] γb[i] (List.getElem?_eq_getElem (by omega))
    (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (by omega))
  refine ⟨hcl, ?_⟩
  generalize γs[i] = x₀ at hst
  cases hst with
  | mk hrun _ _ _ =>
    obtain ⟨n, hrunC⟩ := SrcEvalD.toC hrun
    exact srcEvalDC_valHead9 hR hrunC

/-- **`AppSpineBVarNC9` holds when the head rule's results are `ValHead9`**: the bound variable's
entry is a value with the instance's constant head and at most its arguments, so the instance is
an over-applied constructor or `Quot.mk` spine (excluded by the premise), or its head has no
saturating arity, and then the run is `deltaRec` (`srcEvalDC_app_nonspecial_inv9`) at a head that
is no atom, while `ValHead9` allows a compiled pre-definition only at an atom. -/
theorem appSpineBVarNC9_of_valHead9 (hR : RuleValHead9 σ Rule) :
    AppSpineBVarNC9 E B lps Rule σ C L K := by
  intro n Γ Δ f a fb ab hbv hsp hf ha hFf hFa hcl hΓ k hk γs γ γb hT hR' t₀ T₀ ht hty v c hc hv
    hnβ hncg hnover hspine hrule
  exfalso
  obtain ⟨c', us, as, heq, -⟩ := hspine
  have hfn : (instL γ f).getAppFn = .const c' us := by
    have := congrArg Lean.Expr.getAppFn heq
    simpa [Lean.Expr.getAppFn, SrcDefeq.getAppFn_mkAppN_const] using this
  obtain ⟨i, hbi⟩ := hbv
  have hent := envRelC7_valHead9 hR hR'
  obtain ⟨x, hxγ, hxh, hxn⟩ := instL_bvar_head9 γ (fun y hy => (hent y hy).1) hbi hfn
  obtain ⟨xs, rfl⟩ := eq_mkAppN_of_getAppFn hxh
  obtain ⟨Fas, hF⟩ := eq_mkAppN_of_getAppFn hfn
  rw [hF, SrcDefeq.getAppNumArgs_mkAppN_const, SrcDefeq.getAppNumArgs_mkAppN_const] at hxn
  obtain ⟨hshape, -⟩ := (hent _ hxγ).2
  rcases hshape c' us xs rfl with ⟨cv, hcv, hlen⟩ | ⟨qv, hq, hk', hlen⟩ | ⟨hna, hatom⟩
  · exact hnover ⟨c', us, Fas, hF, .inl ⟨cv, hcv, by omega⟩⟩
  · exact hnover ⟨c', us, Fas, hF, .inr ⟨qv, 3, hq, by rw [hk']; rfl, by omega⟩⟩
  · rcases srcEvalDC_app_nonspecial_inv9 hfn hna hv with h | h | h |
      ⟨as', ci', pre', -, hci', hrp', -, hat⟩
    · exact hnβ h
    · exact hncg h
    · exact hrule h
    · rw [hatom ci' pre' hci' hrp'] at hat
      cases hat

/-- **The field `appOther` at a bound-variable head**, from `RuleValHead9`. -/
theorem appSpineBVarC9_of_valHead9 (hR : RuleValHead9 σ Rule) :
    AppSpineBVarC9 E B lps Rule σ C L K :=
  appSpineBVarC9_of_NC9 (appSpineBVarNC9_of_valHead9 hR)

/-- **`AppSpineC9` from `RuleValHead9` and the δ-recursive case at its arity** (`AppDeltaRecExC9`,
A42): with `appOther_of_spine9` the field `appOther` of `FundC8Open` follows from `hheadS`,
`RuleValHead9` and `AppDeltaRecExC9`. -/
theorem appSpineC9_of_valHead9 (hR : RuleValHead9 σ Rule)
    (hX : AppDeltaRecExC9 E B lps Rule σ C L K) : AppSpineC9 E B lps Rule σ C L K :=
  appSpineC9_of9 (appSpineBVarC9_of_valHead9 hR) (appDeltaRecC9_of_Ex9 hX)

/-- **The field `appOther` of `FundC8Open`** from `hheadS`, `RuleValHead9` and `AppDeltaRecExC9`. -/
theorem appOtherC9_of9 (hH : HeadSimC7 E B lps Rule σ C L) (hR : RuleValHead9 σ Rule)
    (hX : AppDeltaRecExC9 E B lps Rule σ C L K) : AppOtherC9 E B lps Rule σ C L K :=
  appOther_of_spine9 hH (appSpineC9_of_valHead9 hR hX)

/-- **Witness**: the rule set without instances satisfies `RuleValHead9`. -/
theorem ruleValHead9_empty : RuleValHead9 σ (fun _ _ _ => False) := fun _ _ _ h _ => h.elim

end

end EraseProof.Partial
