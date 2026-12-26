import EraseProof.Partial.Tail5

/-!
# Closed substitutions on Lean terms

A list `γ` of Lean terms is a substitution for the loose bound variables, its first entry for
`bvar 0`. `instL γ e` applies it to `e` by iterated instantiation, and `instLd d γ e` does so below
`d` binders. `ClosedE6 x` says that instantiation and lifting leave `x` unchanged.

Proved: `instL γ` leaves a closed term unchanged (`instL_closed`), sends the variable `bvar i` to
entry `i` of `γ` when the entries of `γ` are closed (`instL_bvar`), and `instLd` commutes with a λ
(`instLd_lam`).
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)

/-- **A static type whose values erase**: an arity or a proposition (`isErasable`'s type side,
`MR E/Extract.v:18`). -/
def ErasedTy (T : Metalean.Expr ζ lps.length 0) : Prop :=
  EraseProof.IsArity E .nil T ∨ E[.nil] ⊢ T : .prop

/-- A Lean term without loose bound variables: instantiation and lifting leave it unchanged. -/
def ClosedE6 (x : Lean.Expr) : Prop :=
  (∀ (a : Lean.Expr) (d : Nat), x.instantiate1' a d = x) ∧
    ∀ (s d : Nat), x.liftLooseBVars' s d = x

/-- Iterated instantiation of the loose bound variables of a Lean term, the first entry for
`bvar 0` (the order of `substl`). -/
def instL (γ : List Lean.Expr) (e : Lean.Expr) : Lean.Expr :=
  γ.foldl (fun e a => e.instantiate1' a) e

variable (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) (σ : EvalEnv)
  (C : Lean.Expr → Lean.Expr → Prop) (L : GlobalDeclarations)

/-- **The static term of a value**, the invariant of the relation: `a₀` is the instance by static
terms of an open term `e` whose instance by values runs to `a`, the static terms of the
substitution being, entry by entry, static terms of the values (the call-by-value substitution of
a term by its value). A run `a₀ ⇓ a` is the case without substitution (`StaticOf6.of_run`). -/
inductive StaticOf6 : Lean.Expr → Lean.Expr → Prop
  | mk {e a : Lean.Expr} {γs γ : List Lean.Expr} : SrcEvalD Rule σ C (instL γ e) a →
      γs.length = γ.length →
      (∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x → StaticOf6 x₀ x) →
      StaticOf6 (instL γs e) a

/-- **The value relation** (step-indexed; CertiRocq's `preord_val`). `ValRel6 k T v vb`: the source
value `v` and the λ□ value `vb` are related at step `k` and the closed static type `T`. Step `0`
relates everything; an erased type relates everything. -/
def ValRel6 : Nat → Metalean.Expr ζ lps.length 0 → Lean.Expr → LBTerm → Prop
  | 0, _, _, _ => True
  | k + 1, T, v, vb =>
    ¬ ErasedTy E lps T →
      (∀ (A : Metalean.Expr ζ lps.length 0) (Bd : Metalean.Expr ζ lps.length 1),
        E[.nil] ⊢ T ≡ .forallE A Bd typ →
        ∀ j, j ≤ k → ∀ (a₀ : Lean.Expr) (a₀' : Metalean.Expr ζ lps.length 0) (a : Lean.Expr)
          (ab : LBTerm), TrM E B lps .nil [] a₀ a₀' → E[.nil] ⊢ a₀' : A →
          StaticOf6 Rule σ C a₀ a → ClosedE6 a₀ → ClosedE6 a → closedn 0 ab = true →
          LBEval defaultFlags L ab ab → ValRel6 j A a ab →
          ∀ w, SrcEvalD Rule σ C (.app v a) w →
            ∃ wb, LBEval defaultFlags L (.app vb ab) wb ∧ ValRel6 j (Bd.inst a₀') w wb) ∧
      (∀ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
        (ls : Fin ι.nlevels → Metalean.Level lps.length)
        (ps : Fin ι.nparams → Metalean.Expr ζ lps.length 0)
        (is : Fin (ι.nindices s) → Metalean.Expr ζ lps.length 0),
        E[.nil] ⊢ T ≡ .ind η s ls ps is typ →
        ((AtomSpine σ v ∨ ∃ m, v = .lit (.natVal m)) ∧ Erases E B lps σ .nil [] v vb) ∨
        ∃ (c : Name) (us : List Level) (cv : ConstructorVal) (iid : InductiveId)
          (xs₀ xs : List Lean.Expr) (args : List LBTerm),
          findDecl σ.decls c = some (.ctorInfo cv) ∧ IndIdOf σ cv.induct = some iid ∧
          v = mkAppN (.const c us) xs.toArray ∧ vb = mkApps (.construct iid cv.cidx []) args ∧
          xs₀.length = xs.length ∧ xs.length = args.length ∧
          (∃ v₀', TrM E B lps .nil [] (mkAppN (.const c us) xs₀.toArray) v₀' ∧ E[.nil] ⊢ v₀' : T) ∧
          ∀ (n : Nat) (x₀ x : Lean.Expr) (xb : LBTerm), xs₀[n]? = some x₀ → xs[n]? = some x →
            args[n]? = some xb → StaticOf6 Rule σ C x₀ x ∧
              ∃ (x₀' X : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] x₀ x₀' ∧
                E[.nil] ⊢ x₀' : X ∧ ValRel6 k X x xb)
termination_by k => k

/-- **Related substitutions** (CertiRocq's `preord_env_P`): static closed terms `γs`, source
values `γ` and λ□ values `γb`, entry by entry: the static term runs to the value, and the value is
related to the λ□ value at the static term's type. -/
def EnvRel6 (k : Nat) (γs γ : List Lean.Expr) (γb : List LBTerm) : Prop :=
  γs.length = γ.length ∧ γ.length = γb.length ∧
  ∀ (i : Nat) (x₀ x : Lean.Expr) (xb : LBTerm), γs[i]? = some x₀ → γ[i]? = some x →
    γb[i]? = some xb → StaticOf6 Rule σ C x₀ x ∧ ClosedE6 x₀ ∧ ClosedE6 x ∧ closedn 0 xb = true ∧
      LBEval defaultFlags L xb xb ∧
      ∃ (x₀' X : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] x₀ x₀' ∧
        E[.nil] ⊢ x₀' : X ∧ ValRel6 E B lps Rule σ C L k X x xb

/-- **Typed static substitutions** for an erasure context: every local of `Δ` is a bound variable
(no fix variable), and the static terms `γs` translate to the denotations of `Δ`'s entries under a
closed substitution `s` typed at `Γ` (MetaRocq's `subslet`; a `let` local's static term is its
value's). -/
def EnvTyped6 {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n)
    (γs : List Lean.Expr) : Prop :=
  γs.length = Δ.length ∧ (∀ d ∈ Δ, d.1 = none) ∧
  ∃ s : Metalean.Subst ζ lps.length n 0, E[.nil] ⊢ s ≡ s ⊣ Γ ∧
    ∀ (i : Nat) d x₀, Δ[i]? = some d → γs[i]? = some x₀ →
      TrM E B lps .nil [] x₀ (d.2.denote.subst s)

/-- **The motive of the fundamental lemma** at an erasure `e ↦ tb` in the context `Γ`, `Δ`:
under typed static substitutions and related substitutions, every run of the value instance is
matched by a λ□ run of the λ□ instance, related at the type of the static instance. -/
def Fund6 {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n)
    (e : Lean.Expr) (tb : LBTerm) : Prop :=
  ∀ (k : Nat) (γs γ : List Lean.Expr) (γb : List LBTerm), EnvTyped6 E B lps Γ Δ γs →
    EnvRel6 E B lps Rule σ C L k γs γ γb →
    ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs e) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v, SrcEvalD Rule σ C (instL γ e) v →
        ∃ vb, LBEval defaultFlags L (substl γb tb) vb ∧ ValRel6 E B lps Rule σ C L k T₀ v vb

/-- **The closed simulation at step `k`**: every typed static instance's erasure simulates every
run of `e` (the instance-free form of the fundamental lemma's conclusion). -/
def SimRel6 (k : Nat) (e v : Lean.Expr) : Prop :=
  ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0) (tb : LBTerm), TrM E B lps .nil [] e t₀ →
    E[.nil] ⊢ t₀ : T₀ → Erases E B lps σ .nil [] e tb →
    ∃ vb, LBEval defaultFlags L tb vb ∧ ValRel6 E B lps Rule σ C L k T₀ v vb

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo} {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations}

/-- A run of the static term is a `StaticOf6` link. -/
theorem StaticOf6.of_run {a₀ a : Lean.Expr} (h : SrcEvalD Rule σ C a₀ a) :
    StaticOf6 Rule σ C a₀ a :=
  StaticOf6.mk (γs := List.nil) (γ := List.nil) (e := a₀) h rfl (by intro i x₀ x h; cases h)

/-- Step `0` relates everything. -/
theorem valRel6_zero {T : Metalean.Expr ζ lps.length 0} {v : Lean.Expr} {vb : LBTerm} :
    ValRel6 E B lps Rule σ C L 0 T v vb := by
  rw [ValRel6]; trivial

/-- An erased static type relates everything. -/
theorem valRel6_erased {k : Nat} {T : Metalean.Expr ζ lps.length 0} (hT : ErasedTy E lps T)
    {v : Lean.Expr} {vb : LBTerm} : ValRel6 E B lps Rule σ C L k T v vb := by
  cases k with
  | zero => rw [ValRel6]; trivial
  | succ k => rw [ValRel6]; exact fun h => absurd hT h

/-- **Downward closure in the step index** (CertiRocq's `preord_val_monotonic`). -/
theorem valRel6_mono {k j : Nat} (hjk : j ≤ k) {T : Metalean.Expr ζ lps.length 0} {v : Lean.Expr}
    {vb : LBTerm} (h : ValRel6 E B lps Rule σ C L k T v vb) :
    ValRel6 E B lps Rule σ C L j T v vb := by
  induction k generalizing j T v vb with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact h
  | succ k ih =>
    cases j with
    | zero => rw [ValRel6]; trivial
    | succ j =>
      rw [ValRel6] at h ⊢
      intro hT
      obtain ⟨hpi, hind⟩ := h hT
      refine ⟨fun A Bd hc j' hj' => hpi A Bd hc j' (by omega), fun ι η s ls ps is hc => ?_⟩
      rcases hind ι η s ls ps is hc with hn | ⟨c, us, cv, iid, xs₀, xs, args, h1, h2, h3, h4, h5,
        h6, h7, h8⟩
      · exact .inl hn
      refine .inr ⟨c, us, cv, iid, xs₀, xs, args, h1, h2, h3, h4, h5, h6, h7,
        fun n x₀ x xb ha hb hc' => ?_⟩
      obtain ⟨hr, x₀', X, ht, hty, hv⟩ := h8 n x₀ x xb ha hb hc'
      exact ⟨hr, x₀', X, ht, hty, ih (by omega) hv⟩


/-- **`ErasedTy` is stable under conversion** (uniqueness of types, `Defeq.uniqTy`, and the
injectivity of sorts, `TypeEq.sort_inj`). -/
theorem erasedTy_conv (hE : EnvWF E) {T T' : Metalean.Expr ζ lps.length 0}
    (hTT : E[.nil] ⊢ T ≡ T' typ) (h : ErasedTy E lps T) : ErasedTy E lps T' := by
  rcases h with ⟨k, Δ, u, hA⟩ | hp
  · exact .inl ⟨k, Δ, u, hTT.symm.trans hA⟩
  · right
    obtain ⟨l, hl⟩ := Metalean.TypeEq.sort_uniq hE .nil hTT
    have hu := Metalean.Defeq.uniqTy hE .nil hl.left hp
    obtain rfl := Metalean.TypeEq.sort_inj hE .nil hu
    exact hl.right

/-- **Invariance under conversion of the static type**: every clause quantifies over the
decompositions of the type up to conversion. -/
theorem valRel6_conv (hE : EnvWF E) {k : Nat} {T T' : Metalean.Expr ζ lps.length 0}
    (hTT : E[.nil] ⊢ T ≡ T' typ) {v : Lean.Expr} {vb : LBTerm}
    (h : ValRel6 E B lps Rule σ C L k T v vb) : ValRel6 E B lps Rule σ C L k T' v vb := by
  cases k with
  | zero => exact valRel6_zero
  | succ k =>
    rw [ValRel6] at h ⊢
    intro hT'
    have hT : ¬ ErasedTy E lps T := fun e => hT' (erasedTy_conv hE hTT e)
    obtain ⟨hpi, hind⟩ := h hT
    refine ⟨fun A Bd hc => hpi A Bd (hTT.trans hc), fun ι η s ls ps is hc => ?_⟩
    rcases hind ι η s ls ps is (hTT.trans hc) with hn | ⟨c, us, cv, iid, xs₀, xs, args, h1, h2, h3,
      h4, h5, h6, ⟨v₀', hv₀, hty⟩, h8⟩
    · exact .inl hn
    exact .inr ⟨c, us, cv, iid, xs₀, xs, args, h1, h2, h3, h4, h5, h6, ⟨v₀', hv₀, hTT.conv hty⟩, h8⟩

/-! ## Closed substitutions and the `bvar` case -/

theorem instL_closed {x : Lean.Expr} (hx : ClosedE6 x) : ∀ γ : List Lean.Expr, instL γ x = x
  | [] => rfl
  | a :: γ => by
    show instL γ (x.instantiate1' a) = x
    rw [hx.1 a 0]; exact instL_closed hx γ

theorem instL_bvar : ∀ {γ : List Lean.Expr} {i : Nat} {x : Lean.Expr}, (∀ y ∈ γ, ClosedE6 y) →
    γ[i]? = some x → instL γ (.bvar i) = x
  | [], _, _, _, h => by simp at h
  | a :: γ, 0, x, hc, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    show instL γ ((Lean.Expr.bvar 0).instantiate1' a) = a
    simp only [Lean.Expr.instantiate1', Nat.lt_irrefl, ite_false, ite_true, liftLooseBVars'_zero]
    exact instL_closed (hc a (List.mem_cons_self ..)) γ
  | a :: γ, i + 1, x, hc, h => by
    simp only [List.getElem?_cons_succ] at h
    show instL γ ((Lean.Expr.bvar (i + 1)).instantiate1' a) = x
    simp only [Lean.Expr.instantiate1', Nat.not_lt_zero, ite_false, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    exact instL_bvar (fun y hy => hc y (List.mem_cons_of_mem _ hy)) h

theorem substl_closed0 {t : LBTerm} (ht : closedn 0 t = true) : ∀ ts : List LBTerm, substl ts t = t
  | [] => rfl
  | u :: ts => by
    show substl ts (csubst u 0 t) = t
    rw [TargetSubst.csubst_closedn u t 0 0 ht (Nat.le_refl _)]; exact substl_closed0 ht ts

theorem substl_bvar : ∀ {ts : List LBTerm} {i : Nat} {t : LBTerm}, (∀ u ∈ ts, closedn 0 u = true) →
    ts[i]? = some t → substl ts (.bvar i) = t
  | [], _, _, _, h => by simp at h
  | u :: ts, 0, t, hc, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    show substl ts (csubst u 0 (.bvar 0)) = u
    simp only [csubst, ite_true]
    exact substl_closed0 (hc u (List.mem_cons_self ..)) ts
  | u :: ts, i + 1, t, hc, h => by
    simp only [List.getElem?_cons_succ] at h
    show substl ts (csubst u 0 (.bvar (i + 1))) = t
    simp only [csubst, Nat.zero_ne_add_one, ite_false, Nat.zero_lt_succ, ite_true, Nat.add_sub_cancel]
    exact substl_bvar (fun y hy => hc y (List.mem_cons_of_mem _ hy)) h

/-- **The `bvar` case of the fundamental lemma** (CertiRocq's `preord_exp_var_compat`): the
source instance is the substituted value, whose runs end in it (`hval`: the values of runs are
fixed points of the semantics), the λ□ instance the related λ□ value, which evaluates to itself;
the relation moves from the static term's type to the static instance's by uniqueness of types and
`valRel6_conv`. -/
theorem fundamental6_bvar (hE : EnvWF E)
    (hval : ∀ x₀ x w, SrcEvalD Rule σ C x₀ x → SrcEvalD Rule σ C x w → w = x)
    {k : Nat} {γs γ : List Lean.Expr} {γb : List LBTerm} (hR : EnvRel6 E B lps Rule σ C L k γs γ γb)
    {i : Nat} (hi : i < γs.length) {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil [] (instL γs (.bvar i)) t₀) (hty : E[.nil] ⊢ t₀ : T₀) {v : Lean.Expr}
    (hv : SrcEvalD Rule σ C (instL γ (.bvar i)) v) :
    ∃ vb, LBEval defaultFlags L (substl γb (.bvar i)) vb ∧ ValRel6 E B lps Rule σ C L k T₀ v vb := by
  obtain ⟨hl1, hl2, hR⟩ := hR
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, γs[i]? = some x₀ := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨x, hx⟩ : ∃ x, γ[i]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨xb, hxb⟩ : ∃ xb, γb[i]? = some xb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hcl : ∀ (j : Nat) y, γ[j]? = some y → ClosedE6 y := fun j y hy => by
    have hj := (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact (hR j y₀ y yb hy₀ hy hyb).2.2.1
  have hcl₀ : ∀ (j : Nat) y, γs[j]? = some y → ClosedE6 y := fun j y hy => by
    have hj := (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact (hR j y y₁ yb hy hy₁ hyb).2.1
  have hclb : ∀ (j : Nat) y, γb[j]? = some y → closedn 0 y = true := fun j y hy => by
    have hj := (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact (hR j y₀ y₁ y hy₀ hy₁ hy).2.2.2.1
  have mem_of {α : Type} {l : List α} {P : Nat → α → Prop} (h : ∀ j y, l[j]? = some y → P j y) :
      ∀ y ∈ l, ∃ j, P j y := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact ⟨j, h j _ (List.getElem?_eq_getElem hj)⟩
  obtain ⟨hrun, -, -, -, hself, x₀', X, htr, htyX, hrel⟩ := hR i x₀ x xb hx₀ hx hxb
  rw [instL_bvar (fun y hy => (mem_of hcl₀ y hy).elim fun _ h => h) hx₀] at ht
  rw [instL_bvar (fun y hy => (mem_of hcl y hy).elim fun _ h => h) hx] at hv
  rw [substl_bvar (fun y hy => (mem_of hclb y hy).elim fun _ h => h) hxb]
  obtain rfl : v = x := by
    cases hrun with
    | mk hrun' _ _ => exact hval _ x v hrun' hv
  have hd := SimCases.trM_defeq hE htr ht htyX hty
  have hXT : E[.nil] ⊢ X ≡ T₀ typ := Metalean.Defeq.uniqTy hE .nil hd.right hty
  exact ⟨xb, hself, valRel6_conv hE hXT hrel⟩

/-- **`hval` is satisfiable**: without rule instances, the value of a run is a fixed point
(`SimIota.res_of_eval`). -/
theorem runFixed_noRule {x₀ x w : Lean.Expr}
    (h₁ : SrcEvalD (fun _ _ _ => False) σ C x₀ x) (h₂ : SrcEvalD (fun _ _ _ => False) σ C x w) :
    w = x := by
  rw [← srcEval_iff_D_noRule] at h₁ h₂
  obtain ⟨-, hfix⟩ := SimIota.res_of_eval h₁
  exact hfix w h₂

/-! ## The cases `fvar`, `bvar`, `mdata` of the fundamental lemma -/

theorem instL_fvar {x : FVarId} : ∀ γ : List Lean.Expr, instL γ (.fvar x) = .fvar x
  | [] => rfl
  | _ :: γ => instL_fvar γ

theorem instL_mdata {d : MData} : ∀ (γ : List Lean.Expr) (e : Lean.Expr),
    instL γ (.mdata d e) = .mdata d (instL γ e)
  | [], _ => rfl
  | a :: γ, e => instL_mdata γ (e.instantiate1' a)

theorem instL_bvar_ge : ∀ {γ : List Lean.Expr} {i : Nat}, γ.length ≤ i →
    instL γ (.bvar i) = .bvar (i - γ.length)
  | [], i, _ => rfl
  | a :: γ, i, h => by
    show instL γ ((Lean.Expr.bvar i).instantiate1' a) = _
    have h1 : ¬ i < 0 := Nat.not_lt_zero _
    have h2 : i ≠ 0 := by simp at h; omega
    simp only [Lean.Expr.instantiate1', h1, h2, ite_false]
    rw [instL_bvar_ge (by simp at h; omega)]
    simp only [List.length_cons]; congr 1; omega

/-- A constant spine is not under metadata. -/
theorem mkAppN_const_ne_mdata {c : Name} {us : List Level} (as : List Lean.Expr) {d : MData}
    {e : Lean.Expr} : mkAppN (.const c us) as.toArray ≠ .mdata d e := fun he => by
  have := congrArg Lean.Expr.getAppFn he
  rw [SrcDefeq.getAppFn_mkAppN_const] at this
  cases this

/-- **The runs of a term under metadata** are the runs of the term, when the rule's conclusions
are constant spines. -/
theorem srcEvalD_mdata_inv (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {x v : Lean.Expr} {d : MData} {e : Lean.Expr} (h : SrcEvalD Rule σ C x v)
    (hx : x = .mdata d e) : SrcEvalD Rule σ C e v := by
  induction h with
  | mdata h _ => cases hx; exact h
  | atom ha => subst hx; simp [SrcAtom] at ha
  | head hr _ _ =>
    obtain ⟨c, us, hc⟩ := hhc _ _ _ hr
    subst hx
    simp [Lean.Expr.getAppFn] at hc
  | beta | appCong | zeta | delta | constAtom | proj | projProp | lit => cases hx
  | deltaRec | eta | ctor | casesIota | casesLitZero | casesLitSucc | casesProof | recIota
  | recIotaMut | recIotaNested => exact absurd hx (mkAppN_const_ne_mdata _)
  | quotMk => exact absurd hx (mkAppN_const_ne_mdata _)
  | quotLift => exact absurd hx (mkAppN_const_ne_mdata _)

/-- **The `fvar` case**: a free variable has no closed translation (`Δ` of a closed term is
empty). -/
theorem fund6_fvar {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : FVarId} : Fund6 E B lps Rule σ C L Γ Δ (.fvar x) (.fvar x) := by
  intro k γs γ γb _ _ t₀ T₀ ht
  rw [instL_fvar] at ht
  generalize hx : Lean.Expr.fvar x = e' at ht
  cases ht with
  | fvar h => cases hx; simp [MLCtx.findF] at h
  | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | _ => cases hx

/-- **The `bvar` case** (`fundamental6_bvar`; an index beyond the substitution has no closed
translation). -/
theorem fund6_bvar (hE : EnvWF E)
    (hval : ∀ x₀ x w, SrcEvalD Rule σ C x₀ x → SrcEvalD Rule σ C x w → w = x)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {i : Nat} :
    Fund6 E B lps Rule σ C L Γ Δ (.bvar i) (.bvar i) := by
  intro k γs γ γb _ hR t₀ T₀ ht hty v hv
  by_cases hi : i < γs.length
  · exact fundamental6_bvar hE hval hR hi ht hty hv
  · rw [instL_bvar_ge (by omega)] at ht
    generalize hx : Lean.Expr.bvar (i - γs.length) = e' at ht
    cases ht with
    | bvar h => cases hx; simp [MLCtx.findB] at h
    | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | _ => cases hx

/-- **The `mdata` case**: the translation and the runs pass through the metadata. -/
theorem fund6_mdata (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {d : MData}
    {e : Lean.Expr} {tb : LBTerm} (ih : Fund6 E B lps Rule σ C L Γ Δ e tb) :
    Fund6 E B lps Rule σ C L Γ Δ (.mdata d e) tb := by
  intro k γs γ γb hT hR t₀ T₀ ht hty v hv
  rw [instL_mdata] at ht hv
  exact ih k γs γ γb hT hR t₀ T₀ (Steps.trM_mdata_inv ht) hty v (srcEvalD_mdata_inv hhc hv rfl)

/-! ## Instantiation under binders (the `lam` case's substitutions) -/

/-- Iterated instantiation at depth `d` (`instL` at `d = 0`). -/
def instLd (d : Nat) (γ : List Lean.Expr) (e : Lean.Expr) : Lean.Expr :=
  γ.foldl (fun e a => e.instantiate1' a d) e

theorem instL_eq_instLd (γ : List Lean.Expr) (e : Lean.Expr) : instL γ e = instLd 0 γ e := rfl

theorem instLd_lam {d : Nat} {n : Name} {bi : BinderInfo} :
    ∀ (γ : List Lean.Expr) (A b : Lean.Expr),
      instLd d γ (.lam n A b bi) = .lam n (instLd d γ A) (instLd (d + 1) γ b) bi
  | [], _, _ => rfl
  | a :: γ, A, b => instLd_lam γ (A.instantiate1' a d) (b.instantiate1' a (d + 1))

/-- **Closed instantiations at two depths commute** (the Lean counterpart of
`TargetSubst.csubst_comm`). -/
theorem inst1_comm {x a : Lean.Expr} (hx : ClosedE6 x) (ha : ClosedE6 a) :
    ∀ (e : Lean.Expr) (d : Nat),
      (e.instantiate1' x (d + 1)).instantiate1' a d = (e.instantiate1' a d).instantiate1' x d := by
  intro e
  induction e with
  | bvar i =>
    intro d
    rcases Nat.lt_trichotomy i d with h | rfl | h
    · simp [Lean.Expr.instantiate1', h, Nat.lt_succ_of_lt h]
    · simp [Lean.Expr.instantiate1', ha.2, ha.1]
    · rcases Nat.lt_or_ge (d + 1) i with h' | h'
      · have h1 : ¬ i < d + 1 := by omega
        have h2 : i ≠ d + 1 := by omega
        have h3 : ¬ i - 1 < d := by omega
        have h4 : i - 1 ≠ d := by omega
        have h5 : ¬ i < d := by omega
        have h6 : i ≠ d := by omega
        simp [Lean.Expr.instantiate1', h1, h2, h3, h4, h5, h6]
      · obtain rfl : i = d + 1 := by omega
        simp [Lean.Expr.instantiate1', hx.1, hx.2, show ¬ d + 1 < d by omega]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => intro d; rfl
  | app f g ihf ihg => intro d; simp only [Lean.Expr.instantiate1', ihf d, ihg d]
  | lam n t b bi iht ihb =>
    intro d; simp only [Lean.Expr.instantiate1', iht d, ihb (d + 1)]
  | forallE n t b bi iht ihb =>
    intro d; simp only [Lean.Expr.instantiate1', iht d, ihb (d + 1)]
  | letE n t v b nd iht ihv ihb =>
    intro d; simp only [Lean.Expr.instantiate1', iht d, ihv d, ihb (d + 1)]
  | mdata m e ih => intro d; simp only [Lean.Expr.instantiate1', ih d]
  | proj s i e ih => intro d; simp only [Lean.Expr.instantiate1', ih d]

/-- **The body under a binder, instantiated**: substituting closed values below the binder and
then a closed argument for it is `instL` of the argument followed by the values. -/
theorem inst_instLd {a : Lean.Expr} (ha : ClosedE6 a) :
    ∀ (γ : List Lean.Expr), (∀ x ∈ γ, ClosedE6 x) → ∀ b : Lean.Expr,
      (instLd 1 γ b).instantiate1' a 0 = instL (a :: γ) b
  | [], _, _ => rfl
  | x :: γ, hγ, b => by
    show (instLd 1 γ (b.instantiate1' x 1)).instantiate1' a 0 =
      instL γ ((b.instantiate1' a 0).instantiate1' x 0)
    rw [inst_instLd ha γ (fun y hy => hγ y (List.mem_cons_of_mem _ hy))]
    show instL γ ((b.instantiate1' x (0 + 1)).instantiate1' a 0) = _
    rw [inst1_comm (hγ x List.mem_cons_self) ha b 0]

/-- Iterated λ□ substitution at index `d` (`substl` at `d = 0`). -/
def substlD (d : Nat) (ts : List LBTerm) (t : LBTerm) : LBTerm := ts.foldl (fun t u => csubst u d t) t

theorem substl_lambda {na : BinderName} :
    ∀ (ts : List LBTerm) (b : LBTerm), substl ts (.lambda na b) = .lambda na (substlD 1 ts b)
  | [], _ => rfl
  | u :: ts, b => substl_lambda ts (csubst u 1 b)

/-- **The λ□ body under a binder, instantiated** (`TargetSubst.csubst_comm`). -/
theorem csubst_substlD {ab : LBTerm} (hab : closedn 0 ab = true) :
    ∀ (ts : List LBTerm), (∀ u ∈ ts, closedn 0 u = true) → ∀ t : LBTerm,
      csubst ab 0 (substlD 1 ts t) = substl (ab :: ts) t
  | [], _, _ => rfl
  | u :: ts, hts, t => by
    show csubst ab 0 (substlD 1 ts (csubst u 1 t)) = substl ts (csubst u 0 (csubst ab 0 t))
    rw [csubst_substlD hab ts (fun y hy => hts y (List.mem_cons_of_mem _ hy)),
      TargetSubst.csubst_comm (hts u List.mem_cons_self) hab t 0 0 (Nat.le_refl _)]
    rfl

/-! ## Runs at a λ -/

/-- A constant spine is not an atom. -/
theorem mkAppN_const_not_atom6 {c : Name} {us : List Level} (as : List Lean.Expr) :
    ¬ SrcAtom (mkAppN (.const c us) as.toArray) := by
  intro h
  have hfn := SrcDefeq.getAppFn_mkAppN_const c us as
  revert hfn
  generalize mkAppN (.const c us) as.toArray = e at h
  cases e <;> simp_all [SrcAtom, Lean.Expr.getAppFn]

/-- **An atom runs only to itself** (`SrcEvalT.atom_inv` for `SrcEvalD`), when the rule's
conclusions are constant spines. -/
theorem srcEvalD_atom_inv (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {e v : Lean.Expr} (ha : SrcAtom e) (h : SrcEvalD Rule σ C e v) : v = e := by
  induction h with
  | atom _ => rfl
  | @head e' v' prems hr _ _ =>
    obtain ⟨c, us, hc⟩ := hhc _ _ _ hr
    cases e' <;> simp_all [SrcAtom, Lean.Expr.getAppFn]
  | beta | appCong | zeta | delta | constAtom | proj | projProp | lit | mdata =>
    simp [SrcAtom] at ha
  | deltaRec | eta | ctor | casesIota | casesLitZero | casesLitSucc | casesProof | recIota
  | recIotaMut | recIotaNested => exact absurd ha (mkAppN_const_not_atom6 _)
  | quotMk => exact absurd ha (mkAppN_const_not_atom6 _)
  | quotLift => exact absurd ha (mkAppN_const_not_atom6 _)

/-- A λ applied to an argument is not a constant spine. -/
theorem mkAppN_const_ne_app_lam {c : Name} {us : List Level} (as : List Lean.Expr) {n : Name}
    {A b a : Lean.Expr} {bi : BinderInfo} :
    mkAppN (.const c us) as.toArray ≠ .app (.lam n A b bi) a := fun he => by
  have := congrArg Lean.Expr.getAppFn he
  rw [SrcDefeq.getAppFn_mkAppN_const] at this
  simp [Lean.Expr.getAppFn] at this

/-- **The runs of a λ applied to an argument** are β-steps: the argument's run and the body's at
its value (`appCong` is blocked at a λ, `BlocksCong`; the spine rules and the rule instances need a
constant head). -/
theorem srcEvalD_app_lam_inv (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {x w : Lean.Expr} {n : Name} {A b a : Lean.Expr} {bi : BinderInfo}
    (h : SrcEvalD Rule σ C x w) (hx : x = .app (.lam n A b bi) a) :
    ∃ a', SrcEvalD Rule σ C a a' ∧ SrcEvalD Rule σ C (b.instantiate1' a') w := by
  induction h with
  | beta _ hf ha hb _ _ _ =>
    cases hx
    obtain h1 := srcEvalD_atom_inv hhc (show SrcAtom (.lam n A b bi) from trivial) hf
    cases h1
    exact ⟨_, ha, hb⟩
  | appCong _ hf hnb _ _ _ =>
    cases hx
    obtain rfl := srcEvalD_atom_inv hhc (show SrcAtom (.lam n A b bi) from trivial) hf
    exact absurd trivial hnb
  | head hr _ _ =>
    obtain ⟨c, us, hc⟩ := hhc _ _ _ hr
    subst hx
    simp [Lean.Expr.getAppFn] at hc
  | atom ha => subst hx; simp [SrcAtom] at ha
  | zeta | delta | constAtom | proj | projProp | lit | mdata => cases hx
  | deltaRec | eta | ctor | casesIota | casesLitZero | casesLitSucc | casesProof | recIota
  | recIotaMut | recIotaNested => exact absurd hx (mkAppN_const_ne_app_lam _)
  | quotMk => exact absurd hx (mkAppN_const_ne_app_lam _)
  | quotLift => exact absurd hx (mkAppN_const_ne_app_lam _)

/-- **The `lam` case** (CertiRocq's `preord_exp_fun_compat`), relative to `hext`: typed static
substitutions extend under the binder by a static argument typed at the binder's static type (the
substitution lemma of the translation for `EnvTyped6`; missing, A35). The value is the λ itself,
the λ□ value the λ□ λ; the function clause: the run of the application is a β-step whose argument
runs to the related value (`hval`), the body's run is the body's motive at the extended
substitutions (`inst_instLd`), the static body is typed by `TrM.inst`, the λ□ β-step by
`csubst_substlD`, and the codomain moves by Π-injectivity (`TypeEq.forallE_inj`,
`TypeEq.instCongr`); a λ is at no inductive type (`TypeEq.forallE_ne_ind`). -/
theorem fund6_lam (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hval : ∀ x₀ x w, SrcEvalD Rule σ C x₀ x → SrcEvalD Rule σ C x w → w = x)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {A' : Metalean.Expr ζ lps.length n}
    {b' : LBTerm}
    (hext : ∀ (γs : List Lean.Expr) (a₀ : Lean.Expr) (a₀' tA : Metalean.Expr ζ lps.length 0),
      EnvTyped6 E B lps Γ Δ γs → TrM E B lps .nil [] (instL γs A) tA →
      TrM E B lps .nil [] a₀ a₀' → E[.nil] ⊢ a₀' : tA →
      EnvTyped6 E B lps (Γ.snoc A') (Δ.pushLam none) (a₀ :: γs))
    (ihb : Fund6 E B lps Rule σ C L (Γ.snoc A') (Δ.pushLam none) b b') :
    Fund6 E B lps Rule σ C L Γ Δ (.lam x A b bi) (.lambda (binderNameOf x) b') := by
  intro k γs γ γb hT hR t₀ T₀ ht hty v hv
  obtain ⟨hl1, hl2, hRe⟩ := hR
  have mem_of {α : Type} {l : List α} {Q : α → Prop} (h : ∀ j y, l[j]? = some y → Q y) :
      ∀ y ∈ l, Q y := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact h j _ (List.getElem?_eq_getElem hj)
  have hclγ : ∀ y ∈ γ, ClosedE6 y := mem_of fun j y hy => by
    have hj := (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact (hRe j y₀ y yb hy₀ hy hyb).2.2.1
  have hclγs : ∀ y ∈ γs, ClosedE6 y := mem_of fun j y hy => by
    have hj := (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact (hRe j y y₁ yb hy hy₁ hyb).2.1
  have hclγb : ∀ y ∈ γb, closedn 0 y = true := mem_of fun j y hy => by
    have hj := (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact (hRe j y₀ y₁ y hy₀ hy₁ hy).2.2.2.1
  rw [instL_eq_instLd, instLd_lam] at ht hv
  obtain rfl := srcEvalD_atom_inv hhc
    (show SrcAtom (.lam x (instLd 0 γ A) (instLd 1 γ b) bi) from trivial) hv
  obtain ⟨tA, tb, rfl, htA, htb⟩ := Steps.trM_lam_inv ht
  obtain ⟨TB, -, htbT, hT0⟩ := Metalean.Defeq.lam_inv hty
  refine ⟨.lambda (binderNameOf x) (substlD 1 γb b'), by rw [substl_lambda]; exact .atom rfl, ?_⟩
  cases k with
  | zero => exact valRel6_zero
  | succ k =>
    rw [ValRel6]
    intro _
    refine ⟨fun A₁ Bd hc j hj a₀ a₀' a ab htra htya hst hcl₀ hcl hclb hab hrel w hw => ?_,
      fun ι η s ls ps is hc => absurd (hT0.symm.trans hc) (EraseProof.TypeEq.forallE_ne_ind hE .nil)⟩
    obtain ⟨hAA, hBB, -⟩ := Metalean.TypeEq.forallE_inj hE .nil (hT0.symm.trans hc)
    have ha₀ : E[.nil] ⊢ a₀' : tA := hAA.symm.conv htya
    obtain ⟨a', ha', hbody⟩ := srcEvalD_app_lam_inv hhc hw rfl
    have haa : a' = a := by
      cases hst with
      | mk hrun _ _ => exact hval _ a a' hrun ha'
    rw [haa, inst_instLd hcl γ hclγ b] at hbody
    obtain ⟨tbi, htbi, hdi⟩ := TrM.inst hE .nil henv.metaOrderOK htb htra ha₀ htbT
    rw [inst_instLd hcl₀ γs hclγs b] at htbi
    have hT' := hext γs a₀ a₀' tA hT htA htra ha₀
    have hR' : EnvRel6 E B lps Rule σ C L j (a₀ :: γs) (a :: γ) (ab :: γb) := by
      refine ⟨by simp [hl1], by simp [hl2], fun i y₀ y yb h₀ h₁ h₂ => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h₀ h₁ h₂
        subst h₀ h₁ h₂
        exact ⟨hst, hcl₀, hcl, hclb, hab, a₀', A₁, htra, htya, hrel⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at h₀ h₁ h₂
        obtain ⟨r1, r2, r3, r4, r5, y₀', Y, r6, r7, r8⟩ := hRe i y₀ y yb h₀ h₁ h₂
        exact ⟨r1, r2, r3, r4, r5, y₀', Y, r6, r7, valRel6_mono (by omega) r8⟩
    obtain ⟨wb, hwb, hrw⟩ := ihb j (a₀ :: γs) (a :: γ) (ab :: γb) hT' hR' tbi (TB.inst a₀') htbi
      hdi.left w hbody
    refine ⟨wb, .beta (.atom rfl) hab (by rw [csubst_substlD hclb γb hclγb]; exact hwb), ?_⟩
    exact valRel6_conv hE (Metalean.TypeEq.instCongr .nil ha₀ hBB) hrw
end

end EraseProof.Partial
