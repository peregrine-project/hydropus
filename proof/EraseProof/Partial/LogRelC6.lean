import EraseProof.Partial.CostN6
import EraseProof.Partial.LogRel6
import EraseProof.Partial.ScopeRun6

/-!
# Instantiation of literals

`instL_lit`: the iterated instantiation `instL γ` of `LogRel6.lean` leaves a literal unchanged.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
variable (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) (σ : EvalEnv)
  (C : Lean.Expr → Lean.Expr → Prop) (L : GlobalDeclarations)

/-- **The value relation over the cost-indexed semantics** (step-indexed; CertiRocq's
`preord_val`). Step `0` relates everything; an erased type relates everything. -/
def ValRelC6 : Nat → Metalean.Expr ζ lps.length 0 → Lean.Expr → LBTerm → Prop
  | 0, _, _, _ => True
  | k + 1, T, v, vb =>
    ¬ ErasedTy E lps T →
      (∀ (A : Metalean.Expr ζ lps.length 0) (Bd : Metalean.Expr ζ lps.length 1),
        (T = .forallE A Bd ∨ E[.nil] ⊢ T ≡ .forallE A Bd typ) →
        ∀ j, j ≤ k → ∀ (a₀ : Lean.Expr) (a₀' : Metalean.Expr ζ lps.length 0) (a : Lean.Expr)
          (ab : LBTerm), TrM E B lps .nil [] a₀ a₀' → E[.nil] ⊢ a₀' : A →
          StaticOf6 Rule σ C a₀ a → ClosedE6 a₀ → ClosedE6 a → closedn 0 ab = true →
          LBEval defaultFlags L ab ab → ValRelC6 j A a ab →
          ∀ (x : Name) (A' b : Lean.Expr) (bi : BinderInfo), v = .lam x A' b bi →
          ∀ (w : Lean.Expr) (c : Nat), c ≤ j → SrcEvalDC Rule σ C c (b.instantiate1' a) w →
          ∀ (fb ab' : LBTerm), LBEval defaultFlags L fb vb → LBEval defaultFlags L ab' ab →
            ∃ wb, LBEval defaultFlags L (.app fb ab') wb ∧ ValRelC6 (j - c) (Bd.inst a₀') w wb) ∧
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
                E[.nil] ⊢ x₀' : X ∧ ValRelC6 k X x xb)
termination_by k => k

/-- **Related substitutions** over `ValRelC6` (CertiRocq's `preord_env_P`; `EnvRel6`'s entries). -/
def EnvRelC6 (k : Nat) (γs γ : List Lean.Expr) (γb : List LBTerm) : Prop :=
  γs.length = γ.length ∧ γ.length = γb.length ∧
  ∀ (i : Nat) (x₀ x : Lean.Expr) (xb : LBTerm), γs[i]? = some x₀ → γ[i]? = some x →
    γb[i]? = some xb → StaticOf6 Rule σ C x₀ x ∧ ClosedE6 x₀ ∧ ClosedE6 x ∧ closedn 0 xb = true ∧
      LBEval defaultFlags L xb xb ∧
      ∃ (x₀' X : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] x₀ x₀' ∧
        E[.nil] ⊢ x₀' : X ∧ ValRelC6 E B lps Rule σ C L k X x xb

/-- **The motive of the fundamental lemma over the cost-indexed semantics** (CertiRocq's
`preord_exp`): under typed static substitutions and related substitutions at `k`, every run of
the value instance of cost `c ≤ k` is matched by a λ□ run of the λ□ instance, related at `k - c`
and the type of the static instance. -/
def FundC6 {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n)
    (e : Lean.Expr) (tb : LBTerm) : Prop :=
  ∀ (k : Nat) (γs γ : List Lean.Expr) (γb : List LBTerm), EnvTyped6 E B lps Γ Δ γs →
    EnvRelC6 E B lps Rule σ C L k γs γ γb →
    ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs e) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ e) v →
        ∃ vb, LBEval defaultFlags L (substl γb tb) vb ∧
          ValRelC6 E B lps Rule σ C L (k - c) T₀ v vb

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations}

/-- Step `0` relates everything. -/
theorem valRelC6_zero {T : Metalean.Expr ζ lps.length 0} {v : Lean.Expr} {vb : LBTerm} :
    ValRelC6 E B lps Rule σ C L 0 T v vb := by
  rw [ValRelC6]; trivial

/-- An erased static type relates everything. -/
theorem valRelC6_erased {k : Nat} {T : Metalean.Expr ζ lps.length 0} (hT : ErasedTy E lps T)
    {v : Lean.Expr} {vb : LBTerm} : ValRelC6 E B lps Rule σ C L k T v vb := by
  cases k with
  | zero => rw [ValRelC6]; trivial
  | succ k => rw [ValRelC6]; exact fun h => absurd hT h

/-- **Downward closure in the step index** (CertiRocq's `preord_val_monotonic`). -/
theorem valRelC6_mono {k j : Nat} (hjk : j ≤ k) {T : Metalean.Expr ζ lps.length 0}
    {v : Lean.Expr} {vb : LBTerm} (h : ValRelC6 E B lps Rule σ C L k T v vb) :
    ValRelC6 E B lps Rule σ C L j T v vb := by
  induction k generalizing j T v vb with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact h
  | succ k ih =>
    cases j with
    | zero => rw [ValRelC6]; trivial
    | succ j =>
      rw [ValRelC6] at h ⊢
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

/-- **Invariance under conversion of the static type**. -/
theorem valRelC6_conv (hE : EnvWF E) {k : Nat} {T T' : Metalean.Expr ζ lps.length 0}
    (hTT : E[.nil] ⊢ T ≡ T' typ) {v : Lean.Expr} {vb : LBTerm}
    (h : ValRelC6 E B lps Rule σ C L k T v vb) : ValRelC6 E B lps Rule σ C L k T' v vb := by
  cases k with
  | zero => exact valRelC6_zero
  | succ k =>
    rw [ValRelC6] at h ⊢
    intro hT'
    have hT : ¬ ErasedTy E lps T := fun e => hT' (erasedTy_conv hE hTT e)
    obtain ⟨hpi, hind⟩ := h hT
    refine ⟨fun A Bd hc => hpi A Bd (.inr ?_), fun ι η s ls ps is hc => ?_⟩
    · rcases hc with rfl | hc
      · exact hTT
      · exact hTT.trans hc
    rcases hind ι η s ls ps is (hTT.trans hc) with hn | ⟨c, us, cv, iid, xs₀, xs, args, h1, h2,
      h3, h4, h5, h6, ⟨v₀', hv₀, hty⟩, h8⟩
    · exact .inl hn
    exact .inr ⟨c, us, cv, iid, xs₀, xs, args, h1, h2, h3, h4, h5, h6, ⟨v₀', hv₀, hTT.conv hty⟩,
      h8⟩

/-! ## Literals under iterated instantiation -/

/-- **The runs of a term under metadata** cost one more than the runs of the term, when the
rule's conclusions are constant spines. -/
theorem srcEvalDC_mdata_inv (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {c : Nat} {d : MData} {e v : Lean.Expr} (h : SrcEvalDC Rule σ C c (.mdata d e) v) :
    ∃ c', c = c' + 1 ∧ SrcEvalDC Rule σ C c' e v := by
  generalize hx : Lean.Expr.mdata d e = x at h
  cases h with
  | mdata h => cases hx; exact ⟨_, rfl, h⟩
  | atom ha => subst hx; simp [SrcAtom] at ha
  | head hr _ =>
    obtain ⟨c, us, hc⟩ := hhc _ _ _ hr
    subst hx
    simp [Lean.Expr.getAppFn] at hc
  | beta | appCong | zeta | delta | constAtom | proj | projProp | lit => cases hx
  | deltaRec | eta | ctor | casesIota | casesLitZero | casesLitSucc | casesProof | recIota
  | recIotaMut | recIotaNested => exact absurd hx.symm (mkAppN_const_ne_mdata _)
  | quotMk => exact absurd hx.symm (mkAppN_const_ne_mdata _)
  | quotLift => exact absurd hx.symm (mkAppN_const_ne_mdata _)

/-- **The `fvar` case**: a free variable has no closed translation. -/
theorem fundC6_fvar {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : FVarId} : FundC6 E B lps Rule σ C L Γ Δ (.fvar x) (.fvar x) := by
  intro k γs γ γb _ _ t₀ T₀ ht
  rw [instL_fvar] at ht
  generalize hx : Lean.Expr.fvar x = e' at ht
  cases ht with
  | fvar h => cases hx; simp [MLCtx.findF] at h
  | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | _ => cases hx

/-- **The `bvar` case** (CertiRocq's `preord_exp_var_compat`): the value instance is a related
value, whose runs are fixed points (`hval`); the relation moves down to `k - c`
(`valRelC6_mono`) and to the static instance's type (`valRelC6_conv`). -/
theorem fundC6_bvar (hE : EnvWF E)
    (hval : ∀ x₀ x w, SrcEvalD Rule σ C x₀ x → SrcEvalD Rule σ C x w → w = x)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {i : Nat} :
    FundC6 E B lps Rule σ C L Γ Δ (.bvar i) (.bvar i) := by
  intro k γs γ γb _ hR t₀ T₀ ht hty v c _ hv
  by_cases hi : i < γs.length
  · obtain ⟨hl1, hl2, hR⟩ := hR
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, γs[i]? = some x₀ := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨x, hx⟩ : ∃ x, γ[i]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨xb, hxb⟩ : ∃ xb, γb[i]? = some xb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have mem_of {α : Type} {l : List α} {Q : α → Prop} (h : ∀ j y, l[j]? = some y → Q y) :
        ∀ y ∈ l, Q y := fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact h j _ (List.getElem?_eq_getElem hj)
    have hcl : ∀ y ∈ γ, ClosedE6 y := mem_of fun j y hy => by
      have hj := (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hR j y₀ y yb hy₀ hy hyb).2.2.1
    have hcl₀ : ∀ y ∈ γs, ClosedE6 y := mem_of fun j y hy => by
      have hj := (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hR j y y₁ yb hy hy₁ hyb).2.1
    have hclb : ∀ y ∈ γb, closedn 0 y = true := mem_of fun j y hy => by
      have hj := (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hR j y₀ y₁ y hy₀ hy₁ hy).2.2.2.1
    obtain ⟨hrun, -, -, -, hself, x₀', X, htr, htyX, hrel⟩ := hR i x₀ x xb hx₀ hx hxb
    rw [instL_bvar hcl₀ hx₀] at ht
    rw [instL_bvar hcl hx] at hv
    rw [substl_bvar hclb hxb]
    obtain rfl : v = x := by
      cases hrun with
      | mk hrun' _ _ => exact hval _ x v hrun' hv.toD
    have hd := SimCases.trM_defeq hE htr ht htyX hty
    have hXT : E[.nil] ⊢ X ≡ T₀ typ := Metalean.Defeq.uniqTy hE .nil hd.right hty
    exact ⟨xb, hself, valRelC6_mono (Nat.sub_le k c) (valRelC6_conv hE hXT hrel)⟩
  · rw [instL_bvar_ge (by omega)] at ht
    generalize hx : Lean.Expr.bvar (i - γs.length) = e' at ht
    cases ht with
    | bvar h => cases hx; simp [MLCtx.findB] at h
    | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | _ => cases hx

/-- **The `mdata` case**: the translation and the runs pass through the metadata, the run of the
term costing one less. -/
theorem fundC6_mdata (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {d : MData}
    {e : Lean.Expr} {tb : LBTerm} (ih : FundC6 E B lps Rule σ C L Γ Δ e tb) :
    FundC6 E B lps Rule σ C L Γ Δ (.mdata d e) tb := by
  intro k γs γ γb hT hR t₀ T₀ ht hty v c hc hv
  rw [instL_mdata] at ht hv
  obtain ⟨c', rfl, hv'⟩ := srcEvalDC_mdata_inv hhc hv
  obtain ⟨vb, h1, h2⟩ := ih k γs γ γb hT hR t₀ T₀ (Steps.trM_mdata_inv ht) hty v c' (by omega) hv'
  exact ⟨vb, h1, valRelC6_mono (by omega) h2⟩

/-- **The `lam` case** (CertiRocq's `preord_exp_fun_compat`), relative to `hext` (typed static
substitutions extend under the binder, as for `fund6_lam`). The value is the λ itself, the λ□
value the λ□ λ; the function clause: the body's run at the argument value is the body's motive at
the extended substitutions (`inst_instLd`) and the index `j` of the argument, the static body is
typed by `TrM.inst`, the λ□ β-step by `csubst_substlD`, and the codomain moves by Π-injectivity.
Unlike `fund6_lam`, no fixed-point hypothesis on values is used: the clause gives the body's run
at the argument value directly. -/
theorem fundC6_lam (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {A' : Metalean.Expr ζ lps.length n}
    {b' : LBTerm}
    (hext : ∀ (γs : List Lean.Expr) (a₀ : Lean.Expr) (a₀' tA : Metalean.Expr ζ lps.length 0),
      EnvTyped6 E B lps Γ Δ γs → TrM E B lps .nil [] (instL γs A) tA →
      TrM E B lps .nil [] a₀ a₀' → E[.nil] ⊢ a₀' : tA →
      EnvTyped6 E B lps (Γ.snoc A') (Δ.pushLam none) (a₀ :: γs))
    (ihb : FundC6 E B lps Rule σ C L (Γ.snoc A') (Δ.pushLam none) b b') :
    FundC6 E B lps Rule σ C L Γ Δ (.lam x A b bi) (.lambda (binderNameOf x) b') := by
  intro k γs γ γb hT hR t₀ T₀ ht hty v c hck hv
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
    (show SrcAtom (.lam x (instLd 0 γ A) (instLd 1 γ b) bi) from trivial) hv.toD
  obtain ⟨tA, tb, rfl, htA, htb⟩ := Steps.trM_lam_inv ht
  obtain ⟨TB, -, htbT, hT0⟩ := Metalean.Defeq.lam_inv hty
  refine ⟨.lambda (binderNameOf x) (substlD 1 γb b'), by rw [substl_lambda]; exact .atom rfl, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = k - c := ⟨_, rfl⟩
  rw [← hm]
  cases m with
  | zero => exact valRelC6_zero
  | succ k' =>
    rw [ValRelC6]
    intro _
    refine ⟨fun A₁ Bd hc j hj a₀ a₀' a ab htra htya hst hcl₀ hcl hclb hab hrel x' A'' b'' bi' heq
      w c' hc' hbody fb ab' hfb hab' => ?_,
      fun ι η s ls ps is hc =>
        absurd (hT0.symm.trans hc) (EraseProof.TypeEq.forallE_ne_ind hE .nil)⟩
    have hpiEq : E[.nil] ⊢ Metalean.Expr.forallE tA TB ≡ .forallE A₁ Bd typ := by
      rcases hc with h | h
      · exact h ▸ hT0.symm
      · exact hT0.symm.trans h
    obtain ⟨hAA, hBB, -⟩ := Metalean.TypeEq.forallE_inj hE .nil hpiEq
    have ha₀ : E[.nil] ⊢ a₀' : tA := hAA.symm.conv htya
    simp only [Lean.Expr.lam.injEq] at heq
    obtain ⟨-, -, rfl, -⟩ := heq
    rw [inst_instLd hcl γ hclγ b] at hbody
    obtain ⟨tbi, htbi, hdi⟩ := TrM.inst hE .nil henv.metaOrderOK htb htra ha₀ htbT
    rw [inst_instLd hcl₀ γs hclγs b] at htbi
    have hT' := hext γs a₀ a₀' tA hT htA htra ha₀
    have hR' : EnvRelC6 E B lps Rule σ C L j (a₀ :: γs) (a :: γ) (ab :: γb) := by
      refine ⟨by simp [hl1], by simp [hl2], fun i y₀ y yb h₀ h₁ h₂ => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h₀ h₁ h₂
        subst h₀ h₁ h₂
        exact ⟨hst, hcl₀, hcl, hclb, hab, a₀', A₁, htra, htya, hrel⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at h₀ h₁ h₂
        obtain ⟨r1, r2, r3, r4, r5, y₀', Y, r6, r7, r8⟩ := hRe i y₀ y yb h₀ h₁ h₂
        exact ⟨r1, r2, r3, r4, r5, y₀', Y, r6, r7, valRelC6_mono (by omega) r8⟩
    obtain ⟨wb, hwb, hrw⟩ := ihb j (a₀ :: γs) (a :: γ) (ab :: γb) hT' hR' tbi (TB.inst a₀') htbi
      hdi.left w c' hc' hbody
    refine ⟨wb, .beta hfb hab' (by rw [csubst_substlD hclb γb hclγb]; exact hwb), ?_⟩
    exact valRelC6_conv hE (Metalean.TypeEq.instCongr .nil ha₀ hBB) hrw

/-- **The `box` case**, relative to `hsubE`: the static instance of an erasable term under typed
static substitutions has an erased type (`IsErasable` is stable under the substitution lemma of
`TrM`; missing, A35). The λ□ value is `□`, related at an erased type. Counterpart: the
`isErasable` case of MetaRocq's `erases_correct` (`MR E/ErasureCorrectness.v`). -/
theorem fundC6_box
    (hsubE : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      (e : Lean.Expr) (γs : List Lean.Expr) (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      ErasableS E B lps Γ Δ e → EnvTyped6 E B lps Γ Δ γs →
      TrM E B lps .nil [] (instL γs e) t₀ → E[.nil] ⊢ t₀ : T₀ → ErasedTy E lps T₀)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    (her : ErasableS E B lps Γ Δ e) : FundC6 E B lps Rule σ C L Γ Δ e .box := by
  intro k γs γ γb hT _ t₀ T₀ ht hty v c _ _
  refine ⟨.box, ?_, valRelC6_erased (hsubE e γs t₀ T₀ her hT ht hty)⟩
  rw [substl_closed0 (t := .box) rfl γb]
  exact .atom rfl

theorem instL_lit {l : Literal} : ∀ γ : List Lean.Expr, instL γ (.lit l) = .lit l
  | [] => rfl
  | _ :: γ => instL_lit γ

/-- A constant spine is not a literal. -/
theorem mkAppN_const_ne_lit {c : Name} {us : List Level} (as : List Lean.Expr) {l : Literal} :
    mkAppN (.const c us) as.toArray ≠ .lit l := fun he => by
  have := congrArg Lean.Expr.getAppFn he
  rw [SrcDefeq.getAppFn_mkAppN_const] at this
  cases this

/-- **A literal runs only to itself**, when the rule's conclusions are constant spines. -/
theorem srcEvalDC_lit_inv (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {c : Nat} {l : Literal} {v : Lean.Expr} (h : SrcEvalDC Rule σ C c (.lit l) v) : v = .lit l := by
  generalize hx : Lean.Expr.lit l = x at h
  cases h with
  | lit => cases hx; rfl
  | atom ha => subst hx; simp [SrcAtom] at ha
  | head hr _ =>
    obtain ⟨c, us, hc⟩ := hhc _ _ _ hr
    subst hx
    simp [Lean.Expr.getAppFn] at hc
  | beta | appCong | zeta | delta | constAtom | proj | projProp | mdata => cases hx
  | deltaRec | eta | ctor | casesIota | casesLitZero | casesLitSucc | casesProof | recIota
  | recIotaMut | recIotaNested => exact absurd hx.symm (mkAppN_const_ne_lit _)
  | quotMk => exact absurd hx.symm (mkAppN_const_ne_lit _)
  | quotLift => exact absurd hx.symm (mkAppN_const_ne_lit _)

/-- **The `litZero` case**: the literal runs to itself, its erasure `Nat.zero`'s λ□ constructor
runs to itself when the λ□ environment holds it (`hL0`); the function clause is vacuous (the value
is no λ), the inductive clause holds by the literal disjunct with `Erases.litZero`. Counterpart:
`eval_construct` with no arguments in MetaRocq's `erases_correct`. -/
theorem fundC6_litZero (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {iid : InductiveId} (hiid : IndIdOf σ ``Nat = some iid)
    (hL0 : lbAtom defaultFlags L (.construct iid 0 []) = true) :
    FundC6 E B lps Rule σ C L Γ Δ (.lit (.natVal 0)) (.construct iid 0 []) := by
  intro k γs γ γb _ _ t₀ T₀ _ _ v c _ hv
  rw [instL_lit] at hv
  obtain rfl := srcEvalDC_lit_inv hhc hv
  have hev : LBEval defaultFlags L (substl γb (.construct iid 0 [])) (.construct iid 0 []) := by
    rw [substl_closed0 (t := .construct iid 0 []) rfl γb]
    exact .atom hL0
  refine ⟨.construct iid 0 [], hev, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = k - c := ⟨_, rfl⟩
  rw [← hm]
  cases m with
  | zero => exact valRelC6_zero
  | succ m =>
    rw [ValRelC6]
    intro _
    refine ⟨fun A₁ Bd hc j hj a₀ a₀' a ab htra htya hst hcl₀ hcl hclb hab hrel x' A'' b'' bi' heq =>
      ?_, fun ι η s ls ps is hc => .inl ⟨.inr ⟨0, rfl⟩, .litZero hiid⟩⟩
    cases heq

theorem instLd_letE {d : Nat} {x : Name} {nd : Bool} :
    ∀ (γ : List Lean.Expr) (T v b : Lean.Expr),
      instLd d γ (.letE x T v b nd) =
        .letE x (instLd d γ T) (instLd d γ v) (instLd (d + 1) γ b) nd
  | [], _, _, _ => rfl
  | a :: γ, T, v, b =>
    instLd_letE γ (T.instantiate1' a d) (v.instantiate1' a d) (b.instantiate1' a (d + 1))

/-- A constant spine is not a `let`. -/
theorem mkAppN_const_ne_letE {c : Name} {us : List Level} (as : List Lean.Expr) {x : Name}
    {T v b : Lean.Expr} {nd : Bool} : mkAppN (.const c us) as.toArray ≠ .letE x T v b nd :=
  fun he => by
    have := congrArg Lean.Expr.getAppFn he
    rw [SrcDefeq.getAppFn_mkAppN_const] at this
    cases this

/-- **The runs of a `let`** are ζ-steps: the value's run and the body's at the value, the cost
one more than the sum (when the rule's conclusions are constant spines). -/
theorem srcEvalDC_letE_inv (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {c : Nat} {x : Name} {T v b w : Lean.Expr} {nd : Bool}
    (h : SrcEvalDC Rule σ C c (.letE x T v b nd) w) :
    ∃ c1 c2 v', c = c1 + c2 + 1 ∧ SrcEvalDC Rule σ C c1 v v' ∧
      SrcEvalDC Rule σ C c2 (b.instantiate1' v') w := by
  generalize hx : Lean.Expr.letE x T v b nd = e at h
  cases h with
  | zeta h1 h2 => cases hx; exact ⟨_, _, _, rfl, h1, h2⟩
  | atom ha => subst hx; simp [SrcAtom] at ha
  | head hr _ =>
    obtain ⟨c, us, hc⟩ := hhc _ _ _ hr
    subst hx
    simp [Lean.Expr.getAppFn] at hc
  | beta | appCong | delta | constAtom | proj | projProp | lit | mdata => cases hx
  | deltaRec | eta | ctor | casesIota | casesLitZero | casesLitSucc | casesProof | recIota
  | recIotaMut | recIotaNested => exact absurd hx.symm (mkAppN_const_ne_letE _)
  | quotMk => exact absurd hx.symm (mkAppN_const_ne_letE _)
  | quotLift => exact absurd hx.symm (mkAppN_const_ne_letE _)

theorem substl_letIn {na : BinderName} :
    ∀ (ts : List LBTerm) (v b : LBTerm),
      substl ts (.letIn na v b) = .letIn na (substl ts v) (substlD 1 ts b)
  | [], _, _ => rfl
  | u :: ts, v, b => substl_letIn ts (csubst u 0 v) (csubst u 1 b)

/-- **The `letE` case** (CertiRocq's `preord_exp_letapp_compat` for a value binding), relative to
`hextL` (typed static substitutions extend by the static instance of the value at the `let`
local: the `let` form of `hext`) and to the closedness of the values of the value's closed
instances and of its λ□ values (`hclvL`, `hlbcL`; its static instances are closed by
`trM_closed`). The value's run gives a related value at `k - c₁`
(`ihv`), which extends the substitutions at `k - c₁ - 1`; the body's run is the body's motive at
the extended substitutions (`inst_instLd`), its static instance typed by `TrM.inst_let` and
Metalean's `letE_inv`, the λ□ ζ-step by `csubst_substlD`. -/
theorem fundC6_letE (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {T v b : Lean.Expr} {nd : Bool} {v₀ : Metalean.Expr ζ lps.length n}
    {v' b' : LBTerm}
    (hextL : ∀ γs : List Lean.Expr, EnvTyped6 E B lps Γ Δ γs →
      EnvTyped6 E B lps Γ ((none, .vlet v₀) :: Δ) (instL γs v :: γs))
    (hclvL : ∀ (γ : List Lean.Expr) (y : Lean.Expr), LBnd 0 (instL γ v) →
      SrcEvalD Rule σ C (instL γ v) y → ClosedE6 y)
    (hlbcL : ∀ (γb : List LBTerm) (yb : LBTerm), γb.length = Δ.length →
      (∀ u ∈ γb, closedn 0 u = true) → LBEval defaultFlags L (substl γb v') yb →
      closedn 0 yb = true)
    (ihv : FundC6 E B lps Rule σ C L Γ Δ v v')
    (ihb : FundC6 E B lps Rule σ C L Γ ((none, .vlet v₀) :: Δ) b b') :
    FundC6 E B lps Rule σ C L Γ Δ (.letE x T v b nd) (.letIn (binderNameOf x) v' b') := by
  intro k γs γ γb hT hR t₀ T₀ ht hty w c hck hw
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
  rw [instL_eq_instLd, instLd_letE] at ht hw
  obtain ⟨c1, c2, val', rfl, h1, h2⟩ := srcEvalDC_letE_inv hhc hw
  obtain ⟨T', v'', b'', rfl, -, hv'', hb''⟩ := Steps.trM_letE_inv ht
  obtain ⟨r, -, hvty, hbty, hTr⟩ := Metalean.Defeq.letE_inv hty
  rw [Metalean.Expr.inst_wk] at hbty
  obtain ⟨vvb, hvev, hvrel⟩ :=
    ihv k γs γ γb hT ⟨hl1, hl2, hRe⟩ v'' T' hv'' hvty val' c1 (by omega) h1
  have hcla₀ : ClosedE6 (instL γs v) := trM_closed (e := instL γs v) hv''
  have hγv : LBnd 0 (instL γ v) := by
    have h0 := lbnd_of_instL γs v (closed_lbnd hcla₀)
    rw [hl1] at h0
    exact lbnd_instL γ v (fun y hy => closed_lbnd (hclγ y hy)) h0
  have hclval : ClosedE6 val' := hclvL γ val' hγv h1.toD
  have hclvvb : closedn 0 vvb = true := hlbcL γb vvb (by have := hT.1; omega) hclγb hvev
  rw [inst_instLd hclval γ hclγ b] at h2
  obtain ⟨tbi, htbi, hdi⟩ := TrM.inst_let hE .nil henv.metaOrderOK hb'' hv'' hbty
  rw [← instL_eq_instLd, inst_instLd hcla₀ γs hclγs b] at htbi
  have hT' := hextL γs hT
  have hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
      StaticOf6 Rule σ C x₀ x := fun i x₀ x hx₀ hx => by
    have hi := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨xb, hxb⟩ : ∃ xb, γb[i]? = some xb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact (hRe i x₀ x xb hx₀ hx hxb).1
  have hR' : EnvRelC6 E B lps Rule σ C L (k - c1 - 1) (instL γs v :: γs) (val' :: γ)
      (vvb :: γb) := by
    refine ⟨by simp [hl1], by simp [hl2], fun i y₀ y yb h₀ h₁ h₂ => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h₀ h₁ h₂
      subst h₀ h₁ h₂
      exact ⟨StaticOf6.mk (e := v) h1.toD hl1 hlink, hcla₀, hclval, hclvvb,
        RecEval.LBEval.self hvev, v'', T', hv'', hvty, valRelC6_mono (by omega) hvrel⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at h₀ h₁ h₂
      obtain ⟨r1, r2, r3, r4, r5, y₀', Y, r6, r7, r8⟩ := hRe i y₀ y yb h₀ h₁ h₂
      exact ⟨r1, r2, r3, r4, r5, y₀', Y, r6, r7, valRelC6_mono (by omega) r8⟩
  obtain ⟨wb, hwb, hrw⟩ := ihb (k - c1 - 1) (instL γs v :: γs) (val' :: γ) (vvb :: γb) hT' hR'
    tbi r htbi hdi.left w c2 (by omega) h2
  rw [substl_letIn]
  refine ⟨wb, .zeta hvev (by rw [csubst_substlD hclvvb γb hclγb]; exact hwb), ?_⟩
  have hidx : k - c1 - 1 - c2 = k - (c1 + c2 + 1) := by omega
  rw [hidx] at hrw
  exact valRelC6_conv hE hTr.symm hrw

/-- The λ□ unary numeral of `k` over the inductive `iid` (`Nat`): the erasure of the literal `k`
(`Erases.litZero`, `Erases.litSucc`). -/
def lbNum (iid : InductiveId) : Nat → LBTerm
  | 0 => .construct iid 0 []
  | k + 1 => .app (.construct iid 1 []) (lbNum iid k)

theorem lbNum_closed (iid : InductiveId) : ∀ k, closedn 0 (lbNum iid k) = true
  | 0 => rfl
  | k + 1 => by simp only [lbNum, closedn, Bool.and_eq_true]; exact ⟨rfl, lbNum_closed iid k⟩

/-- **The erasures of a literal that is not erasable are its numeral.** -/
theorem erases_lit_num {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {iid : InductiveId} (hiid : IndIdOf σ ``Nat = some iid)
    (hnb : ∀ k, ¬ ErasableS E B lps Γ Δ (.lit (.natVal k))) :
    ∀ (k : Nat) {t : LBTerm}, Erases E B lps σ Γ Δ (.lit (.natVal k)) t → t = lbNum iid k := by
  intro k
  induction k with
  | zero =>
    intro t h
    generalize hx : Lean.Expr.lit (.natVal 0) = x at h
    cases h with
    | litZero hi => cases hx; rw [hiid] at hi; cases hi; rfl
    | box hb => subst hx; exact absurd hb (hnb 0)
    | _ => first | cases hx | exact absurd hx.symm (mkAppN_const_ne_lit _)
  | succ k ih =>
    intro t h
    generalize hx : Lean.Expr.lit (.natVal (k + 1)) = x at h
    cases h with
    | litSucc hi h' => cases hx; rw [hiid] at hi; cases hi; rw [ih h']; rfl
    | box hb => subst hx; exact absurd hb (hnb (k + 1))
    | _ => first | cases hx | exact absurd hx.symm (mkAppN_const_ne_lit _)

/-- The numeral is an erasure of the literal in the closed context. -/
theorem erases_num_nil {iid : InductiveId} (hiid : IndIdOf σ ``Nat = some iid) :
    ∀ k, Erases E B lps σ .nil [] (.lit (.natVal k)) (lbNum iid k)
  | 0 => .litZero hiid
  | k + 1 => .litSucc hiid (erases_num_nil hiid k)

/-- **A numeral runs to itself** when the λ□ environment holds `Nat`'s constructors. -/
theorem lbEval_num {iid : InductiveId} (hL0 : lbAtom defaultFlags L (.construct iid 0 []) = true)
    {m : MutualInductiveBody} {i : OneInductiveBody} {cd : ConstructorBody}
    (hL1 : lookupCtor L iid 1 = some (m, i, cd)) (hpos : 0 < m.npars + cd.nargs) :
    ∀ k, LBEval defaultFlags L (lbNum iid k) (lbNum iid k)
  | 0 => .atom hL0
  | k + 1 => by
    have h1 : lbAtom defaultFlags L (.construct iid 1 []) = true := by
      simp only [lbAtom, hL1]; rfl
    exact LBEval.construct (args := []) rfl hL1 (.atom h1) hpos (lbEval_num hL0 hL1 hpos k)

/-- **The literal cases** (`litZero` and `litSucc` at once): relative to `hnb` (a `Nat` literal is
not erasable: its type is `Nat`, neither an arity nor a proposition) and to the λ□ environment
holding `Nat`'s constructors (`hL0`, `hL1`, `hpos`, decidable). The erasure is the numeral
(`erases_lit_num`), which runs to itself (`lbEval_num`); the function clause is vacuous at a
literal, the inductive clause holds by the literal disjunct with `erases_num_nil`. -/
theorem fundC6_lit (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {iid : InductiveId} (hiid : IndIdOf σ ``Nat = some iid)
    (hnb : ∀ k, ¬ ErasableS E B lps Γ Δ (.lit (.natVal k)))
    (hL0 : lbAtom defaultFlags L (.construct iid 0 []) = true)
    {m : MutualInductiveBody} {i : OneInductiveBody} {cd : ConstructorBody}
    (hL1 : lookupCtor L iid 1 = some (m, i, cd)) (hpos : 0 < m.npars + cd.nargs)
    {k : Nat} {t : LBTerm} (her : Erases E B lps σ Γ Δ (.lit (.natVal k)) t) :
    FundC6 E B lps Rule σ C L Γ Δ (.lit (.natVal k)) t := by
  obtain rfl := erases_lit_num hiid hnb k her
  intro k' γs γ γb _ _ t₀ T₀ _ _ v c _ hv
  rw [instL_lit] at hv
  obtain rfl := srcEvalDC_lit_inv hhc hv
  have hev : LBEval defaultFlags L (substl γb (lbNum iid k)) (lbNum iid k) := by
    rw [substl_closed0 (lbNum_closed iid k) γb]
    exact lbEval_num hL0 hL1 hpos k
  refine ⟨_, hev, ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, j = k' - c := ⟨_, rfl⟩
  rw [← hj]
  cases j with
  | zero => exact valRelC6_zero
  | succ j =>
    rw [ValRelC6]
    intro _
    refine ⟨fun A₁ Bd hc j' hj' a₀ a₀' a ab htra htya hst hcl₀ hcl hclb hab hrel x' A'' b'' bi'
      heq => ?_, fun ι η s ls ps is hc => .inl ⟨.inr ⟨k, rfl⟩, erases_num_nil hiid k⟩⟩
    cases heq

/-- A context of bound locals only has no fix variable. -/
theorem findFix_of_none {ℓ n : Nat} : ∀ {Δ : MLCtx ζ ℓ n} {x : FVarId},
    (∀ d ∈ Δ, d.1 = none) → Δ.findFix x = none
  | [], _, _ => rfl
  | (some y, d) :: Δ, x, h => by
    have := h (some y, d) List.mem_cons_self
    simp at this
  | (none, _) :: Δ, x, h => by
    simp only [MLCtx.findFix]
    exact findFix_of_none fun d hd => h d (List.mem_cons_of_mem _ hd)

/-- **The `fixVar` case is vacuous**: typed static substitutions (`EnvTyped6`) have no fix
variable in their context, and a fix variable's erasure needs one (`Δ.findFix x`). -/
theorem fundC6_fixVar {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {c : Name} {us : List Level} {x : FVarId} {t : Metalean.Expr ζ lps.length n}
    (hfix : Δ.findFix x = some t) : FundC6 E B lps Rule σ C L Γ Δ (.const c us) (.fvar x) := by
  intro k γs γ γb hT
  rw [findFix_of_none hT.2.1] at hfix
  cases hfix

/-- **The β case of the fundamental lemma** (CertiRocq's `preord_exp_app_compat`): the fundamental
lemma's conclusion for the function `f` and the argument `a` under the substitutions
`γs`, `γ`, `γb` (`hf`, `ha`) gives it for a β run of the application, of cost
`c₁ + c₂ + c₃ + 1 ≤ k`, at `k` minus the cost. The other hypotheses are the open steps listed in
the module docstring. -/
theorem fundC6_beta (hE : EnvWF E)
    {k : Nat} {γs γ : List Lean.Expr} {γb : List LBTerm} {f a : Lean.Expr} {fb ab : LBTerm}
    (hf : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs f) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ f) v →
        ∃ vb, LBEval defaultFlags L (substl γb fb) vb ∧
          ValRelC6 E B lps Rule σ C L (k - c) T₀ v vb)
    (ha : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs a) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ a) v →
        ∃ vb, LBEval defaultFlags L (substl γb ab) vb ∧
          ValRelC6 E B lps Rule σ C L (k - c) T₀ v vb)
    (hns : ¬ SpecialHead B (instL γs f))
    (hne : ∀ (h' A : Metalean.Expr ζ lps.length 0) (Bd : Metalean.Expr ζ lps.length 1),
      TrM E B lps .nil [] (instL γs f) h' → E[.nil] ⊢ h' : .forallE A Bd →
      ¬ ErasedTy E lps (.forallE A Bd))
    (hlen : γs.length = γ.length)
    (hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
      StaticOf6 Rule σ C x₀ x)
    (hclv : ∀ v, SrcEvalD Rule σ C (instL γ a) v → ClosedE6 v)
    (hlbc : ∀ vb, LBEval defaultFlags L (substl γb ab) vb → closedn 0 vb = true)
    {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀) (hty : E[.nil] ⊢ t₀ : T₀)
    {c1 c2 c3 : Nat} {x : Name} {A' b a' v : Lean.Expr} {bi : BinderInfo}
    (h1 : SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi))
    (h2 : SrcEvalDC Rule σ C c2 (instL γ a) a')
    (h3 : SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) (hk : c1 + c2 + c3 + 1 ≤ k) :
    ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
      ValRelC6 E B lps Rule σ C L (k - (c1 + c2 + c3 + 1)) T₀ v vb := by
  have ht' : TrM E B lps .nil [] (mkAppN (instL γs f) [instL γs a].toArray) t₀ := ht
  obtain ⟨h', as', hh, has, rfl⟩ := CasesWhred.trM_spine_inv hns [instL γs a] ht'
  cases has with
  | cons ha' hnil =>
    cases hnil
    rename_i a₀'
    have hcl : ClosedE6 (instL γs a) := trM_closed ha'
    have hty' : E[.nil] ⊢ Metalean.Expr.app h' a₀' : T₀ := hty
    obtain ⟨A, Bd, hfty, haty, hT⟩ := Metalean.Defeq.app_inv hty'
    obtain ⟨fvb, hfe, hfr⟩ := hf h' (.forallE A Bd) hh hfty _ c1 (by omega) h1
    obtain ⟨avb, hae, har⟩ := ha a₀' A ha' haty a' c2 (by omega) h2
    obtain ⟨k', hk'⟩ : ∃ k', k - c1 = k' + 1 := ⟨k - c1 - 1, by omega⟩
    rw [hk', ValRelC6] at hfr
    obtain ⟨hpic, -⟩ := hfr (hne h' A Bd hh hfty)
    have hcb := hlbc avb hae
    have hlb := RecEval.LBEval.self hae
    obtain ⟨wb, hwe, hwr⟩ := hpic A Bd (.inl rfl) (k - c1 - c2 - 1) (by omega) (instL γs a) a₀' a'
      avb ha' haty (StaticOf6.mk (e := a) h2.toD hlen hlink) hcl (hclv a' h2.toD) hcb hlb
      (valRelC6_mono (by omega) har) x A' b bi rfl v c3 (by omega) h3 _ _ hfe hae
    refine ⟨wb, hwe, ?_⟩
    have hidx : k - c1 - c2 - 1 - c3 = k - (c1 + c2 + c3 + 1) := by omega
    rw [hidx] at hwr
    exact valRelC6_conv hE hT.symm hwr

end

end EraseProof.Partial
