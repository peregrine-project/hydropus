import EraseProof.Partial.NoConf7
import EraseProof.Partial.Static8

/-!
# Instantiation of constants

`instL_const7`: the iterated instantiation `instL γ` of `LogRel6.lean` leaves a constant
unchanged.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
variable (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) (σ : EvalEnv)
  (C : Lean.Expr → Lean.Expr → Prop) (L : GlobalDeclarations)

/-- **A neutral value with its λ□ value**: an atom spine or a `PropProj` spine, whose λ□ value is
`□` (the erasure of such a spine evaluates to `□`: `Erases.atomSpine_box`, `Erases.propProj_box`). -/
def NeutralBox7 (v : Lean.Expr) (vb : LBTerm) : Prop :=
  (AtomSpine σ v ∨ PropProj σ v) ∧ vb = .box

/-- **The value relation with neutral values** (step-indexed; CertiRocq's `preord_val`). Step `0`
relates everything. At `k + 1`: either the static type is erased and the λ□ value is `□`, or the
function clause holds at every decomposition of the type as a Π-type (also at an erased type: an
erasable λ may be erased to a λ□ λ), at a type that is not erased the inductive clause, and the
quotient clause: at a quotient type whose head the program binds (also an erased one: an erasure
of a proof need not be `□`, A51), the value is neutral or a `Quot.mk` spine whose element is
related to the λ□ value at the quotient's carrier (the erasure of `Quot.mk α r a` is the erasure
of `a`); Rocq has no counterpart of this clause. Last, the
clause on `Prop` blocks: at an inductive type whose block is in `Prop` the λ□ value is `□`
(MetaRocq's `erases_tConstruct` asks `~~ isPropositional`, so a value of a propositional
inductive is erased by the box rule; attempt A46). -/
def ValRelC7 : Nat → Metalean.Expr ζ lps.length 0 → Lean.Expr → LBTerm → Prop
  | 0, _, _, _ => True
  | k + 1, T, v, vb =>
    (ErasedTy E lps T ∧ vb = .box) ∨
      (∀ (A : Metalean.Expr ζ lps.length 0) (Bd : Metalean.Expr ζ lps.length 1),
        (T = .forallE A Bd ∨ E[.nil] ⊢ T ≡ .forallE A Bd typ) →
        (NeutralBox7 σ v vb ∨ ∃ (x : Name) (A' b : Lean.Expr) (bi : BinderInfo),
          v = .lam x A' b bi) ∧
        ∀ j, j ≤ k → ∀ (a₀ : Lean.Expr) (a₀' : Metalean.Expr ζ lps.length 0) (a : Lean.Expr)
          (ab : LBTerm), TrM E B lps .nil [] a₀ a₀' → E[.nil] ⊢ a₀' : A →
          StaticOfC8 Rule σ C a₀ a → ClosedE6 a₀ → ClosedE6 a → closedn 0 ab = true →
          LBEval defaultFlags L ab ab → ValRelC7 j A a ab →
          ∀ (x : Name) (A' b : Lean.Expr) (bi : BinderInfo), v = .lam x A' b bi →
          ∀ (w : Lean.Expr) (c : Nat), c ≤ j → SrcEvalDC Rule σ C c (b.instantiate1' a) w →
          ∀ (fb ab' : LBTerm), LBEval defaultFlags L fb vb → LBEval defaultFlags L ab' ab →
            ∃ wb, LBEval defaultFlags L (.app fb ab') wb ∧ ValRelC7 (j - c) (Bd.inst a₀') w wb) ∧
      (¬ ErasedTy E lps T → ∀ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
        (ls : Fin ι.nlevels → Metalean.Level lps.length)
        (ps : Fin ι.nparams → Metalean.Expr ζ lps.length 0)
        (is : Fin (ι.nindices s) → Metalean.Expr ζ lps.length 0),
        E[.nil] ⊢ T ≡ .ind η s ls ps is typ →
        (NeutralBox7 σ v vb ∨
          (∃ m, v = .lit (.natVal m)) ∧ Erases E B lps σ .nil [] v vb) ∨
        ∃ (c : Name) (us : List Level) (cv : ConstructorVal) (iid : InductiveId)
          (xs₀ xs : List Lean.Expr) (args : List LBTerm),
          findDecl σ.decls c = some (.ctorInfo cv) ∧ IndIdOf σ cv.induct = some iid ∧
          v = mkAppN (.const c us) xs.toArray ∧ vb = mkApps (.construct iid cv.cidx []) args ∧
          xs₀.length = xs.length ∧ xs.length = args.length ∧
          (∃ v₀', TrM E B lps .nil [] (mkAppN (.const c us) xs₀.toArray) v₀' ∧ E[.nil] ⊢ v₀' : T) ∧
          ∀ (n : Nat) (x₀ x : Lean.Expr) (xb : LBTerm), xs₀[n]? = some x₀ → xs[n]? = some x →
            args[n]? = some xb → StaticOfC8 Rule σ C x₀ x ∧
              ∃ (x₀' X : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] x₀ x₀' ∧
                E[.nil] ⊢ x₀' : X ∧ ValRelC7 k X x xb) ∧
      (∀ (θ : Metalean.Head ζ .quot) (u : Metalean.Level lps.length)
        (α r : Metalean.Expr ζ lps.length 0) (cq : Name) (kq : Metalean.Export.QuotKind),
        B cq = some (.quot θ kq) → E[.nil] ⊢ T ≡ .quot θ u α r typ →
        NeutralBox7 σ v vb ∨
        ∃ (c : Name) (us : List Level) (qv : QuotVal) (α₁ r₁ a₀ a : Lean.Expr)
          (a₀' : Metalean.Expr ζ lps.length 0),
          findDecl σ.decls c = some (.quotInfo qv) ∧ qv.kind = .ctor ∧
          v = mkAppN (.const c us) [α₁, r₁, a].toArray ∧ StaticOfC8 Rule σ C a₀ a ∧
          ClosedE6 a₀ ∧ ClosedE6 a ∧ closedn 0 vb = true ∧ LBEval defaultFlags L vb vb ∧
          TrM E B lps .nil [] a₀ a₀' ∧ E[.nil] ⊢ a₀' : α ∧ ValRelC7 k α a vb) ∧
      (∀ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
        (ls : Fin ι.nlevels → Metalean.Level lps.length)
        (ps : Fin ι.nparams → Metalean.Expr ζ lps.length 0)
        (is : Fin (ι.nindices s) → Metalean.Expr ζ lps.length 0),
        E[.nil] ⊢ T ≡ .ind η s ls ps is typ → (E.get η).block.level = .zero → vb = .box)
termination_by k => k

/-- **Related substitutions** over `ValRelC7` (CertiRocq's `preord_env_P`). -/
def EnvRelC7 (k : Nat) (γs γ : List Lean.Expr) (γb : List LBTerm) : Prop :=
  γs.length = γ.length ∧ γ.length = γb.length ∧
  ∀ (i : Nat) (x₀ x : Lean.Expr) (xb : LBTerm), γs[i]? = some x₀ → γ[i]? = some x →
    γb[i]? = some xb → StaticOfC8 Rule σ C x₀ x ∧ ClosedE6 x₀ ∧ ClosedE6 x ∧ closedn 0 xb = true ∧
      LBEval defaultFlags L xb xb ∧
      ∃ (x₀' X : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] x₀ x₀' ∧
        E[.nil] ⊢ x₀' : X ∧ ValRelC7 E B lps Rule σ C L k X x xb

/-- **The motive of the fundamental lemma over `ValRelC7`** (CertiRocq's `preord_exp`), with the
typed static substitutions up to definitional equality (`EnvTypedD6`), at the steps up to a bound
`K` (the bound of the outer induction of the assembly: the global environment's simulation is
used below the bound, `fundC7_const`). -/
def FundC7 (K : Nat) {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n)
    (e : Lean.Expr) (tb : LBTerm) : Prop :=
  ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm), EnvTypedD6 E B lps Γ Δ γs →
    EnvRelC7 E B lps Rule σ C L k γs γ γb →
    ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs e) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ e) v →
        ∃ vb, LBEval defaultFlags L (substl γb tb) vb ∧
          ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb

/-- **The closed simulation at step `k`** over `ValRelC7`: every typed static instance's erasure
simulates every costed run of the closed term `e`. -/
def SimRelC7 (k : Nat) (e : Lean.Expr) (tb : LBTerm) : Prop :=
  ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] e t₀ → E[.nil] ⊢ t₀ : T₀ →
    ∀ v c, c ≤ k → SrcEvalDC Rule σ C c e v →
      ∃ vb, LBEval defaultFlags L tb vb ∧ ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations} {K : Nat}

/-- Step `0` relates everything. -/
theorem valRelC7_zero {T : Metalean.Expr ζ lps.length 0} {v : Lean.Expr} {vb : LBTerm} :
    ValRelC7 E B lps Rule σ C L 0 T v vb := by
  rw [ValRelC7]; trivial

/-- **At an erased type, `□` is related to every value.** -/
theorem valRelC7_box {k : Nat} {T : Metalean.Expr ζ lps.length 0} (hT : ErasedTy E lps T)
    {v : Lean.Expr} : ValRelC7 E B lps Rule σ C L k T v .box := by
  cases k with
  | zero => rw [ValRelC7]; trivial
  | succ k => rw [ValRelC7]; exact .inl ⟨hT, rfl⟩

/-- **Downward closure in the step index** (CertiRocq's `preord_val_monotonic`). -/
theorem valRelC7_mono {k j : Nat} (hjk : j ≤ k) {T : Metalean.Expr ζ lps.length 0}
    {v : Lean.Expr} {vb : LBTerm} (h : ValRelC7 E B lps Rule σ C L k T v vb) :
    ValRelC7 E B lps Rule σ C L j T v vb := by
  induction k generalizing j T v vb with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact h
  | succ k ih =>
    cases j with
    | zero => rw [ValRelC7]; trivial
    | succ j =>
      rw [ValRelC7] at h ⊢
      rcases h with hb | ⟨hpi, hind, hquot, hprop⟩
      · exact .inl hb
      refine .inr ⟨fun A Bd hc => ⟨(hpi A Bd hc).1, fun j' hj' => (hpi A Bd hc).2 j' (by omega)⟩,
        fun hT ι η s ls ps is hc => ?ind, fun θ u α r cq kq hcq hc => ?quot, hprop⟩
      case quot =>
        rcases hquot θ u α r cq kq hcq hc with hn | ⟨c, us, qv, α₁, r₁, a₀, a, a₀', h1, h2, h3,
          h4, h5, h6, h7, h8, h9, h10, h11⟩
        · exact .inl hn
        · exact .inr ⟨c, us, qv, α₁, r₁, a₀, a, a₀', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
            ih (by omega) h11⟩
      rcases hind hT ι η s ls ps is hc with hn | ⟨c, us, cv, iid, xs₀, xs, args, h1, h2, h3, h4,
        h5, h6, h7, h8⟩
      · exact .inl hn
      refine .inr ⟨c, us, cv, iid, xs₀, xs, args, h1, h2, h3, h4, h5, h6, h7,
        fun n x₀ x xb ha hb hc' => ?_⟩
      obtain ⟨hr, x₀', X, ht, hty, hv⟩ := h8 n x₀ x xb ha hb hc'
      exact ⟨hr, x₀', X, ht, hty, ih (by omega) hv⟩

/-- **Invariance under conversion of the static type**. -/
theorem valRelC7_conv (hE : EnvWF E) {k : Nat} {T T' : Metalean.Expr ζ lps.length 0}
    (hTT : E[.nil] ⊢ T ≡ T' typ) {v : Lean.Expr} {vb : LBTerm}
    (h : ValRelC7 E B lps Rule σ C L k T v vb) : ValRelC7 E B lps Rule σ C L k T' v vb := by
  cases k with
  | zero => exact valRelC7_zero
  | succ k =>
    rw [ValRelC7] at h ⊢
    rcases h with ⟨hT, hb⟩ | ⟨hpi, hind, hquot, hprop⟩
    · exact .inl ⟨erasedTy_conv hE hTT hT, hb⟩
    refine .inr ⟨fun A Bd hc => hpi A Bd (.inr ?_), fun hT' ι η s ls ps is hc => ?_,
      fun θ u α r cq kq hcq hc => ?quot,
      fun ι η s ls ps is hc hz => hprop ι η s ls ps is (hTT.trans hc) hz⟩
    case quot =>
      exact hquot θ u α r cq kq hcq (hTT.trans hc)
    · rcases hc with rfl | hc
      · exact hTT
      · exact hTT.trans hc
    have hT : ¬ ErasedTy E lps T := fun e => hT' (erasedTy_conv hE hTT e)
    rcases hind hT ι η s ls ps is (hTT.trans hc) with hn | ⟨c, us, cv, iid, xs₀, xs, args, h1, h2,
      h3, h4, h5, h6, ⟨v₀', hv₀, hty⟩, h8⟩
    · exact .inl hn
    exact .inr ⟨c, us, cv, iid, xs₀, xs, args, h1, h2, h3, h4, h5, h6, ⟨v₀', hv₀, hTT.conv hty⟩,
      h8⟩

/-- **The application of a term of an erased Π-type has an erased type** (`IsErasable.app`,
uniqueness of types up to conversion). -/
theorem erasedTy_app7 (hE : EnvWF E) {h' a₀' T₀ A : Metalean.Expr ζ lps.length 0}
    {Bd : Metalean.Expr ζ lps.length 1} (hfty : E[.nil] ⊢ h' : .forallE A Bd)
    (her : ErasedTy E lps (.forallE A Bd)) (hty : E[.nil] ⊢ .app h' a₀' : T₀) :
    ErasedTy E lps T₀ := by
  obtain ⟨T', ht', hT'⟩ := IsErasable.app hE .nil ⟨_, hfty, her⟩ hty
  exact erasedTy_conv hE (Metalean.Defeq.uniqTy hE .nil ht' hty) hT'

/-- **The static type of a literal is no Π-type** (it is `Nat`'s inductive type up to conversion,
`OracleInfer.natLitM_typed`, `Defeq.uniqTy`): the function clause is vacuous at a literal. -/
theorem lit_ty_not_pi7 (hE : EnvWF E) {k : Nat} {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil [] (.lit (.natVal k)) t₀) (hty : E[.nil] ⊢ t₀ : T₀)
    {A : Metalean.Expr ζ lps.length 0} {Bd : Metalean.Expr ζ lps.length 1}
    (hc : T₀ = .forallE A Bd ∨ E[.nil] ⊢ T₀ ≡ .forallE A Bd typ) : False := by
  obtain ⟨ηNat, -, rfl⟩ := CasesWhred.trM_lit_inv ht
  have h1 := Metalean.Defeq.uniqTy hE .nil hty (OracleInfer.natLitM_typed ηNat k)
  rcases hc with rfl | h
  · exact EraseProof.TypeEq.forallE_ne_ind hE .nil h1
  · exact EraseProof.TypeEq.forallE_ne_ind hE .nil (h.symm.trans h1)

/-- **The static type of a literal is no quotient type** (`ind_ne_quot7`): the quotient clause
is vacuous at a literal. Counterpart: none (Rocq has no primitive quotients). -/
theorem lit_ty_not_quot7 (hE : EnvWF E) {k : Nat} {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil [] (.lit (.natVal k)) t₀) (hty : E[.nil] ⊢ t₀ : T₀)
    {θ : Metalean.Head ζ .quot} {u : Metalean.Level lps.length}
    {α r : Metalean.Expr ζ lps.length 0} (hc : E[.nil] ⊢ T₀ ≡ .quot θ u α r typ) : False := by
  obtain ⟨ηNat, -, rfl⟩ := CasesWhred.trM_lit_inv ht
  have h1 := Metalean.Defeq.uniqTy hE .nil hty (OracleInfer.natLitM_typed ηNat k)
  exact ind_ne_quot7 hE .nil (h1.symm.trans hc)

/-- **The static type of a literal is no inductive type of a `Prop` block** (`ind_head_eq7`: its
head is `Nat`'s, whose level is not zero, `hlev`): the clause on `Prop` blocks is vacuous at a
literal. Counterpart: MetaRocq erases a primitive or constructor value of a non-propositional
inductive by its own rule (`erases_tConstruct`, `MR E/Extract.v`). -/
theorem lit_ty_not_propInd7 (hE : EnvWF E)
    (hlev : ∀ ηNat : Metalean.Head ζ (.inductive natSig), B ``Nat = some (.ind ηNat 0) →
      (E.get ηNat).block.level{(![] : Fin natSig.nlevels → Metalean.Level lps.length)} ≠
        Metalean.Level.zero)
    {k : Nat} {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil [] (.lit (.natVal k)) t₀) (hty : E[.nil] ⊢ t₀ : T₀)
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Metalean.Level lps.length}
    {ps : Fin ι.nparams → Metalean.Expr ζ lps.length 0}
    {is : Fin (ι.nindices s) → Metalean.Expr ζ lps.length 0}
    (hc : E[.nil] ⊢ T₀ ≡ .ind η s ls ps is typ) (hz : (E.get η).block.level = .zero) : False := by
  obtain ⟨ηNat, hB, rfl⟩ := CasesWhred.trM_lit_inv ht
  have h1 := Metalean.Defeq.uniqTy hE .nil hty (OracleInfer.natLitM_typed ηNat k)
  have hh := ind_head_eq7 hE .nil (h1.symm.trans hc)
  cases hh
  exact hlev ηNat hB (by rw [hz]; rfl)

/-! ## The cases of `FundCD7` over `ValRelC7` -/

/-- **The `fvar` case**: a free variable has no closed translation. -/
theorem fundC7_fvar {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : FVarId} : FundC7 E B lps Rule σ C L K Γ Δ (.fvar x) (.fvar x) := by
  intro k hkK γs γ γb _ _ t₀ T₀ ht
  rw [instL_fvar] at ht
  generalize hx : Lean.Expr.fvar x = e' at ht
  cases ht with
  | fvar h => cases hx; simp [MLCtx.findF] at h
  | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | _ => cases hx

/-- **The `bvar` case** (CertiRocq's `preord_exp_var_compat`): the value instance is a related
value, whose runs are fixed points (`hval`); the relation moves down to `k - c`
(`valRelC7_mono`) and to the static instance's type (`valRelC7_conv`). -/
theorem fundC7_bvar (hE : EnvWF E)
    (hval : ∀ x₀ x w, SrcEvalD Rule σ C x₀ x → SrcEvalD Rule σ C x w → w = x)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {i : Nat} :
    FundC7 E B lps Rule σ C L K Γ Δ (.bvar i) (.bvar i) := by
  intro k hkK γs γ γb _ hR t₀ T₀ ht hty v c _ hv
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
    exact ⟨xb, hself, valRelC7_mono (Nat.sub_le k c) (valRelC7_conv hE hXT hrel)⟩
  · rw [instL_bvar_ge (by omega)] at ht
    generalize hx : Lean.Expr.bvar (i - γs.length) = e' at ht
    cases ht with
    | bvar h => cases hx; simp [MLCtx.findB] at h
    | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | _ => cases hx

/-- **The `mdata` case**: the translation and the runs pass through the metadata, the run of the
term costing one less. -/
theorem fundC7_mdata (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {d : MData}
    {e : Lean.Expr} {tb : LBTerm} (ih : FundC7 E B lps Rule σ C L K Γ Δ e tb) :
    FundC7 E B lps Rule σ C L K Γ Δ (.mdata d e) tb := by
  intro k hkK γs γ γb hT hR t₀ T₀ ht hty v c hc hv
  rw [instL_mdata] at ht hv
  obtain ⟨c', rfl, hv'⟩ := srcEvalDC_mdata_inv hhc hv
  obtain ⟨vb, h1, h2⟩ := ih k hkK γs γ γb hT hR t₀ T₀ (Steps.trM_mdata_inv ht) hty v c' (by omega) hv'
  exact ⟨vb, h1, valRelC7_mono (by omega) h2⟩

/-- **The `lam` case** (CertiRocq's `preord_exp_fun_compat`), relative to `hext` (typed static
substitutions extend under the binder, as for `fund6_lam`). The value is the λ itself, the λ□
value the λ□ λ; the function clause: the body's run at the argument value is the body's motive at
the extended substitutions (`inst_instLd`) and the index `j` of the argument, the static body is
typed by `TrM.inst`, the λ□ β-step by `csubst_substlD`, and the codomain moves by Π-injectivity.
Unlike `fund6_lam`, no fixed-point hypothesis on values is used: the clause gives the body's run
at the argument value directly. -/
theorem fundC7_lam (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {A' : Metalean.Expr ζ lps.length n}
    {b' : LBTerm}
    (hext : ∀ (γs : List Lean.Expr) (a₀ : Lean.Expr) (a₀' tA : Metalean.Expr ζ lps.length 0),
      EnvTypedD6 E B lps Γ Δ γs → TrM E B lps .nil [] (instL γs A) tA →
      TrM E B lps .nil [] a₀ a₀' → E[.nil] ⊢ a₀' : tA →
      EnvTypedD6 E B lps (Γ.snoc A') (Δ.pushLam none) (a₀ :: γs))
    (ihb : FundC7 E B lps Rule σ C L K (Γ.snoc A') (Δ.pushLam none) b b') :
    FundC7 E B lps Rule σ C L K Γ Δ (.lam x A b bi) (.lambda (binderNameOf x) b') := by
  intro k hkK γs γ γb hT hR t₀ T₀ ht hty v c hck hv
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
  | zero => exact valRelC7_zero
  | succ k' =>
    rw [ValRelC7]
    refine .inr ⟨fun A₁ Bd hc => ⟨.inr ⟨x, _, _, bi, rfl⟩, fun j hj a₀ a₀' a ab htra htya hst hcl₀
      hcl hclb hab hrel x' A'' b'' bi' heq w c' hc' hbody fb ab' hfb hab' => ?_⟩,
      fun _ ι η s ls ps is hc =>
        absurd (hT0.symm.trans hc) (EraseProof.TypeEq.forallE_ne_ind hE .nil),
      fun θ u α r _ _ _ hc =>
        absurd (hT0.symm.trans hc) (EraseProof.TypeEq.forallE_ne_quot hE .nil),
      fun ι η s ls ps is hc _ =>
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
    have hR' : EnvRelC7 E B lps Rule σ C L j (a₀ :: γs) (a :: γ) (ab :: γb) := by
      refine ⟨by simp [hl1], by simp [hl2], fun i y₀ y yb h₀ h₁ h₂ => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h₀ h₁ h₂
        subst h₀ h₁ h₂
        exact ⟨hst, hcl₀, hcl, hclb, hab, a₀', A₁, htra, htya, hrel⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at h₀ h₁ h₂
        obtain ⟨r1, r2, r3, r4, r5, y₀', Y, r6, r7, r8⟩ := hRe i y₀ y yb h₀ h₁ h₂
        exact ⟨r1, r2, r3, r4, r5, y₀', Y, r6, r7, valRelC7_mono (by omega) r8⟩
    obtain ⟨wb, hwb, hrw⟩ := ihb j (by omega) (a₀ :: γs) (a :: γ) (ab :: γb) hT' hR' tbi (TB.inst a₀') htbi
      hdi.left w c' hc' hbody
    refine ⟨wb, .beta hfb hab' (by rw [csubst_substlD hclb γb hclγb]; exact hwb), ?_⟩
    exact valRelC7_conv hE (Metalean.TypeEq.instCongr .nil ha₀ hBB) hrw

/-- **The `box` case**, relative to `hsubE`: the static instance of an erasable term under typed
static substitutions has an erased type (`IsErasable` is stable under the substitution lemma of
`TrM`; missing, A35). The λ□ value is `□`, related at an erased type. Counterpart: the
`isErasable` case of MetaRocq's `erases_correct` (`MR E/ErasureCorrectness.v`). -/
theorem fundC7_box
    (hsubE : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      (e : Lean.Expr) (γs : List Lean.Expr) (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      ErasableS E B lps Γ Δ e → EnvTypedD6 E B lps Γ Δ γs →
      TrM E B lps .nil [] (instL γs e) t₀ → E[.nil] ⊢ t₀ : T₀ → ErasedTy E lps T₀)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    (her : ErasableS E B lps Γ Δ e) : FundC7 E B lps Rule σ C L K Γ Δ e .box := by
  intro k hkK γs γ γb hT _ t₀ T₀ ht hty v c _ _
  refine ⟨.box, ?_, valRelC7_box (hsubE e γs t₀ T₀ her hT ht hty)⟩
  rw [substl_closed0 (t := .box) rfl γb]
  exact .atom rfl

/-- **The `litZero` case**: the literal runs to itself, its erasure `Nat.zero`'s λ□ constructor
runs to itself when the λ□ environment holds it (`hL0`); the function clause is vacuous (the value
is no λ), the inductive clause holds by the literal disjunct with `Erases.litZero`. Counterpart:
`eval_construct` with no arguments in MetaRocq's `erases_correct`. -/
theorem fundC7_litZero (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hlev : ∀ ηNat : Metalean.Head ζ (.inductive natSig), B ``Nat = some (.ind ηNat 0) →
      (E.get ηNat).block.level{(![] : Fin natSig.nlevels → Metalean.Level lps.length)} ≠
        Metalean.Level.zero)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {iid : InductiveId} (hiid : IndIdOf σ ``Nat = some iid)
    (hL0 : lbAtom defaultFlags L (.construct iid 0 []) = true) :
    FundC7 E B lps Rule σ C L K Γ Δ (.lit (.natVal 0)) (.construct iid 0 []) := by
  intro k hkK γs γ γb _ _ t₀ T₀ ht hty v c _ hv
  rw [instL_lit] at ht hv
  obtain rfl := srcEvalDC_lit_inv hhc hv
  have hev : LBEval defaultFlags L (substl γb (.construct iid 0 [])) (.construct iid 0 []) := by
    rw [substl_closed0 (t := .construct iid 0 []) rfl γb]
    exact .atom hL0
  refine ⟨.construct iid 0 [], hev, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = k - c := ⟨_, rfl⟩
  rw [← hm]
  cases m with
  | zero => exact valRelC7_zero
  | succ m =>
    rw [ValRelC7]
    exact .inr ⟨fun A₁ Bd hc => (lit_ty_not_pi7 hE ht hty hc).elim,
      fun _ ι η s ls ps is hc => .inl (.inr ⟨⟨0, rfl⟩, .litZero hiid⟩),
      fun θ u α r _ _ _ hc => (lit_ty_not_quot7 hE ht hty hc).elim,
      fun ι η s ls ps is hc hz => (lit_ty_not_propInd7 hE hlev ht hty hc hz).elim⟩

/-- **The `letE` case** (CertiRocq's `preord_exp_letapp_compat` for a value binding), relative to
`hextL` (typed static substitutions extend by the static instance of the value at the `let`
local: the `let` form of `hext`) and to the closedness of the values of the value's closed
instances and of its λ□ values (`hclvL`, `hlbcL`; its static instances are closed by
`trM_closed`). The value's run gives a related value at `k - c₁`
(`ihv`), which extends the substitutions at `k - c₁ - 1`; the body's run is the body's motive at
the extended substitutions (`inst_instLd`), its static instance typed by `TrM.inst_let` and
Metalean's `letE_inv`, the λ□ ζ-step by `csubst_substlD`. -/
theorem fundC7_letE (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {T v b : Lean.Expr} {nd : Bool} {v₀ : Metalean.Expr ζ lps.length n}
    {v' b' : LBTerm}
    (hextL : ∀ γs : List Lean.Expr, EnvTypedD6 E B lps Γ Δ γs →
      EnvTypedD6 E B lps Γ ((none, .vlet v₀) :: Δ) (instL γs v :: γs))
    (hclvL : ∀ (γ : List Lean.Expr) (y : Lean.Expr), LBnd 0 (instL γ v) →
      SrcEvalD Rule σ C (instL γ v) y → ClosedE6 y)
    (hlbcL : ∀ (γb : List LBTerm) (yb : LBTerm), γb.length = Δ.length →
      (∀ u ∈ γb, closedn 0 u = true) → LBEval defaultFlags L (substl γb v') yb →
      closedn 0 yb = true)
    (ihv : FundC7 E B lps Rule σ C L K Γ Δ v v')
    (ihb : FundC7 E B lps Rule σ C L K Γ ((none, .vlet v₀) :: Δ) b b') :
    FundC7 E B lps Rule σ C L K Γ Δ (.letE x T v b nd) (.letIn (binderNameOf x) v' b') := by
  intro k hkK γs γ γb hT hR t₀ T₀ ht hty w c hck hw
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
    ihv k hkK γs γ γb hT ⟨hl1, hl2, hRe⟩ v'' T' hv'' hvty val' c1 (by omega) h1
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
      StaticOfC8 Rule σ C x₀ x ∧ ClosedE6 x₀ ∧ ClosedE6 x :=
        fun i x₀ x hx₀ hx => by
    have hi := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨xb, hxb⟩ : ∃ xb, γb[i]? = some xb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact ⟨(hRe i x₀ x xb hx₀ hx hxb).1, (hRe i x₀ x xb hx₀ hx hxb).2.1,
        (hRe i x₀ x xb hx₀ hx hxb).2.2.1⟩
  have hR' : EnvRelC7 E B lps Rule σ C L (k - c1 - 1) (instL γs v :: γs) (val' :: γ)
      (vvb :: γb) := by
    refine ⟨by simp [hl1], by simp [hl2], fun i y₀ y yb h₀ h₁ h₂ => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h₀ h₁ h₂
      subst h₀ h₁ h₂
      exact ⟨StaticOfC8.mk' (e := v) h1.toD hl1 hlink, hcla₀, hclval, hclvvb,
        RecEval.LBEval.self hvev, v'', T', hv'', hvty, valRelC7_mono (by omega) hvrel⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at h₀ h₁ h₂
      obtain ⟨r1, r2, r3, r4, r5, y₀', Y, r6, r7, r8⟩ := hRe i y₀ y yb h₀ h₁ h₂
      exact ⟨r1, r2, r3, r4, r5, y₀', Y, r6, r7, valRelC7_mono (by omega) r8⟩
  obtain ⟨wb, hwb, hrw⟩ := ihb (k - c1 - 1) (by omega) (instL γs v :: γs) (val' :: γ) (vvb :: γb) hT' hR'
    tbi r htbi hdi.left w c2 (by omega) h2
  rw [substl_letIn]
  refine ⟨wb, .zeta hvev (by rw [csubst_substlD hclvvb γb hclγb]; exact hwb), ?_⟩
  have hidx : k - c1 - 1 - c2 = k - (c1 + c2 + 1) := by omega
  rw [hidx] at hrw
  exact valRelC7_conv hE hTr.symm hrw

/-- **The literal cases** (`litZero` and `litSucc` at once): relative to `hnb` (a `Nat` literal is
not erasable: its type is `Nat`, neither an arity nor a proposition) and to the λ□ environment
holding `Nat`'s constructors (`hL0`, `hL1`, `hpos`, decidable). The erasure is the numeral
(`erases_lit_num`), which runs to itself (`lbEval_num`); the function clause is vacuous at a
literal, the inductive clause holds by the literal disjunct with `erases_num_nil`. -/
theorem fundC7_lit (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hlev : ∀ ηNat : Metalean.Head ζ (.inductive natSig), B ``Nat = some (.ind ηNat 0) →
      (E.get ηNat).block.level{(![] : Fin natSig.nlevels → Metalean.Level lps.length)} ≠
        Metalean.Level.zero)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {iid : InductiveId} (hiid : IndIdOf σ ``Nat = some iid)
    (hnb : ∀ k, ¬ ErasableS E B lps Γ Δ (.lit (.natVal k)))
    (hL0 : lbAtom defaultFlags L (.construct iid 0 []) = true)
    {m : MutualInductiveBody} {i : OneInductiveBody} {cd : ConstructorBody}
    (hL1 : lookupCtor L iid 1 = some (m, i, cd)) (hpos : 0 < m.npars + cd.nargs)
    {k : Nat} {t : LBTerm} (her : Erases E B lps σ Γ Δ (.lit (.natVal k)) t) :
    FundC7 E B lps Rule σ C L K Γ Δ (.lit (.natVal k)) t := by
  obtain rfl := erases_lit_num hiid hnb k her
  intro k' hkK γs γ γb _ _ t₀ T₀ ht hty v c _ hv
  rw [instL_lit] at ht hv
  obtain rfl := srcEvalDC_lit_inv hhc hv
  have hev : LBEval defaultFlags L (substl γb (lbNum iid k)) (lbNum iid k) := by
    rw [substl_closed0 (lbNum_closed iid k) γb]
    exact lbEval_num hL0 hL1 hpos k
  refine ⟨_, hev, ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, j = k' - c := ⟨_, rfl⟩
  rw [← hj]
  cases j with
  | zero => exact valRelC7_zero
  | succ j =>
    rw [ValRelC7]
    exact .inr ⟨fun A₁ Bd hc => (lit_ty_not_pi7 hE ht hty hc).elim,
      fun _ ι η s ls ps is hc => .inl (.inr ⟨⟨k, rfl⟩, erases_num_nil hiid k⟩),
      fun θ u α r _ _ _ hc => (lit_ty_not_quot7 hE ht hty hc).elim,
      fun ι η s ls ps is hc hz => (lit_ty_not_propInd7 hE hlev ht hty hc hz).elim⟩

theorem fundC7_fixVar {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {c : Name} {us : List Level} {x : FVarId} {t : Metalean.Expr ζ lps.length n}
    (hfix : Δ.findFix x = some t) : FundC7 E B lps Rule σ C L K Γ Δ (.const c us) (.fvar x) := by
  intro k hkK γs γ γb hT
  rw [findFix_of_none hT.2.1] at hfix
  cases hfix

/-- **The β case of the fundamental lemma** (CertiRocq's `preord_exp_app_compat`): the fundamental
lemma's conclusion for the function `f` and the argument `a` under the substitutions
`γs`, `γ`, `γb` (`hf`, `ha`) gives it for a β run of the application, of cost
`c₁ + c₂ + c₃ + 1 ≤ k`, at `k` minus the cost. At an erased function type whose λ□ value is `□`
the λ□ application runs to `□` (`eval_box`) at the application's erased type (`erasedTy_app7`); at
a function clause the body's run is matched. The other hypotheses: the typed image of the
application is the application of the images (`hsp`), the static argument links (`hlen`, `hlink`), the closed values (`hclv`) and closed λ□
argument values (`hlbc`). -/
theorem fundC7_betaG (hE : EnvWF E)
    {k : Nat} {γs γ : List Lean.Expr} {γb : List LBTerm} {f a : Lean.Expr} {fb ab : LBTerm}
    (hf : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs f) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ f) v →
        ∃ vb, LBEval defaultFlags L (substl γb fb) vb ∧
          ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb)
    (ha : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs a) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ a) v →
        ∃ vb, LBEval defaultFlags L (substl γb ab) vb ∧
          ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb)
    (hlen : γs.length = γ.length)
    (hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
      StaticOfC8 Rule σ C x₀ x ∧ ClosedE6 x₀ ∧ ClosedE6 x)
    (hclv : ∀ v, SrcEvalD Rule σ C (instL γ a) v → ClosedE6 v)
    (hlbc : ∀ vb, LBEval defaultFlags L (substl γb ab) vb → closedn 0 vb = true)
    {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀) (hty : E[.nil] ⊢ t₀ : T₀)
    (hsp : ∃ (h' a₀' : Metalean.Expr ζ lps.length 0), t₀ = Metalean.Expr.app h' a₀' ∧
      TrM E B lps .nil [] (instL γs f) h' ∧ TrM E B lps .nil [] (instL γs a) a₀')
    {c1 c2 c3 : Nat} {x : Name} {A' b a' v : Lean.Expr} {bi : BinderInfo}
    (h1 : SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi))
    (h2 : SrcEvalDC Rule σ C c2 (instL γ a) a')
    (h3 : SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) (hk : c1 + c2 + c3 + 1 ≤ k) :
    ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
      ValRelC7 E B lps Rule σ C L (k - (c1 + c2 + c3 + 1)) T₀ v vb := by
  obtain ⟨h', a₀', rfl, hh, ha'⟩ := hsp
  have hcl : ClosedE6 (instL γs a) := trM_closed ha'
  have hty' : E[.nil] ⊢ Metalean.Expr.app h' a₀' : T₀ := hty
  obtain ⟨A, Bd, hfty, haty, hT⟩ := Metalean.Defeq.app_inv hty'
  obtain ⟨fvb, hfe, hfr⟩ := hf h' (.forallE A Bd) hh hfty _ c1 (by omega) h1
  obtain ⟨avb, hae, har⟩ := ha a₀' A ha' haty a' c2 (by omega) h2
  obtain ⟨k', hk'⟩ : ∃ k', k - c1 = k' + 1 := ⟨k - c1 - 1, by omega⟩
  rw [hk', ValRelC7] at hfr
  rcases hfr with ⟨hfe0, rfl⟩ | ⟨hpic, -⟩
  · exact ⟨.box, .box hfe hae, valRelC7_box (erasedTy_app7 hE hfty hfe0 hty')⟩
  have hcb := hlbc avb hae
  have hlb := RecEval.LBEval.self hae
  obtain ⟨wb, hwe, hwr⟩ := (hpic A Bd (.inl rfl)).2 (k - c1 - c2 - 1) (by omega) (instL γs a) a₀' a'
    avb ha' haty (StaticOfC8.mk' (e := a) h2.toD hlen hlink) hcl (hclv a' h2.toD) hcb hlb
    (valRelC7_mono (by omega) har) x A' b bi rfl v c3 (by omega) h3 _ _ hfe hae
  refine ⟨wb, hwe, ?_⟩
  have hidx : k - c1 - c2 - 1 - c3 = k - (c1 + c2 + c3 + 1) := by omega
  rw [hidx] at hwr
  exact valRelC7_conv hE hT.symm hwr

/-- `fundC7_betaG` at a head that is not special (`hns`): the typed image of the application is
the application of the images (`CasesWhred.trM_spine_inv`). -/
theorem fundC7_beta (hE : EnvWF E)
    {k : Nat} {γs γ : List Lean.Expr} {γb : List LBTerm} {f a : Lean.Expr} {fb ab : LBTerm}
    (hf : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs f) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ f) v →
        ∃ vb, LBEval defaultFlags L (substl γb fb) vb ∧
          ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb)
    (ha : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs a) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ a) v →
        ∃ vb, LBEval defaultFlags L (substl γb ab) vb ∧
          ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb)
    (hns : ¬ SpecialHead B (instL γs f))
    (hlen : γs.length = γ.length)
    (hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
      StaticOfC8 Rule σ C x₀ x ∧ ClosedE6 x₀ ∧ ClosedE6 x)
    (hclv : ∀ v, SrcEvalD Rule σ C (instL γ a) v → ClosedE6 v)
    (hlbc : ∀ vb, LBEval defaultFlags L (substl γb ab) vb → closedn 0 vb = true)
    {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀) (hty : E[.nil] ⊢ t₀ : T₀)
    {c1 c2 c3 : Nat} {x : Name} {A' b a' v : Lean.Expr} {bi : BinderInfo}
    (h1 : SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi))
    (h2 : SrcEvalDC Rule σ C c2 (instL γ a) a')
    (h3 : SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) (hk : c1 + c2 + c3 + 1 ≤ k) :
    ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
      ValRelC7 E B lps Rule σ C L (k - (c1 + c2 + c3 + 1)) T₀ v vb := by
  have ht' : TrM E B lps .nil [] (mkAppN (instL γs f) [instL γs a].toArray) t₀ := ht
  obtain ⟨h', as', hh, has, rfl⟩ := CasesWhred.trM_spine_inv hns [instL γs a] ht'
  cases has with
  | cons ha' hnil =>
    cases hnil
    exact fundC7_betaG hE hf ha hlen hlink hclv hlbc ht hty ⟨_, _, rfl, hh, ha'⟩ h1 h2 h3 hk

/-- **The literal cases with `hnb` discharged** (`fundC7_lit` with `lit_not_erasable`). -/
theorem fundC7_litN (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hlev : ∀ ηNat : Metalean.Head ζ (.inductive natSig), B ``Nat = some (.ind ηNat 0) →
      (E.get ηNat).block.level{(![] : Fin natSig.nlevels → Metalean.Level lps.length)} ≠
        Metalean.Level.zero)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    {iid : InductiveId} (hiid : IndIdOf σ ``Nat = some iid)
    (hL0 : lbAtom defaultFlags L (.construct iid 0 []) = true)
    {m : MutualInductiveBody} {i : OneInductiveBody} {cd : ConstructorBody}
    (hL1 : lookupCtor L iid 1 = some (m, i, cd)) (hpos : 0 < m.npars + cd.nargs)
    {k : Nat} {t : LBTerm} (her : Erases E B lps σ Γ Δ (.lit (.natVal k)) t) :
    FundC7 E B lps Rule σ C L K Γ Δ (.lit (.natVal k)) t :=
  fundC7_lit hE hhc hlev hiid (lit_not_erasable hE hΓ hlev) hL0 hL1 hpos her

/-- **The `box` case relative to the erasability of the closed instance** (`fundC7_box` with
`hsubE` reduced to `hsubE'`: the static instance of an erasable term under typed static
substitutions is erasable, a consequence of the substitution lemma of `TrM`). -/
theorem fundC7_boxC (hE : EnvWF E)
    (hsubE' : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      (e : Lean.Expr) (γs : List Lean.Expr), ErasableS E B lps Γ Δ e →
      EnvTypedD6 E B lps Γ Δ γs → ErasableS E B lps .nil [] (instL γs e))
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    (her : ErasableS E B lps Γ Δ e) : FundC7 E B lps Rule σ C L K Γ Δ e .box :=
  fundC7_box (fun e γs _ _ her hT ht hty => erasedTy_of_erasableS hE (hsubE' e γs her hT) ht hty)
    her

/-- **The β case with the λ□ closedness from the environment and the erasure's scope**:
`fundC7_beta` with `hlbc` discharged by `LBEval.closed0` from `LenvClosed L` (the eraser keeps it,
`StateOK.closed`) and the bound `closedn γb.length ab` (decidable). -/
theorem fundC7_beta' (hE : EnvWF E) (hL : LenvClosed L)
    {k : Nat} {γs γ : List Lean.Expr} {γb : List LBTerm} {f a : Lean.Expr} {fb ab : LBTerm}
    (hf : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs f) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ f) v →
        ∃ vb, LBEval defaultFlags L (substl γb fb) vb ∧
          ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb)
    (ha : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs a) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ a) v →
        ∃ vb, LBEval defaultFlags L (substl γb ab) vb ∧
          ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb)
    (hns : ¬ SpecialHead B (instL γs f))
    (hlen : γs.length = γ.length)
    (hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
      StaticOfC8 Rule σ C x₀ x ∧ ClosedE6 x₀ ∧ ClosedE6 x)
    (hclv : ∀ v, SrcEvalD Rule σ C (instL γ a) v → ClosedE6 v)
    (hγb : ∀ u ∈ γb, closedn 0 u = true) (hab : closedn γb.length ab = true)
    {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀) (hty : E[.nil] ⊢ t₀ : T₀)
    {c1 c2 c3 : Nat} {x : Name} {A' b a' v : Lean.Expr} {bi : BinderInfo}
    (h1 : SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi))
    (h2 : SrcEvalDC Rule σ C c2 (instL γ a) a')
    (h3 : SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) (hk : c1 + c2 + c3 + 1 ≤ k) :
    ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
      ValRelC7 E B lps Rule σ C L (k - (c1 + c2 + c3 + 1)) T₀ v vb :=
  fundC7_beta hE hf ha hns hlen hlink hclv
    (fun _ hev => LBEval.closed0 hL hev (closedn_substl γb ab hγb hab)) ht hty h1 h2 h3 hk

/-- **The `letE` case with the λ□ closedness from the environment and the erasure's scope**:
`fundC7_letE` with `hlbcL` discharged by `LBEval.closed0` from `LenvClosed L` and the bound
`closedn Δ.length v'` (decidable). -/
theorem fundC7_letE' (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hL : LenvClosed L)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {T v b : Lean.Expr} {nd : Bool} {v₀ : Metalean.Expr ζ lps.length n}
    {v' b' : LBTerm}
    (hextL : ∀ γs : List Lean.Expr, EnvTypedD6 E B lps Γ Δ γs →
      EnvTypedD6 E B lps Γ ((none, .vlet v₀) :: Δ) (instL γs v :: γs))
    (hclvL : ∀ (γ : List Lean.Expr) (y : Lean.Expr), LBnd 0 (instL γ v) →
      SrcEvalD Rule σ C (instL γ v) y → ClosedE6 y)
    (hv'c : closedn Δ.length v' = true)
    (ihv : FundC7 E B lps Rule σ C L K Γ Δ v v')
    (ihb : FundC7 E B lps Rule σ C L K Γ ((none, .vlet v₀) :: Δ) b b') :
    FundC7 E B lps Rule σ C L K Γ Δ (.letE x T v b nd) (.letIn (binderNameOf x) v' b') :=
  fundC7_letE henv hE hhc hextL hclvL
    (fun γb _ hlen hγb hev => LBEval.closed0 hL hev (closedn_substl γb v' hγb (hlen ▸ hv'c)))
    ihv ihb

/-- **The β case with every closedness hypothesis discharged** (`fundC7_beta'` with `hclv` from
`srcEvalD_lbnd`): relative to the closedness of the declarations the semantics unfolds, of the
η-expansions and of the rule instances (`hrule`, `hunf`, `hpre`, `heta`), and the closed values of
the substitution (`hγc`, as `EnvRelC7` provides them). -/
theorem fundC7_betaC (hE : EnvWF E) (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {k : Nat} {γs γ : List Lean.Expr} {γb : List LBTerm} {f a : Lean.Expr} {fb ab : LBTerm}
    (hf : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs f) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ f) v →
        ∃ vb, LBEval defaultFlags L (substl γb fb) vb ∧
          ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb)
    (ha : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs a) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ a) v →
        ∃ vb, LBEval defaultFlags L (substl γb ab) vb ∧
          ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb)
    (hns : ¬ SpecialHead B (instL γs f))
    (hlen : γs.length = γ.length)
    (hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
      StaticOfC8 Rule σ C x₀ x ∧ ClosedE6 x₀ ∧ ClosedE6 x)
    (hγc : ∀ y ∈ γ, ClosedE6 y)
    (hγb : ∀ u ∈ γb, closedn 0 u = true) (hab : closedn γb.length ab = true)
    {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀) (hty : E[.nil] ⊢ t₀ : T₀)
    {c1 c2 c3 : Nat} {x : Name} {A' b a' v : Lean.Expr} {bi : BinderInfo}
    (h1 : SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi))
    (h2 : SrcEvalDC Rule σ C c2 (instL γ a) a')
    (h3 : SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) (hk : c1 + c2 + c3 + 1 ≤ k) :
    ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
      ValRelC7 E B lps Rule σ C L (k - (c1 + c2 + c3 + 1)) T₀ v vb := by
  have hγa : LBnd 0 (instL γ a) := by
    have h0 : LBnd 0 (instL γs a) := by
      have := trM_lbnd ht
      simp only [List.countP_nil, LBnd] at this
      exact this.2
    have h1' := lbnd_of_instL γs a h0
    rw [hlen] at h1'
    exact lbnd_instL γ a (fun y hy => closed_lbnd (hγc y hy)) h1'
  exact fundC7_beta' hE hL hf ha hns hlen hlink
    (fun _ hv => lbnd_closed (srcEvalD_lbnd hrule hunf hpre heta hv hγa)) hγb hab ht hty h1 h2 h3 hk

/-- **The `letE` case with every closedness hypothesis discharged** (`fundC7_letE'` with
`hclvL` from `srcEvalD_lbnd`): relative to `hextL` and the closedness of the declarations the
semantics unfolds, of the η-expansions and of the rule instances. -/
theorem fundC7_letEC (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hL : LenvClosed L)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {T v b : Lean.Expr} {nd : Bool} {v₀ : Metalean.Expr ζ lps.length n}
    {v' b' : LBTerm}
    (hextL : ∀ γs : List Lean.Expr, EnvTypedD6 E B lps Γ Δ γs →
      EnvTypedD6 E B lps Γ ((none, .vlet v₀) :: Δ) (instL γs v :: γs))
    (hv'c : closedn Δ.length v' = true)
    (ihv : FundC7 E B lps Rule σ C L K Γ Δ v v')
    (ihb : FundC7 E B lps Rule σ C L K Γ ((none, .vlet v₀) :: Δ) b b') :
    FundC7 E B lps Rule σ C L K Γ Δ (.letE x T v b nd) (.letIn (binderNameOf x) v' b') :=
  fundC7_letE' henv hE hL hhc hextL
    (fun _ _ h0 hy => lbnd_closed (srcEvalD_lbnd hrule hunf hpre heta hy h0)) hv'c ihv ihb

/-- **The application case in the form of the motive** (CertiRocq's `preord_exp_app_compat`):
from the motive for the function and the argument, the motive for the application, its β runs by
`fundC7_betaC`; relative to `hother`, the motive's conclusion for the runs that are not β runs
(`appCong`, the spine rules and the head rule), and to the β case's hypotheses for every typed
static substitution (`hns`), with the λ□ argument's scope bound (`hab`). -/
theorem fundC7_app (hE : EnvWF E) (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm}
    (hf : FundC7 E B lps Rule σ C L K Γ Δ f fb) (ha : FundC7 E B lps Rule σ C L K Γ Δ a ab)
    (hns : ∀ γs, EnvTypedD6 E B lps Γ Δ γs → ¬ SpecialHead B (instL γs f))
    (hab : closedn Δ.length ab = true)
    (hother : ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀ → E[.nil] ⊢ t₀ : T₀ →
      ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (.app (instL γ f) (instL γ a)) v →
      (¬ ∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
        c = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi) ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) →
      ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
        ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb) :
    FundC7 E B lps Rule σ C L K Γ Δ (.app f a) (.app fb ab) := by
  intro k hkK γs γ γb hT hR t₀ T₀ ht hty v c hc hv
  rw [instL_app] at ht hv
  rw [substl_app]
  by_cases hβ : ∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
      c = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi) ∧
      SrcEvalDC Rule σ C c2 (instL γ a) a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v
  · obtain ⟨c1, c2, c3, x, A', b, a', bi, rfl, h1, h2, h3⟩ := hβ
    obtain ⟨hl1, hl2, hRe⟩ := hR
    have mem_of {α : Type} {l : List α} {Q : α → Prop} (h : ∀ j y, l[j]? = some y → Q y) :
        ∀ y ∈ l, Q y := fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact h j _ (List.getElem?_eq_getElem hj)
    have hγc : ∀ y ∈ γ, ClosedE6 y := mem_of fun j y hy => by
      have hj := (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hRe j y₀ y yb hy₀ hy hyb).2.2.1
    have hγb : ∀ y ∈ γb, closedn 0 y = true := mem_of fun j y hy => by
      have hj := (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hRe j y₀ y₁ y hy₀ hy₁ hy).2.2.2.1
    have hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
        StaticOfC8 Rule σ C x₀ x ∧ ClosedE6 x₀ ∧ ClosedE6 x :=
        fun i x₀ x hx₀ hx => by
      have hi := (List.getElem?_eq_some_iff.mp hx).1
      obtain ⟨xb, hxb⟩ : ∃ xb, γb[i]? = some xb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact ⟨(hRe i x₀ x xb hx₀ hx hxb).1, (hRe i x₀ x xb hx₀ hx hxb).2.1,
        (hRe i x₀ x xb hx₀ hx hxb).2.2.1⟩
    have hab' : closedn γb.length ab = true := by
      have : γb.length = Δ.length := by have := hT.1; omega
      rw [this]; exact hab
    exact fundC7_betaC hE hL hrule hunf hpre heta
      (fun t₀ T₀ ht' hty' v' c' hc' hv' =>
        hf k hkK γs γ γb hT ⟨hl1, hl2, hRe⟩ t₀ T₀ ht' hty' v' c' hc' hv')
      (fun t₀ T₀ ht' hty' v' c' hc' hv' =>
        ha k hkK γs γ γb hT ⟨hl1, hl2, hRe⟩ t₀ T₀ ht' hty' v' c' hc' hv')
      (hns γs hT) hl1 hlink hγc hγb hab' ht hty h1 h2 h3 hc
  · exact hother k hkK γs γ γb hT hR t₀ T₀ ht hty v c hc hv hβ

/-! ## The extensions discharged by the substitution lemma of `TrM` -/

/-- **The `lam` case over `ValRelC7`** with `hext` discharged (`envTypedD6_pushLam7`). -/
theorem fundC7_lamT (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {A' : Metalean.Expr ζ lps.length n}
    {b' : LBTerm} (hA : TrM E B lps Γ Δ A A') (hAty : E[Γ] ⊢ A' typ)
    (ihb : FundC7 E B lps Rule σ C L K (Γ.snoc A') (Δ.pushLam none) b b') :
    FundC7 E B lps Rule σ C L K Γ Δ (.lam x A b bi) (.lambda (binderNameOf x) b') :=
  fundC7_lam henv hE hhc (envTypedD6_pushLam7 henv hE hA hAty) ihb

/-- **The `box` case over `ValRelC7`** with `hsubE'` discharged (`erasableS_instD7`). -/
theorem fundC7_boxT (henv : ProgEnv P ζ E B) (hE : EnvWF E) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    (her : ErasableS E B lps Γ Δ e) : FundC7 E B lps Rule σ C L K Γ Δ e .box :=
  fundC7_boxC hE (fun e γs her hT => erasableS_instD7 henv hE e γs her hT) her

/-- **The `letE` case over `ValRelC7`** with `hextL` discharged (`envTypedD6_pushLet7`) and the
closedness hypotheses as in `fundC7_letEC`. -/
theorem fundC7_letET (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hL : LenvClosed L)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {T v b : Lean.Expr} {nd : Bool} {v₀ Tv : Metalean.Expr ζ lps.length n}
    {v' b' : LBTerm} (hv : TrM E B lps Γ Δ v v₀) (hvT : E[Γ] ⊢ v₀ : Tv)
    (hv'c : closedn Δ.length v' = true)
    (ihv : FundC7 E B lps Rule σ C L K Γ Δ v v')
    (ihb : FundC7 E B lps Rule σ C L K Γ ((none, .vlet v₀) :: Δ) b b') :
    FundC7 E B lps Rule σ C L K Γ Δ (.letE x T v b nd) (.letIn (binderNameOf x) v' b') :=
  fundC7_letEC henv hE hL hhc hrule hunf hpre heta
    (fun γs hT => envTypedD6_pushLet7 henv hE hv hvT γs hT) hv'c ihv ihb

/-! ## `appCong`: a neutral function value -/

/-- **A neutral value with λ□ value `□` is related at every type and step.** -/
theorem valRelC7_neutral {k : Nat} {T : Metalean.Expr ζ lps.length 0} {v : Lean.Expr}
    (hv : AtomSpine σ v ∨ PropProj σ v) : ValRelC7 E B lps Rule σ C L k T v .box := by
  cases k with
  | zero => exact valRelC7_zero
  | succ k =>
    rw [ValRelC7]
    refine .inr ⟨fun A Bd _ => ⟨.inl ⟨hv, rfl⟩, fun j _ a₀ a₀' a ab _ _ _ _ _ _ _ _ x A' b bi heq =>
      ?_⟩, fun _ _ _ _ _ _ _ _ => .inl (.inl ⟨hv, rfl⟩),
      fun _ _ _ _ _ _ _ _ => .inl ⟨hv, rfl⟩, fun _ _ _ _ _ _ _ _ => rfl⟩
    subst heq
    rcases hv with h | h <;> cases h

/-- **The `appCong` case** (MetaRocq's `eval_app_cong` case of `erases_correct`; CertiRocq's
`preord_exp_app_compat` at a stuck head): the function's value is not blocked, so by the shape
conjunct of the function clause it is neutral with λ□ value `□`; the λ□ application runs to `□`
(`eval_box`), and the application's value is neutral (`AtomSpine.app`, `PropProj.app`). Relative,
as `fundC7_betaG`, to the typed image of the application (`hsp`). At an erased function type
with λ□ value `□` the λ□ application runs to `□`, at the application's erased type
(`erasedTy_app7`). -/
theorem fundC7_appCongG (hE : EnvWF E)
    {k : Nat} {γs γ : List Lean.Expr} {γb : List LBTerm} {f a : Lean.Expr} {fb ab : LBTerm}
    (hf : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs f) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ f) v →
        ∃ vb, LBEval defaultFlags L (substl γb fb) vb ∧
          ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb)
    (ha : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs a) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ a) v →
        ∃ vb, LBEval defaultFlags L (substl γb ab) vb ∧
          ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb)
    {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀) (hty : E[.nil] ⊢ t₀ : T₀)
    (hsp : ∃ (h' a₀' : Metalean.Expr ζ lps.length 0), t₀ = Metalean.Expr.app h' a₀' ∧
      TrM E B lps .nil [] (instL γs f) h' ∧ TrM E B lps .nil [] (instL γs a) a₀')
    {c1 c2 : Nat} {f' a' : Lean.Expr}
    (h1 : SrcEvalDC Rule σ C c1 (instL γ f) f') (hnb : ¬ BlocksCong σ f')
    (h2 : SrcEvalDC Rule σ C c2 (instL γ a) a') (hk : c1 + c2 + 1 ≤ k) :
    ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
      ValRelC7 E B lps Rule σ C L (k - (c1 + c2 + 1)) T₀ (.app f' a') vb := by
  obtain ⟨h', a₀', rfl, hh, ha'⟩ := hsp
  have hty' : E[.nil] ⊢ Metalean.Expr.app h' a₀' : T₀ := hty
  obtain ⟨A, Bd, hfty, haty, -⟩ := Metalean.Defeq.app_inv hty'
  obtain ⟨fvb, hfe, hfr⟩ := hf h' (.forallE A Bd) hh hfty _ c1 (by omega) h1
  obtain ⟨avb, hae, -⟩ := ha a₀' A ha' haty a' c2 (by omega) h2
  obtain ⟨k', hk'⟩ : ∃ k', k - c1 = k' + 1 := ⟨k - c1 - 1, by omega⟩
  rw [hk', ValRelC7] at hfr
  rcases hfr with ⟨hfe0, rfl⟩ | ⟨hpic, -⟩
  · exact ⟨.box, .box hfe hae, valRelC7_box (erasedTy_app7 hE hfty hfe0 hty')⟩
  obtain ⟨hshape, -⟩ := hpic A Bd (.inl rfl)
  have hneu : NeutralBox7 σ f' fvb := by
    rcases hshape with h | ⟨x, A', b, bi, rfl⟩
    · exact h
    · exact absurd trivial hnb
  obtain ⟨hsp, rfl⟩ := hneu
  exact ⟨.box, .box hfe hae, valRelC7_neutral (hsp.imp .app .app)⟩

/-- `fundC7_appCongG` at a head that is not special (`hns`): the typed image of the application is
the application of the images (`CasesWhred.trM_spine_inv`). -/
theorem fundC7_appCong (hE : EnvWF E)
    {k : Nat} {γs γ : List Lean.Expr} {γb : List LBTerm} {f a : Lean.Expr} {fb ab : LBTerm}
    (hf : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs f) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ f) v →
        ∃ vb, LBEval defaultFlags L (substl γb fb) vb ∧
          ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb)
    (ha : ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs a) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ a) v →
        ∃ vb, LBEval defaultFlags L (substl γb ab) vb ∧
          ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb)
    (hns : ¬ SpecialHead B (instL γs f))
    {t₀ T₀ : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀) (hty : E[.nil] ⊢ t₀ : T₀)
    {c1 c2 : Nat} {f' a' : Lean.Expr}
    (h1 : SrcEvalDC Rule σ C c1 (instL γ f) f') (hnb : ¬ BlocksCong σ f')
    (h2 : SrcEvalDC Rule σ C c2 (instL γ a) a') (hk : c1 + c2 + 1 ≤ k) :
    ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
      ValRelC7 E B lps Rule σ C L (k - (c1 + c2 + 1)) T₀ (.app f' a') vb := by
  have ht' : TrM E B lps .nil [] (mkAppN (instL γs f) [instL γs a].toArray) t₀ := ht
  obtain ⟨h', as', hh, has, rfl⟩ := CasesWhred.trM_spine_inv hns [instL γs a] ht'
  cases has with
  | cons ha' hnil =>
    cases hnil
    exact fundC7_appCongG hE hf ha ht hty ⟨_, _, rfl, hh, ha'⟩ h1 hnb h2 hk

/-- **The application case with its β and `appCong` runs** (`fundC7_app` with `fundC7_appCong`):
relative to `hother`, the motive's conclusion for the runs that are neither β nor `appCong` (the
spine rules and the head rule), and to the β case's hypotheses for every typed static substitution
(`hns`). -/
theorem fundC7_appX (hE : EnvWF E) (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm}
    (hf : FundC7 E B lps Rule σ C L K Γ Δ f fb) (ha : FundC7 E B lps Rule σ C L K Γ Δ a ab)
    (hns : ∀ γs, EnvTypedD6 E B lps Γ Δ γs → ¬ SpecialHead B (instL γs f))
    (hab : closedn Δ.length ab = true)
    (hother : ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀ → E[.nil] ⊢ t₀ : T₀ →
      ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (.app (instL γ f) (instL γ a)) v →
      (¬ ∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
        c = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi) ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) →
      (¬ ∃ (c1 c2 : Nat) (f' a' : Lean.Expr), c = c1 + c2 + 1 ∧ v = .app f' a' ∧
        SrcEvalDC Rule σ C c1 (instL γ f) f' ∧ ¬ BlocksCong σ f' ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a') →
      ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
        ValRelC7 E B lps Rule σ C L (k - c) T₀ v vb) :
    FundC7 E B lps Rule σ C L K Γ Δ (.app f a) (.app fb ab) := by
  refine fundC7_app hE hL hrule hunf hpre heta hf ha hns hab
    fun k hkK γs γ γb hT hR t₀ T₀ ht hty v c hc hv hnβ => ?_
  by_cases hcg : ∃ (c1 c2 : Nat) (f' a' : Lean.Expr), c = c1 + c2 + 1 ∧ v = .app f' a' ∧
      SrcEvalDC Rule σ C c1 (instL γ f) f' ∧ ¬ BlocksCong σ f' ∧
      SrcEvalDC Rule σ C c2 (instL γ a) a'
  · obtain ⟨c1, c2, f', a', rfl, rfl, h1, hnb, h2⟩ := hcg
    exact fundC7_appCong hE
      (fun t₀ T₀ ht' hty' v' c' hc' hv' => hf k hkK γs γ γb hT hR t₀ T₀ ht' hty' v' c' hc' hv')
      (fun t₀ T₀ ht' hty' v' c' hc' hv' => ha k hkK γs γ γb hT hR t₀ T₀ ht' hty' v' c' hc' hv')
      (hns γs hT) ht hty h1 hnb h2 hc
  · exact hother k hkK γs γ γb hT hR t₀ T₀ ht hty v c hc hv hnβ hcg

/-! ## Constants under iterated instantiation -/

theorem instL_const7 {c : Name} {us : List Level} :
    ∀ γ : List Lean.Expr, instL γ (.const c us) = .const c us
  | [] => rfl
  | _ :: γ => instL_const7 γ

/-- **The runs of a constant that is no atom and has no special arity** (the constants of
`Erases.const`): `delta` and the head rule. `constAtom` needs an atom; `eta`, `ctor`, the `cases*`,
quotient and recursor rules a special arity; `deltaRec` arguments. -/
theorem srcEvalDC_const_inv7 {c : Name} {us : List Level} {m : Nat} {v : Lean.Expr}
    (ha : σ.isAtom c = false) (hsa : specialArity σ c = none)
    (h : SrcEvalDC Rule σ C m (.const c us) v) :
    (∃ ci body m', σ.unfold? c = some (ci, body) ∧ m = m' + 1 ∧
      SrcEvalDC Rule σ C m' (Pure.instLevels ci.levelParams us body) v) ∨
    ∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (.const c us) v prems ∧ (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧
      m = (prems.map cs1).sum + 1 := by
  generalize hx : Lean.Expr.const c us = x at h
  cases h with
  | delta hu hb => cases hx; exact .inl ⟨_, _, _, hu, rfl, hb⟩
  | constAtom ha' => cases hx; rw [ha] at ha'; cases ha'
  | head hr hp => subst hx; exact .inr ⟨_, _, hr, hp, rfl⟩
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨ar, har, -⟩ := SimCases.etaSpine?_lt he
    rw [hsa] at har; cases har
  | ctor hc =>
    obtain ⟨rfl, rfl, rfl⟩ := SrcDefeq.spine_const hx.symm
    unfold specialArity at hsa
    rw [hc] at hsa; cases hsa
  | deltaRec _ _ _ _ _ _ hpos hlen =>
    obtain ⟨rfl, rfl, rfl⟩ := SrcDefeq.spine_const hx.symm
    simp at hlen; omega
  | casesIota _ hlen | casesLitZero _ _ hlen | casesLitSucc _ _ hlen | casesProof _ hlen =>
    obtain ⟨rfl, rfl, rfl⟩ := SrcDefeq.spine_const hx.symm
    simp only [List.length_nil, casesArity] at hlen
    omega
  | quotMk | quotLift =>
    obtain ⟨h3, -, -⟩ := SrcDefeq.spine_const hx.symm
    simp at h3
  | recIota | recIotaMut | recIotaNested =>
    obtain ⟨h3, -, -⟩ := SrcDefeq.spine_const hx.symm
    simp at h3
  | beta | appCong | zeta | proj | projProp | lit | mdata => cases hx
  | atom ha' => subst hx; simp [SrcAtom] at ha'

/-- **The `const` case** (MetaRocq's `eval_delta` case of `erases_correct`, CertiRocq's
`preord_exp_const_compat` through the global environment): a constant of `Erases.const` runs by
`delta`, matched by λ□'s `eval_delta` at the constant's λ□ declaration, whose body simulates the
constant's value instantiated at the levels (`hglob`, the outer induction on the global
environment); the static body is typed at the constant's static type (`ProgEnv.unfold`,
`WHRed.defeq`). A head-rule run is the rule's own case (`hhead`). -/
theorem fundC7_const (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {us : List Level}
    (hglob : ∀ ci body, σ.unfold? c = some (ci, body) →
      (∃ t₀ : Metalean.Expr ζ lps.length 0, TrM E B lps .nil [] (.const c us) t₀) →
      ∃ decl bb, lookupConst L (toKername c) = some decl ∧ decl.cst_body = some bb ∧
        ∀ k, k < K → SimRelC7 E B lps Rule σ C L k (Pure.instLevels ci.levelParams us body) bb)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    (hhead : ∀ (k : Nat) (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (instL γs (.const c us)) t₀ → E[.nil] ⊢ t₀ : T₀ →
      ∀ (v : Lean.Expr) (prems : List (Lean.Expr × Lean.Expr))
        (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (instL γ (.const c us)) v prems →
      (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) → (prems.map cs1).sum + 1 ≤ k →
      ∃ vb, LBEval defaultFlags L (substl γb (.const (toKername c))) vb ∧
        ValRelC7 E B lps Rule σ C L (k - ((prems.map cs1).sum + 1)) T₀ v vb)
    (ha : σ.isAtom c = false) (hsa : specialArity σ c = none) :
    FundC7 E B lps Rule σ C L K Γ Δ (.const c us) (.const (toKername c)) := by
  intro k hkK γs γ γb hT hR t₀ T₀ ht hty v m hm hv
  have ht0 := ht
  rw [instL_const7] at ht hv
  rw [substl_closed0 (t := .const (toKername c)) rfl γb]
  rcases srcEvalDC_const_inv7 ha hsa hv with ⟨ci, body, m', hu, rfl, hb⟩ |
    ⟨prems, cs1, hr, hp, rfl⟩
  · obtain ⟨decl, bb, hl, hcb, hsim⟩ := hglob ci body hu ⟨_, ht⟩
    obtain ⟨b', hb', hred⟩ := ProgEnv.unfold henv hsub hu ht
    have hd := WHRed.defeq hE hred SrcDefeq.nil_ok hty
    obtain ⟨vb, hev, hrel⟩ := hsim (k - 1) (by omega) b' T₀ hb' hd.right v m' (by omega) hb
    exact ⟨vb, .delta hl hcb hev, valRelC7_mono (by omega) hrel⟩
  · have h := hhead k γs γ γb hT hR t₀ T₀ ht0 hty v prems cs1 (by rw [instL_const7]; exact hr) hp hm
    rwa [substl_closed0 (t := .const (toKername c)) rfl γb] at h

end

end EraseProof.Partial
