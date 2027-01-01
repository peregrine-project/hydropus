import Middle.Typed.HeadTr
import Middle.Typed.HeadSrc
import Middle.Typed.CmpTr

/-!
# The fragment with operations and numerals

`OTyped` is the fragment `CTyped` of `Typing.lean` with two more rules, for closed heads (`HeadTr.lean`):

* `op`: `h a b` for a head `h` that computes an operation of the table at `a`, `b` of type `Nat`:
  `Nat.add a b`, `a + b`, `a == b`;
* `num`: a closed head that is a numeral: `@OfNat.ofNat Nat k (instOfNatNat k)`.

There are two rules for the comparisons `<` and `≤` (`CmpSrc.lean`, `CmpTr.lean`):

* `dec`: `decide (a < b)`, that is `Decidable.decide (q a b) (d a b)` with the relation `q` and the instance `d`;
* `ite`: `if a < b then t else e`, that is `ite T (q a b) (d a b) t e` at a simple type `T`.

What a head must satisfy is a check on the environments of the source and of Metalean (`OpHead`, `NumHead`,
`CmpHead`, `DecideHead`, `IteHead`).
`otyped_typed`, `otyped_nat`, `connectO`, `connectO_nat` are the lemmas of `Typing.lean` and `Connect.lean` for
this fragment. The rule `delta` asks that the definition is not in the table of erasures.

Counterpart: none.
-/

open Lean hiding Level
open Erasure EraseProof EraseProof.Machine
open EraseProof.Partial hiding substl_app substl_lambda
open Pipeline Pipeline.Spec AsmNat
open EraseProof.Machine.Iface15 (natM)
open Middle.ComposeK.Iface15 (evalMA noOrc)
open Metalean (Defeq TypeEq EnvWF CtxWF Head Level WHRed)
open NaturalModel.SetModel.Real (RParams ErParams Ev substl_closed substl_app substl_lambda
  substl_bvar substl1 csubst_substl1 evalHyps_holds)
open NaturalModel.Struct3 (ProofOracle OracleOK erS erS_var erS_app erS_lam boxIf_of_not erS_closed)
open NaturalModel.Struct3.NatI (iidN recHN fixN fnN)
open EraseProof.Test.NV1 (iidB)
open LM.Glue (lbNum lbNum_inj)

namespace Middle.Typed

/-- The simple type of a result. -/
def OpRes.ty : OpRes → STy
  | .nat => .nat
  | .bool => .bool

/-- What the Metalean environment says of a closed head: its translation, its type, no argument a proof. -/
def HeadTy {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (ηs : Heads ζ) (h : Lean.Expr) (A : STy) :
    Prop :=
  ∃ t, trH B ηs.N h = some t ∧ synT E t = some (tyM ηs A) ∧ npH E B ηs.N h = true

/-- **A closed head that computes the operation `t` with a result of the kind `r`.** -/
structure OpHead {ζ : Metalean.Sigs} (fb : Bool) (σ : EvalEnv) (E : Metalean.Env ζ) (B : Binds ζ)
    (ηs : Heads ζ) (h : Lean.Expr) (t : PR) (r : OpRes) : Prop where
  bnd : LBnd 0 h
  bool : r = .bool → fb = true
  const : constHeadB B h = true
  ty : HeadTy E B ηs h (.arr .nat (.arr .nat r.ty))
  op : ∃ c, srcH σ h = some c ∧ opPR c = some (t, r) ∧ evH h = some (.op c)

/-- **A closed term that is the numeral `k`.** -/
structure NumHead {ζ : Metalean.Sigs} (σ : EvalEnv) (E : Metalean.Env ζ) (B : Binds ζ)
    (ηs : Heads ζ) (h : Lean.Expr) (k : Nat) : Prop where
  bnd : LBnd 0 h
  ty : HeadTy E B ηs h .nat
  src : evalMA σ noOrc 40 h = some (.lit (.natVal k))
  ev : evH h = some (.num k)

section
variable {ζ : Metalean.Sigs}

/-- **The fragment with operations and numerals.** -/
inductive OTyped (fb : Bool) (σ : EvalEnv) (E : Metalean.Env ζ) (B : Binds ζ) (ηs : Heads ζ) :
    List STy → Lean.Expr → STy → Prop
  | bvar {Θ i A} : Θ[i]? = some A → OTyped fb σ E B ηs Θ (.bvar i) A
  | lam {Θ n T b bi A A'} : rdTy T = some A → OTyped fb σ E B ηs (A :: Θ) b A' →
      OTyped fb σ E B ηs Θ (.lam n T b bi) (.arr A A')
  | app {Θ f a A A'} : ¬ ShortSpine σ (.app f a) → OTyped fb σ E B ηs Θ f (.arr A A') →
      OTyped fb σ E B ηs Θ a A → OTyped fb σ E B ηs Θ (.app f a) A'
  | lit {Θ k} : OTyped fb σ E B ηs Θ (.lit (.natVal k)) .nat
  | zero {Θ us} : OTyped fb σ E B ηs Θ (.const ``Nat.zero us) .nat
  | succ {Θ us a} : OTyped fb σ E B ηs Θ a .nat →
      OTyped fb σ E B ηs Θ (.app (.const ``Nat.succ us) a) .nat
  | natRec {Θ us n T C bi z s m A} : rdTy T = some .nat → rdTy C = some A → OTyped fb σ E B ηs Θ z A →
      OTyped fb σ E B ηs Θ s (.arr .nat (.arr A A)) → OTyped fb σ E B ηs Θ m .nat →
      OTyped fb σ E B ηs Θ (.app (.app (.app (.app (.const ``Nat.rec us) (.lam n T C bi)) z) s) m) A
  | bool {Θ us} (b : Bool) : fb = true → OTyped fb σ E B ηs Θ (.const (bName b) us) .bool
  | boolRec {Θ us n T C bi f t m A} : fb = true → BoolRecOK σ → rdTy T = some .bool →
      rdTy C = some A → OTyped fb σ E B ηs Θ f A → OTyped fb σ E B ηs Θ t A →
      OTyped fb σ E B ηs Θ m .bool →
      OTyped fb σ E B ηs Θ (.app (.app (.app (.app (.const ``Bool.rec us) (.lam n T C bi)) f) t) m) A
  | delta {Θ c us ci body A} : kernelOp? c = none → ovS c = none → σ.unfold? c = some (ci, body) →
      ci.levelParams = List.nil →
      OTyped fb σ E B ηs List.nil (Pure.instLevels ci.levelParams us body) A →
      OTyped fb σ E B ηs Θ (.const c us) A
  /-- An operation at two numbers. -/
  | op {Θ h a b t r} : OpHead fb σ E B ηs h t r → OTyped fb σ E B ηs Θ a .nat →
      OTyped fb σ E B ηs Θ b .nat → OTyped fb σ E B ηs Θ (.app (.app h a) b) r.ty
  /-- A numeral. -/
  | num {Θ h k} : NumHead σ E B ηs h k → OTyped fb σ E B ηs Θ h .nat
  /-- `decide (a < b)`, `decide (a ≤ b)`. -/
  | dec {Θ us q d a b c} : fb = true → CmpHead σ E B ηs q d c → DecideHead σ E B ηs us →
      OTyped fb σ E B ηs Θ a .nat → OTyped fb σ E B ηs Θ b .nat →
      OTyped fb σ E B ηs Θ (.app (.app (.const ``Decidable.decide us) (.app (.app q a) b))
        (.app (.app d a) b)) .bool
  /-- `if a < b then t else e`, `if a ≤ b then t else e`. -/
  | ite {Θ us T q d a b t e c A} : fb = true → CmpHead σ E B ηs q d c → IteHead σ E B ηs us →
      rdTy T = some A → OTyped fb σ E B ηs Θ a .nat → OTyped fb σ E B ηs Θ b .nat →
      OTyped fb σ E B ηs Θ t A → OTyped fb σ E B ηs Θ e A →
      OTyped fb σ E B ηs Θ (.app (.app (.app (.app (.app (.const ``ite us) T) (.app (.app q a) b))
        (.app (.app d a) b)) t) e) A

variable {fb : Bool} {σ : EvalEnv} {E : Metalean.Env ζ} {B : Binds ζ} {ηs : Heads ζ}

/-- A term typed in a context has no loose bound variable beyond it (`STyped.lbnd`). -/
theorem OTyped.lbnd {Θ : List STy} {e : Lean.Expr} {A : STy} (h : OTyped fb σ E B ηs Θ e A) :
    LBnd Θ.length e := by
  induction h with
  | bvar h => exact (List.getElem?_eq_some_iff.1 h).1
  | lam hT _ ih => exact ⟨rdTy_lbnd hT, ih⟩
  | app _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | lit => trivial
  | zero => trivial
  | succ _ ih => exact ⟨trivial, ih⟩
  | natRec hT hC _ _ _ ih1 ih2 ih3 =>
    exact ⟨⟨⟨⟨trivial, rdTy_lbnd hT, rdTy_lbnd hC⟩, ih1⟩, ih2⟩, ih3⟩
  | bool => trivial
  | boolRec _ _ hT hC _ _ _ ih1 ih2 ih3 =>
    exact ⟨⟨⟨⟨trivial, rdTy_lbnd hT, rdTy_lbnd hC⟩, ih1⟩, ih2⟩, ih3⟩
  | delta => trivial
  | op hh _ _ ih1 ih2 => exact ⟨⟨lbnd_mono _ hh.bnd (Nat.zero_le _), ih1⟩, ih2⟩
  | num hh => exact lbnd_mono _ hh.bnd (Nat.zero_le _)
  | dec _ hh _ _ _ ih1 ih2 =>
    exact ⟨⟨trivial, ⟨lbnd_mono _ hh.bq (Nat.zero_le _), ih1⟩, ih2⟩,
      ⟨lbnd_mono _ hh.bd (Nat.zero_le _), ih1⟩, ih2⟩
  | ite _ hh _ hT _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact ⟨⟨⟨⟨⟨trivial, rdTy_lbnd hT⟩, ⟨lbnd_mono _ hh.bq (Nat.zero_le _), ih1⟩, ih2⟩,
      ⟨lbnd_mono _ hh.bd (Nat.zero_le _), ih1⟩, ih2⟩, ih3⟩, ih4⟩

theorem OpRes.ty_base (r : OpRes) : r.ty = .nat ∨ r.ty = .bool := by cases r <;> simp [OpRes.ty]

/-- The constant heads of the terms of the fragment (`CTyped.head`). -/
theorem OTyped.head {Θ : List STy} {e : Lean.Expr} {A : STy} (h : OTyped fb σ E B ηs Θ e A) :
    ∀ c us, e.getAppFn = .const c us → (A = .nat ∨ A = .bool) ∨
      ((c = ``Nat.rec ∨ c = ``Bool.rec) ∧ ∃ as : List Lean.Expr, e = mkAppN (.const c us) as.toArray ∧
        4 ≤ as.length) ∨ ∃ ci b, σ.unfold? c = some (ci, b) := by
  induction h with
  | bvar => intro c us h; cases h
  | lam => intro c us h; cases h
  | lit => intro c us h; cases h
  | zero => intro c us h; exact .inl (.inl rfl)
  | succ => intro c us h; exact .inl (.inl rfl)
  | bool => intro c us h; exact .inl (.inr rfl)
  | num => intro c us h; exact .inl (.inl rfl)
  | op => intro c us h; exact .inl (OpRes.ty_base _)
  | dec => intro c us h; exact .inl (.inr rfl)
  | ite _ _ hi =>
    intro c us h
    cases h
    exact .inr (.inr hi.unf)
  | @natRec _ us' n T C bi z s m =>
    intro c us h
    cases h
    exact .inr (.inl ⟨.inl rfl, .lam n T C bi :: z :: s :: m :: List.nil, rfl, Nat.le_refl 4⟩)
  | @boolRec _ us' n T C bi f t m =>
    intro c us h
    cases h
    exact .inr (.inl ⟨.inr rfl, .lam n T C bi :: f :: t :: m :: List.nil, rfl, Nat.le_refl 4⟩)
  | delta _ _ hu => intro c us h; cases h; exact .inr (.inr ⟨_, _, hu⟩)
  | @app _ f a _ _ _ _ _ ih _ =>
    intro c us h
    rcases ih c us h with (h | h) | ⟨hc, as, hf, hl⟩ | h
    · cases h
    · cases h
    · refine .inr (.inl ⟨hc, as ++ [a], ?_, by simp; omega⟩)
      rw [SrcDefeq.mkAppN_snoc, ← hf]
    · exact .inr (.inr h)

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {fb : Bool} {σ : EvalEnv} {ηs : Heads ζ}

/-- An application of the fragment translates to an application (`trM_app_ctyped`). -/
theorem trM_app_otyped {lps : List Name} (hB : NatB B ηs) (henv : ProgEnv P ζ E B)
    (hsub : SubEnv σ.decls P)
    {Θ : List STy} {f a : Lean.Expr} {A A' : STy} (hf : OTyped fb σ E B ηs Θ f (.arr A A')) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ (.app f a) t) :
    ∃ f' a', t = .app f' a' ∧ TrM E B lps Γ Δ f f' ∧ TrM E B lps Γ Δ a a' := by
  generalize hx : Lean.Expr.app f a = e at h
  cases h with
  | app _ h1 h2 => cases hx; exact ⟨_, _, rfl, h1, h2⟩
  | @special c us _ _ _ as as' b _ hb hsp hlen hargs hsat =>
    have hfn : f.getAppFn = .const c us := by
      have := congrArg Lean.Expr.getAppFn hx
      rw [SrcDefeq.getAppFn_mkAppN_const] at this
      exact this
    rcases hf.head c us hfn with (h | h) | ⟨hc, as0, hf0, hl⟩ | ⟨ci, bd, hu⟩
    · cases h
    · cases h
    · have has : as = as0 ++ a :: List.nil := by
        rw [hf0, ← SrcDefeq.mkAppN_snoc, EraseProof.mkAppN_eq_foldl, EraseProof.mkAppN_eq_foldl] at hx
        exact (EraseProof.foldl_app_const_inj hx).2.2.symm
      subst has
      rcases hc with rfl | rfl
      · rw [hB.recr] at hb
        cases hb
        exact trM_app_recr hB.recr rfl hf0 hl hlen hargs hsat
      · obtain rfl := hB.brecr _ hb
        exact trM_app_recr hb rfl hf0 hl hlen hargs hsat
    · obtain ⟨v, η, hc⟩ := unfold_const henv hsub hu
      rw [hc] at hb
      cases hb
      cases hsp
  | _ => cases hx

/-- The translation of a closed head, at any context, is the translation `trH`, with its type. -/
theorem HeadTy.typed (hE : EnvWF E) (hB : NatB B ηs) {h : Lean.Expr} {A : STy} (hh : HeadTy E B ηs h A)
    {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n} {Δ : MLCtx ζ (List.nil : List Name).length n}
    {t X : Metalean.Expr ζ 0 n} (hΓ : CtxWF E Γ) (ht : TrM E B (List.nil : List Name) Γ Δ h t)
    (hX : Defeq E Γ t t X) : Defeq E Γ t t (tyM ηs A) := by
  obtain ⟨t0, h1, h2, -⟩ := hh
  obtain rfl := trH_sound hB h1 ht
  have := synT_sound hE (synT_wkClosed (n := n) h2) hΓ hX
  rwa [tyM_wkClosed] at this

/-- The translation of an operation at two arguments. -/
theorem trM_op_inv {h a b : Lean.Expr} (hc : constHeadB B h = true) {n : Nat}
    {Γ : Metalean.Ctx ζ 0 0 n} {Δ : MLCtx ζ (List.nil : List Name).length n} {t : Metalean.Expr ζ 0 n}
    (ht : TrM E B (List.nil : List Name) Γ Δ (.app (.app h a) b) t) :
    ∃ h' a' b', t = .app (.app h' a') b' ∧ TrM E B (List.nil : List Name) Γ Δ h h' ∧
      TrM E B (List.nil : List Name) Γ Δ a a' ∧ TrM E B (List.nil : List Name) Γ Δ b b' := by
  obtain ⟨f', b', rfl, h1, hb⟩ := trM_app_const (lps := List.nil) (f := .app h a) hc ht
  obtain ⟨h', a', rfl, h2, ha⟩ := trM_app_const (lps := List.nil) hc h1
  exact ⟨h', a', b', rfl, h2, ha, hb⟩

/-- The translation of `decide` at two arguments. -/
theorem DecideHead.inv (hB : NatB B ηs) {us : List Lean.Level} (h : DecideHead σ E B ηs us)
    {p i : Lean.Expr} {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n} {Δ : MLCtx ζ (List.nil : List Name).length n}
    {t : Metalean.Expr ζ 0 n}
    (ht : TrM E B (List.nil : List Name) Γ Δ (.app (.app (.const ``Decidable.decide us) p) i) t) :
    ∃ t0 p' i', trH B ηs.N (.const ``Decidable.decide us) = some t0 ∧ DecTy E ηs t0 ∧
      t = .app (.app t0.wkClosed p') i' ∧ TrM E B (List.nil : List Name) Γ Δ p p' ∧
      TrM E B (List.nil : List Name) Γ Δ i i' := by
  obtain ⟨t0, h1, h2⟩ := h.ty
  obtain ⟨h', p', i', rfl, hh, hp, hi⟩ := trM_op_inv h.const ht
  obtain rfl := trH_sound hB h1 hh
  exact ⟨t0, p', i', h1, h2, rfl, hp, hi⟩

/-- The translation of `ite` at a simple type and four arguments. -/
theorem IteHead.inv (hB : NatB B ηs) {us : List Lean.Level} (h : IteHead σ E B ηs us)
    {T p i x y : Lean.Expr} {A : STy} (hT : rdTy T = some A) {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n}
    {Δ : MLCtx ζ (List.nil : List Name).length n} {t : Metalean.Expr ζ 0 n}
    (ht : TrM E B (List.nil : List Name) Γ Δ
      (.app (.app (.app (.app (.app (.const ``ite us) T) p) i) x) y) t) :
    ∃ t0 p' i' x' y', trH B ηs.N (.const ``ite us) = some t0 ∧ iteTyB E t0 = true ∧
      t = .app (.app (.app (.app (.app t0.wkClosed (tyM ηs A)) p') i') x') y' ∧
      TrM E B (List.nil : List Name) Γ Δ p p' ∧ TrM E B (List.nil : List Name) Γ Δ i i' ∧
      TrM E B (List.nil : List Name) Γ Δ x x' ∧ TrM E B (List.nil : List Name) Γ Δ y y' := by
  obtain ⟨t0, h1, h2⟩ := h.ty
  obtain ⟨f₁, y', rfl, ht, hy⟩ := trM_app_const (lps := List.nil)
    (f := .app (.app (.app (.app (.const ``ite us) T) p) i) x) h.const ht
  obtain ⟨f₂, x', rfl, ht, hx⟩ := trM_app_const (lps := List.nil)
    (f := .app (.app (.app (.const ``ite us) T) p) i) h.const ht
  obtain ⟨f₃, i', rfl, ht, hi⟩ := trM_app_const (lps := List.nil)
    (f := .app (.app (.const ``ite us) T) p) h.const ht
  obtain ⟨f₄, p', rfl, ht, hp⟩ := trM_app_const (lps := List.nil) (f := .app (.const ``ite us) T) h.const ht
  obtain ⟨f₅, T', rfl, ht, hT'⟩ := trM_app_const (lps := List.nil) h.const ht
  obtain rfl := trH_sound hB h1 ht
  obtain rfl := trM_rdTy (lps := List.nil) hB hT hT'
  exact ⟨t0, p', i', x', y', h1, h2, rfl, hp, hi, hx, hy⟩

/-- **A typed translation of a term of the fragment has the type of its simple type** (`ctyped_typed`). -/
theorem otyped_typed (hE : EnvWF E) (hB : NatB B ηs) (henv : ProgEnv P ζ E B)
    (hsub : SubEnv σ.decls P) {Θ : List STy} {e : Lean.Expr} {A : STy} (h : OTyped fb σ E B ηs Θ e A) :
    ∀ {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n} {Δ : MLCtx ζ (List.nil : List Name).length n}
      {t X : Metalean.Expr ζ 0 n}, CtxOK (lps := List.nil) ηs Θ Γ Δ → CtxWF E Γ →
      TrM E B (List.nil : List Name) Γ Δ e t → Defeq E Γ t t X → Defeq E Γ t t (tyM ηs A) := by
  induction h with
  | bvar hi =>
    intro n Γ Δ t X hΔ hΓ ht hX
    exact ctyped_typed (fb := fb) (σ := σ) (lps := List.nil) hE hB henv hsub (.bvar hi) hΔ hΓ ht hX
  | lam hT _ ih =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain ⟨T', b', rfl, hT', hb⟩ := EraseProof.Steps.trM_lam_inv ht
    obtain rfl := trM_rdTy hB hT hT'
    obtain ⟨Y, hd, hY, -⟩ := hX.lam_inv
    exact TypeEq.lam_congr hd.typeEq (ih (.cons _ hΔ) (hΓ.snoc hd) hb hY)
  | app _ hf _ ih1 ih2 =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain ⟨f', a', rfl, hf', ha'⟩ := trM_app_otyped (lps := List.nil) hB henv hsub hf ht
    obtain ⟨Y, Z, hY, hY', -⟩ := hX.app_inv
    have := (ih1 hΔ hΓ hf' hY).app (ih2 hΔ hΓ ha' hY')
    rwa [tyM_inst] at this
  | lit =>
    intro n Γ Δ t X hΔ hΓ ht hX
    exact ctyped_typed (fb := fb) (σ := σ) (lps := List.nil) hE hB henv hsub .lit hΔ hΓ ht hX
  | zero =>
    intro n Γ Δ t X hΔ hΓ ht hX
    exact ctyped_typed (fb := fb) (σ := σ) (lps := List.nil) hE hB henv hsub .zero hΔ hΓ ht hX
  | succ _ ih =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain ⟨a', rfl, ha'⟩ := trM_succ_inv (lps := List.nil) hB ht
    have hr := hX.ctor_result
    have e : (Metalean.Expr.ind ηs.N 0 ![] ![] (((E.get ηs.N).block.ctors 0 1).targetIndex ![] ![] ![]) :
        Metalean.Expr ζ 0 n) = natM ηs.N := by
      unfold natM; congr 1; exact fin0_fun _ _
    rw [e] at hr
    exact hr.conv hX
  | natRec hT hC _ _ _ ih1 ih2 ih3 =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain ⟨ls, l, ps, ms, mins, is, m', rfl, hM, hz, hs, hm⟩ := trM_natRec_inv (lps := List.nil) hB ht
    obtain ⟨T', C', hM', hT', hC'⟩ := EraseProof.Steps.trM_lam_inv hM
    obtain rfl := trM_rdTy hB hT hT'
    obtain rfl := trM_rdTy hB hC hC'
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hres, -⟩ := hX.recr_inv
    have h1 := hres.right
    have h2 := hX.recr_result
    simp only [Metalean.Inductive.motiveResult] at h1 h2
    rw [Metalean.Expr.apps_zero, hM'] at h1 h2
    have h3 := (WHRed.beta (E := E)).defeq hE hΓ h1
    rw [tyM_inst] at h3
    exact (h2.trans (.ofDefEq h3)).conv hX
  | bool b hb =>
    intro n Γ Δ t X hΔ hΓ ht hX
    exact ctyped_typed (fb := fb) (σ := σ) (lps := List.nil) hE hB henv hsub (.bool b hb) hΔ hΓ ht hX
  | boolRec _ h0 hT hC _ _ _ ih1 ih2 ih3 =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain ⟨ls, l, ps, ms, mins, is, m', rfl, hM, hz, hs, hm⟩ :=
      trM_boolRec_inv (lps := List.nil) (boolRec_bound hB henv hsub h0) ht
    obtain ⟨T', C', hM', hT', hC'⟩ := EraseProof.Steps.trM_lam_inv hM
    obtain rfl := trM_rdTy hB hT hT'
    obtain rfl := trM_rdTy hB hC hC'
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hres, -⟩ := hX.recr_inv
    have h1 := hres.right
    have h2 := hX.recr_result
    simp only [Metalean.Inductive.motiveResult] at h1 h2
    rw [Metalean.Expr.apps_zero, hM'] at h1 h2
    have h3 := (WHRed.beta (E := E)).defeq hE hΓ h1
    rw [tyM_inst] at h3
    exact (h2.trans (.ofDefEq h3)).conv hX
  | delta _ _ hu _ _ ih =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain ⟨nl, η, ls, -, rfl, hb, hred⟩ := trM_delta_inv (lps := List.nil) henv hsub hu ht
    obtain ⟨u, hty⟩ := (hE.entryWF η).constType (Γ := .nil) ls
    have hc : Defeq E .nil (.const η ls) (.const η ls) _ := .constDF hty
    have hd := hred.defeq hE .nil hc
    have hb' := ih .nil .nil hb hd.right
    have := (TypeEq.conv (Defeq.uniqTy hE .nil hd.right hb') hc).wkClosed (Γ := Γ)
    rwa [tyM_wkClosed, Metalean.Expr.wkClosed_const] at this
  | op hh _ _ ih1 ih2 =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain ⟨h', a', b', rfl, hh', ha', hb'⟩ := trM_op_inv hh.const ht
    obtain ⟨_, _, hY, hYb, -⟩ := hX.app_inv
    obtain ⟨_, _, hZ, hZa, -⟩ := hY.app_inv
    have h1 := (hh.ty.typed hE hB hΓ hh' hZ).app (ih1 hΔ hΓ ha' hZa)
    rw [tyM_inst] at h1
    have h2 := h1.app (ih2 hΔ hΓ hb' hYb)
    rwa [tyM_inst] at h2
  | num hh =>
    intro n Γ Δ t X hΔ hΓ ht hX
    exact hh.ty.typed hE hB hΓ ht hX
  | dec _ _ hd =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain ⟨t0, p', i', -, h2, rfl, -, -⟩ := hd.inv hB ht
    exact synT_sound hE (synT_dec h2 p' i') hΓ hX
  | @ite _ _ _ _ _ _ _ _ _ _ A _ _ hi hT =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain ⟨t0, p', i', x', y', -, h2, rfl, -⟩ := hi.inv hB hT ht
    exact synT_sound hE (synT_ite h2 A p' i' x' y') hΓ hX

/-- **At the type `Nat` the simple type is `Nat`** (`ctyped_nat`). -/
theorem otyped_nat (hE : EnvWF E) (hB : NatB B ηs) (henv : ProgEnv P ζ E B)
    (hsub : SubEnv σ.decls P) {e : Lean.Expr} {A : STy} (h : OTyped fb σ E B ηs List.nil e A)
    {t : Metalean.Expr ζ 0 0} (ht : TrM E B (List.nil : List Name) .nil List.nil e t)
    (hX : Defeq E .nil t t (natM ηs.N)) : A = .nat := by
  have h1 := Defeq.uniqTy hE .nil (otyped_typed hE hB henv hsub h .nil .nil ht hX) hX
  cases A with
  | nat => rfl
  | bool => exact absurd h1 (boolM_ne_natM (lps := List.nil) hE .nil)
  | arr => exact absurd h1 (TypeEq.forallE_ne_ind hE .nil)

/-! ## The connecting lemma -/

variable {ρ : RParams} {C : Lean.Expr → Lean.Expr → Prop} {Ep : ErParams ζ} {pf : ProofOracle ζ}

theorem instL_num {γ : List Lean.Expr} {h : Lean.Expr} (hb : LBnd 0 h) : instL γ h = h :=
  instL_closed (lbnd_closed hb) γ

/-- Related values of the result of an operation. -/
theorem rel_res (hBD : BoolDecl σ) {t : PR} {r : OpRes} (hb : r = .bool → fb = true) {x y : Nat}
    {v : Lean.Expr} (hv : ResV (resOf t r x y) v) :
    Rel (fb := fb) ρ σ C r.ty v (resL (resOf t r x y)) := by
  cases r with
  | nat => exact ⟨_, hv, rfl⟩
  | bool => exact ⟨hb rfl, _, by rw [show v = _ from hv]; exact boolVal hBD _ _, rfl⟩

/-- **The connecting lemma for the fragment with operations** (`connect`). -/
theorem connectO (hL : LamOK fb ρ) (hE : EnvWF E) (hB : NatB B ηs) (henv : ProgEnv P ζ E B)
    (hsub : SubEnv σ.decls P) (hR : NatRecOK σ) (hBD : BoolDecl σ) (hpf : OracleOK E pf)
    (hEp : EpOKO E B Ep pf ηs) (hlev : LevOK E ηs)
    {Θ : List STy} {e : Lean.Expr} {A : STy} (h : OTyped fb σ E B ηs Θ e A) :
    ∀ {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n} {Δ : MLCtx ζ (List.nil : List Name).length n}
      {t X : Metalean.Expr ζ 0 n} {γ : List Lean.Expr} {δ : List LBTerm},
      CtxOK (lps := List.nil) ηs Θ Γ Δ → CtxWF E Γ → TrM E B (List.nil : List Name) Γ Δ e t →
      Defeq E Γ t t X → REnv fb ρ σ C Θ γ δ →
      ∃ v w, Rel (fb := fb) ρ σ C A v w ∧ SrcEvalMA σ C (instL γ e) v ∧
        Ev ρ (substl δ (erS Ep pf Γ t)) w := by
  have hEnv := @hsub
  induction h with
  | bvar hi =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ (otyped_typed (fb := fb) hE hB henv hsub (.bvar hi) hΔ hΓ ht hX)
    obtain ⟨v, rfl, hv, -⟩ := hΔ.find.2 hi (CasesWhred.trM_bvar_inv ht)
    obtain ⟨x, y, hx, hy, hR⟩ := hγ.get hi
    have hn := hΔ.find.1
    have hlt := (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨hj, hy'⟩ := List.getElem?_eq_some_iff.1 hy
    refine ⟨x, y, hR, by rw [instL_bvar hγ.facts.2.2.1 hx]; exact hR.self, ?_⟩
    have hvi : n - 1 - v.val = _ := (congrArg (n - 1 - ·) hv).trans (Nat.sub_sub_self (by omega))
    rw [erS_var, boxIf_of_not hp, hvi, substl_bvar δ _ hγ.facts.2.2.2.2 hj, hy']
    exact hR.tself hL
  | @lam Θ m T b bi A A' hT hb ih =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ (otyped_typed hE hB henv hsub (.lam hT hb) hΔ hΓ ht hX)
    obtain ⟨T', b', rfl, hT', hb'⟩ := EraseProof.Steps.trM_lam_inv ht
    obtain rfl := trM_rdTy hB hT hT'
    obtain ⟨Y, hd, hY, -⟩ := hX.lam_inv
    obtain ⟨g1, g2, g3, g4, g5⟩ := hγ.facts
    have hcl : ClosedE6 (instL γ (.lam m T b bi)) := by
      refine lbnd_closed (lbnd_instL γ _ (fun x hx => ClosedE6.lbnd (g3 x hx) 0) ?_)
      have := (OTyped.lam (n := m) (bi := bi) hT hb).lbnd
      rwa [g1] at this
    have hl : instL γ (.lam m T b bi) = .lam m (instL γ T) (instLd 1 γ b) bi := instLd_lam γ T b
    have htc : closedn 0 (substl δ (erS Ep pf Γ (.lam (tyM ηs A) b'))) = true := by
      refine TargetLift.closedn_substl δ _ 0 g5 ?_
      rw [Nat.zero_add, ← g2, hΔ.find.1]
      exact erS_closed hEp.closed Γ _
    rw [erS_lam, boxIf_of_not hp, substl_lambda] at htc ⊢
    refine ⟨_, _, ⟨hcl, htc, .atom rfl, m, _, _, bi, hl, fun a a' ha => ?_⟩,
      by rw [hl]; exact .atom trivial, .atom rfl⟩
    obtain ⟨r, r', hr, er, er'⟩ := ih (.cons _ hΔ) (hΓ.snoc hd) hb' hY (.cons ha hγ)
    refine ⟨r, r', hr, by rw [inst_instLd_one g3 ha.closed]; exact er, ?_⟩
    refine NaturalModel.SetModel.Real.Ev.beta (.atom rfl) (ha.tself hL) ?_
    rw [csubst_substl1 ha.tclosed δ _ g5]
    exact er'
  | app hs hf ha ih1 ih2 =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ (otyped_typed hE hB henv hsub (.app hs hf ha) hΔ hΓ ht hX)
    obtain ⟨f', a', rfl, hf', ha'⟩ := trM_app_otyped (lps := List.nil) hB henv hsub hf ht
    obtain ⟨Y, Z, hY, hY', -⟩ := hX.app_inv
    obtain ⟨g, g', hg, eg, eg'⟩ := ih1 hΔ hΓ hf' hY hγ
    obtain ⟨x, x', hx, ex, ex'⟩ := ih2 hΔ hΓ ha' hY' hγ
    obtain ⟨-, -, -, m, T, b, bi, rfl, hb⟩ := hg
    obtain ⟨r, r', hr, er, er'⟩ := hb x x' hx
    have hs' := not_short_instL hγ.facts.2.2.1 hγ.facts.2.2.2.1 hs
    rw [instL_app] at hs' ⊢
    refine ⟨r, r', hr, .beta hs' eg ex er, ?_⟩
    rw [erS_app, boxIf_of_not hp, substl_app]
    exact (evalHyps_holds.appSplit _ _ _).2 ⟨g', x', eg', ex', er'⟩
  | @lit Θ k =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    obtain ⟨η', hB', rfl⟩ := CasesWhred.trM_lit_inv ht
    rw [hB.ind] at hB'
    cases hB'
    refine ⟨_, _, ⟨k, rfl, rfl⟩, by rw [instL_lit]; exact .lit, ?_⟩
    rw [erS_numO hEp hpf hlev hΓ, substl_closed _ _ (lbNum_closed k)]
    exact hL.num k
  | zero =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    obtain rfl := trM_zero_inv (lps := List.nil) hB ht
    refine ⟨_, _, ⟨0, rfl, rfl⟩, by rw [instL_const7]; exact .natZero, ?_⟩
    rw [erS_numO hEp hpf hlev hΓ, substl_closed _ _ (lbNum_closed 0)]
    exact hL.num 0
  | succ ha ih =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ (otyped_typed hE hB henv hsub (.succ ha) hΔ hΓ ht hX)
    obtain ⟨a', rfl, ha'⟩ := trM_succ_inv (lps := List.nil) hB ht
    obtain ⟨_, _, _, -, -, hr, -⟩ := hX.ctor_inv
    obtain ⟨_, _, ⟨k, rfl, rfl⟩, ea, ea'⟩ := ih hΔ hΓ ha' (hr (0 : Fin 1)).right hγ
    refine ⟨_, _, ⟨k + 1, rfl, rfl⟩, by rw [instL_app, instL_const7]; exact .natSucc ea, ?_⟩
    rw [erS, boxIf_of_not hp, hEp.ctor]
    show Ev ρ (substl δ (LBTerm.app (.construct iidN 1 List.nil) (erS Ep pf Γ a'))) _
    rw [substl_app, substl_closed _ _ rfl]
    exact hL.c1 ea'
  | natRec hT hC hz hs hm ih1 ih2 ih3 =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ
      (otyped_typed hE hB henv hsub (.natRec hT hC hz hs hm) hΔ hΓ ht hX)
    obtain ⟨ls, l, ps, ms, mins, is, m', rfl, hM, hz', hs', hm'⟩ :=
      trM_natRec_inv (lps := List.nil) hB ht
    obtain ⟨_, _, _, _, _, -, -, -, hmi, -, hmaj, -, -⟩ := hX.recr_inv
    obtain ⟨zv, zw, rz, ez, ez'⟩ := ih1 hΔ hΓ hz' (hmi 0 (0 : Fin 2)).right hγ
    obtain ⟨sv, sw, rs, es, es'⟩ := ih2 hΔ hΓ hs' (hmi 0 (1 : Fin 2)).right hγ
    obtain ⟨_, _, ⟨k, rfl, rfl⟩, em, em'⟩ := ih3 hΔ hΓ hm' hmaj.right hγ
    obtain ⟨r, r', hr, er, er'⟩ := rel_natRec hL hR rz rs k ez es em
    refine ⟨r, r', hr, by simp only [instL_app, instL_const7]; exact er, ?_⟩
    rw [erS, boxIf_of_not hp, hEp.recr]
    show Ev ρ (substl δ (LBTerm.app (.app (.app recHN (erS Ep pf Γ (mins 0 0)))
      (erS Ep pf Γ (mins 0 1))) (erS Ep pf Γ m'))) _
    rw [substl_app, substl_app, substl_app, substl_closed _ _ (rfl : closedn 0 recHN = true)]
    exact hL.fixN_app rz.tclosed rs.tclosed (hL.head rz.tclosed rs.tclosed ez' es') em' er'
  | @bool Θ us b hb =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ (otyped_typed hE hB henv hsub (.bool b hb) hΔ hΓ ht hX)
    obtain ⟨ls, ps, fds, rs, rfl⟩ := trM_boolCtor_inv (lps := List.nil) hB b ht
    refine ⟨_, _, ⟨hb, b, boolVal hBD b us, rfl⟩,
      by rw [instL_const7]; exact (boolVal hBD b us).2.1, ?_⟩
    rw [erS, boxIf_of_not hp, hEp.bctor]
    have e : mkApps (.construct iidB (bIx b).val List.nil)
        ((List.ofFn fun f => erS Ep pf Γ (fds f)) ++ List.ofFn fun f => erS Ep pf Γ (rs f)) =
          lbBool b := by
      cases b <;> rfl
    refine Eq.mpr (congrArg (fun x => Ev ρ (substl δ x) (lbBool b)) e) ?_
    rw [substl_closed _ _ rfl]
    exact hL.bool hb b
  | boolRec hb h0 hT hC hf hs hm ih1 ih2 ih3 =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ
      (otyped_typed hE hB henv hsub (.boolRec hb h0 hT hC hf hs hm) hΔ hΓ ht hX)
    obtain ⟨ls, l, ps, ms, mins, is, m', rfl, hM, hf', hs', hm'⟩ :=
      trM_boolRec_inv (lps := List.nil) (boolRec_bound hB henv hsub h0) ht
    obtain ⟨_, _, _, _, _, -, -, -, hmi, -, hmaj, -, -⟩ := hX.recr_inv
    obtain ⟨fv, fw, rf, ef, ef'⟩ := ih1 hΔ hΓ hf' (hmi 0 (0 : Fin 2)).right hγ
    obtain ⟨sv, sw, rs, es, es'⟩ := ih2 hΔ hΓ hs' (hmi 0 (1 : Fin 2)).right hγ
    obtain ⟨mv, _, ⟨-, b, hbv, rfl⟩, em, em'⟩ := ih3 hΔ hΓ hm' hmaj.right hγ
    refine ⟨match b with | false => fv | true => sv, match b with | false => fw | true => sw, ?_, ?_, ?_⟩
    · cases b
      · exact rf
      · exact rs
    · simp only [instL_app, instL_const7]
      have := fun us M => boolRec_step h0 hBD (us := us) (M := M) ef es rf.self rs.self hbv em
      cases b <;> exact this _ _
    · rw [erS, boxIf_of_not hp, hEp.brecr]
      show Ev ρ (substl δ (caseB (erS Ep pf Γ m') (erS Ep pf Γ (mins 0 0)) (erS Ep pf Γ (mins 0 1)))) _
      rw [substl_caseB]
      refine hL.case hb b em' ?_
      cases b
      · exact ef'
      · exact es'
  | delta hk ho hu hlp hb ih =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ
      (otyped_typed hE hB henv hsub (.delta hk ho hu hlp hb) hΔ hΓ ht hX)
    obtain ⟨v0, η0, hc0⟩ := unfold_const henv hsub hu
    obtain ⟨ls0, h00, -⟩ := SrcDefeq.trM_const_inv' (lps := List.nil) hc0 ht
    obtain ⟨nl, η, ls, hnl, rfl, hbt, hred⟩ := trM_delta_inv (lps := List.nil) henv hsub hu ht
    cases h00
    obtain ⟨u, hty⟩ := (hE.entryWF η0).constType (Γ := .nil) ls0
    have hd := hred.defeq hE .nil (.constDF hty)
    obtain ⟨v, w, hr, ev, ev'⟩ := ih .nil .nil hbt hd.right .nil
    refine ⟨v, w, hr, by rw [instL_const7]; exact .delta hk hu ev, ?_⟩
    rw [erS, boxIf_of_not hp, substl_closed _ _ (hEp.closed.cst η0),
      hEp.cst η0 ls0 (by rw [hnl, hlp]; rfl) hc0 ho]
    exact ev'
  | @op Θ h a b t r hh ha hb ih1 ih2 =>
    intro n Γ Δ t' X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ (otyped_typed hE hB henv hsub (.op hh ha hb) hΔ hΓ ht hX)
    obtain ⟨h', a', b', rfl, hh', ha', hb'⟩ := trM_op_inv hh.const ht
    obtain ⟨_, _, hY, hYb, -⟩ := hX.app_inv
    obtain ⟨_, _, hZ, hZa, -⟩ := hY.app_inv
    obtain ⟨_, _, ⟨x, rfl, rfl⟩, ea, ea'⟩ := ih1 hΔ hΓ ha' hZa hγ
    obtain ⟨_, _, ⟨y, rfl, rfl⟩, eb, eb'⟩ := ih2 hΔ hΓ hb' hYb hγ
    obtain ⟨c, hs, hc, hev⟩ := hh.op
    obtain ⟨v, hv, ev⟩ := srcH_sound hBD hs hc ea eb
    refine ⟨v, _, rel_res hBD hh.bool hv, by simp only [instL_app, instL_num hh.bnd]; exact ev, ?_⟩
    have hp1 := pf_head hpf hΓ hX hp
    have hp2 := pf_head hpf hΓ hY hp1
    obtain ⟨t0, h1, -, h3⟩ := hh.ty
    obtain rfl := trH_sound hB h1 hh'
    obtain ⟨w, hw, ew⟩ := evH_sound hL hev
    have hlb : (HV.op c).lb = opLam t r := by simp only [HV.lb, hc]
    rw [hlb] at ew
    have he := erS_head hE hEp hpf hlev h1 hw h3 hΓ hZ (.inr hp2)
    have hwc : closedn 0 w = true := by
      have := trH_sound hB h1 (n := n) (Γ := Γ) (Δ := Δ) hh'
      exact lbH_closed hw
    rw [erS_app, boxIf_of_not hp, erS_app, boxIf_of_not hp1, he, substl_app, substl_app,
      substl_closed _ _ hwc]
    have hop := opLam_ev hL (opPR_spec hc).1 hh.bool x y
    obtain ⟨f1, y1, e1, e2, e3⟩ := (evalHyps_holds.appSplit _ _ _).1 hop
    obtain ⟨f2, x1, e4, e5, e6⟩ := (evalHyps_holds.appSplit _ _ _).1 e1
    obtain rfl := (hL.numF y).2 _ e2
    obtain rfl := (hL.numF x).2 _ e5
    have e7 : f2 = opLam t r := NaturalModel.SetModel.Real.Ev.det e4 (.atom rfl)
    subst e7
    exact (evalHyps_holds.appSplit _ _ _).2
      ⟨f1, _, (evalHyps_holds.appSplit _ _ _).2 ⟨_, _, ew, ea', e6⟩, eb', e3⟩
  | @num Θ h k hh =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ (hh.ty.typed hE hB hΓ ht hX)
    obtain ⟨t0, h1, -, h3⟩ := hh.ty
    obtain rfl := trH_sound hB h1 ht
    obtain ⟨w, hw, ew⟩ := evH_sound hL hh.ev
    refine ⟨_, _, ⟨k, rfl, rfl⟩, by rw [instL_num hh.bnd]; exact ev_run hh.src, ?_⟩
    rw [erS_head hE hEp hpf hlev h1 hw h3 hΓ hX (.inr hp), substl_closed _ _ (lbH_closed hw)]
    exact ew
  | @dec Θ us q d a b c hb hh hd ha hb' ih1 ih2 =>
    intro n Γ Δ t X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ (otyped_typed hE hB henv hsub (.dec hb hh hd ha hb') hΔ hΓ ht hX)
    obtain ⟨t0, p', i', h1, -, rfl, hp', hi'⟩ := hd.inv hB ht
    obtain ⟨_, _, hY, hYi, -⟩ := hX.app_inv
    obtain ⟨_, _, hZ, hZp, -⟩ := hY.app_inv
    -- the proposition
    obtain ⟨q', a₁, b₁, rfl, hq, ha₁, hb₁⟩ := trM_op_inv hh.cq hp'
    obtain ⟨tq, q1, q2⟩ := hh.tq
    obtain rfl := trH_sound hB q1 hq
    obtain ⟨_, _, hP, hPb, -⟩ := hZp.app_inv
    obtain ⟨_, _, -, hPa, -⟩ := hP.app_inv
    obtain ⟨_, _, -, -, ea₁⟩ := ih1 hΔ hΓ ha₁ hPa hγ
    obtain ⟨_, _, -, -, eb₁⟩ := ih2 hΔ hΓ hb₁ hPb hγ
    have eq := cmp_box hL hE hEp hpf hlev q1 hh.eq q2 hΓ hZp ea₁ eb₁
    -- the instance
    obtain ⟨d', a₂, b₂, rfl, hd', ha₂, hb₂⟩ := trM_op_inv hh.cd hi'
    obtain ⟨td, d1, d2, d3⟩ := hh.td
    obtain rfl := trH_sound hB d1 hd'
    obtain ⟨_, _, hI, hIb, -⟩ := hYi.app_inv
    obtain ⟨_, _, -, hIa, -⟩ := hI.app_inv
    obtain ⟨_, _, ⟨x, rfl, rfl⟩, ea, ea₂⟩ := ih1 hΔ hΓ ha₂ hIa hγ
    obtain ⟨_, _, ⟨y, rfl, rfl⟩, eb, eb₂⟩ := ih2 hΔ hΓ hb₂ hIb hγ
    have ei := cmp_bool hL hb hE hEp hpf hlev d1 hh.ed d2 d3 hΓ hYi ea₂ eb₂
    refine ⟨boolE (c.f x y), lbBool (c.f x y), ⟨hb, c.f x y, ?_, rfl⟩, ?_, ?_⟩
    · cases c.f x y
      · exact boolVal hBD false List.nil
      · exact boolVal hBD true List.nil
    · simp only [instL_app, instL_const7, instL_num hh.bq, instL_num hh.bd]
      exact ev_decideC hBD hh.atom hh.decl hd.src (ev_prop hh.sq ea eb) (ev_cmp hh.decl hh.sd ea eb)
    · have hp1 := pf_head hpf hΓ hX hp
      have hp2 := pf_head hpf hΓ hY hp1
      obtain ⟨hc, he⟩ := erS_constH (ρ := ρ) hL hE hEp hpf hlev h1 (v := .last 1) (by rfl) (by rfl) hΓ hZ hp2
      rw [erS_app (f := .app _ _), boxIf_of_not hp, erS_app (f := t0.wkClosed), boxIf_of_not hp1,
        substl_app, substl_app, substl_closed _ _ hc]
      exact ev_last1 he eq rfl ei rfl (hL.bool hb _)
  | @ite Θ us T q d a b t e c A hb hh hi hT ha hb' ht' he' ih1 ih2 ih3 ih4 =>
    intro n Γ Δ t₁ X γ δ hΔ hΓ ht hX hγ
    have hp := pf_false hpf hlev hΓ
      (otyped_typed hE hB henv hsub (.ite hb hh hi hT ha hb' ht' he') hΔ hΓ ht hX)
    obtain ⟨t0, p', i', x', y', h1, -, rfl, hp', hi', hx', hy'⟩ := hi.inv hB hT ht
    obtain ⟨_, _, h₁, hYy, -⟩ := hX.app_inv
    obtain ⟨_, _, h₂, hYx, -⟩ := h₁.app_inv
    obtain ⟨_, _, h₃, hYi, -⟩ := h₂.app_inv
    obtain ⟨_, _, h₄, hZp, -⟩ := h₃.app_inv
    obtain ⟨_, _, h₅, -, -⟩ := h₄.app_inv
    -- the proposition
    obtain ⟨q', a₁, b₁, rfl, hq, ha₁, hb₁⟩ := trM_op_inv hh.cq hp'
    obtain ⟨tq, q1, q2⟩ := hh.tq
    obtain rfl := trH_sound hB q1 hq
    obtain ⟨_, _, hP, hPb, -⟩ := hZp.app_inv
    obtain ⟨_, _, -, hPa, -⟩ := hP.app_inv
    obtain ⟨_, _, -, -, ea₁⟩ := ih1 hΔ hΓ ha₁ hPa hγ
    obtain ⟨_, _, -, -, eb₁⟩ := ih2 hΔ hΓ hb₁ hPb hγ
    have eq := cmp_box hL hE hEp hpf hlev q1 hh.eq q2 hΓ hZp ea₁ eb₁
    -- the instance
    obtain ⟨d', a₂, b₂, rfl, hd', ha₂, hb₂⟩ := trM_op_inv hh.cd hi'
    obtain ⟨td, d1, d2, d3⟩ := hh.td
    obtain rfl := trH_sound hB d1 hd'
    obtain ⟨_, _, hI, hIb, -⟩ := hYi.app_inv
    obtain ⟨_, _, -, hIa, -⟩ := hI.app_inv
    obtain ⟨_, _, ⟨x, rfl, rfl⟩, ea, ea₂⟩ := ih1 hΔ hΓ ha₂ hIa hγ
    obtain ⟨_, _, ⟨y, rfl, rfl⟩, eb, eb₂⟩ := ih2 hΔ hΓ hb₂ hIb hγ
    have ei := cmp_bool hL hb hE hEp hpf hlev d1 hh.ed d2 d3 hΓ hYi ea₂ eb₂
    -- the branches
    obtain ⟨tv, tw, rt, et, et'⟩ := ih3 hΔ hΓ hx' hYx hγ
    obtain ⟨ev, ew, re, ee, ee'⟩ := ih4 hΔ hΓ hy' hYy hγ
    refine ⟨if c.f x y then tv else ev, if c.f x y then tw else ew, ?_, ?_, ?_⟩
    · cases c.f x y
      · exact re
      · exact rt
    · have cT : ClosedE6 T := lbnd_closed (rdTy_lbnd hT)
      simp only [instL_app, instL_const7, instL_num hh.bq, instL_num hh.bd, instL_closed cT]
      exact ev_ite hBD hh.atom hh.decl hi.src (ev_rdTy hi.nat hi.bool hT) cT (ev_prop hh.sq ea eb)
        (ev_cmp hh.decl hh.sd ea eb) et rt.closed rt.self ee re.closed re.self
    · have p₁ := pf_head hpf hΓ hX hp
      have p₂ := pf_head hpf hΓ h₁ p₁
      have p₃ := pf_head hpf hΓ h₂ p₂
      have p₄ := pf_head hpf hΓ h₃ p₃
      have p₅ := pf_head hpf hΓ h₄ p₄
      obtain ⟨hc, he⟩ := erS_constH (ρ := ρ) hL hE hEp hpf hlev h1 (v := .ite) (by rfl) (by rfl) hΓ h₅ p₅
      have eT : Ev ρ (substl δ (erS Ep pf Γ (tyM ηs A))) .box := by
        rw [erS_tyM, substl_closed _ _ rfl]
        exact .atom rfl
      rw [erS_app (a := y'), boxIf_of_not hp, erS_app (a := x'), boxIf_of_not p₁, erS_app (f := .app (.app _ _) _),
        boxIf_of_not p₂, erS_app (f := .app t0.wkClosed _), boxIf_of_not p₃, erS_app (f := t0.wkClosed),
        boxIf_of_not p₄]
      simp only [substl_app]
      rw [substl_closed _ _ hc]
      exact ev_iteL hL hb (c.f x y) he eT rfl eq rfl ei et' rt.tclosed (rt.tself hL) ee' re.tclosed
        (re.tself hL)

/-- **At the type `Nat`** (`connect_nat`). -/
theorem connectO_nat (hL : LamOK fb ρ) (hE : EnvWF E) (hB : NatB B ηs) (henv : ProgEnv P ζ E B)
    (hsub : SubEnv σ.decls P) (hR : NatRecOK σ) (hBD : BoolDecl σ) (hpf : OracleOK E pf)
    (hEp : EpOKO E B Ep pf ηs) (hlev : LevOK E ηs)
    {e : Lean.Expr} {A : STy} (h : OTyped fb σ E B ηs List.nil e A) {t : Metalean.Expr ζ 0 0}
    (ht : TrM E B (List.nil : List Name) .nil List.nil e t) (hX : Defeq E .nil t t (natM ηs.N)) :
    ∃ n, SrcEvalMA σ C e (.lit (.natVal n)) ∧ ∀ w, Ev ρ (erS Ep pf .nil t) w ↔ w = lbNum n := by
  obtain rfl := otyped_nat hE hB henv hsub h ht hX
  obtain ⟨_, _, ⟨n, rfl, rfl⟩, h1, h2⟩ :=
    connectO (C := C) hL hE hB henv hsub hR hBD hpf hEp hlev h .nil .nil ht hX .nil
  exact ⟨n, h1, fun w => ⟨fun hw => NaturalModel.SetModel.Real.Ev.det hw h2, fun e => e ▸ h2⟩⟩

end

end Middle.Typed
