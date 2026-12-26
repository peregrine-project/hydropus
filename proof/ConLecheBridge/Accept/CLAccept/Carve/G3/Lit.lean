import CLAccept.Carve.Rules.DefEq
import CLAccept.Carve.Rules.Red
import CLAccept.Carve.MathlibBase

/-!
# The `Nat` literal rules

Metalean has no literals; a con-leche `Nat` literal is read through the binding `B.lit`. Under
`NatLitB E B env` (the head the binding gives `.lit (.natVal k)` is definitionally equal, in the
empty context, to the translation of its constructor form `natLitToConstructor k`, i.e. `Nat.zero`
or `Nat.succ` applied to the literal one below; once `Nat` is stored every literal is bound),
the literal rules below are admissible. The intended instance is the
binding of lean-to-lambdabox's `TrM`, the unary numerals of constructor nodes (`natLitHead`,
`EraseProof.natLitM`); there the translation of `Nat.succ` is the constructor's η-term, so the
two agree up to β (EraseProof's `ctorEta_defeq`), not syntactically, and the invariant is stated
by definitional equality:

* `Red.natLit` (a literal to its constructor form): `red_natLit_ml`;
* `Red.natSucc` (`Nat.succ` of a literal reading packs): `red_natSucc_ml`;
* `DefEq.natZero`: `defeq_natZero_ml`;
* `DefEq.natSucc` (unpack one layer): `defeq_natSucc_ml`, by `defeq_app`.

The structure `Open` of hypotheses asks `NatLitB B env` for these rules (`Open.natLits`).

`Red.strLit` (a `String` literal to `String.ofList` of a list of `Char.ofNat` literals)
is `red_strLit_ml`, by the same invariant at the `String` literals (`NatLitB.str`). `LitStep` is the
step of a fold that binds them, once `String`, `List` and `Char` are stored.

The rule for binary operations is a named hypothesis (the field `Open.red_natOp`: the operations `Nat.add`, `Nat.mul`, … folded by GMP
arithmetic; its admissibility needs the unary computation of each operation's definition in Metalean,
by its recursor, against con-leche's `natOpResult`).

MetaRocq has no literals (PCUIC's `tPrim` integers are a separate extension); lean4lean's
`Nat` literal extension reads them as `Nat.succ` iterates the same way.
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Subst Ren Expr Defeq TypeEq IsType CtxWF SubstWF)
open ConLeche (natLitToConstructor natZeroName natSuccName rawNatLit? natLitStored
  strLitToConstructor)

variable {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {lps : LvCtx}

/-- **The binding reads `Nat` literals as unary numerals**, up to definitional equality: a bound
literal's head is definitionally equal (closed) to the translation of its constructor form, and
once `Nat` is stored (`natLitStored`, the guard of the reduction rules) every literal is bound. -/
structure NatLitB (E : Env ζ) (B : CBinds ζ) (env : ConLeche.Env) : Prop where
  lit : ∀ (lps : LvCtx) (k : Nat) (h : LitHead ζ), B.lit (.natVal k) = some h →
    ∃ (y T : Expr ζ lps.ℓ 0), TrX B lps 0 0 (natLitToConstructor k) y ∧
      E[.nil] ⊢ h.term (ℓ := lps.ℓ) ≡ y : T
  stored : natLitStored env = true → ∀ k : Nat, ∃ h, B.lit (.natVal k) = some h
  /-- A bound `String` literal's head is definitionally equal to the translation of its constructor
  form, `String.ofList` of a list of characters (`red_strLit_ml`). -/
  str : ∀ (lps : LvCtx) (s : String) (h : LitHead ζ), B.lit (.strVal s) = some h →
    ∃ (y T : Expr ζ lps.ℓ 0), TrX B lps 0 0 (strLitToConstructor s) y ∧
      E[.nil] ⊢ h.term (ℓ := lps.ℓ) ≡ y : T
  /-- `String` literals are bound only where `Nat` is stored: their characters are `Nat` literals. -/
  strNat : ∀ (s : String) (h : LitHead ζ), B.lit (.strVal s) = some h → natLitStored env = true

/-- Where `Nat` is not stored, no `String` literal is bound. -/
theorem NatLitB.noStr {env : ConLeche.Env} (hN : NatLitB E B env) (h : natLitStored env = false)
    (s : String) : B.lit (.strVal s) = none := by
  cases hs : B.lit (.strVal s) with
  | none => rfl
  | some _ => rw [hN.strNat s _ hs] at h; cases h

theorem noProj_strLitToConstructor (s : String) : NoProj (strLitToConstructor s) := by
  refine ⟨trivial, ?_⟩
  induction s.toList with
  | nil => exact ⟨trivial, trivial⟩
  | cons c l ih => exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, ih⟩

theorem fvTys_strLitToConstructor (tys : Nat → CExpr) (d : Nat) (s : String) :
    FvTys tys d (strLitToConstructor s) := by
  refine ⟨trivial, ?_⟩
  induction s.toList with
  | nil => exact ⟨trivial, trivial⟩
  | cons c l ih => exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, ih⟩

/-- **A step that binds `String` literals only**: the constants, the structures and the literals bound
before are kept; a new literal is a `String` literal, read as the translation of its constructor form,
which has the translation of `String` as its type. -/
structure LitStep (E : Env ζ) (B B' : CBinds ζ) : Prop where
  const : B'.const = B.const
  proj : B'.proj = B.proj
  old : ∀ {l h}, B.lit l = some h → B'.lit l = some h
  new : ∀ {l h}, B'.lit l = some h → B.lit l = none → ∃ s, l = .strVal s ∧
    ∀ lps : LvCtx, ∃ T : Expr ζ lps.ℓ 0,
      TrX B lps 0 0 (strLitToConstructor s) (h.term (ℓ := lps.ℓ)) ∧
        TrX B lps 0 0 (.const ConLeche.stringName []) T ∧ E[.nil] ⊢ h.term (ℓ := lps.ℓ) : T

/-- `NatLitB` holds for a binding without literals in an environment without `Nat` (the states of
the fold for programs that declare no constant named `Nat`, `Nat.zero` or
`Nat.succ`: the fold's binding keeps the empty literal binding of its base, by
`extendBinds`). -/
theorem natLitB_empty {env : ConLeche.Env} (hB : ∀ l, B.lit l = none)
    (hs : natLitStored env = false) : NatLitB E B env where
  lit _ k h hk := by rw [hB] at hk; cases hk
  stored h := by rw [hs] at h; cases h
  str _ _ _ h := by rw [hB] at h; cases h
  strNat _ _ h := by rw [hB] at h; cases h

/-- The translation of a closed term at any opening depth `d ≤ n`. -/
theorem TrX.closedAt {e : CExpr} {x : Expr ζ lps.ℓ 0} (h : TrX B lps 0 0 e x) {d n : Nat}
    (hdn : d ≤ n) : TrX B lps d n e (x.wkClosed (n := n)) := by
  have := h.rename (d' := d) (m := n) (Fin.castLE (Nat.zero_le n))
    (fun i _ => absurd i.isLt (by omega)) (fun i _ => absurd i.isLt (by omega))
    (Nat.zero_le d) (by omega)
  have e2 := wkClosed_rename x (n := 0) (m := n) (Fin.castLE (Nat.zero_le n))
  rw [show x.wkClosed (n := 0) = x from rfl] at e2
  rwa [e2] at this

/-- A literal's translation is definitionally equal to its constructor form's, in every
context. -/
theorem NatLitB.toCtor {env : ConLeche.Env} (hN : NatLitB E B env) {d k : Nat}
    {x : Expr ζ lps.ℓ d} (hx : TrX B lps d d (.lit (.natVal k)) x) :
    ∃ (y T : Expr ζ lps.ℓ d), TrX B lps d d (natLitToConstructor k) y ∧
      ∀ Γ : Ctx ζ lps.ℓ 0 d, E[Γ] ⊢ x ≡ y : T := by
  cases hx with
  | @lit _ _ h hn hB =>
    obtain ⟨y, T, hy, hd⟩ := hN.lit lps k h hB
    exact ⟨_, _, hy.closed d, fun Γ => Defeq.wkClosed hd⟩

/-- The constructor form's translation is definitionally equal to a literal's translation, once
`Nat` is stored. -/
theorem NatLitB.ofCtor {env : ConLeche.Env} (hN : NatLitB E B env)
    (hs : natLitStored env = true) {d k : Nat} {y : Expr ζ lps.ℓ d}
    (hy : TrX B lps d d (natLitToConstructor k) y) :
    ∃ (x T : Expr ζ lps.ℓ d), TrX B lps d d (.lit (.natVal k)) x ∧
      ∀ Γ : Ctx ζ lps.ℓ 0 d, E[Γ] ⊢ x ≡ y : T := by
  obtain ⟨h, hB⟩ := hN.stored hs k
  have hl : TrX B lps d d (.lit (.natVal k)) (h.term (ℓ := lps.ℓ)).wkClosed :=
    .lit (Nat.le_refl d) hB
  obtain ⟨y', T, hy', hd⟩ := hN.toCtor hl
  rw [TrX.det_np (noProj_natLitToConstructor k) hy' hy] at hd
  exact ⟨_, T, hl, hd⟩

theorem fvTys_natLitToConstructor (tys : Nat → CExpr) (d k : Nat) :
    FvTys tys d (natLitToConstructor k) := by
  cases k <;> simp [natLitToConstructor, FvTys]

/-- Two terms definitionally equal at some type, one of them typed at `U`, are equal at `U`. -/
theorem defeq_at (hE : Metalean.EnvWF E) {n : Nat} {Γ : Ctx ζ lps.ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {x y T U : Expr ζ lps.ℓ n} (h : E[Γ] ⊢ x ≡ y : T) (hx : E[Γ] ⊢ x : U) :
    E[Γ] ⊢ x ≡ y : U :=
  (Defeq.uniqTy hE hΓ h.left hx).conv h

/-- A literal reading (`rawNatLit?`) translates, up to definitional equality, as the literal. -/
theorem NatLitB.ofRaw {env : ConLeche.Env} (hN : NatLitB E B env) (hE : Metalean.EnvWF E)
    (hs : natLitStored env = true) {d k : Nat} {w : CExpr} {x U : Expr ζ lps.ℓ d}
    {Γ : Ctx ζ lps.ℓ 0 d} (hΓ : E[Γ] ⊢ ok)
    (hw : rawNatLit? w = some k) (hx : TrX B lps d d w x) (hxU : E[Γ] ⊢ x : U) :
    ∃ x', TrX B lps d d (.lit (.natVal k)) x' ∧ E[Γ] ⊢ x' ≡ x : U := by
  match w, hw with
  | .lit (.natVal m), hw =>
    simp only [rawNatLit?, Option.some.injEq] at hw; subst hw; exact ⟨x, hx, hxU⟩
  | .const c [], hw =>
    simp only [rawNatLit?] at hw
    split at hw
    · rename_i hc; subst hc
      simp only [Option.some.injEq] at hw; subst hw
      obtain ⟨x', T, hx', hd⟩ := hN.ofCtor hs (k := 0) hx
      exact ⟨x', hx', ((defeq_at hE hΓ (hd Γ).symm hxU)).symm⟩
    · cases hw

/-! ## The rules -/

/-- **`Red.strLit`**: a `String` literal is definitionally equal to its constructor form. -/
theorem red_strLit_ml {env : ConLeche.Env} (hN : NatLitB E B env) (hE : Metalean.EnvWF E) {d : Nat}
    {s : String} : RedML E B lps d (.lit (.strVal s)) (strLitToConstructor s) := by
  intro Γ tys hΓ _ x T hx hxT
  cases hx with
  | @lit _ _ h _ hB =>
    obtain ⟨y, T₀, hy, hd⟩ := hN.str lps s h hB
    exact ⟨_, hy.closed d, fvTys_strLitToConstructor tys d s,
      defeq_at hE hΓ.wf (Defeq.wkClosed hd) hxT⟩

/-- **`Red.natLit`**: the literal is definitionally equal to its constructor form. -/
theorem red_natLit_ml {env : ConLeche.Env} (hN : NatLitB E B env) (hE : Metalean.EnvWF E)
    {d k : Nat} : RedML E B lps d (.lit (.natVal k)) (natLitToConstructor k) := by
  intro Γ tys hΓ _ x T hx hxT
  obtain ⟨y, T₀, hy, hd⟩ := hN.toCtor hx
  exact ⟨y, hy, fvTys_natLitToConstructor tys d k, defeq_at hE hΓ.wf (hd Γ) hxT⟩

/-- **`DefEq.natZero`**: the literal `0` against `Nat.zero`. -/
theorem defeq_natZero_ml {env : ConLeche.Env} (hN : NatLitB E B env) (hE : Metalean.EnvWF E)
    {d : Nat} : DefEqML E B lps d (.lit (.natVal 0)) (.const natZeroName []) := by
  intro Γ tys hΓ _ _ x y A A' hx hy hxA _
  obtain ⟨y₀, T₀, hy₀, hd⟩ := hN.toCtor (k := 0) hx
  have hy₀' : TrX B lps d d (.const natZeroName []) y₀ := hy₀
  rw [TrX.det_np (e := .const natZeroName []) trivial hy hy₀']
  exact .inl (defeq_at hE hΓ.wf (hd Γ) hxA)

/-- **`DefEq.natSucc`**: the literal `k + 1` is definitionally equal to the translation of
`Nat.succ` of the literal `k`; then application congruence (`defeq_app`). -/
theorem defeq_natSucc_ml {env : ConLeche.Env} (hN : NatLitB E B env) (hE : Metalean.EnvWF E)
    {d k : Nat} {b : CExpr} (h : DefEqML E B lps d (.lit (.natVal k)) b) :
    DefEqML E B lps d (.lit (.natVal (k + 1))) (.app (.const natSuccName []) b) := by
  intro Γ tys hΓ hfa hfb x y A A' hx hy hxA hyA'
  obtain ⟨y₀, T₀, hy₀, hd⟩ := hN.toCtor (k := k + 1) hx
  have hy₀' : TrX B lps d d (.app (.const natSuccName []) (.lit (.natVal k))) y₀ := hy₀
  have hxy₀ : E[Γ] ⊢ x ≡ y₀ : A := defeq_at hE hΓ.wf (hd Γ) hxA
  rcases defeq_app (f₁ := .const natSuccName []) (a₁ := .lit (.natVal k)) hE (defeq_refl_np trivial) h Γ tys
    hΓ (by simp [FvTys]) hfb y₀ y A A' hy₀' hy hxy₀.right hyA' with h' | ⟨hp₀, hp⟩
  · exact .inl (hxy₀.trans h')
  · exact .inr ⟨⟨A, hxA, hp₀.of_type hE hΓ.wf hxy₀.right⟩, hp⟩

/-- **`Red.natSucc`**: `Nat.succ a` with `a` reducing to a literal reading `k` is
definitionally equal to `Nat.succ` of the literal `k` (argument congruence after inversion),
hence to the literal `k + 1`. -/
theorem red_natSucc_ml {env : ConLeche.Env} (hN : NatLitB E B env) (hE : Metalean.EnvWF E)
    (hs : natLitStored env = true) {d k : Nat} {a w : CExpr}
    (ha : RedML E B lps d a w) (hw : rawNatLit? w = some k) :
    RedML E B lps d (.app (.const natSuccName []) a) (.lit (.natVal (k + 1))) := by
  intro Γ tys hΓ hfv x T hx hxT
  cases hx with
  | @app _ _ _ S A' hS hA' =>
    obtain ⟨t₁, t', hSt, hAt, hT⟩ := hxT.app_inv
    obtain ⟨w', hw', -, hAw⟩ := ha Γ tys hΓ hfv.2 A' t₁ hA' hAt
    obtain ⟨x', hx', hx'w⟩ := hN.ofRaw hE hs hΓ.wf hw hw' hAw.right
    have hAx : E[Γ] ⊢ A' ≡ x' : t₁ := hAw.trans hx'w.symm
    obtain ⟨m, hm⟩ := hSt.regular
    obtain ⟨l₁, l₂, ht₁l, ht'l, -⟩ := hm.forallE_ty_inv
    have hres := ht'l.inst_congr hAx
    simp only [Expr.inst] at hres
    have happ : E[Γ] ⊢ .app S A' ≡ .app S x' : T :=
      hT.symm.conv (Defeq.appDF ht₁l ht'l hSt hAx hres)
    have hc : TrX B lps d d (natLitToConstructor (k + 1)) (.app S x') := .app hS hx'
    obtain ⟨z, T₁, hz, hzd⟩ := hN.ofCtor hs hc
    exact ⟨z, hz, trivial, happ.trans (defeq_at hE hΓ.wf (hzd Γ).symm happ.right)⟩

end CLAccept
