import EraseProof.MachineEnv.AddBeq

/-!
# `NatOpEq` for `Nat.sub`, `Nat.mul` and `Nat.shiftLeft`

As `AddBeq.lean` for `Nat.add`: the equations of Metalean's `Sub.Spec`, `Mul.Spec` and
`ShiftLeft.Spec` (`Checker/Fast/Acceleration/Sub.lean`, `Mul.lean`, `ShiftLeft.lean`) as open
equations of Metalean terms, the induction on Metalean's literals (Metalean's `LiteralRec`), and the
checks by `SlowF` on terms built without casts of heads.

* `Nat.sub` steps through `Nat.pred` (`x - (y+1) ≡ pred (x - y)`); `PredSchemas` are
  the three equations of Metalean's `Pred.Spec` (`base`, `step`, `congr`).
* `Nat.mul` steps through `Nat.add` (`x * (y+1) ≡ add (x * y) x`); its induction uses
  `NatOpEq` of the `Nat.add` that `B` binds and the typing of `Nat.add` (`addTy`, Metalean's
  `Mul.Spec.addCongr`).
* `Nat.shiftLeft` steps through `Nat.mul` (`x <<< (y+1) ≡ (mul 2 x) <<< y`); its
  induction uses `NatOpEq` of the bound `Nat.mul` and its own typing (`ty`, Metalean's
  `LiteralRec.opCongr`).

A congruence in the first argument of a binary operation (`op2_congr_left`) is the instantiation
(`Defeq.inst_congr`) of the operation's typing in the context `(x y : Nat)`.

Counterpart: Metalean's `Pred.Spec.eval`, `Sub.Spec.eval`, `Mul.Spec.eval`, `ShiftLeft.Spec.eval`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx Sigs Env)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)
open EraseProof.ProgModel.SlowF (holds_of_toBool ctxWF_nil)

namespace EraseProof.MachineEnv

variable {ζ : Sigs} {E : Env ζ} {kind kind' : ConstKind}

/-- **The equations of `Nat.pred`** (`Pred.base`, `Pred.step`, `Pred.congr` of Metalean). -/
structure PredSchemas (E : Env ζ) (ηNat : Head ζ (.inductive Metalean.Nat.sig))
    (ηP : Head ζ (.const kind 0)) : Prop where
  base : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ Metalean.Expr.op₁ ηP (Metalean.Expr.zero ηNat) ≡
    Metalean.Expr.zero ηNat : Metalean.Expr.nat ηNat
  step : E[ctxN ηNat] ⊢ Metalean.Expr.op₁ ηP (Metalean.Expr.succ ηNat (.var 0)) ≡ .var 0 :
    Metalean.Expr.nat ηNat
  ty : E[ctxN ηNat] ⊢ Metalean.Expr.op₁ ηP (.var 0) : Metalean.Expr.nat ηNat

/-- **The equations of `Nat.sub`** (`Sub.base`, `Sub.step` of Metalean) and those of the
`Nat.pred` it steps through. -/
structure SubSchemas (E : Env ζ) (ηNat : Head ζ (.inductive Metalean.Nat.sig))
    (ηP : Head ζ (.const kind' 0)) (ηOp : Head ζ (.const kind 0)) : Prop where
  pred : PredSchemas E ηNat ηP
  base : E[ctxN ηNat] ⊢ Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.zero ηNat) ≡ .var 0 :
    Metalean.Expr.nat ηNat
  step : E[ctxNN ηNat] ⊢ Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.succ ηNat (.var 1)) ≡
    Metalean.Expr.op₁ ηP (Metalean.Expr.op₂ ηOp (.var 0) (.var 1)) : Metalean.Expr.nat ηNat

/-- **The equations of `Nat.mul`** (`Mul.base`, `Mul.step`, `Mul.addCongr` of Metalean) at the
`Nat.add` constant `ηAdd`. -/
structure MulSchemas (E : Env ζ) (ηNat : Head ζ (.inductive Metalean.Nat.sig))
    (ηAdd : Head ζ (.const kind' 0)) (ηOp : Head ζ (.const kind 0)) : Prop where
  base : E[ctxN ηNat] ⊢ Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.zero ηNat) ≡
    Metalean.Expr.zero ηNat : Metalean.Expr.nat ηNat
  step : E[ctxNN ηNat] ⊢ Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.succ ηNat (.var 1)) ≡
    Metalean.Expr.op₂ ηAdd (Metalean.Expr.op₂ ηOp (.var 0) (.var 1)) (.var 0) :
    Metalean.Expr.nat ηNat
  addTy : E[ctxNN ηNat] ⊢ Metalean.Expr.op₂ ηAdd (.var 0) (.var 1) : Metalean.Expr.nat ηNat

/-- **The equations of `Nat.shiftLeft`** (`ShiftLeft.base`, `ShiftLeft.step` and
`LiteralRec.opCongr` of Metalean) at the `Nat.mul` constant `ηMul`. -/
structure ShlSchemas (E : Env ζ) (ηNat : Head ζ (.inductive Metalean.Nat.sig))
    (ηMul : Head ζ (.const kind' 0)) (ηOp : Head ζ (.const kind 0)) : Prop where
  base : E[ctxN ηNat] ⊢ Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.zero ηNat) ≡ .var 0 :
    Metalean.Expr.nat ηNat
  step : E[ctxNN ηNat] ⊢ Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.succ ηNat (.var 1)) ≡
    Metalean.Expr.op₂ ηOp (Metalean.Expr.op₂ ηMul (Metalean.Expr.natLit ηNat 2) (.var 0)) (.var 1) :
    Metalean.Expr.nat ηNat
  ty : E[ctxNN ηNat] ⊢ Metalean.Expr.op₂ ηOp (.var 0) (.var 1) : Metalean.Expr.nat ηNat

/-! ## Instantiation -/

section Inst
variable {ℓ n : Nat} (ηNat : Head ζ (.inductive Metalean.Nat.sig)) (ηOp : Head ζ (.const kind 0))
  (ηQ : Head ζ (.const kind' 0))

theorem inst_op1_succ (v : Metalean.Expr ζ ℓ 0) :
    (Metalean.Expr.op₁ ηOp (Metalean.Expr.succ ηNat (.var 0)) : Metalean.Expr ζ ℓ 1).inst v =
      Metalean.Expr.op₁ ηOp (Metalean.Expr.succ ηNat v) := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty, ext0_1, fun1_eq]

theorem inst_op1_var (v : Metalean.Expr ζ ℓ 0) :
    (Metalean.Expr.op₁ ηOp (.var 0) : Metalean.Expr ζ ℓ 1).inst v = Metalean.Expr.op₁ ηOp v := by
  simp [Metalean.Expr.inst, ext0_1]

theorem inst_op1_op (v : Metalean.Expr ζ ℓ 1) :
    (Metalean.Expr.op₁ ηQ (Metalean.Expr.op₂ ηOp (.var 0) (.var 1)) : Metalean.Expr ζ ℓ 2).inst v =
      Metalean.Expr.op₁ ηQ (Metalean.Expr.op₂ ηOp (.var 0) v) := by
  simp [Metalean.Expr.inst, ext1_2, ext0_2]

theorem inst_op1_oplit (v : Metalean.Expr ζ ℓ 0) (c : Nat) :
    (Metalean.Expr.op₁ ηQ (Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.natLit ηNat c)) :
      Metalean.Expr ζ ℓ 1).inst v =
      Metalean.Expr.op₁ ηQ (Metalean.Expr.op₂ ηOp v (Metalean.Expr.natLit ηNat c)) := by
  simp [Metalean.Expr.inst, ext0_1]

theorem inst_add_op (v : Metalean.Expr ζ ℓ 1) :
    (Metalean.Expr.op₂ ηQ (Metalean.Expr.op₂ ηOp (.var 0) (.var 1)) (.var 0) :
      Metalean.Expr ζ ℓ 2).inst v =
      Metalean.Expr.op₂ ηQ (Metalean.Expr.op₂ ηOp (.var 0) v) (.var 0) := by
  simp [Metalean.Expr.inst, ext1_2, ext0_2]

theorem inst_add_oplit (v : Metalean.Expr ζ ℓ 0) (c : Nat) :
    (Metalean.Expr.op₂ ηQ (Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.natLit ηNat c)) (.var 0) :
      Metalean.Expr ζ ℓ 1).inst v =
      Metalean.Expr.op₂ ηQ (Metalean.Expr.op₂ ηOp v (Metalean.Expr.natLit ηNat c)) v := by
  simp [Metalean.Expr.inst, ext0_1]

theorem inst_shl_op (v : Metalean.Expr ζ ℓ 1) :
    (Metalean.Expr.op₂ ηOp (Metalean.Expr.op₂ ηQ (Metalean.Expr.natLit ηNat 2) (.var 0)) (.var 1) :
      Metalean.Expr ζ ℓ 2).inst v =
      Metalean.Expr.op₂ ηOp (Metalean.Expr.op₂ ηQ (Metalean.Expr.natLit ηNat 2) (.var 0)) v := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty, ext1_2, ext0_2, fun1_eq]

theorem inst_shl_oplit (v : Metalean.Expr ζ ℓ 0) (c : Nat) :
    (Metalean.Expr.op₂ ηOp (Metalean.Expr.op₂ ηQ (Metalean.Expr.natLit ηNat 2) (.var 0))
      (Metalean.Expr.natLit ηNat c) : Metalean.Expr ζ ℓ 1).inst v =
      Metalean.Expr.op₂ ηOp (Metalean.Expr.op₂ ηQ (Metalean.Expr.natLit ηNat 2) v)
        (Metalean.Expr.natLit ηNat c) := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty, ext0_1, fun1_eq]

theorem inst_zero (v : Metalean.Expr ζ ℓ n) :
    (Metalean.Expr.zero ηNat : Metalean.Expr ζ ℓ (n + 1)).inst v = Metalean.Expr.zero ηNat := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty]

end Inst

/-! ## Congruences and the inductions -/

section Ind
variable {ηNat : Head ζ (.inductive Metalean.Nat.sig)}

theorem lit_typed (c : Nat) :
    E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ Metalean.Expr.natLit ηNat c : Metalean.Expr.nat ηNat :=
  Metalean.Expr.natLit_typed ηNat c

theorem lit_typed1 (c : Nat) :
    E[ctxN ηNat] ⊢ Metalean.Expr.natLit ηNat c : Metalean.Expr.nat ηNat :=
  Metalean.Expr.natLit_typed ηNat c

/-- Congruence of a binary operation in its first argument, from its typing. -/
theorem op2_congr_left {η : Head ζ (.const kind 0)}
    (hty : E[ctxNN ηNat] ⊢ Metalean.Expr.op₂ η (.var 0) (.var 1) : Metalean.Expr.nat ηNat)
    {u u' : Metalean.Expr ζ 0 0}
    (hu : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ u ≡ u' : Metalean.Expr.nat ηNat) (c : Nat) :
    E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ Metalean.Expr.op₂ η u (Metalean.Expr.natLit ηNat c) ≡
      Metalean.Expr.op₂ η u' (Metalean.Expr.natLit ηNat c) : Metalean.Expr.nat ηNat := by
  have h1 := Defeq.inst_congr hty (lit_typed1 c)
  rw [inst_var_var, inst_nat] at h1
  have h2 := Defeq.inst_congr h1 hu
  rwa [inst_var_lit, inst_var_lit, inst_nat] at h2

/-- `Nat.pred` on a term equal to a literal. -/
theorem pred_lit {ηP : Head ζ (.const kind 0)} (h : PredSchemas E ηNat ηP)
    {u : Metalean.Expr ζ 0 0} (a : Nat)
    (hu : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ u ≡ Metalean.Expr.natLit ηNat a : Metalean.Expr.nat ηNat) :
    E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ Metalean.Expr.op₁ ηP u ≡
      Metalean.Expr.natLit ηNat (Nat.pred a) : Metalean.Expr.nat ηNat := by
  have hc := Defeq.inst_congr h.ty hu
  rw [inst_op1_var, inst_op1_var, inst_nat] at hc
  refine hc.trans ?_
  cases a with
  | zero => exact h.base
  | succ a =>
    have h0 := Defeq.inst_congr h.step (lit_typed a)
    rwa [inst_op1_succ, inst_var0, inst_nat] at h0

/-- **`NatOpEq` for `Nat.sub`** from its equations and those of `Nat.pred`. -/
theorem natOpEq_sub {ηP : Head ζ (.const kind' 0)} {ηOp : Head ζ (.const kind 0)}
    (h : SubSchemas E ηNat ηP ηOp) : NatOpEq E ηNat ηOp (fun a b => a - b) := by
  refine NatOpEq.ofClosed fun a c => ?_
  induction c with
  | zero =>
    have h0 := Defeq.inst_congr h.base (lit_typed a)
    rw [inst_var_zero, inst_var0, inst_nat] at h0
    exact h0
  | succ c ih =>
    have h1 := Defeq.inst_congr h.step (lit_typed1 c)
    rw [inst_var_succ, inst_op1_op, inst_nat] at h1
    have h2 := Defeq.inst_congr h1 (lit_typed a)
    rw [inst_var_succlit, inst_op1_oplit, inst_nat] at h2
    rw [Nat.sub_succ]
    exact h2.trans (pred_lit h.pred _ ih)

/-- **`NatOpEq` for `Nat.mul`** from its equations and `NatOpEq` of the `Nat.add` it steps
through. -/
theorem natOpEq_mul {ηAdd : Head ζ (.const kind' 0)} {ηOp : Head ζ (.const kind 0)}
    (h : MulSchemas E ηNat ηAdd ηOp) (hadd : NatOpEq E ηNat ηAdd (fun a b => a + b)) :
    NatOpEq E ηNat ηOp (fun a b => a * b) := by
  refine NatOpEq.ofClosed fun a c => ?_
  induction c with
  | zero =>
    have h0 := Defeq.inst_congr h.base (lit_typed a)
    rw [inst_var_zero, inst_zero, inst_nat] at h0
    exact h0
  | succ c ih =>
    have h1 := Defeq.inst_congr h.step (lit_typed1 c)
    rw [inst_var_succ, inst_add_op, inst_nat] at h1
    have h2 := Defeq.inst_congr h1 (lit_typed a)
    rw [inst_var_succlit, inst_add_oplit, inst_nat] at h2
    rw [Nat.mul_succ]
    exact h2.trans ((op2_congr_left h.addTy ih a).trans (hadd _ _ _))

/-- **`NatOpEq` for `Nat.shiftLeft`** from its equations and `NatOpEq` of the `Nat.mul` it steps
through. -/
theorem natOpEq_shl {ηMul : Head ζ (.const kind' 0)} {ηOp : Head ζ (.const kind 0)}
    (h : ShlSchemas E ηNat ηMul ηOp) (hmul : NatOpEq E ηNat ηMul (fun a b => a * b)) :
    NatOpEq E ηNat ηOp (fun a b => a <<< b) := by
  refine NatOpEq.ofClosed fun a c => ?_
  induction c generalizing a with
  | zero =>
    have h0 := Defeq.inst_congr h.base (lit_typed a)
    rw [inst_var_zero, inst_var0, inst_nat] at h0
    exact h0
  | succ c ih =>
    have h1 := Defeq.inst_congr h.step (lit_typed1 c)
    rw [inst_var_succ, inst_shl_op, inst_nat] at h1
    have h2 := Defeq.inst_congr h1 (lit_typed a)
    rw [inst_var_succlit, inst_shl_oplit, inst_nat] at h2
    rw [Nat.shiftLeft_succ_inside]
    exact h2.trans ((op2_congr_left h.ty (hmul _ 2 a) c).trans (ih (2 * a)))

end Ind

/-! ## The checks without casts -/

section G
variable {ℓ n : Nat}

def op1G {nl : Nat} (ηOp : Head ζ (.const kind nl)) (h : nl = 0) (a : Metalean.Expr ζ ℓ n) :
    Metalean.Expr ζ ℓ n :=
  Metalean.Expr.app (.const ηOp (fun i => False.elim (by subst h; exact i.elim0))) a

theorem op1G_eq (ηOp : Head ζ (.const kind 0)) (a : Metalean.Expr ζ ℓ n) :
    op1G ηOp rfl a = Metalean.Expr.op₁ ηOp a := by
  unfold op1G
  congr 2

/-- The literal `2` built from the head at its own signature. -/
def twoG {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (h : ι = Metalean.Nat.sig) :
    Metalean.Expr ζ ℓ n :=
  succG η h (succG η h (zeroG η h))

theorem twoG_eq (η : Head ζ (.inductive Metalean.Nat.sig)) :
    (twoG η rfl : Metalean.Expr ζ ℓ n) = Metalean.Expr.natLit η 2 := by
  simp only [twoG, succG_eq, zeroG_eq, Metalean.Expr.natLit]

end G

/-- **The check of `PredSchemas`.** -/
def predSchemasG (k : Nat) (hE : EnvWF E) {ιN : Metalean.IndSig} {nl : Nat}
    (ηN : Head ζ (.inductive ιN)) (hN : ιN = Metalean.Nat.sig) (ηP : Head ζ (.const kind nl))
    (hP : nl = 0) : Bool :=
  (defeqCheck k hE (Γ := (Ctx.nil : Ctx ζ 0 0 0)) ctxWF_nil
      (natG ηN hN) (op1G ηP hP (zeroG ηN hN)) (zeroG ηN hN)).toBool &&
  (defeqCheck k hE (Γ := Ctx.nil.snoc (natG ηN hN)) (by subst hN; simpa [natG_eq] using ctxN_ok ηN)
      (natG ηN hN) (op1G ηP hP (succG ηN hN (.var 0))) (.var 0)).toBool &&
  (defeqCheck k hE (Γ := Ctx.nil.snoc (natG ηN hN)) (by subst hN; simpa [natG_eq] using ctxN_ok ηN)
      (natG ηN hN) (op1G ηP hP (.var 0)) (op1G ηP hP (.var 0))).toBool

theorem predSchemas_of_G {k : Nat} {hE : EnvWF E} {ηN : Head ζ (.inductive Metalean.Nat.sig)}
    {ηP : Head ζ (.const kind 0)} (h : predSchemasG k hE ηN rfl ηP rfl = true) :
    PredSchemas E ηN ηP := by
  simp only [predSchemasG, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have d0 := holds_of_toBool h0
  have d1 := holds_of_toBool h1
  have d2 := holds_of_toBool h2
  simp only [natG_eq, zeroG_eq, succG_eq, op1G_eq] at d0 d1 d2
  exact ⟨d0, d1, d2⟩

/-- **The check of `SubSchemas`.** -/
def subSchemasG (k : Nat) (hE : EnvWF E) {ιN : Metalean.IndSig} {nl nl' : Nat}
    (ηN : Head ζ (.inductive ιN)) (hN : ιN = Metalean.Nat.sig) (ηP : Head ζ (.const kind' nl'))
    (hP : nl' = 0) (ηOp : Head ζ (.const kind nl)) (hO : nl = 0) : Bool :=
  predSchemasG k hE ηN hN ηP hP &&
  (defeqCheck k hE (Γ := Ctx.nil.snoc (natG ηN hN)) (by subst hN; simpa [natG_eq] using ctxN_ok ηN)
      (natG ηN hN) (opG ηOp hO (.var 0) (zeroG ηN hN)) (.var 0)).toBool &&
  (defeqCheck k hE (Γ := (Ctx.nil.snoc (natG ηN hN)).snoc (natG ηN hN))
      (by subst hN; simpa [natG_eq] using ctxNN_ok ηN)
      (natG ηN hN) (opG ηOp hO (.var 0) (succG ηN hN (.var 1)))
      (op1G ηP hP (opG ηOp hO (.var 0) (.var 1)))).toBool

theorem subSchemas_of_G {k : Nat} {hE : EnvWF E} {ηN : Head ζ (.inductive Metalean.Nat.sig)}
    {ηP : Head ζ (.const kind' 0)} {ηOp : Head ζ (.const kind 0)}
    (h : subSchemasG k hE ηN rfl ηP rfl ηOp rfl = true) : SubSchemas E ηN ηP ηOp := by
  simp only [subSchemasG, Bool.and_eq_true] at h
  obtain ⟨⟨hp, h0⟩, h1⟩ := h
  have d0 := holds_of_toBool h0
  have d1 := holds_of_toBool h1
  simp only [natG_eq, zeroG_eq, succG_eq, opG_eq, op1G_eq] at d0 d1
  exact ⟨predSchemas_of_G hp, d0, d1⟩

/-- **The check of `MulSchemas`.** -/
def mulSchemasG (k : Nat) (hE : EnvWF E) {ιN : Metalean.IndSig} {nl nl' : Nat}
    (ηN : Head ζ (.inductive ιN)) (hN : ιN = Metalean.Nat.sig) (ηA : Head ζ (.const kind' nl'))
    (hA : nl' = 0) (ηOp : Head ζ (.const kind nl)) (hO : nl = 0) : Bool :=
  (defeqCheck k hE (Γ := Ctx.nil.snoc (natG ηN hN)) (by subst hN; simpa [natG_eq] using ctxN_ok ηN)
      (natG ηN hN) (opG ηOp hO (.var 0) (zeroG ηN hN)) (zeroG ηN hN)).toBool &&
  (defeqCheck k hE (Γ := (Ctx.nil.snoc (natG ηN hN)).snoc (natG ηN hN))
      (by subst hN; simpa [natG_eq] using ctxNN_ok ηN)
      (natG ηN hN) (opG ηOp hO (.var 0) (succG ηN hN (.var 1)))
      (opG ηA hA (opG ηOp hO (.var 0) (.var 1)) (.var 0))).toBool &&
  (defeqCheck k hE (Γ := (Ctx.nil.snoc (natG ηN hN)).snoc (natG ηN hN))
      (by subst hN; simpa [natG_eq] using ctxNN_ok ηN)
      (natG ηN hN) (opG ηA hA (.var 0) (.var 1)) (opG ηA hA (.var 0) (.var 1))).toBool

theorem mulSchemas_of_G {k : Nat} {hE : EnvWF E} {ηN : Head ζ (.inductive Metalean.Nat.sig)}
    {ηA : Head ζ (.const kind' 0)} {ηOp : Head ζ (.const kind 0)}
    (h : mulSchemasG k hE ηN rfl ηA rfl ηOp rfl = true) : MulSchemas E ηN ηA ηOp := by
  simp only [mulSchemasG, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have d0 := holds_of_toBool h0
  have d1 := holds_of_toBool h1
  have d2 := holds_of_toBool h2
  simp only [natG_eq, zeroG_eq, succG_eq, opG_eq] at d0 d1 d2
  exact ⟨d0, d1, d2⟩

/-- **The check of `ShlSchemas`.** -/
def shlSchemasG (k : Nat) (hE : EnvWF E) {ιN : Metalean.IndSig} {nl nl' : Nat}
    (ηN : Head ζ (.inductive ιN)) (hN : ιN = Metalean.Nat.sig) (ηM : Head ζ (.const kind' nl'))
    (hM : nl' = 0) (ηOp : Head ζ (.const kind nl)) (hO : nl = 0) : Bool :=
  (defeqCheck k hE (Γ := Ctx.nil.snoc (natG ηN hN)) (by subst hN; simpa [natG_eq] using ctxN_ok ηN)
      (natG ηN hN) (opG ηOp hO (.var 0) (zeroG ηN hN)) (.var 0)).toBool &&
  (defeqCheck k hE (Γ := (Ctx.nil.snoc (natG ηN hN)).snoc (natG ηN hN))
      (by subst hN; simpa [natG_eq] using ctxNN_ok ηN)
      (natG ηN hN) (opG ηOp hO (.var 0) (succG ηN hN (.var 1)))
      (opG ηOp hO (opG ηM hM (twoG ηN hN) (.var 0)) (.var 1))).toBool &&
  (defeqCheck k hE (Γ := (Ctx.nil.snoc (natG ηN hN)).snoc (natG ηN hN))
      (by subst hN; simpa [natG_eq] using ctxNN_ok ηN)
      (natG ηN hN) (opG ηOp hO (.var 0) (.var 1)) (opG ηOp hO (.var 0) (.var 1))).toBool

theorem shlSchemas_of_G {k : Nat} {hE : EnvWF E} {ηN : Head ζ (.inductive Metalean.Nat.sig)}
    {ηM : Head ζ (.const kind' 0)} {ηOp : Head ζ (.const kind 0)}
    (h : shlSchemasG k hE ηN rfl ηM rfl ηOp rfl = true) : ShlSchemas E ηN ηM ηOp := by
  simp only [shlSchemasG, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have d0 := holds_of_toBool h0
  have d1 := holds_of_toBool h1
  have d2 := holds_of_toBool h2
  simp only [natG_eq, zeroG_eq, succG_eq, opG_eq, twoG_eq] at d0 d1 d2
  exact ⟨d0, d1, d2⟩

/-! ## `OpEqAt` -/

section OpEq
variable {B : Binds ζ}

/-- `OpEqAt` at a binary operation with a `Nat` result, from `NatOpEq`. -/
theorem opEqAt_nat {c : Name} {op : NatOp} {ηOp : Head ζ (.const kind 0)}
    {ηN : Head ζ (.inductive natSig)} (hb : B c = some (.const ηOp))
    (hN : B ``Nat = some (.ind ηN 0)) (har : op.ar = 2) {f : Nat → Nat → Nat}
    (hf : ∀ a b, op.f [a, b] = .nat (f a b)) (hs : NatOpEq E ηN ηOp f) : OpEqAt E B c op := by
  intro bc hbc
  rw [hb] at hbc
  cases hbc
  refine ⟨kind, ηOp, rfl, fun ηN' hN' => ?_⟩
  rw [hN] at hN'
  cases hN'
  exact .inl ⟨har, .inl ⟨f, hf, hs⟩⟩

/-- `NatOpEq` from `OpEqAt` at a binary operation with a `Nat` result. -/
theorem natOpEq_of_opEqAt {c : Name} {op : NatOp} {ηOp : Head ζ (.const kind 0)}
    {ηN : Head ζ (.inductive natSig)} (hA : OpEqAt E B c op) (hb : B c = some (.const ηOp))
    (hN : B ``Nat = some (.ind ηN 0)) (har : op.ar = 2) {f : Nat → Nat → Nat}
    (hf : ∀ a b, op.f [a, b] = .nat (f a b)) : NatOpEq E ηN ηOp f := by
  obtain ⟨kind', ηOp', he, hall⟩ := hA _ hb
  cases he
  rcases hall ηN hN with ⟨_, ⟨g, hg, hnat⟩ | ⟨g, hg, _⟩⟩ | ⟨har', _⟩
  · have hgf : g = f := by
      funext a b
      have e := (hg a b).symm.trans (hf a b)
      injection e
    subst hgf
    exact hnat
  · have e := (hg 0 0).symm.trans (hf 0 0)
    cases e
  · omega

end OpEq

/-! ## The checks on `B` -/

section B
variable {B : Binds ζ}

/-- The check of `Nat.sub`'s equations, when `B` binds it (with the `Nat.pred` that `B` binds). -/
def subEqB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  match B ``Nat.sub, B ``Nat, B ``Nat.pred with
  | none, _, _ => true
  | some (.const (nl := nl) ηOp), some (.ind (ι := ι) ηN s), some (.const (nl := nl₂) ηP) =>
    if h : nl = 0 then
      if h₂ : nl₂ = 0 then
        match natSig? ι with
        | some ⟨h1⟩ => s.val == 0 && subSchemasG k hE ηN h1 ηP h₂ ηOp h
        | none => false
      else false
    else false
  | _, _, _ => false

theorem opEqAt_sub_of_B {k : Nat} {hE : EnvWF E} (h : subEqB k E hE B = true) :
    OpEqAt E B ``Nat.sub opSub := by
  unfold subEqB at h
  split at h
  · rename_i _ _ _ hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i kind nl ηOp ι ηN s kind₂ nl₂ ηP hb hN hP
    split at h
    · rename_i hnl
      subst hnl
      split at h
      · rename_i hnl₂
        subst hnl₂
        split at h
        · rename_i h1 _
          subst h1
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨hs, hc⟩ := h
          have e : s = 0 := Fin.ext hs
          subst e
          exact opEqAt_nat hb hN rfl (fun _ _ => rfl) (natOpEq_sub (subSchemas_of_G hc))
        · cases h
      · cases h
    · cases h
  · cases h

/-- The check of `Nat.mul`'s equations, when `B` binds it (at the `Nat.add` that `B` binds). -/
def mulEqB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  match B ``Nat.mul, B ``Nat, B ``Nat.add with
  | none, _, _ => true
  | some (.const (nl := nl) ηOp), some (.ind (ι := ι) ηN s), some (.const (nl := nl₂) ηA) =>
    if h : nl = 0 then
      if h₂ : nl₂ = 0 then
        match natSig? ι with
        | some ⟨h1⟩ => s.val == 0 && mulSchemasG k hE ηN h1 ηA h₂ ηOp h
        | none => false
      else false
    else false
  | _, _, _ => false

theorem opEqAt_mul_of_B {k : Nat} {hE : EnvWF E} (h : mulEqB k E hE B = true)
    (hadd : OpEqAt E B ``Nat.add opAdd) : OpEqAt E B ``Nat.mul opMul := by
  unfold mulEqB at h
  split at h
  · rename_i _ _ _ hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i kind nl ηOp ι ηN s kind₂ nl₂ ηA hb hN hA
    split at h
    · rename_i hnl
      subst hnl
      split at h
      · rename_i hnl₂
        subst hnl₂
        split at h
        · rename_i h1 _
          subst h1
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨hs, hc⟩ := h
          have e : s = 0 := Fin.ext hs
          subst e
          exact opEqAt_nat hb hN rfl (fun _ _ => rfl) (natOpEq_mul (mulSchemas_of_G hc)
            (natOpEq_of_opEqAt hadd hA hN rfl (fun _ _ => rfl)))
        · cases h
      · cases h
    · cases h
  · cases h

/-- The check of `Nat.shiftLeft`'s equations, when `B` binds it (at the `Nat.mul` that `B`
binds). -/
def shlEqB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  match B ``Nat.shiftLeft, B ``Nat, B ``Nat.mul with
  | none, _, _ => true
  | some (.const (nl := nl) ηOp), some (.ind (ι := ι) ηN s), some (.const (nl := nl₂) ηM) =>
    if h : nl = 0 then
      if h₂ : nl₂ = 0 then
        match natSig? ι with
        | some ⟨h1⟩ => s.val == 0 && shlSchemasG k hE ηN h1 ηM h₂ ηOp h
        | none => false
      else false
    else false
  | _, _, _ => false

theorem opEqAt_shl_of_B {k : Nat} {hE : EnvWF E} (h : shlEqB k E hE B = true)
    (hmul : OpEqAt E B ``Nat.mul opMul) : OpEqAt E B ``Nat.shiftLeft opShiftLeft := by
  unfold shlEqB at h
  split at h
  · rename_i _ _ _ hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i kind nl ηOp ι ηN s kind₂ nl₂ ηM hb hN hM
    split at h
    · rename_i hnl
      subst hnl
      split at h
      · rename_i hnl₂
        subst hnl₂
        split at h
        · rename_i h1 _
          subst h1
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨hs, hc⟩ := h
          have e : s = 0 := Fin.ext hs
          subst e
          exact opEqAt_nat hb hN rfl (fun _ _ => rfl) (natOpEq_shl (shlSchemas_of_G hc)
            (natOpEq_of_opEqAt hmul hM hN rfl (fun _ _ => rfl)))
        · cases h
      · cases h
    · cases h
  · cases h

end B

end EraseProof.MachineEnv
