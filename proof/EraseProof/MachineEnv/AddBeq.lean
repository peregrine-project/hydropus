import EraseProof.MachineEnv.BleOp
import EraseProof.MachineEnv.Sig

/-!
# `NatOpEq` for `Nat.add`, `BoolOpEq` for `Nat.beq`

As `BleOp.lean` for `Nat.ble`: the equations of Metalean's `Add.Spec` and `Beq.Spec`
(`Checker/Fast/Acceleration/Add.lean`, `Beq.lean`) as open equations of Metalean terms
(`AddSchemas`, `BeqSchemas`), the induction on Metalean's literals (Metalean's `LiteralRec`)
(`natOpEq_add`, `boolOpEq_beq`), the checks by `SlowF` on terms built without casts of heads
(`addSchemasG`, `beqSchemasG`), and `OpEqAt` at `Nat.add` and `Nat.beq` (`opEqAt_add`,
`opEqAt_beq`).

Counterpart: Metalean's `Add.Spec.eval`, `Beq.Spec.eval`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx Sigs Env)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)
open EraseProof.ProgModel.SlowF (holds_of_toBool ctxWF_nil)

namespace EraseProof.MachineEnv

variable {ζ : Sigs} {E : Env ζ} {kind : ConstKind}

/-- **The equations of `Nat.add`** (`Add.base`, `Add.step` of Metalean). -/
structure AddSchemas (E : Env ζ) (ηNat : Head ζ (.inductive Metalean.Nat.sig))
    (ηOp : Head ζ (.const kind 0)) : Prop where
  base : E[ctxN ηNat] ⊢ Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.zero ηNat) ≡ .var 0 :
    Metalean.Expr.nat ηNat
  step : E[ctxNN ηNat] ⊢ Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.succ ηNat (.var 1)) ≡
    Metalean.Expr.succ ηNat (Metalean.Expr.op₂ ηOp (.var 0) (.var 1)) : Metalean.Expr.nat ηNat

/-- **The equations of `Nat.beq`**, one for each pair of constructors of the two arguments. -/
structure BeqSchemas (E : Env ζ) (ηNat : Head ζ (.inductive Metalean.Nat.sig))
    (ηBool : Head ζ (.inductive Metalean.Bool.sig)) (ηOp : Head ζ (.const kind 0)) : Prop where
  zeroZero : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢
    Metalean.Expr.op₂ ηOp (Metalean.Expr.zero ηNat) (Metalean.Expr.zero ηNat) ≡
    Metalean.Expr.boolLit ηBool true : Metalean.Expr.bool ηBool
  zeroSucc : E[ctxN ηNat] ⊢
    Metalean.Expr.op₂ ηOp (Metalean.Expr.zero ηNat) (Metalean.Expr.succ ηNat (.var 0)) ≡
    Metalean.Expr.boolLit ηBool false : Metalean.Expr.bool ηBool
  succZero : E[ctxN ηNat] ⊢
    Metalean.Expr.op₂ ηOp (Metalean.Expr.succ ηNat (.var 0)) (Metalean.Expr.zero ηNat) ≡
    Metalean.Expr.boolLit ηBool false : Metalean.Expr.bool ηBool
  succSucc : E[ctxNN ηNat] ⊢
    Metalean.Expr.op₂ ηOp (Metalean.Expr.succ ηNat (.var 0)) (Metalean.Expr.succ ηNat (.var 1)) ≡
    Metalean.Expr.op₂ ηOp (.var 0) (.var 1) : Metalean.Expr.bool ηBool

/-! ## Instantiation -/

section Inst
variable {ℓ n : Nat} (ηNat : Head ζ (.inductive Metalean.Nat.sig)) (ηOp : Head ζ (.const kind 0))

theorem inst_nat (v : Metalean.Expr ζ ℓ n) :
    (Metalean.Expr.nat ηNat : Metalean.Expr ζ ℓ (n + 1)).inst v = Metalean.Expr.nat ηNat := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty]

theorem inst_var0 (v : Metalean.Expr ζ ℓ 0) :
    (.var 0 : Metalean.Expr ζ ℓ 1).inst v = v := by
  simp [Metalean.Expr.inst, ext0_1]

theorem inst_var_zero (v : Metalean.Expr ζ ℓ 0) :
    (Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.zero ηNat) : Metalean.Expr ζ ℓ 1).inst v =
      Metalean.Expr.op₂ ηOp v (Metalean.Expr.zero ηNat) := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty, ext0_1]

theorem inst_var_succ (v : Metalean.Expr ζ ℓ 1) :
    (Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.succ ηNat (.var 1)) : Metalean.Expr ζ ℓ 2).inst v =
      Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.succ ηNat v) := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty, ext1_2, ext0_2, fun1_eq]

theorem inst_succ_op (v : Metalean.Expr ζ ℓ 1) :
    (Metalean.Expr.succ ηNat (Metalean.Expr.op₂ ηOp (.var 0) (.var 1)) : Metalean.Expr ζ ℓ 2).inst v =
      Metalean.Expr.succ ηNat (Metalean.Expr.op₂ ηOp (.var 0) v) := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty, ext1_2, ext0_2, fun1_eq]

theorem inst_var_succlit (v : Metalean.Expr ζ ℓ 0) (c : Nat) :
    (Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.succ ηNat (Metalean.Expr.natLit ηNat c)) :
      Metalean.Expr ζ ℓ 1).inst v =
      Metalean.Expr.op₂ ηOp v (Metalean.Expr.succ ηNat (Metalean.Expr.natLit ηNat c)) := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty, ext0_1, fun1_eq]

theorem inst_succ_oplit (v : Metalean.Expr ζ ℓ 0) (c : Nat) :
    (Metalean.Expr.succ ηNat (Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.natLit ηNat c)) :
      Metalean.Expr ζ ℓ 1).inst v =
      Metalean.Expr.succ ηNat (Metalean.Expr.op₂ ηOp v (Metalean.Expr.natLit ηNat c)) := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty, ext0_1, fun1_eq]

theorem inst_zero_succ (v : Metalean.Expr ζ ℓ 0) :
    (Metalean.Expr.op₂ ηOp (Metalean.Expr.zero ηNat) (Metalean.Expr.succ ηNat (.var 0)) :
      Metalean.Expr ζ ℓ 1).inst v =
      Metalean.Expr.op₂ ηOp (Metalean.Expr.zero ηNat) (Metalean.Expr.succ ηNat v) := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty, ext0_1, fun1_eq]

end Inst

/-! ## The inductions -/

/-- **`NatOpEq` for `Nat.add`** from its two equations. -/
theorem natOpEq_add {ηNat : Head ζ (.inductive Metalean.Nat.sig)} {ηOp : Head ζ (.const kind 0)}
    (h : AddSchemas E ηNat ηOp) : NatOpEq E ηNat ηOp (fun a b => a + b) := by
  have hl : ∀ c, E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ Metalean.Expr.natLit ηNat c : Metalean.Expr.nat ηNat :=
    fun c => Metalean.Expr.natLit_typed ηNat c
  have hl1 : ∀ c, E[ctxN ηNat] ⊢ Metalean.Expr.natLit ηNat c : Metalean.Expr.nat ηNat :=
    fun c => Metalean.Expr.natLit_typed ηNat c
  refine NatOpEq.ofClosed fun a c => ?_
  induction c with
  | zero =>
    have h0 := Defeq.inst_congr h.base (hl a)
    rw [inst_var_zero, inst_var0, inst_nat] at h0
    exact h0
  | succ c ih =>
    have h1 := Defeq.inst_congr h.step (hl1 c)
    rw [inst_var_succ, inst_succ_op, inst_nat] at h1
    have h2 := Defeq.inst_congr h1 (hl a)
    rw [inst_var_succlit, inst_succ_oplit, inst_nat] at h2
    exact h2.trans (Metalean.Expr.succ_congr ih)

/-- **`BoolOpEq` for `Nat.beq`** (as `==` on `Nat`) from its four equations. -/
theorem boolOpEq_beq {ηNat : Head ζ (.inductive Metalean.Nat.sig)}
    {ηBool : Head ζ (.inductive Metalean.Bool.sig)} {ηOp : Head ζ (.const kind 0)}
    (h : BeqSchemas E ηNat ηBool ηOp) : BoolOpEq E ηNat ηBool ηOp (fun a b => a == b) := by
  have hl : ∀ c, E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ Metalean.Expr.natLit ηNat c : Metalean.Expr.nat ηNat :=
    fun c => Metalean.Expr.natLit_typed ηNat c
  have hl1 : ∀ c, E[ctxN ηNat] ⊢ Metalean.Expr.natLit ηNat c : Metalean.Expr.nat ηNat :=
    fun c => Metalean.Expr.natLit_typed ηNat c
  have hss : ∀ a c, E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢
      Metalean.Expr.op₂ ηOp (Metalean.Expr.succ ηNat (Metalean.Expr.natLit ηNat a))
        (Metalean.Expr.succ ηNat (Metalean.Expr.natLit ηNat c)) ≡
      Metalean.Expr.op₂ ηOp (Metalean.Expr.natLit ηNat a) (Metalean.Expr.natLit ηNat c) :
        Metalean.Expr.bool ηBool := by
    intro a c
    have h1 := Defeq.inst_congr h.succSucc (hl1 c)
    rw [inst_succ_succ, inst_var_var, inst_bool] at h1
    have h2 := Defeq.inst_congr h1 (hl a)
    rwa [inst_succ_lit, inst_var_lit, inst_bool] at h2
  refine BoolOpEq.ofClosed fun a b => ?_
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact h.zeroZero
    | succ b =>
      have h0 := Defeq.inst_congr h.zeroSucc (hl b)
      rw [inst_zero_succ, inst_boolLit, inst_bool] at h0
      have hb : ((0 : Nat) == b + 1) = false := by simp
      rw [hb]
      exact h0
  | succ a ih =>
    cases b with
    | zero =>
      have h0 := Defeq.inst_congr h.succZero (hl a)
      rw [inst_succ_zero, inst_boolLit, inst_bool] at h0
      have hb : (a + 1 == (0 : Nat)) = false := by simp
      rw [hb]
      exact h0
    | succ b =>
      have hb : (a + 1 == b + 1) = (a == b) := by simp
      rw [hb]
      exact (hss a b).trans (ih b)

/-! ## The checks without casts -/

/-- **The check of `AddSchemas`.** -/
def addSchemasG (k : Nat) (hE : EnvWF E) {ιN : Metalean.IndSig} {nl : Nat}
    (ηN : Head ζ (.inductive ιN)) (hN : ιN = Metalean.Nat.sig) (ηOp : Head ζ (.const kind nl))
    (hO : nl = 0) : Bool :=
  (defeqCheck k hE (Γ := Ctx.nil.snoc (natG ηN hN)) (by subst hN; simpa [natG_eq] using ctxN_ok ηN)
      (natG ηN hN) (opG ηOp hO (.var 0) (zeroG ηN hN)) (.var 0)).toBool &&
  (defeqCheck k hE (Γ := (Ctx.nil.snoc (natG ηN hN)).snoc (natG ηN hN))
      (by subst hN; simpa [natG_eq] using ctxNN_ok ηN)
      (natG ηN hN) (opG ηOp hO (.var 0) (succG ηN hN (.var 1)))
      (succG ηN hN (opG ηOp hO (.var 0) (.var 1)))).toBool

theorem addSchemas_of_G {k : Nat} {hE : EnvWF E} {ηN : Head ζ (.inductive Metalean.Nat.sig)}
    {ηOp : Head ζ (.const kind 0)} (h : addSchemasG k hE ηN rfl ηOp rfl = true) :
    AddSchemas E ηN ηOp := by
  simp only [addSchemasG, Bool.and_eq_true] at h
  obtain ⟨h0, h1⟩ := h
  have d0 := holds_of_toBool h0
  have d1 := holds_of_toBool h1
  simp only [natG_eq, zeroG_eq, succG_eq, opG_eq] at d0 d1
  exact ⟨d0, d1⟩

/-- **The check of `BeqSchemas`.** -/
def beqSchemasG (k : Nat) (hE : EnvWF E) {ιN ιB : Metalean.IndSig} {nl : Nat}
    (ηN : Head ζ (.inductive ιN)) (hN : ιN = Metalean.Nat.sig) (ηB : Head ζ (.inductive ιB))
    (hB : ιB = Metalean.Bool.sig) (ηOp : Head ζ (.const kind nl)) (hO : nl = 0) : Bool :=
  (defeqCheck k hE (Γ := (Ctx.nil : Ctx ζ 0 0 0)) ctxWF_nil
      (boolG ηB hB) (opG ηOp hO (zeroG ηN hN) (zeroG ηN hN)) (boolLitG ηB hB true)).toBool &&
  (defeqCheck k hE (Γ := Ctx.nil.snoc (natG ηN hN)) (by subst hN; simpa [natG_eq] using ctxN_ok ηN)
      (boolG ηB hB) (opG ηOp hO (zeroG ηN hN) (succG ηN hN (.var 0)))
      (boolLitG ηB hB false)).toBool &&
  (defeqCheck k hE (Γ := Ctx.nil.snoc (natG ηN hN)) (by subst hN; simpa [natG_eq] using ctxN_ok ηN)
      (boolG ηB hB) (opG ηOp hO (succG ηN hN (.var 0)) (zeroG ηN hN))
      (boolLitG ηB hB false)).toBool &&
  (defeqCheck k hE (Γ := (Ctx.nil.snoc (natG ηN hN)).snoc (natG ηN hN))
      (by subst hN; simpa [natG_eq] using ctxNN_ok ηN)
      (boolG ηB hB) (opG ηOp hO (succG ηN hN (.var 0)) (succG ηN hN (.var 1)))
      (opG ηOp hO (.var 0) (.var 1))).toBool

theorem beqSchemas_of_G {k : Nat} {hE : EnvWF E} {ηN : Head ζ (.inductive Metalean.Nat.sig)}
    {ηB : Head ζ (.inductive Metalean.Bool.sig)} {ηOp : Head ζ (.const kind 0)}
    (h : beqSchemasG k hE ηN rfl ηB rfl ηOp rfl = true) : BeqSchemas E ηN ηB ηOp := by
  simp only [beqSchemasG, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have d0 := holds_of_toBool h0
  have d1 := holds_of_toBool h1
  have d2 := holds_of_toBool h2
  have d3 := holds_of_toBool h3
  simp only [natG_eq, zeroG_eq, succG_eq, boolG_eq, boolLitG_eq, opG_eq] at d0 d1 d2 d3
  exact ⟨d0, d1, d2, d3⟩

/-! ## `OpEqAt` -/

variable {B : Binds ζ}

theorem opEqAt_add {ηOp : Head ζ (.const kind 0)} {ηN : Head ζ (.inductive natSig)}
    (hb : B ``Nat.add = some (.const ηOp)) (hN : B ``Nat = some (.ind ηN 0))
    (hs : AddSchemas E ηN ηOp) : OpEqAt E B ``Nat.add opAdd := by
  intro bc hbc
  rw [hb] at hbc
  cases hbc
  refine ⟨kind, ηOp, rfl, fun ηN' hN' => ?_⟩
  rw [hN] at hN'
  cases hN'
  exact .inl ⟨rfl, .inl ⟨fun a b => a + b, fun a b => rfl, natOpEq_add hs⟩⟩

theorem opEqAt_beq {ηOp : Head ζ (.const kind 0)} {ηN : Head ζ (.inductive natSig)}
    {ηB : Head ζ (.inductive Metalean.Bool.sig)} (hb : B ``Nat.beq = some (.const ηOp))
    (hN : B ``Nat = some (.ind ηN 0)) (hBo : B ``Bool = some (.ind ηB 0))
    (hs : BeqSchemas E ηN ηB ηOp) : OpEqAt E B ``Nat.beq opBeq := by
  intro bc hbc
  rw [hb] at hbc
  cases hbc
  refine ⟨kind, ηOp, rfl, fun ηN' hN' => ?_⟩
  rw [hN] at hN'
  cases hN'
  refine .inl ⟨rfl, .inr ⟨fun a b => a == b, fun a b => rfl, fun ηB' hB' => ?_⟩⟩
  rw [hBo] at hB'
  cases hB'
  exact boolOpEq_beq hs

/-- The check of `Nat.add`'s equations, when `B` binds it. -/
def addEqB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  match B ``Nat.add, B ``Nat with
  | none, _ => true
  | some (.const (nl := nl) ηOp), some (.ind (ι := ι) ηN s) =>
    if h : nl = 0 then
      match natSig? ι with
      | some ⟨h1⟩ => s.val == 0 && addSchemasG k hE ηN h1 ηOp h
      | none => false
    else false
  | _, _ => false

theorem opEqAt_add_of_B {k : Nat} {hE : EnvWF E} (h : addEqB k E hE B = true) :
    OpEqAt E B ``Nat.add opAdd := by
  unfold addEqB at h
  split at h
  · rename_i _ _ hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i kind nl ηOp ι ηN s hb hN
    split at h
    · rename_i hnl
      subst hnl
      split at h
      · rename_i h1 _
        subst h1
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hs, hc⟩ := h
        have e : s = 0 := Fin.ext hs
        subst e
        exact opEqAt_add hb hN (addSchemas_of_G hc)
      · cases h
    · cases h
  · cases h

/-- The check of `Nat.beq`'s equations, when `B` binds it. -/
def beqEqB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  match B ``Nat.beq, B ``Nat, B ``Bool with
  | none, _, _ => true
  | some (.const (nl := nl) ηOp), some (.ind (ι := ι) ηN s), some (.ind (ι := ι₂) ηB s₂) =>
    if h : nl = 0 then
      match natSig? ι, boolSig? ι₂ with
      | some ⟨h1⟩, some ⟨h2⟩ => s.val == 0 && s₂.val == 0 && beqSchemasG k hE ηN h1 ηB h2 ηOp h
      | _, _ => false
    else false
  | _, _, _ => false

theorem opEqAt_beq_of_B {k : Nat} {hE : EnvWF E} (h : beqEqB k E hE B = true) :
    OpEqAt E B ``Nat.beq opBeq := by
  unfold beqEqB at h
  split at h
  · rename_i _ _ _ hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i kind nl ηOp ι ηN s ι₂ ηB s₂ hb hN hBo
    split at h
    · rename_i hnl
      subst hnl
      split at h
      · rename_i h1 h2 _ _
        subst h1 h2
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hs, hs₂⟩, hc⟩ := h
        have e : s = 0 := Fin.ext hs
        have e₂ : s₂ = 0 := Fin.ext hs₂
        subst e e₂
        exact opEqAt_beq hb hN hBo (beqSchemas_of_G hc)
      · cases h
    · cases h
  · cases h

end EraseProof.MachineEnv
