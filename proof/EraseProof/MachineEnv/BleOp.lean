import EraseProof.MachineEnv.Defeq
import EraseProof.MachineEnv.SlowC

/-!
# `BoolOpEq` for `Nat.ble` from three open equations

Metalean proves its per-operation equalities on the environments of its fast checker (Metalean's
`FEnv`; for `Nat.ble`, Metalean's `Ble.Spec.eval` in `Checker/Fast/Acceleration/Ble.lean`) by an
induction on literals (Metalean's `LiteralRec`): open equations (schemas) checked once by the fast checker, then
instantiated at literals. The environments of the `.machine` front come from `buildEnv`
(`LcnfProof/ProgModel/EnvBuild.lean`), which builds a Metalean environment with the slow checker
`SlowF` and no `FEnv`, so Metalean's `Ble.Spec.eval` does not apply to them. The same induction is done here
on Metalean terms:

* `BleSchemas E ηNat ηBool ηOp`: the three equations of Metalean's `Ble.Spec` (`ble 0 y ≡ true`,
  `ble (x+1) 0 ≡ false`, `ble (x+1) (y+1) ≡ ble x y`) in the contexts `(y : Nat)` and
  `(x y : Nat)` at level count `0`;
* `boolOpEq_ble`: `BoolOpEq E ηNat ηBool ηOp Nat.ble` from them, by instantiation
  (`Defeq.inst_congr`), an induction on the literals and `BoolOpEq.ofClosed`. Metalean's
  `Expr.natLit (k+1)` is syntactically `succ (natLit k)`, so the induction needs no congruence step
  for literals;
* `defeqCheck`: a `SlowF` run that returns an equation with its derivation; `bleSchemasG` checks
  the three equations on terms built without casts of heads (`bleSchemas_of_G`).

Counterpart: Metalean's `Ble.Spec.eval` (`Checker/Fast/Acceleration/Ble.lean`).
-/

open Lean Erasure EraseProof
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx Sigs Env)
open Metalean.Checker.Acceleration (BoolOpEq)
open EraseProof.ProgModel.SlowF
open EraseProof.ProgModel.SlowF (holds_of_toBool)

namespace EraseProof.MachineEnv

variable {ζ : Sigs} {E : Env ζ} {kind : ConstKind}

/-- The context `(y : Nat)`. -/
abbrev ctxN (ηNat : Head ζ (.inductive Metalean.Nat.sig)) : Ctx ζ 0 0 1 :=
  Ctx.nil.snoc (Metalean.Expr.nat ηNat)

/-- The context `(x y : Nat)`. -/
abbrev ctxNN (ηNat : Head ζ (.inductive Metalean.Nat.sig)) : Ctx ζ 0 0 2 :=
  (ctxN ηNat).snoc (Metalean.Expr.nat ηNat)

/-- **The three equations of `Nat.ble`** (`Ble.zero`, `Ble.succZero`, `Ble.succSucc` of Metalean)
at the constant `ηOp`. -/
structure BleSchemas (E : Env ζ) (ηNat : Head ζ (.inductive Metalean.Nat.sig))
    (ηBool : Head ζ (.inductive Metalean.Bool.sig)) (ηOp : Head ζ (.const kind 0)) : Prop where
  zero : E[ctxN ηNat] ⊢ Metalean.Expr.op₂ ηOp (Metalean.Expr.zero ηNat) (.var 0) ≡
    Metalean.Expr.boolLit ηBool true : Metalean.Expr.bool ηBool
  succZero : E[ctxN ηNat] ⊢
    Metalean.Expr.op₂ ηOp (Metalean.Expr.succ ηNat (.var 0)) (Metalean.Expr.zero ηNat) ≡
    Metalean.Expr.boolLit ηBool false : Metalean.Expr.bool ηBool
  succSucc : E[ctxNN ηNat] ⊢
    Metalean.Expr.op₂ ηOp (Metalean.Expr.succ ηNat (.var 0)) (Metalean.Expr.succ ηNat (.var 1)) ≡
    Metalean.Expr.op₂ ηOp (.var 0) (.var 1) : Metalean.Expr.bool ηBool

/-! ## Instantiation at literals -/

section Inst
variable {ℓ n : Nat}

theorem ext0_1 (σ : Metalean.Subst ζ ℓ 0 n) (v : Metalean.Expr ζ ℓ n) :
    σ.extend v (0 : Fin 1) = v := Metalean.Subst.extend_last σ v

theorem ext1_2 (σ : Metalean.Subst ζ ℓ 1 n) (v : Metalean.Expr ζ ℓ n) :
    σ.extend v (1 : Fin 2) = v := Metalean.Subst.extend_last σ v

theorem ext0_2 (v : Metalean.Expr ζ ℓ 1) :
    (Metalean.Subst.id : Metalean.Subst ζ ℓ 1 1).extend v (0 : Fin 2) = .var 0 := by
  rw [show (0 : Fin 2) = Fin.castSucc (0 : Fin 1) from rfl, Metalean.Subst.extend_castSucc]
  rfl

theorem fun1_eq {α : Type} (v : α) : (fun _ : Fin 1 => v) = ![v] := by
  funext i
  fin_cases i
  rfl

variable (ηNat : Head ζ (.inductive Metalean.Nat.sig))
  (ηBool : Head ζ (.inductive Metalean.Bool.sig)) (ηOp : Head ζ (.const kind 0))

theorem inst_bool (v : Metalean.Expr ζ ℓ n) :
    (Metalean.Expr.bool ηBool : Metalean.Expr ζ ℓ (n + 1)).inst v = Metalean.Expr.bool ηBool := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty]

theorem inst_boolLit (b : Bool) (v : Metalean.Expr ζ ℓ n) :
    (Metalean.Expr.boolLit ηBool b : Metalean.Expr ζ ℓ (n + 1)).inst v =
      Metalean.Expr.boolLit ηBool b := by
  cases b <;> simp [Metalean.Expr.inst, Fin.fun_vecEmpty, Metalean.Expr.boolLit]

theorem inst_zero_var (v : Metalean.Expr ζ ℓ 0) :
    (Metalean.Expr.op₂ ηOp (Metalean.Expr.zero ηNat) (.var 0) : Metalean.Expr ζ ℓ 1).inst v =
      Metalean.Expr.op₂ ηOp (Metalean.Expr.zero ηNat) v := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty, ext0_1]

theorem inst_succ_zero (v : Metalean.Expr ζ ℓ 0) :
    (Metalean.Expr.op₂ ηOp (Metalean.Expr.succ ηNat (.var 0)) (Metalean.Expr.zero ηNat) :
      Metalean.Expr ζ ℓ 1).inst v =
      Metalean.Expr.op₂ ηOp (Metalean.Expr.succ ηNat v) (Metalean.Expr.zero ηNat) := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty, ext0_1, fun1_eq]

theorem inst_succ_succ (v : Metalean.Expr ζ ℓ 1) :
    (Metalean.Expr.op₂ ηOp (Metalean.Expr.succ ηNat (.var 0)) (Metalean.Expr.succ ηNat (.var 1)) :
      Metalean.Expr ζ ℓ 2).inst v =
      Metalean.Expr.op₂ ηOp (Metalean.Expr.succ ηNat (.var 0)) (Metalean.Expr.succ ηNat v) := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty, ext1_2, ext0_2, fun1_eq]

theorem inst_var_var (v : Metalean.Expr ζ ℓ 1) :
    (Metalean.Expr.op₂ ηOp (.var 0) (.var 1) : Metalean.Expr ζ ℓ 2).inst v =
      Metalean.Expr.op₂ ηOp (.var 0) v := by
  simp [Metalean.Expr.inst, ext1_2, ext0_2]

theorem inst_succ_lit (v : Metalean.Expr ζ ℓ 0) (c : Nat) :
    (Metalean.Expr.op₂ ηOp (Metalean.Expr.succ ηNat (.var 0))
      (Metalean.Expr.succ ηNat (Metalean.Expr.natLit ηNat c)) : Metalean.Expr ζ ℓ 1).inst v =
      Metalean.Expr.op₂ ηOp (Metalean.Expr.succ ηNat v)
        (Metalean.Expr.succ ηNat (Metalean.Expr.natLit ηNat c)) := by
  simp [Metalean.Expr.inst, Fin.fun_vecEmpty, ext0_1, fun1_eq]

theorem inst_var_lit (v : Metalean.Expr ζ ℓ 0) (c : Nat) :
    (Metalean.Expr.op₂ ηOp (.var 0) (Metalean.Expr.natLit ηNat c) : Metalean.Expr ζ ℓ 1).inst v =
      Metalean.Expr.op₂ ηOp v (Metalean.Expr.natLit ηNat c) := by
  simp [Metalean.Expr.inst, ext0_1]

end Inst

/-- **`BoolOpEq` for `Nat.ble`** from its three equations. -/
theorem boolOpEq_ble {ηNat : Head ζ (.inductive Metalean.Nat.sig)}
    {ηBool : Head ζ (.inductive Metalean.Bool.sig)} {ηOp : Head ζ (.const kind 0)}
    (h : BleSchemas E ηNat ηBool ηOp) : BoolOpEq E ηNat ηBool ηOp Nat.ble := by
  have hl : ∀ c, E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ Metalean.Expr.natLit ηNat c : Metalean.Expr.nat ηNat :=
    fun c => Metalean.Expr.natLit_typed ηNat c
  have hl1 : ∀ c, E[ctxN ηNat] ⊢ Metalean.Expr.natLit ηNat c : Metalean.Expr.nat ηNat :=
    fun c => Metalean.Expr.natLit_typed ηNat c
  have hz : ∀ c, E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢
      Metalean.Expr.op₂ ηOp (Metalean.Expr.zero ηNat) (Metalean.Expr.natLit ηNat c) ≡
      Metalean.Expr.boolLit ηBool true : Metalean.Expr.bool ηBool := by
    intro c
    have h0 := Defeq.inst_congr h.zero (hl c)
    rwa [inst_zero_var, inst_boolLit, inst_bool] at h0
  have hsz : ∀ c, E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢
      Metalean.Expr.op₂ ηOp (Metalean.Expr.succ ηNat (Metalean.Expr.natLit ηNat c))
        (Metalean.Expr.zero ηNat) ≡
      Metalean.Expr.boolLit ηBool false : Metalean.Expr.bool ηBool := by
    intro c
    have h0 := Defeq.inst_congr h.succZero (hl c)
    rwa [inst_succ_zero, inst_boolLit, inst_bool] at h0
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
    have hb : Nat.ble 0 b = true := by cases b <;> rfl
    rw [hb]
    exact hz b
  | succ a ih =>
    cases b with
    | zero => exact hsz a
    | succ b => exact (hss a b).trans (ih b)

/-! ## The check -/

theorem ctxN_ok (ηNat : Head ζ (.inductive Metalean.Nat.sig)) : E[ctxN ηNat] ⊢ ok :=
  Tele.Forall.snoc .nil ⟨_, Metalean.Expr.nat_typed⟩

theorem ctxNN_ok (ηNat : Head ζ (.inductive Metalean.Nat.sig)) : E[ctxNN ηNat] ⊢ ok :=
  Tele.Forall.snoc (ctxN_ok ηNat) ⟨_, Metalean.Expr.nat_typed⟩

/-- A definitional equality at `T`, decided by the checker at the parameter `k` (`SlowC.recSelC k`): `a` is checked
at `T`, `b` is inferred, and the two are compared. -/
def defeqCheck (k : Nat) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    (T a b : Metalean.Expr ζ 0 n) : Except Metalean.Frontend.Failure (PLift (E[Γ] ⊢ a ≡ b : T)) := do
  let ⟨ha⟩ ← checkTypedP (EraseProof.ProgModel.SlowC.recSelC k) hE hΓ a T
  let ⟨T', hb⟩ ← (EraseProof.ProgModel.SlowC.recSelC k).infer hE hΓ b
  (EraseProof.ProgModel.SlowC.recSelC k).isDefEqTyped hE hΓ T a b ha ⟨T', hb⟩

/-! ## The check without casts

The kernel does not reduce a cast `h ▸ η` of a head along an equation of signatures that holds
only propositionally (`Bool`'s signature as `buildEnv` computes it is not definitionally
Metalean's `Bool.sig`). The terms of the three equations are therefore built from the heads at
their own signatures (`natG`, `zeroG`, `succG`, `boolG`, `boolLitG`, `opG`, with empty argument
arrays justified by the equations of signatures), and equal Metalean's terms once the equations
are substituted (`natG_eq`, ...). -/

section G
variable {ℓ n : Nat}

def natG {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (h : ι = Metalean.Nat.sig) :
    Metalean.Expr ζ ℓ n :=
  .ind η ⟨0, by subst h; exact (by decide : 0 < 1)⟩ (fun i => False.elim (by subst h; exact i.elim0))
    (fun i => False.elim (by subst h; exact i.elim0)) (fun i => False.elim (by subst h; exact i.elim0))

def zeroG {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (h : ι = Metalean.Nat.sig) :
    Metalean.Expr ζ ℓ n :=
  .ctor η ⟨0, by subst h; exact (by decide : 0 < 1)⟩ ⟨0, by subst h; exact (by decide : 0 < 2)⟩
    (fun i => False.elim (by subst h; exact i.elim0)) (fun i => False.elim (by subst h; exact i.elim0))
    (fun i => False.elim (by subst h; exact i.elim0)) (fun i => False.elim (by subst h; exact i.elim0))

def succG {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (h : ι = Metalean.Nat.sig)
    (e : Metalean.Expr ζ ℓ n) : Metalean.Expr ζ ℓ n :=
  .ctor η ⟨0, by subst h; exact (by decide : 0 < 1)⟩ ⟨1, by subst h; exact (by decide : 1 < 2)⟩
    (fun i => False.elim (by subst h; exact i.elim0)) (fun i => False.elim (by subst h; exact i.elim0))
    (fun i => False.elim (by subst h; exact i.elim0)) (fun _ => e)

def boolG {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (h : ι = Metalean.Bool.sig) :
    Metalean.Expr ζ ℓ n :=
  .ind η ⟨0, by subst h; exact (by decide : 0 < 1)⟩ (fun i => False.elim (by subst h; exact i.elim0))
    (fun i => False.elim (by subst h; exact i.elim0)) (fun i => False.elim (by subst h; exact i.elim0))

def boolLitG {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (h : ι = Metalean.Bool.sig)
    (b : Bool) : Metalean.Expr ζ ℓ n :=
  .ctor η ⟨0, by subst h; exact (by decide : 0 < 1)⟩
    ⟨if b then 1 else 0, by subst h; cases b <;> simp⟩
    (fun i => False.elim (by subst h; exact i.elim0)) (fun i => False.elim (by subst h; exact i.elim0))
    (fun i => False.elim (by subst h; cases b <;> exact i.elim0))
    (fun i => False.elim (by subst h; cases b <;> exact i.elim0))

def opG {nl : Nat} (ηOp : Head ζ (.const kind nl)) (h : nl = 0) (a b : Metalean.Expr ζ ℓ n) :
    Metalean.Expr ζ ℓ n :=
  Metalean.Expr.appList (.const ηOp (fun i => False.elim (by subst h; exact i.elim0)))
    (List.cons a (List.cons b List.nil))

theorem natG_eq (η : Head ζ (.inductive Metalean.Nat.sig)) :
    (natG η rfl : Metalean.Expr ζ ℓ n) = Metalean.Expr.nat η := by
  unfold natG
  congr 1

theorem zeroG_eq (η : Head ζ (.inductive Metalean.Nat.sig)) :
    (zeroG η rfl : Metalean.Expr ζ ℓ n) = Metalean.Expr.zero η := by
  unfold zeroG
  congr 1

theorem succG_eq (η : Head ζ (.inductive Metalean.Nat.sig)) (e : Metalean.Expr ζ ℓ n) :
    succG η rfl e = Metalean.Expr.succ η e := by
  unfold succG
  congr 1
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

theorem boolG_eq (η : Head ζ (.inductive Metalean.Bool.sig)) :
    (boolG η rfl : Metalean.Expr ζ ℓ n) = Metalean.Expr.bool η := by
  unfold boolG
  congr 1

theorem boolLitG_eq (η : Head ζ (.inductive Metalean.Bool.sig)) (b : Bool) :
    (boolLitG η rfl b : Metalean.Expr ζ ℓ n) = Metalean.Expr.boolLit η b := by
  cases b <;>
  · unfold boolLitG
    simp only [Metalean.Expr.boolLit]
    congr 1

theorem opG_eq (ηOp : Head ζ (.const kind 0)) (a b : Metalean.Expr ζ ℓ n) :
    opG ηOp rfl a b = Metalean.Expr.op₂ ηOp a b := by
  unfold opG
  congr 2

end G

/-- **The check of the three equations without casts.** -/
def bleSchemasG (k : Nat) (hE : EnvWF E) {ιN ιB : Metalean.IndSig} {nl : Nat}
    (ηN : Head ζ (.inductive ιN)) (hN : ιN = Metalean.Nat.sig) (ηB : Head ζ (.inductive ιB))
    (hB : ιB = Metalean.Bool.sig) (ηOp : Head ζ (.const kind nl)) (hO : nl = 0) : Bool :=
  (defeqCheck k hE (Γ := Ctx.nil.snoc (natG ηN hN)) (by subst hN; simpa [natG_eq] using ctxN_ok ηN)
      (boolG ηB hB) (opG ηOp hO (zeroG ηN hN) (.var 0)) (boolLitG ηB hB true)).toBool &&
  (defeqCheck k hE (Γ := Ctx.nil.snoc (natG ηN hN)) (by subst hN; simpa [natG_eq] using ctxN_ok ηN)
      (boolG ηB hB) (opG ηOp hO (succG ηN hN (.var 0)) (zeroG ηN hN)) (boolLitG ηB hB false)).toBool &&
  (defeqCheck k hE (Γ := (Ctx.nil.snoc (natG ηN hN)).snoc (natG ηN hN))
      (by subst hN; simpa [natG_eq] using ctxNN_ok ηN)
      (boolG ηB hB) (opG ηOp hO (succG ηN hN (.var 0)) (succG ηN hN (.var 1)))
      (opG ηOp hO (.var 0) (.var 1))).toBool

theorem bleSchemas_of_G {k : Nat} {hE : EnvWF E} {ηN : Head ζ (.inductive Metalean.Nat.sig)}
    {ηB : Head ζ (.inductive Metalean.Bool.sig)} {ηOp : Head ζ (.const kind 0)}
    (h : bleSchemasG k hE ηN rfl ηB rfl ηOp rfl = true) : BleSchemas E ηN ηB ηOp := by
  simp only [bleSchemasG, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have d0 := holds_of_toBool h0
  have d1 := holds_of_toBool h1
  have d2 := holds_of_toBool h2
  simp only [natG_eq, zeroG_eq, succG_eq, boolG_eq, boolLitG_eq, opG_eq] at d0 d1 d2
  exact ⟨d0, d1, d2⟩

end EraseProof.MachineEnv
