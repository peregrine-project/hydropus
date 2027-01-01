import EraseProof.MachineEnv.SlowC
import EraseProof.MachineEnv.Ops
import EraseProof.Bridge.WkEnv

/-!
# The equations of the operations, kept when the environment grows

`Arith.ar?` checks the equations of the operations on `Nat` in an environment. The environment of a program grows with each declaration, and the driver had them checked again for
each declaration that computes: for `UInt32.toNat_or` in the program `"hello".length` this was nearly all of its time. An equation between closed terms holds in every larger
environment (`Metalean.Defeq.map`), so one check is enough.

* `Ext E B E' B'`: `E'` has one entry more than `E`, and `B'` binds what `B` binds. `Exts`: several entries.
* `opEqAt_ext`: the equation of an operation in the larger environment.
* `OpK E B c op`: the equation in the first environment that has the operation, checked when it is first needed. In a larger environment it is the same thunk (`OpK.next`), so
  there is one check for the program.
* `OpsK`: all operations. `OpsK.new`: nothing is kept. `OpsK.next`: from one environment to the next.

Counterpart: Metalean's `Checker/Acceleration`, which verifies an operation when the environment declares it; Lean's kernel trusts its own.
-/

open Lean Erasure EraseProof AsmNat
open EraseProof.ProgModel
open Metalean (Sigs Sig Env Entry Head ConstKind EnvWF Ctx Defeq)

namespace EraseProof.MachineEnv.Arith

/-- `E'` is `E` with one entry more, and `B'` keeps the names of `B`. -/
inductive Ext {ζ : Sigs} (E : Env ζ) (B : Binds ζ) : {ζ' : Sigs} → Env ζ' → Binds ζ' → Prop where
  | mk {sig : Sig} (ent : Entry ζ sig) (B' : Binds (ζ.snoc sig)) (h : ∀ c b, B c = some b → B' c = some b.wk) : Ext E B (E.snoc ent) B'

/-- `E'` is `E` with more entries, and `B'` keeps the names of `B`. -/
inductive Exts {ζ : Sigs} (E : Env ζ) (B : Binds ζ) : {ζ' : Sigs} → Env ζ' → Binds ζ' → Prop where
  | refl : Exts E B E B
  | step {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {B₁ : Binds ζ₁} {E₂ : Env ζ₂} {B₂ : Binds ζ₂} : Exts E B E₁ B₁ → Ext E₁ B₁ E₂ B₂ → Exts E B E₂ B₂

/-! ## Closed terms in a larger environment -/

section
variable {ζ : Sigs} {sig : Sig} {E : Env ζ} {B : Binds ζ} {ent : Entry ζ sig} {B' : Binds (ζ.snoc sig)} {ℓ n : Nat}

/-- A closed term without levels, in a larger environment and in any context. -/
def up (e : Metalean.Expr ζ 0 0) : Metalean.Expr (ζ.snoc sig) ℓ n :=
  ((e.map (wkS (sig := sig))){(fun i => i.elim0 : Fin 0 → Metalean.Level ℓ)}).subst fun i => i.elim0

theorem wkClosed_eq_subst (e : Metalean.Expr ζ ℓ 0) : ∀ {n : Nat} (σ : Metalean.Subst ζ ℓ 0 n), (e.wkClosed : Metalean.Expr ζ ℓ n) = e.subst σ
  | 0, σ => by
    have : σ = Metalean.Subst.id := funext fun i => i.elim0
    rw [this, Metalean.Expr.subst_id]
    rfl
  | n + 1, σ => by
    show (e.wkClosed (n := n)).wk = _
    rw [wkClosed_eq_subst e (n := n) (fun i => i.elim0), ← Metalean.Expr.subst_wk, Metalean.Expr.subst_subst]
    congr 1
    funext i
    exact i.elim0

theorem up_defeq {e v T : Metalean.Expr ζ 0 0} (h : E[.nil] ⊢ e ≡ v : T) (Γ : Ctx (ζ.snoc sig) ℓ 0 n) :
    (E.snoc ent)[Γ] ⊢ up e ≡ up v : up T := by
  have h1 := ((Metalean.Defeq.map (envS E ent) h).instLevel (fun i => i.elim0 : Fin 0 → Metalean.Level ℓ)).wkClosed (Γ := Γ)
  rw [wkClosed_eq_subst _ (fun i => i.elim0), wkClosed_eq_subst _ (fun i => i.elim0), wkClosed_eq_subst _ (fun i => i.elim0)] at h1
  exact h1

theorem up_natLit (η : Head ζ (.inductive natSig)) (k : Nat) :
    (up (sig := sig) (Metalean.Expr.natLit η k) : Metalean.Expr _ ℓ n) = Metalean.Expr.natLit (.there η) k := by
  rw [← natLitM_eq, ← natLitM_eq]
  unfold up
  rw [natLitM_map, natLitM_instL, natLitM_subst]
  rfl

theorem up_appList (xs : List (Metalean.Expr ζ 0 0)) : ∀ f : Metalean.Expr ζ 0 0,
    (up (sig := sig) (f.appList xs) : Metalean.Expr _ ℓ n) = (up f).appList (xs.map up) := by
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro f
    rw [Metalean.Expr.appList_cons, ih, List.map_cons, Metalean.Expr.appList_cons]
    rfl

theorem up_const {kind : ConstKind} (η : Head ζ (.const kind 0)) : (up (sig := sig) (.const η ![]) : Metalean.Expr _ ℓ n) = .const (.there η) ![] := by
  show Metalean.Expr.const _ _ = _
  congr 1
  funext i
  exact i.elim0

theorem up_nat (η : Head ζ (.inductive natSig)) : (up (sig := sig) (Metalean.Expr.nat η) : Metalean.Expr _ ℓ n) = Metalean.Expr.nat (.there η) := by
  show Metalean.Expr.ind _ _ _ _ _ = _
  congr 1 <;> funext i <;> exact i.elim0

theorem up_bool (η : Head ζ (.inductive Metalean.Bool.sig)) :
    (up (sig := sig) (Metalean.Expr.bool η) : Metalean.Expr _ ℓ n) = Metalean.Expr.bool (.there η) := by
  show Metalean.Expr.ind _ _ _ _ _ = _
  congr 1 <;> funext i <;> exact i.elim0

theorem up_boolLit (η : Head ζ (.inductive Metalean.Bool.sig)) (b : Bool) :
    (up (sig := sig) (Metalean.Expr.boolLit η b) : Metalean.Expr _ ℓ n) = Metalean.Expr.boolLit (.there η) b := by
  cases b <;> (show Metalean.Expr.ctor _ _ _ _ _ _ _ = _; congr 1 <;> funext i <;> exact i.elim0)

theorem wk_ind {b : MBinding ζ} {ι : Metalean.IndSig} {η' : Head (ζ.snoc sig) (.inductive ι)} {s : Fin ι.nsorts} (h : b.wk = .ind η' s) :
    ∃ η : Head ζ (.inductive ι), b = .ind η s ∧ η' = .there η := by
  cases b <;> cases h
  exact ⟨_, rfl, rfl⟩

end

/-! ## The equation of an operation -/

section
variable {ζ ζ' : Sigs} {E : Env ζ} {B : Binds ζ} {E' : Env ζ'} {B' : Binds ζ'} {c : Name} {op : NatOp}

/-- The names that the equation of the operation `c` mentions are bound. -/
def bound (B : Binds ζ) (c : Name) : Bool := (B c).isSome && (B ``Nat).isSome && (B ``Bool).isSome

theorem bound_ext (h : Ext E B E' B') (hb : bound B c = true) : bound B' c = true := by
  obtain ⟨ent, B', h⟩ := h
  simp only [bound, Bool.and_eq_true, Option.isSome_iff_exists] at hb ⊢
  obtain ⟨⟨⟨_, h1⟩, _, h2⟩, _, h3⟩ := hb
  exact ⟨⟨⟨_, h _ _ h1⟩, _, h _ _ h2⟩, _, h _ _ h3⟩

/-- **The equation of an operation holds in the next environment.** -/
theorem opEqAt_ext (h : Ext E B E' B') (hb : bound B c = true) (H : OpEqAt E B c op) : OpEqAt E' B' c op := by
  obtain @⟨sig, ent, B', h⟩ := h
  simp only [bound, Bool.and_eq_true, Option.isSome_iff_exists] at hb
  obtain ⟨⟨⟨b, h1⟩, bN, h2⟩, bB, h3⟩ := hb
  obtain ⟨kind, η, rfl, hall⟩ := H b h1
  intro bc hbc
  rw [h _ _ h1] at hbc
  cases hbc
  refine ⟨kind, .there η, rfl, fun ηN' hN' ℓ n Γ xs hl => ?_⟩
  rw [h _ _ h2] at hN'
  obtain ⟨ηN, rfl, rfl⟩ := wk_ind (Option.some.inj hN')
  have h0 := hall ηN h2 (ℓ := 0) (n := 0) .nil xs hl
  have e1 : (Metalean.Expr.const (.there η) ![] : Metalean.Expr _ ℓ n).appList (xs.map fun x => Metalean.Expr.natLit (.there ηN) x) =
      up (sig := sig) ((Metalean.Expr.const η ![]).appList (xs.map fun x => Metalean.Expr.natLit ηN x)) := by
    rw [up_appList, up_const, List.map_map]
    congr 1
    exact List.map_congr_left fun x _ => (up_natLit ηN x).symm
  rw [e1]
  generalize op.f xs = r at h0 ⊢
  cases r with
  | nat m =>
    have h4 := up_defeq (ent := ent) h0 Γ
    rw [up_natLit, up_nat] at h4
    exact h4
  | bool b =>
    intro ηB' hB'
    rw [h _ _ h3] at hB'
    obtain ⟨ηB, rfl, rfl⟩ := wk_ind (Option.some.inj hB')
    have h4 := up_defeq (ent := ent) (h0 ηB h3) Γ
    rw [up_boolLit, up_bool] at h4
    exact h4
  | dec b => exact h0.elim

theorem opEqAt_exts (h : Exts E B E' B') (hb : bound B c = true) (H : OpEqAt E B c op) : OpEqAt E' B' c op :=
  have : bound B' c = true ∧ OpEqAt E' B' c op := by
    induction h with
    | refl => exact ⟨hb, H⟩
    | step _ h ih => exact ⟨bound_ext h ih.1, opEqAt_ext h ih.1 ih.2⟩
  this.2

end

/-! ## The record -/

/-- A proof, if the check holds. -/
def ofB {p : Prop} (c : Bool) (h : c = true → p) : Option (PLift p) := if hc : c = true then some ⟨h hc⟩ else none

/-- The equation of the operation `c`, checked when it is first needed. -/
abbrev OpT {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (c : Name) (op : NatOp) : Type := Thunk (Option (PLift (OpEqAt E B c op)))

/-- The equation of an operation, by a check in this environment or in an earlier one. -/
inductive OpK {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (c : Name) (op : NatOp) where
  | here (eq : OpT E B c op)
  | kept {ζ₀ : Sigs} {E₀ : Env ζ₀} {B₀ : Binds ζ₀} (h : Exts E₀ B₀ E B) (hb : bound B₀ c = true) (eq : OpT E₀ B₀ c op)

section
variable {ζ ζ' : Sigs} {E : Env ζ} {B : Binds ζ} {E' : Env ζ'} {B' : Binds ζ'} {c : Name} {op : NatOp}

/-- The equation in this environment. -/
def OpK.get : OpK E B c op → Option (PLift (OpEqAt E B c op))
  | .here eq => eq.get
  | .kept h hb eq => match eq.get with
    | some ⟨H⟩ => some ⟨opEqAt_exts h hb H⟩
    | none => none

/-- The equation in the next environment: the same check if the operation was bound, else the new check `t`. -/
def OpK.next (h : Ext E B E' B') (t : OpT E' B' c op) : OpK E B c op → OpK E' B' c op
  | .here eq => if hb : bound B c = true then .kept (.step .refl h) hb eq else .here t
  | .kept h' hb eq => .kept (h'.step h) hb eq

end

/-- The operations. -/
inductive OpI : Name → NatOp → Type where
  | add : OpI ``Nat.add opAdd
  | mul : OpI ``Nat.mul opMul
  | ble : OpI ``Nat.ble opBle
  | beq : OpI ``Nat.beq opBeq
  | sub : OpI ``Nat.sub opSub
  | div : OpI ``Nat.div opDiv
  | mod : OpI ``Nat.mod opMod
  | pow : OpI ``Nat.pow opPow
  | shl : OpI ``Nat.shiftLeft opShiftLeft
  | shr : OpI ``Nat.shiftRight opShiftRight
  | gcd : OpI ``Nat.gcd opGcd
  | land : OpI ``Nat.land opLand
  | lor : OpI ``Nat.lor opLor
  | xor : OpI ``Nat.xor opXor

/-- The equations of all operations. -/
structure OpsK {ζ : Sigs} (E : Env ζ) (B : Binds ζ) where
  add : OpK E B ``Nat.add opAdd
  mul : OpK E B ``Nat.mul opMul
  ble : OpK E B ``Nat.ble opBle
  beq : OpK E B ``Nat.beq opBeq
  sub : OpK E B ``Nat.sub opSub
  div : OpK E B ``Nat.div opDiv
  mod : OpK E B ``Nat.mod opMod
  pow : OpK E B ``Nat.pow opPow
  shl : OpK E B ``Nat.shiftLeft opShiftLeft
  shr : OpK E B ``Nat.shiftRight opShiftRight
  gcd : OpK E B ``Nat.gcd opGcd
  land : OpK E B ``Nat.land opLand
  lor : OpK E B ``Nat.lor opLor
  xor : OpK E B ``Nat.xor opXor

section
variable {ζ ζ' : Sigs} {E : Env ζ} {B : Binds ζ} {E' : Env ζ'} {B' : Binds ζ'}

def OpsK.at (K : OpsK E B) {c : Name} {op : NatOp} : OpI c op → OpK E B c op
  | .add => K.add
  | .mul => K.mul
  | .ble => K.ble
  | .beq => K.beq
  | .sub => K.sub
  | .div => K.div
  | .mod => K.mod
  | .pow => K.pow
  | .shl => K.shl
  | .shr => K.shr
  | .gcd => K.gcd
  | .land => K.land
  | .lor => K.lor
  | .xor => K.xor

/-- The checks of the operations at the parameter `k`, each after those of the operations that it steps through; `st` chooses between the check here and a kept one. -/
def OpsK.build (k : Nat) (hE : EnvWF E) (st : {c : Name} → {op : NatOp} → OpI c op → OpT E B c op → OpK E B c op) : OpsK E B :=
  let add := st .add (Thunk.mk fun _ => ofB (addEqB k E hE B) opEqAt_add_of_B)
  let mul := st .mul (Thunk.mk fun _ => do ofB (mulEqB k E hE B) (opEqAt_mul_of_B · (← add.get).down))
  let ble := st .ble (Thunk.mk fun _ => ofB (bleEqB k E hE B) opEqAt_ble_of_B)
  let beq := st .beq (Thunk.mk fun _ => ofB (beqEqB k E hE B) opEqAt_beq_of_B)
  let sub := st .sub (Thunk.mk fun _ => ofB (subEqB k E hE B) opEqAt_sub_of_B)
  let div := st .div (Thunk.mk fun _ => do ofB (DivGo.divEqB k E hE B) (DivGo.opEqAt_div_of_B · (← sub.get).down (← ble.get).down))
  let mod := st .mod (Thunk.mk fun _ => do ofB (ModGo.modEqB k E hE B) (ModGo.opEqAt_mod_of_B · (← sub.get).down (← ble.get).down))
  let bit {c : Name} {op : NatOp} (f : Bool → Bool → Bool) (har : op.ar = 2) (hop : ∀ a b, op.f [a, b] = .nat (Nat.bitwise f a b)) : OpT E B c op :=
    Thunk.mk fun _ => do
      ofB (BitFix.bitEqB k E hE B c f) (BitFix.opEqAt_bit_of_B · har hop (← mod.get).down (← beq.get).down (← div.get).down (← add.get).down)
  { add, mul, ble, beq, sub, div, mod
    pow := st .pow (Thunk.mk fun _ => do ofB (powEqB k E hE B) (opEqAt_pow_of_B · (← mul.get).down))
    shl := st .shl (Thunk.mk fun _ => do ofB (shlEqB k E hE B) (opEqAt_shl_of_B · (← mul.get).down))
    shr := st .shr (Thunk.mk fun _ => do ofB (shrEqB k E hE B) (opEqAt_shr_of_B · (← div.get).down))
    gcd := st .gcd (Thunk.mk fun _ => do ofB (GcdFix.gcdEqB k E hE B) (GcdFix.opEqAt_gcd_of_B · (← mod.get).down (← beq.get).down))
    land := st .land (bit and rfl fun _ _ => rfl)
    lor := st .lor (bit or rfl fun _ _ => rfl)
    xor := st .xor (bit bne rfl fun _ _ => rfl) }

/-- The checks in this environment. -/
def OpsK.new (k : Nat) (hE : EnvWF E) : OpsK E B := .build k hE fun _ t => .here t

/-- **The equations in the next environment.** -/
def OpsK.next (k : Nat) (h : Ext E B E' B') (hE : EnvWF E') (K : OpsK E B) : OpsK E' B' := .build k hE fun i t => (K.at i).next h t

end

end EraseProof.MachineEnv.Arith
