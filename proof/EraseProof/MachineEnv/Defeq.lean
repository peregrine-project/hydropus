import EraseProof.Machine.Pass
import EraseProof.Bridge.CasesWhred
import EraseProof.Source.Defeq
import MetaleanExt.Compat.Checker.Acceleration.Operations

/-!
# `KernelOpsDefeq` from Metalean's per-operation equalities

`KernelOpsDefeq E B lps` (`Pipeline/Spec/Machine.lean`) says: when a saturated application of a
kernel-table constant to literals translates to a typed Metalean term, the result of the operation
has a translation that is definitionally equal to this term at its type. Metalean states the per-operation equality of its
accelerated operations as `NatOpEq E ηNat ηOp f` and `BoolOpEq E ηNat ηBool ηOp f`
(`Metalean/Checker/Acceleration/Operations.lean`): `op₂ ηOp (natLit a) (natLit b) ≡ natLit (f a b)`
at `Nat` (resp. `boolLit (f a b)` at `Bool`).

* `TrM.lit` translates a literal to `natLitM ηNat k`, the project's copy of Metalean's
  `Expr.natLit`; `natSig` is Metalean's `Nat.sig` definitionally and `natLitM_eq` identifies the
  two literals, so a Metalean definitional equality between literals is one between translations.
* `OpEqAt E B c op`: the Metalean constant that `B` gives `c` satisfies `NatOpEq` (an operation
  with a `Nat` result) or `BoolOpEq` (a `Bool` result) for `op.f`, or, for a unary operation,
  `NatOp1Eq` (the unary form, defined here: Metalean has no unary `NatOpEq`).
* `kernelOpsDefeq_of_natOpEq`: `KernelOpsDefeq` from `OpEqAt` at every table constant, the
  bindings of `Nat` (`NatBinds`) and of `Bool` (`BoolBinds`) and `EnvWF E` (to move the
  equality from Metalean's type `Nat`/`Bool` to the type `T` of the statement, `Defeq.uniqTy`).

Counterpart: MetaRocq's `eval_prim` for primitive integers is justified by the
typing of MetaRocq's `prim_val`; there is no per-operation lemma there. Reference: Metalean
`Checker/Acceleration/Operations.lean`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)

namespace EraseProof.MachineEnv

variable {ζ : Metalean.Sigs}

/-! ## Literals -/

/-- The project's `natSig` is Metalean's `Nat.sig`. -/
theorem natSig_eq : natSig = Metalean.Nat.sig := rfl

/-- The project's unary literal is Metalean's `Expr.natLit`. -/
theorem natLitM_eq {ℓ n : Nat} (ηNat : Head ζ (.inductive natSig)) (k : Nat) :
    (natLitM ηNat k : Metalean.Expr ζ ℓ n) = Metalean.Expr.natLit ηNat k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [natLitM, Metalean.Expr.natLit, ih]

/-! ## The per-operation hypothesis -/

/-- The unary form of `NatOpEq`: `op₁ ηOp (natLit a) ≡ natLit (f a)` at `Nat`. -/
def NatOp1Eq (E : Metalean.Env ζ) (ηNat : Head ζ (.inductive Metalean.Nat.sig)) {kind : ConstKind}
    (ηOp : Head ζ (.const kind 0)) (f : Nat → Nat) : Prop :=
  ∀ ⦃ℓ n : Nat⦄ (Γ : Metalean.Ctx ζ ℓ 0 n) (a : Nat),
    E[Γ] ⊢ Metalean.Expr.op₁ ηOp (Metalean.Expr.natLit ηNat a) ≡
      Metalean.Expr.natLit ηNat (f a) : Metalean.Expr.nat ηNat

/-- The bindings of `Bool` and its constructors: `B` maps `Bool`, `Bool.false`, `Bool.true` to a
Metalean inductive of signature `Bool.sig` and its constructors `0`, `1` (without fields, so with
the empty field order). -/
def BoolBinds (B : Binds ζ) : Prop :=
  ∃ ηBool : Head ζ (.inductive Metalean.Bool.sig), B ``Bool = some (.ind ηBool 0) ∧
    B ``Bool.false = some (.ctor ηBool 0 0 List.nil) ∧ B ``Bool.true = some (.ctor ηBool 0 1 List.nil)

/-- **The per-operation equality at a table constant `c`**: if `B` binds `c`, it binds it to a
Metalean constant `ηOp` without universe parameters, and, at the `Nat` (and `Bool`) that `B` binds, `ηOp` computes
`op.f`: by `NatOpEq` for a binary operation with a `Nat` result, by `BoolOpEq` for one with a
`Bool` result, by `NatOp1Eq` for a unary one. -/
def OpEqAt (E : Metalean.Env ζ) (B : Binds ζ) (c : Name) (op : NatOp) : Prop :=
  ∀ bc, B c = some bc → ∃ (kind : ConstKind) (ηOp : Head ζ (.const kind 0)), bc = .const ηOp ∧
    ∀ ηNat : Head ζ (.inductive natSig), B ``Nat = some (.ind ηNat 0) →
      (op.ar = 2 ∧
        ((∃ f : Nat → Nat → Nat, (∀ a b, op.f [a, b] = .nat (f a b)) ∧ NatOpEq E ηNat ηOp f) ∨
          (∃ f : Nat → Nat → Bool, (∀ a b, op.f [a, b] = .bool (f a b)) ∧
            ∀ ηBool : Head ζ (.inductive Metalean.Bool.sig), B ``Bool = some (.ind ηBool 0) →
              BoolOpEq E ηNat ηBool ηOp f))) ∨
      (op.ar = 1 ∧ ∃ f : Nat → Nat, (∀ a, op.f [a] = .nat (f a)) ∧ NatOp1Eq E ηNat ηOp f)

/-! ## The translation of a table application to literals -/

section
variable {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

theorem lits_inv {ηNat : Head ζ (.inductive natSig)} (hN : B ``Nat = some (.ind ηNat 0)) :
    ∀ (xs : List Nat) (as' : List (Metalean.Expr ζ lps.length 0)),
      List.Forall₂ (TrM E B lps .nil List.nil) (xs.map fun x => Lean.Expr.lit (.natVal x)) as' →
      as' = xs.map fun x => natLitM ηNat x := by
  intro xs
  induction xs with
  | nil => intro as' h; cases h; rfl
  | cons x xs ih =>
    intro as' h
    cases h with
    | cons hx hr =>
      obtain ⟨η', hη', rfl⟩ := CasesWhred.trM_lit_inv hx
      rw [hN] at hη'
      cases hη'
      rw [ih _ hr]
      rfl

/-- A table application to literals translates to the Metalean constant applied to the unary
literals. -/
theorem trM_table_inv {c : Name} {us : List Level} {kind : ConstKind}
    {ηOp : Head ζ (.const kind 0)} (hc : B c = some (.const ηOp))
    {ηNat : Head ζ (.inductive natSig)} (hN : B ``Nat = some (.ind ηNat 0)) {xs : List Nat}
    {t : Metalean.Expr ζ lps.length 0}
    (h : TrM E B lps .nil List.nil (mkAppN (.const c us) (xs.map fun x => Lean.Expr.lit (.natVal x)).toArray) t) :
    t = (Metalean.Expr.const ηOp ![]).appList (xs.map fun x => natLitM ηNat x) := by
  have hns : ¬ SpecialHead B (.const c us) := by
    rintro ⟨c', us', b, h1, h2, h3⟩
    cases h1
    rw [hc] at h2
    cases h2
    cases h3
  obtain ⟨h', as', hh, has, rfl⟩ := CasesWhred.trM_spine_inv hns _ h
  obtain ⟨ls, rfl, -⟩ := SrcDefeq.trM_const_inv' hc hh
  have hls : ls = ![] := funext fun i => i.elim0
  rw [hls, lits_inv hN xs as' has]

/-- The head of a translated constant spine is bound. -/
theorem trM_head_some {c : Name} {us : List Level} {as : List Lean.Expr}
    {t : Metalean.Expr ζ lps.length 0}
    (h : TrM E B lps .nil List.nil (mkAppN (.const c us) as.toArray) t) : ∃ b, B c = some b := by
  cases hB : B c with
  | some b => exact ⟨b, rfl⟩
  | none =>
    exfalso
    have hns : ¬ SpecialHead B (.const c us) := by
      rintro ⟨c', us', b, h1, h2, -⟩
      cases h1
      rw [hB] at h2
      cases h2
    obtain ⟨h', -, hh, -, -⟩ := CasesWhred.trM_spine_inv hns _ h
    generalize hx : Lean.Expr.const c us = e at hh
    cases hh with
    | const hb => cases hx; rw [hB] at hb; cases hb
    | @special c' us' _ _ _ as' _ b _ hb hsp =>
      have := congrArg Lean.Expr.getAppFn hx
      rw [mkAppN_eq_foldl, EraseProof.foldl_app_getAppFn] at this
      cases this
      rw [hB] at hb
      cases hb
    | _ => cases hx

/-- The translation of the `Bool` result. -/
theorem trM_bool {ηBool : Head ζ (.inductive Metalean.Bool.sig)} (hb : BoolBinds B)
    (hbB : B ``Bool = some (.ind ηBool 0)) (b : Bool) :
    TrM E B lps .nil List.nil (.const (if b then ``Bool.true else ``Bool.false) List.nil)
      (Metalean.Expr.boolLit ηBool b) := by
  obtain ⟨ηB', hB1, hF, hT⟩ := hb
  rw [hbB] at hB1
  cases hB1
  have htl : TrLevels lps List.nil 0 = some ![] := by
    unfold TrLevels
    simp only [List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      List.length_nil, dite_true, Option.some.injEq]
    funext i
    exact i.elim0
  cases b
  · have h := TrM.special (E := E) (lps := lps) (Γ := .nil) (Δ := List.nil) (c := ``Bool.false)
      (us := List.nil) (as := List.nil) (as' := List.nil) hF rfl rfl (by simp)
      (SatTr.ctorSat (ls := ![]) (order := List.nil) (fun i => i.elim0) List.nil List.nil
        (fun i => i.elim0) (fun i => i.elim0) htl rfl rfl (fun o => o.elim0))
    exact h
  · have h := TrM.special (E := E) (lps := lps) (Γ := .nil) (Δ := List.nil) (c := ``Bool.true)
      (us := List.nil) (as := List.nil) (as' := List.nil) hT rfl rfl (by simp)
      (SatTr.ctorSat (ls := ![]) (order := List.nil) (fun i => i.elim0) List.nil List.nil
        (fun i => i.elim0) (fun i => i.elim0) htl rfl rfl (fun o => o.elim0))
    exact h

end

/-! ## `KernelOpsDefeq` -/

/-- A comparison of the table has two arguments, and its result is no value of `resExpr`. -/
theorem resExpr_decOp {c : Name} {o : DecOp} {op : NatOp} {xs : List Nat}
    (hk : kernelOp? c = some op) (ho : decOp? c = some o) (hlen : xs.length = op.ar) :
    resExpr (op.f xs) = none := by
  obtain ⟨hm, rfl⟩ := decOp?_spec ho
  simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · have h1 : kernelOp? ``Nat.decEq = some opDecEq := rfl
    cases h1.symm.trans hk
    match xs, hlen with
    | [_, _], _ => rfl
  · have h1 : kernelOp? ``Nat.decLt = some opDecLt := rfl
    cases h1.symm.trans hk
    match xs, hlen with
    | [_, _], _ => rfl
  · have h1 : kernelOp? ``Nat.decLe = some opDecLe := rfl
    cases h1.symm.trans hk
    match xs, hlen with
    | [_, _], _ => rfl

/-- `KernelOpsDefeq` from Metalean's per-operation equalities. The comparisons have no
value in `resExpr` (their equation is `DecOpsOK`, `DecOp.lean`). -/
theorem kernelOpsDefeq_of_natOpEq {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
    (hE : EnvWF E) (hB : NatBinds B) (hbool : BoolBinds B)
    (hops : ∀ c op, kernelOp? c = some op → decOp? c = none → OpEqAt E B c op) :
    KernelOpsDefeq E B lps := by
  intro c us op xs v t T hk hlen hres htr hty
  have hnd : decOp? c = none := by
    cases ho : decOp? c with
    | none => rfl
    | some o => rw [resExpr_decOp hk ho hlen] at hres; cases hres
  obtain ⟨bc, hbc⟩ := trM_head_some htr
  obtain ⟨kind, ηOp, rfl, hopq⟩ := hops c op hk hnd bc hbc
  have hc := hbc
  obtain ⟨ηNat, o₀, o₁, hN, hZ, hS⟩ := hB
  have ht := trM_table_inv hc hN htr
  subst ht
  rcases hopq ηNat hN with ⟨h2, ⟨f, hf, hEq⟩ | ⟨f, hf, hEq⟩⟩ | ⟨h1, f, hf, hEq⟩
  · obtain ⟨a, b, rfl⟩ : ∃ a b, xs = [a, b] := by
      rw [h2] at hlen
      match xs, hlen with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    rw [hf] at hres
    simp only [resExpr, Option.some.injEq] at hres
    subst hres
    refine ⟨natLitM ηNat (f a b), TrM.lit hN hZ hS, ?_⟩
    simp only [List.map_cons, List.map_nil, natLitM_eq] at hty ⊢
    exact Defeq.retype hE SrcDefeq.nil_ok (hEq (Γ := (.nil : Metalean.Ctx ζ lps.length 0 0)) a b)
      hty
  · obtain ⟨a, b, rfl⟩ : ∃ a b, xs = [a, b] := by
      rw [h2] at hlen
      match xs, hlen with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    rw [hf] at hres
    simp only [resExpr, Option.some.injEq] at hres
    subst hres
    obtain ⟨ηBool, hbB, hbF, hbT⟩ := hbool
    refine ⟨Metalean.Expr.boolLit ηBool (f a b), trM_bool ⟨ηBool, hbB, hbF, hbT⟩ hbB _, ?_⟩
    simp only [List.map_cons, List.map_nil, natLitM_eq] at hty ⊢
    exact Defeq.retype hE SrcDefeq.nil_ok
      (hEq ηBool hbB (Γ := (.nil : Metalean.Ctx ζ lps.length 0 0)) a b) hty
  · obtain ⟨a, rfl⟩ : ∃ a, xs = [a] := by
      rw [h1] at hlen
      match xs, hlen with
      | [a], _ => exact ⟨a, rfl⟩
    rw [hf] at hres
    simp only [resExpr, Option.some.injEq] at hres
    subst hres
    refine ⟨natLitM ηNat (f a), TrM.lit hN hZ hS, ?_⟩
    simp only [List.map_cons, List.map_nil, natLitM_eq] at hty ⊢
    exact Defeq.retype hE SrcDefeq.nil_ok (hEq (Γ := (.nil : Metalean.Ctx ζ lps.length 0 0)) a)
      hty

end EraseProof.MachineEnv
