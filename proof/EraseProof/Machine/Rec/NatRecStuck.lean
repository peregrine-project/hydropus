import EraseProof.Machine.Rec.Iota

/-!
# The `recIota` case at `Nat`: what blocks it

Under `nat := .machine` an application of the recursor of `Nat` erases to the λ□ constant
`Nat.rec` applied to the erasures of all its arguments (`ErasesM.natRec`). Two facts block the
field `recIota` of `OpenCasesMA7` at `T = Nat`:

* `ErasesDepsM` admits the λ□ constant `Nat.rec` by its rule `const` (the source recursor has no
  value, so the λ□ entry has no body), besides the rule `natRec` (body `natRecMachineBody`).
  `MachineEnv` does not exclude the first: in an environment where `Nat.rec` is a λ□ axiom, no
  application of it evaluates (`not_evalS_natRec_axiom`, `RNatS` does not realise it), while the
  source evaluates `Nat.rec motive z s 0` to `z`'s value. The check `natRecBodyB` (`Nat.rec` has a
  body in `lenv`, as `ensureNatRecMachine` emits it) excludes this environment
  (`natRecBody_of_B`).
* `ErasesM.natRec` keeps the motive (and the parameters, none for `Nat`), and λ□ evaluates them
  before β, while `SrcEvalMA.recIota` does not evaluate them, so the field has no induction
  hypothesis for the motive's erasure: an erasure of the spine whose motive erasure has no value
  has none (`not_evalS_natRec_of_motive`).

Counterpart: none (MetaRocq's `nat` is unary; its recursors are fixpoints).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec

namespace EraseProof.Machine.Rec

/-- `RNatS` does not realise `Nat.rec`. -/
theorem rNatS_natRec : RNatS (toKername ``Nat.rec) = none := by
  simp only [RNatS, Option.map_eq_none_iff]
  decide

/-- **A λ□ axiom that `RNatS` does not realise is stuck**: no application spine of it evaluates. -/
theorem not_evalS_axiom {fl : WcbvFlags} {lenv : GlobalDeclarations} {k : Kername}
    (hk : lookupConst lenv k = some ⟨none⟩) (hR : RNatS k = none) :
    ∀ (as : List LBTerm) (v : LBTerm), ¬ LBEvalS RNatS fl lenv (mkApps (.const k) as) v := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro v h
    cases h with
    | delta h1 h2 => rw [hk] at h1; cases h1; cases h2
    | axConst _ h2 => rw [hR] at h2; cases h2
    | atom h1 => simp [lbAtom, mkApps] at h1
  | append_singleton as a ih =>
    intro v h
    rw [RecEval.mkApps_snoc] at h
    cases h with
    | box h1 => exact ih _ h1
    | beta h1 => exact ih _ h1
    | fix _ h1 => exact ih _ h1
    | fixValue _ h1 => exact ih _ h1
    | fix' _ h1 => exact ih _ h1
    | construct _ _ h1 => exact ih _ h1
    | appCong h1 => exact ih _ h1
    | axPartial h1 => exact ih _ h1
    | axFull h1 => exact ih _ h1
    | atom h1 => simp [lbAtom] at h1

/-- **`Nat.rec` as a λ□ axiom is stuck**: in an environment where the λ□ constant `Nat.rec` has no
body (which `ErasesDepsM.const` admits), no application of it evaluates. -/
theorem not_evalS_natRec_axiom {fl : WcbvFlags} {lenv : GlobalDeclarations}
    (hk : lookupConst lenv (toKername ``Nat.rec) = some ⟨none⟩) (as : List LBTerm) (v : LBTerm) :
    ¬ LBEvalS RNatS fl lenv (mkApps (.const (toKername ``Nat.rec)) as) v :=
  not_evalS_axiom hk rNatS_natRec as v

/-- **An argument without a value blocks the application**: every rule of `LBEvalS` for an
application evaluates its argument. -/
theorem not_evalS_app_of_arg {fl : WcbvFlags} {lenv : GlobalDeclarations} {a : LBTerm}
    (ha : ∀ w, ¬ LBEvalS RNatS fl lenv a w) (f r : LBTerm) :
    ¬ LBEvalS RNatS fl lenv (.app f a) r := by
  intro h
  cases h with
  | box _ h2 => exact ha _ h2
  | beta _ _ h3 => exact ha _ h3
  | fix _ _ h3 => exact ha _ h3
  | fixValue _ _ h3 => exact ha _ h3
  | fix' _ _ _ h4 => exact ha _ h4
  | construct _ _ _ _ h5 => exact ha _ h5
  | appCong _ _ h3 => exact ha _ h3
  | axPartial _ _ _ _ h5 => exact ha _ h5
  | axFull _ _ _ _ h5 => exact ha _ h5
  | atom h1 => simp [lbAtom] at h1

/-- An application spine is blocked by its first argument: if the first argument has no value,
neither has `f a rest` (λ□ evaluates `f a` first). -/
theorem not_evalS_spine_of_arg {fl : WcbvFlags} {lenv : GlobalDeclarations} {a : LBTerm}
    (ha : ∀ w, ¬ LBEvalS RNatS fl lenv a w) (f : LBTerm) :
    ∀ (rest : List LBTerm) (r : LBTerm), ¬ LBEvalS RNatS fl lenv (mkApps f (a :: rest)) r := by
  intro rest
  induction rest using List.reverseRecOn with
  | nil => intro r; exact not_evalS_app_of_arg ha f r
  | append_singleton rest x ih =>
    intro r h
    rw [← List.cons_append, RecEval.mkApps_snoc] at h
    cases h with
    | box h1 => exact ih _ h1
    | beta h1 => exact ih _ h1
    | fix _ h1 => exact ih _ h1
    | fixValue _ h1 => exact ih _ h1
    | fix' _ h1 => exact ih _ h1
    | construct _ _ h1 => exact ih _ h1
    | appCong h1 => exact ih _ h1
    | axPartial h1 => exact ih _ h1
    | axFull h1 => exact ih _ h1
    | atom h1 => simp [lbAtom] at h1

/-- **The motive blocks `Nat.rec`**: an erasure `mkApps (.const Nat.rec) (mo' :: rest)`
(`ErasesM.natRec`, which keeps the motive) whose motive erasure `mo'` has no value has no value,
whatever the body of `Nat.rec`; `SrcEvalMA.recIota` does not evaluate the motive. -/
theorem not_evalS_natRec_of_motive {fl : WcbvFlags} {lenv : GlobalDeclarations} {mo' : LBTerm}
    (hmo : ∀ w, ¬ LBEvalS RNatS fl lenv mo' w) (rest : List LBTerm) (r : LBTerm) :
    ¬ LBEvalS RNatS fl lenv (mkApps (.const (toKername ``Nat.rec)) (mo' :: rest)) r :=
  not_evalS_spine_of_arg hmo _ rest r

/-- The λ□ constant `Nat.rec` has a body in `lenv`. -/
def NatRecBody (lenv : GlobalDeclarations) : Prop :=
  ∃ b, lookupConst lenv (toKername ``Nat.rec) = some ⟨some b⟩

/-- The check of `NatRecBody`. -/
def natRecBodyB (lenv : GlobalDeclarations) : Bool :=
  match lookupConst lenv (toKername ``Nat.rec) with
  | some ⟨some _⟩ => true
  | _ => false

/-- **Soundness of the check.** -/
theorem natRecBody_of_B {lenv : GlobalDeclarations} (h : natRecBodyB lenv = true) :
    NatRecBody lenv := by
  unfold natRecBodyB at h
  split at h
  · rename_i b hb
    exact ⟨b, hb⟩
  · cases h

end EraseProof.Machine.Rec
