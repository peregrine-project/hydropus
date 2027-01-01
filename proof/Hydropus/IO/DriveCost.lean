import Hydropus.IO.ReturnsCost
import Hydropus.IO.ReturnsPrim
import Hydropus.IO.Run

/-!
# The cost of a run of the driver of a kit, on λpure

`CostObs` builds the tree of each observation again from the start. The driver keeps the tree, so its cost is defined along its state.

* **`DriveCost P rs ops res R A`**: the driver `drive` at the responses `rs` gives the operations `ops` and the result `res`, with at most `R` references and
  `A` bytes requested. `R` counts each `pg_inc` of the driver, each number that it passes, and two for each application, as `CostObs` does. Nothing that the
  program releases is subtracted, so `R` grows with the run.
* `DriveCost.det`: the four values do not depend on the fuel. `driveCostOf`: they are computed, `driveCostOf_sound`.
* The price of the primitives is the parameter `PrimCost`; `arrPrimCost` (`ReturnsPrim.lean`) is the one for the kernels on arrays.
-/

set_option autoImplicit false
set_option linter.concreteInstances false

open Lean Lean.Compiler.LCNF
open Veir PureVeir PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcRlink

namespace Hydropus.IO

section
variable [PrimCost]

/-- One application that the driver makes: the value, the references and the bytes. -/
def ApCost (P : IProg) (vf vx w : IVal) (R A : Nat) : Prop :=
  ∃ k b, applyValS P k vf (List.cons vx List.nil) = .ok (w, b) ∧ R = b + 2 ∧ A = bytesApply noX P k vf (List.cons vx List.nil)

/-- `askNode`: two `pg_inc`, the application of `ask` to the tree, and that to the number `i`. -/
inductive AskCost (P : IProg) (va vt : IVal) (i n : Nat) : Nat → Nat → Prop
  | mk {vg r₁ r₂ a₁ a₂} : ApCost P va vt vg r₁ a₁ → ApCost P vg (.num i) (.num n) r₂ a₂ → AskCost P va vt i n (r₁ + r₂ + 3) (a₁ + a₂)

/-- `driveFrom`, where the driver holds the closure of `main` (`vk`), `ask` (`va`) and the tree. -/
inductive FromCost (P : IProg) (vk va : IVal) : IVal → List Nat → List (Nat × Nat) → Option Nat → Nat → Nat → Prop
  | done {vt rs n r₁ r₂ a₁ a₂} : AskCost P va vt 0 0 r₁ a₁ → AskCost P va vt 1 n r₂ a₂ →
      FromCost P vk va vt rs List.nil (some n) (r₁ + r₂) (a₁ + a₂)
  | wait {vt c x r₁ r₂ a₁ a₂} : AskCost P va vt 0 (c + 1) r₁ a₁ → AskCost P va vt 1 x r₂ a₂ →
      FromCost P vk va vt List.nil (List.cons (c, x) List.nil) none (r₁ + r₂) (a₁ + a₂)
  | step {vt c x r rs ops res v₁ v₂ v₃ v₄ r₁ r₂ r₃ r₄ r₅ r₆ R a₁ a₂ a₃ a₄ a₅ a₆ A} : AskCost P va vt 0 (c + 1) r₁ a₁ → AskCost P va vt 1 x r₂ a₂ →
      ApCost P vk (.num 2) v₁ r₃ a₃ → ApCost P v₁ vt v₂ r₄ a₄ → ApCost P v₂ (.num r) v₃ r₅ a₅ → ApCost P v₃ (.num 0) v₄ r₆ a₆ →
      FromCost P vk va v₄ rs ops res R A →
      FromCost P vk va vt (List.cons r rs) (List.cons (c, x) ops) res (r₁ + r₂ + (r₃ + r₄ + r₅ + r₆ + 4) + R) (a₁ + a₂ + (a₃ + a₄ + a₅ + a₆) + A)

/-- **The cost of a run of the driver**: the operations, the result, a bound on the references and a bound on the bytes requested. -/
inductive DriveCost (P : IProg) (rs : List Nat) (ops : List (Nat × Nat)) (res : Option Nat) : Nat → Nat → Prop
  | mk {k b vk vt va r₁ r₂ R a₁ a₂ A} : callDeclS P k LcnfProof.PassB.mainName List.nil = .ok (vk, b) →
      ApCost P vk (.num 0) vt r₁ a₁ → ApCost P vk (.num 1) va r₂ a₂ → FromCost P vk va vt rs ops res R A →
      DriveCost P rs ops res (b + 1 + (r₁ + r₂ + 4) + R) (bytesCall noX P k LcnfProof.PassB.mainName List.nil + (a₁ + a₂) + A)

theorem ApCost.det {P : IProg} {vf vx w w' : IVal} {R R' A A' : Nat} (h : ApCost P vf vx w R A) (h' : ApCost P vf vx w' R' A') :
    w = w' ∧ R = R' ∧ A = A' := by
  obtain ⟨k, b, h, rfl, rfl⟩ := h
  obtain ⟨k', b', h', rfl, rfl⟩ := h'
  have e1 := (evalS_mono P k (max k k') (Nat.le_max_left _ _)).2.2.2 _ _ _ h
  have e2 := (evalS_mono P k' (max k k') (Nat.le_max_right _ _)).2.2.2 _ _ _ h'
  cases e1.symm.trans e2
  exact ⟨rfl, rfl, bytesApply_det ((evalS_sound P k).2.2.2 _ _ _ h) ((evalS_sound P k').2.2.2 _ _ _ h')⟩

theorem AskCost.det {P : IProg} {va vt : IVal} {i n n' R R' A A' : Nat} (h : AskCost P va vt i n R A) (h' : AskCost P va vt i n' R' A') :
    n = n' ∧ R = R' ∧ A = A' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  obtain ⟨rfl, rfl, rfl⟩ := h1.det h1'
  obtain ⟨e, rfl, rfl⟩ := h2.det h2'
  cases e
  exact ⟨rfl, rfl, rfl⟩

theorem FromCost.det {P : IProg} {vk va vt : IVal} {rs : List Nat} {ops ops' : List (Nat × Nat)} {res res' : Option Nat} {R R' A A' : Nat}
    (h : FromCost P vk va vt rs ops res R A) (h' : FromCost P vk va vt rs ops' res' R' A') : ops = ops' ∧ res = res' ∧ R = R' ∧ A = A' := by
  induction h generalizing ops' res' R' A' with
  | done h0 h1 =>
    cases h' with
    | done h0' h1' =>
      obtain ⟨-, rfl, rfl⟩ := h0.det h0'
      obtain ⟨rfl, rfl, rfl⟩ := h1.det h1'
      exact ⟨rfl, rfl, rfl, rfl⟩
    | wait h0' _ => cases (h0.det h0').1
    | step h0' _ _ _ _ _ _ => cases (h0.det h0').1
  | wait h0 h1 =>
    cases h' with
    | done h0' _ => cases (h0.det h0').1
    | wait h0' h1' =>
      obtain ⟨e, rfl, rfl⟩ := h0.det h0'
      cases e
      obtain ⟨rfl, rfl, rfl⟩ := h1.det h1'
      exact ⟨rfl, rfl, rfl, rfl⟩
  | step h0 h1 h2 h3 h4 h5 _ ih =>
    cases h' with
    | done h0' _ => cases (h0.det h0').1
    | step h0' h1' h2' h3' h4' h5' h6' =>
      obtain ⟨e, rfl, rfl⟩ := h0.det h0'
      cases e
      obtain ⟨rfl, rfl, rfl⟩ := h1.det h1'
      obtain ⟨rfl, rfl, rfl⟩ := h2.det h2'
      obtain ⟨rfl, rfl, rfl⟩ := h3.det h3'
      obtain ⟨rfl, rfl, rfl⟩ := h4.det h4'
      obtain ⟨rfl, rfl, rfl⟩ := h5.det h5'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih h6'
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The operations, the result and the costs are functions of the program and the responses.** -/
theorem DriveCost.det {P : IProg} {rs : List Nat} {ops ops' : List (Nat × Nat)} {res res' : Option Nat} {R R' A A' : Nat}
    (h : DriveCost P rs ops res R A) (h' : DriveCost P rs ops' res' R' A') : ops = ops' ∧ res = res' ∧ R = R' ∧ A = A' := by
  cases h with
  | @mk k b _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 =>
  cases h' with
  | @mk k' b' _ _ _ _ _ _ _ _ _ h0' h1' h2' h3' =>
  have e1 := (evalS_mono P k (max k k') (Nat.le_max_left _ _)).2.2.1 _ _ _ h0
  have e2 := (evalS_mono P k' (max k k') (Nat.le_max_right _ _)).2.2.1 _ _ _ h0'
  cases e1.symm.trans e2
  obtain ⟨rfl, rfl, rfl⟩ := h1.det h1'
  obtain ⟨rfl, rfl, rfl⟩ := h2.det h2'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h3.det h3'
  exact ⟨rfl, rfl, rfl, by rw [bytesCall_det (callDeclS_sound h0) (callDeclS_sound h0')]⟩

/-! ## The cost, computed -/

/-- `ApCost`, computed. -/
def apCostOf (P : IProg) (k : Nat) (vf vx : IVal) : Option (IVal × Nat × Nat) :=
  match applyValS P k vf (List.cons vx List.nil) with
  | .ok (w, b) => some (w, b + 2, bytesApply noX P k vf (List.cons vx List.nil))
  | _ => none

/-- `AskCost`, computed. -/
def askCostOf (P : IProg) (k : Nat) (va vt : IVal) (i : Nat) : Option (Nat × Nat × Nat) := do
  let (vg, r₁, a₁) ← apCostOf P k va vt
  let (.num n, r₂, a₂) ← apCostOf P k vg (.num i) | none
  some (n, r₁ + r₂ + 3, a₁ + a₂)

/-- `FromCost`, computed. -/
def fromCostOf (P : IProg) (k : Nat) (vk va : IVal) : List Nat → IVal → Option (List (Nat × Nat) × Option Nat × Nat × Nat)
  | .nil, vt => do
    let (kind, r₁, a₁) ← askCostOf P k va vt 0
    let (x, r₂, a₂) ← askCostOf P k va vt 1
    match kind with
    | 0 => some (List.nil, some x, r₁ + r₂, a₁ + a₂)
    | c + 1 => some (List.cons (c, x) List.nil, none, r₁ + r₂, a₁ + a₂)
  | .cons r rs, vt => do
    let (kind, r₁, a₁) ← askCostOf P k va vt 0
    let (x, r₂, a₂) ← askCostOf P k va vt 1
    match kind with
    | 0 => some (List.nil, some x, r₁ + r₂, a₁ + a₂)
    | c + 1 => do
      let (v₁, r₃, a₃) ← apCostOf P k vk (.num 2)
      let (v₂, r₄, a₄) ← apCostOf P k v₁ vt
      let (v₃, r₅, a₅) ← apCostOf P k v₂ (.num r)
      let (v₄, r₆, a₆) ← apCostOf P k v₃ (.num 0)
      let (ops, res, R, A) ← fromCostOf P k vk va rs v₄
      some (List.cons (c, x) ops, res, r₁ + r₂ + (r₃ + r₄ + r₅ + r₆ + 4) + R, a₁ + a₂ + (a₃ + a₄ + a₅ + a₆) + A)

/-- **`DriveCost`, computed**: the operations, the result, the references and the bytes; `none` if the fuel is too small. -/
def driveCostOf (P : IProg) (k : Nat) (rs : List Nat) : Option (List (Nat × Nat) × Option Nat × Nat × Nat) :=
  match callDeclS P k LcnfProof.PassB.mainName List.nil with
  | .ok (vk, b) => do
    let (vt, r₁, a₁) ← apCostOf P k vk (.num 0)
    let (va, r₂, a₂) ← apCostOf P k vk (.num 1)
    let (ops, res, R, A) ← fromCostOf P k vk va rs vt
    some (ops, res, b + 1 + (r₁ + r₂ + 4) + R, bytesCall noX P k LcnfProof.PassB.mainName List.nil + (a₁ + a₂) + A)
  | _ => none

theorem apCostOf_sound {P : IProg} {k : Nat} {vf vx w : IVal} {R A : Nat} (h : apCostOf P k vf vx = some (w, R, A)) : ApCost P vf vx w R A := by
  unfold apCostOf at h
  split at h
  · rename_i w' b e; cases h; exact ⟨k, b, e, rfl, rfl⟩
  · cases h

theorem askCostOf_sound {P : IProg} {k : Nat} {va vt : IVal} {i n R A : Nat} (h : askCostOf P k va vt i = some (n, R, A)) : AskCost P va vt i n R A := by
  unfold askCostOf at h
  obtain ⟨⟨vg, r₁, a₁⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨w, r₂, a₂⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  cases w with
  | num n => cases h; exact .mk (apCostOf_sound h1) (apCostOf_sound h2)
  | _ => cases h

theorem fromCostOf_sound {P : IProg} {k : Nat} {vk va : IVal} : ∀ {rs : List Nat} {vt : IVal} {ops : List (Nat × Nat)} {res : Option Nat} {R A : Nat},
    fromCostOf P k vk va rs vt = some (ops, res, R, A) → FromCost P vk va vt rs ops res R A := by
  intro rs
  induction rs with
  | nil =>
    intro vt ops res R A h
    unfold fromCostOf at h
    obtain ⟨⟨c, r₁, a₁⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨x, r₂, a₂⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases c with
    | zero => cases h; exact .done (askCostOf_sound h1) (askCostOf_sound h2)
    | succ c => cases h; exact .wait (askCostOf_sound h1) (askCostOf_sound h2)
  | cons r rs ih =>
    intro vt ops res R A h
    unfold fromCostOf at h
    obtain ⟨⟨c, r₁, a₁⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨x, r₂, a₂⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases c with
    | zero => cases h; exact .done (askCostOf_sound h1) (askCostOf_sound h2)
    | succ c =>
      obtain ⟨⟨v₁, r₃, a₃⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨v₂, r₄, a₄⟩, h4, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨v₃, r₅, a₅⟩, h5, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨v₄, r₆, a₆⟩, h6, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨ops', res', R', A'⟩, h7, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact .step (askCostOf_sound h1) (askCostOf_sound h2) (apCostOf_sound h3) (apCostOf_sound h4) (apCostOf_sound h5) (apCostOf_sound h6) (ih h7)

theorem driveCostOf_sound {P : IProg} {k : Nat} {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat} {R A : Nat}
    (h : driveCostOf P k rs = some (ops, res, R, A)) : DriveCost P rs ops res R A := by
  unfold driveCostOf at h
  split at h
  · rename_i vk b e
    obtain ⟨⟨vt, r₁, a₁⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨va, r₂, a₂⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ops', res', R', A'⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact .mk e (apCostOf_sound h1) (apCostOf_sound h2) (fromCostOf_sound h3)
  · cases h
end

end Hydropus.IO
