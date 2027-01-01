import Middle.E2E.RealDataCmd

/-!
# `#realize` proves the runs at an argument of the type `Bool`

Tests at the results `Nat`, `Bool × Nat` and `List Nat`: the command finds the runs of the source, so `x_code` has no premise on them.
-/

set_option autoImplicit false

namespace KleeneReal.DataBool

def toN : Bool → ℕ := fun b => Bool.rec (motive := fun _ => ℕ) Nat.zero (Nat.succ Nat.zero) b
def withN : Bool → Bool × ℕ := fun b => (b, 3)
def single : Bool → List ℕ := fun b => List.cons (Bool.rec (motive := fun _ => ℕ) 2 5 b) List.nil

#realize tn := toN
#realize wn := withN
#realize sg := single

example : RunsToD tn_P ``toN .bool .nat toN := tn_runs
example : RunsToD wn_P ``withN .bool (.prod .bool .nat) withN := wn_runs
example : RunsToD sg_P ``single .bool (.list .nat) single := sg_runs

end KleeneReal.DataBool
