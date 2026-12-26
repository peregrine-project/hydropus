import Middle.Typed.RunsO
import Middle.Prim.Eq.ModSplit

/-!
# The equations of the operations from their parts

* `opEqAt_mod_of_on`: the equation of `Nat.mod` from any test that gives its 18 judgements;
* `absentB`: the operations that a program must not declare;
* `opsAt_of_facts`: the equations of all operations from those of `ble`, `add`, `beq`, `sub`, `mul`, `shiftLeft`, `mod`.

These were in `RunsM.lean`, which adds one way to check them on a literal. The other way is `Cost/KEqns.lean`.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.EnvLit
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV
open EraseProof.MachineEnv.DivGo EraseProof.MachineEnv.ModGo
open EraseProof.ProgModel.Gen Pipeline Pipeline.Spec
open Middle.Prim.Eq (modEqOn modJs modJ modEqOn_and defeqS stopOf ok_of_defeqS)
open Metalean (Env Sigs EnvWF Expr Ctx Defeq)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)

namespace Middle.Typed

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

/-- **The equation of `Nat.mod` from any test `chk` that gives its judgements** (the proof of
`ModGo.opEqAt_mod_of_B`). -/
theorem opEqAt_mod_of_on {chk : Atoms ζ → CH ζ → Bool} (hchk : ∀ A mc, chk A mc = true → ModSchemas A mc E)
    (h : modEqOn chk B = true) (hsub : OpEqAt E B ``Nat.sub opSub) (hble : OpEqAt E B ``Nat.ble opBle) :
    OpEqAt E B ``Nat.mod opMod := by
  unfold modEqOn at h
  split at h
  · rename_i hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i k0 n0 ηM k1 n1 ηC k2 n2 ηS k3 n3 ηL ι ηN s ι₂ ηB s₂ R hM hC hS hL hNb hBb hR
    split at h
    · rename_i hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      split at h
      · rename_i hN hB _ _
        subst hN hB
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hs, hs₂⟩, hc⟩ := h
        have e : s = 0 := Fin.ext hs
        have e₂ : s₂ = 0 := Fin.ext hs₂
        subst e e₂
        have hsch := hchk _ _ hc
        rw [atomsG_eq] at hsch
        have hsubN := natOpEq_of_opEqAt hsub hS hNb (f := fun a b => a - b) rfl (fun _ _ => rfl)
        have hbleN := boolOpEq_of_opEqAt hble hL hNb hBb (f := Nat.ble) rfl (fun _ _ => rfl)
        have hmod := modEval hsch (fun a b => by
            show E[Ctx.nil] ⊢ Expr.appList (.const ηS (fun _ => .zero))
              (List.cons (Expr.natLit ηN a) (List.cons (Expr.natLit ηN b) List.nil)) ≡ _ : _
            rw [fin0_levels]
            exact hsubN .nil a b)
          (fun a b => by
            show E[Ctx.nil] ⊢ Expr.appList (.const ηL (fun _ => .zero))
              (List.cons (Expr.natLit ηN a) (List.cons (Expr.natLit ηN b) List.nil)) ≡ _ : _
            rw [fin0_levels]
            exact hbleN .nil a b)
        refine opEqAt_nat hM hNb rfl (fun _ _ => rfl) (NatOpEq.ofClosed fun a b => ?_)
        have hd := hmod a b
        change E[Ctx.nil] ⊢ Expr.appList (.const ηM (fun _ => .zero))
          (List.cons (Expr.natLit ηN a) (List.cons (Expr.natLit ηN b) List.nil)) ≡ _ : _ at hd
        rw [fin0_levels] at hd
        exact hd
      · cases h
    · cases h
  · cases h

/-! ## All operations -/

/-- The table constants whose equations the program must not need: `EnvChecksM` asks that they are not declared. -/
def absentOps : List Name :=
  List.cons ``Nat.pow (List.cons ``Nat.div (List.cons ``Nat.shiftRight (List.cons ``Nat.gcd
    (List.cons ``Nat.land (List.cons ``Nat.lor (List.cons ``Nat.xor List.nil))))))

/-- None of `absentOps` is declared. -/
def absentB (B : Binds ζ) : Bool := absentOps.all fun c => (B c).isNone

/-- **The equations of all operations** from those of the operations that the program may declare. -/
theorem opsAt_of_facts
    (hall : (kernelOps.all fun op =>
      op.name == ``Nat.ble || op.name == ``Nat.add || op.name == ``Nat.beq ||
        moreOps.contains op.name || (decOp? op.name).isSome || (B op.name).isNone) = true)
    (hble : OpEqAt E B ``Nat.ble opBle) (hadd : OpEqAt E B ``Nat.add opAdd) (hbeq : OpEqAt E B ``Nat.beq opBeq)
    (hsub : OpEqAt E B ``Nat.sub opSub) (hmul : OpEqAt E B ``Nat.mul opMul)
    (hshl : OpEqAt E B ``Nat.shiftLeft opShiftLeft)
    (hmod : OpEqAt E B ``Nat.mod opMod) (habs : absentB B = true) :
    ∀ c op, kernelOp? c = some op → decOp? c = none → OpEqAt E B c op := by
  intro c op hk hnd
  have habs' : ∀ d ∈ absentOps, B d = none := fun d hd => by
    simpa using List.all_eq_true.1 habs d hd
  have none_ok : B c = none → OpEqAt E B c op := fun h0 bc hbc => by
    rw [h0] at hbc
    cases hbc
  have at_ : ∀ {d : Name} {o : NatOp}, c = d → kernelOp? d = some o → OpEqAt E B d o → OpEqAt E B c op := by
    rintro d o rfl h1 h2
    rw [h1] at hk
    cases hk
    exact h2
  obtain ⟨hmem, rfl⟩ := kernelOp?_some hk
  by_cases hn : op.name = ``Nat.ble
  · exact at_ hn rfl hble
  by_cases hn2 : op.name = ``Nat.add
  · exact at_ hn2 rfl hadd
  by_cases hn3 : op.name = ``Nat.beq
  · exact at_ hn3 rfl hbeq
  by_cases hn4 : op.name ∈ moreOps
  · simp only [moreOps, List.mem_cons, List.not_mem_nil, or_false] at hn4
    rcases hn4 with h | h | h | h | h | h | h | h | h | h | h
    · exact at_ h rfl hsub
    · exact at_ h rfl hmul
    · exact at_ h rfl hshl
    · exact none_ok (h ▸ habs' _ (by decide))
    · exact none_ok (h ▸ habs' _ (by decide))
    · exact none_ok (h ▸ habs' _ (by decide))
    · exact at_ h rfl hmod
    · exact none_ok (h ▸ habs' _ (by decide))
    · exact none_ok (h ▸ habs' _ (by decide))
    · exact none_ok (h ▸ habs' _ (by decide))
    · exact none_ok (h ▸ habs' _ (by decide))
  · have := List.all_eq_true.1 hall op hmem
    simp only [Bool.or_eq_true, beq_iff_eq, hn, hn2, hn3, false_or, Option.isNone_iff_eq_none,
      List.contains_iff_mem, hn4, hnd, Option.isSome_none, Bool.false_eq_true] at this
    exact none_ok this

end Middle.Typed
