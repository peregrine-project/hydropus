import NaturalModel.Er.OracleRun
import LcnfProof.ProgModel.SlowLit
import EraseProof.Test.NVLModel
import EraseProof.Core.Steps

/-!
# The shipped oracle answers "not erasable" at a proof

`Pure.isErasable` answers `false`, and not an error, when the type of the type of the node does not
reduce to a sort. `Pure.whnf` does not reduce a recursor at a literal, so there are proofs with this
answer. The example, over the program of `EraseProof/Test/NVLData.lean` (`Nat` as `Init` declares it):

    T := @Nat.rec.{2} (fun _ => Type) Prop (fun _ _ => Prop) 0       -- the same as `Prop`
    q : T, p : q  ⊢  p

* `stuck_answer`: the oracle answers `false` at `p` (evaluation in the kernel, on the declarations of
  the program, with the fuel of the eraser).
* `stuck_level`: the level query is an error there.
* `stuck_proof`: `p` is a proof: its type `q` is a proposition, since `T` is convertible to `Prop`.
* `isErasable_no_needs_level`: so `isErasable_no` without the premise on `Pure.typeLevel` is false.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Stuck

open Lean Erasure EraseProof EraseProof.Steps EraseProof.Test.NVL
open Metalean (Defeq TypeEq EnvWF Sigs)
open NaturalModel.Struct3
open EraseProof.ProgModel.SlowF (holds_of_toBool checkTypedP checkIsTypeP ctxWF_nil)
open EraseProof.ProgModel.SlowW (recSel)

/-! ## The Lean side -/

/-- `fun _ : Nat => Type`. -/
def motT : Lean.Expr := .lam `x tN (.sort (.succ .zero)) .default
/-- `fun (_ : Nat) (_ : Type) => Prop`. -/
def minT : Lean.Expr := .lam `n tN (.lam `ih (.sort (.succ .zero)) (.sort .zero) .default) .default

/-- The level `2` of the recursor. -/
abbrev us2 : List Lean.Level := List.cons (.succ (.succ .zero)) List.nil

/-- The arguments: motive, minor premises, major premise. -/
abbrev stuckArgs : List Lean.Expr := [motT, .sort .zero, minT, .lit (.natVal 0)]

/-- The type `T`, a recursor at the literal `0`. -/
def stuckT : Lean.Expr :=
  mkAppN (.const `Nat.rec us2) (List.toArray stuckArgs)

/-- The locals `q : T, p : q`, as the traversal pushes them. -/
def stuckLs : List Local :=
  [⟨pureFVar 1, `p, .fvar (pureFVar 0), none⟩, ⟨pureFVar 0, `q, stuckT, none⟩]

/-- **The oracle answers "not erasable" at `p`.** -/
theorem stuck_answer :
    Pure.isErasable ⟨P⟩ oracleFuel stuckLs (.fvar (pureFVar 1)) = .ok false := by rfl

/-- The level query is an error there. -/
theorem stuck_level :
    (Pure.typeLevel ⟨P⟩ oracleFuel stuckLs (.fvar (pureFVar 1))).toBool = false := by rfl

/-! ## The Metalean side -/

/-- The minor premises `Prop` and `fun _ _ => Prop`. -/
def minsM : (t : Fin 1) → Fin (nSig.nctors t) → Metalean.Expr ζN 0 0 :=
  fun _ c => if c.val = 0 then .sort .zero else
    .lam (mN ηNN) (.lam (.sort (.succ .zero)) (.sort .zero))

/-- The translation of `T`. -/
def stuckTM : Metalean.Expr ζN 0 0 :=
  .recr ηNN 0 Fin.elim0 (.succ (.succ .zero)) Fin.elim0
    (fun _ => .lam (mN ηNN) (.sort (.succ .zero))) minsM Fin.elim0 (natLitM ηNN 0)

theorem tr_stuckT : TrM EN BN List.nil .nil List.nil stuckT stuckTM := by
  have h : TrM EN BN List.nil .nil List.nil
      (mkAppN (.const `Nat.rec us2) (List.toArray stuckArgs)) _ :=
    TrM.special (c := `Nat.rec) (us := us2)
      (as := stuckArgs)
      (as' := ([.lam (mN ηNN) (.sort (.succ .zero)), .sort .zero,
        .lam (mN ηNN) (.lam (.sort (.succ .zero)) (.sort .zero)), natLitM ηNN 0] :
          List (Metalean.Expr ζN 0 0))) BN_rec rfl rfl
      (by
        intro i a a' h1 h2
        rcases i with _ | _ | _ | _ | i <;> simp at h1 h2 <;> subst h1 h2
        · exact TrM.lam (tr_N BN_N) (.sort rfl)
        · exact .sort rfl
        · exact TrM.lam (tr_N BN_N) (TrM.lam (.sort rfl) (.sort rfl))
        · exact TrM.lit BN_N BN_z BN_s)
      (SatTr.recrSat (E := EN) (lps := List.nil) (η := ηNN) (s := 0) (orders := [[[], [0]]])
        (us := us2) (us' := List.nil) (ls := Fin.elim0) (l := .succ (.succ .zero))
        ordersN
        ![.lam (mN ηNN) (.sort (.succ .zero)), .sort .zero,
          .lam (mN ηNN) (.lam (.sort (.succ .zero)) (.sort .zero)), natLitM ηNN 0] List.nil minsM
        (Or.inl ⟨by rw [hnN]; exact largeElimN, _, rfl, rfl⟩) EraseProof.Test.NV1.trLevels_nil
        (by intro t c; fin_cases t; fin_cases c <;> rfl)
        (by intro t c; fin_cases t; fin_cases c <;> rfl))
  convert h using 1
  show Metalean.Expr.recr _ _ _ _ _ _ _ _ _ = Metalean.Expr.recr _ _ _ _ _ _ _ _ _
  congr 1
  · exact funext fun i => i.elim0
  · exact funext fun t => by fin_cases t; rfl
  · exact funext fun i => i.elim0
  · rfl

theorem stuckTM_typed : EN[.nil] ⊢ stuckTM : .sort (.succ .zero) :=
  holds_of_toBool (x := checkTypedP (recSel 40) wfN ctxWF_nil _ _) (by decide +kernel)

/-- The context `q : T, p : q`. -/
def stuckΓ1 : Metalean.Ctx ζN 0 0 1 := Metalean.Ctx.nil.snoc stuckTM
def stuckΓ : Metalean.Ctx ζN 0 0 2 := stuckΓ1.snoc (.var 0)

theorem stuckΓ1_ok : EN[stuckΓ1] ⊢ ok := .snoc .nil ⟨_, stuckTM_typed⟩

/-- `q` is a proposition, since `T` is convertible to `Prop`. -/
theorem q_prop : EN[stuckΓ1] ⊢ (.var 0) : .prop :=
  holds_of_toBool (x := checkTypedP (recSel 40) wfN stuckΓ1_ok _ _) (by decide +kernel)

theorem stuckΓ_ok : EN[stuckΓ] ⊢ ok := .snoc stuckΓ1_ok ⟨_, q_prop⟩

/-- **`p` is a proof**: its type is a proposition. -/
theorem stuck_proof : EN[stuckΓ] ⊢ (.var 1) : (.var 0) ∧ EN[stuckΓ] ⊢ (.var 0) : .prop :=
  ⟨EraseProof.Test.NV1.var_of_get stuckΓ_ok 1 rfl, q_prop.wk (.var 0)⟩

/-- The locals of the Metalean side. -/
def stuckΔ : MLCtx ζN 0 2 :=
  (MLCtx.pushLam (MLCtx.pushLam (List.nil : MLCtx ζN 0 0) (some (pureFVar 0))) (some (pureFVar 1)))

theorem stuck_locals : LocalsOK EN BN List.nil stuckΓ stuckΔ stuckLs := by
  have h0 : LocalsOK EN BN List.nil (.nil : Metalean.Ctx ζN 0 0 0) List.nil List.nil :=
    fun _ h => nomatch h
  have h1 := h0.pushFVar (x := pureFVar 0) (nm := `q) rfl tr_stuckT ⟨_, stuckTM_typed⟩ .nil
  exact h1.pushFVar (x := pureFVar 1) (nm := `p) (A := .fvar (pureFVar 0)) (A' := .var 0) rfl
    (.fvar rfl) ⟨_, q_prop⟩ stuckΓ1_ok

/-- **`isErasable_no` without the premise on the level query is false.** -/
theorem isErasable_no_needs_level :
    ¬ ∀ {ζ : Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo} {n : Nat}
      {Γ : Metalean.Ctx ζ 0 0 n} {Δ : MLCtx ζ 0 n} {cx : Pure.Ctx} {fuel : Nat} {ls : List Local}
      {e : Lean.Expr} {t : Metalean.Expr ζ 0 n} {pf : ProofOracle ζ},
      ProgEnv P ζ E B → EnvWF E → SubEnv cx.decls P → OracleOK E pf → E[Γ] ⊢ ok →
      LocalsOK E B List.nil Γ Δ ls → (∀ i, Δ.findB i = none) → TrM E B List.nil Γ Δ e t →
      (∃ T, E[Γ] ⊢ t : T) → Pure.isErasable cx fuel ls e = .ok false → pf Γ t = false := by
  intro h
  have hsub : SubEnv P P := by
    intro ci hci
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hci
    rcases hci with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have h1 : canonPf EN stuckΓ (.var 1) = false :=
    h (cx := ⟨P⟩) (Δ := stuckΔ) henvN wfN hsub (canonPf_ok wfN) stuckΓ_ok stuck_locals
      (fun i => rfl) (.fvar rfl) ⟨_, stuck_proof.1⟩ stuck_answer
  have h2 := (canonPf_ok wfN _ _ _ _ stuckΓ_ok stuck_proof.1 stuck_proof.2).2 (by simp)
  exact Bool.false_ne_true (h1.symm.trans h2)

end NaturalModel.E4.Stuck
