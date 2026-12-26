import EraseProof.Machine.MotiveMA

/-!
# The constant `Nat.succ` under `SrcEvalMA`

`evalMA_succConst`: the constant `Nat.succ` (a constructor of `Nat`, `TableOK`) evaluates under
`SrcEvalMA` only to a λ, and `evalMA_succConst_eta`: this λ is its η-expansion. The lemma
`eval_shortMA`, on constants applied to fewer arguments than their arity, leaves out `Nat.succ`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine

variable {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}

theorem evalMA_succConst (hT : TableOK σ) {us : List Level} {w : Lean.Expr}
    (h : SrcEvalMA σ C (.const ``Nat.succ us) w) : ∃ x A b bi, w = .lam x A b bi := by
  obtain ⟨cv, hcv, hind⟩ := hT.succ
  have hsa : specialArity σ ``Nat.succ = some (cv.numParams + cv.numFields) := by
    unfold specialArity; rw [hcv]
  generalize hx : Lean.Expr.const ``Nat.succ us = x at h
  cases h with
  | eta he =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨y, A, b, bi, rfl⟩ := SimInd.etaSpine?_lam he
    exact ⟨y, A, b, bi, rfl⟩
  | constAtom ha =>
    cases hx
    rw [(SimIota.isAtom_spec ha).2] at hsa; cases hsa
  | kernelConst hk => cases hx; exact absurd rfl (kernelOp_ne hk).2
  | delta _ hu =>
    cases hx
    obtain ⟨d, hd⟩ := SrcDefeq.unfold?_defn hu
    rw [hcv] at hd; cases hd
  | ctor hc hnN =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    rw [hcv] at hc; cases hc; exact absurd hind hnN
  | casesIota hcs | casesLitZero hcs | casesLitSucc hcs | casesProof hcs =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs
    rw [hcv] at hd; cases hd
  | quotMk | quotLift | recIota | recIotaMut | recIotaNested | recProof =>
    exact absurd (SrcDefeq.spine_const hx.symm).1 (by simp)
  | deltaRec _ _ _ _ _ _ _ hpos hlen =>
    obtain ⟨rfl, -, -⟩ := SrcDefeq.spine_const hx.symm
    simp only [List.length_nil] at hlen
    omega
  | kernelOp hk =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    exact absurd rfl (kernelOp_ne hk).2
  | atom ha' => subst hx; simp [SrcAtom] at ha'
  | natZero =>
    have h1 := congrArg (fun e => e.constName!) hx
    simp [Lean.Expr.constName!] at h1
  | beta | zeta | proj | projProp | lit | appCong | mdata | natSucc | kernelOpApp => cases hx

/-- `evalMA_succConst` with the η-expansion: `Nat.succ` evaluates to `etaSpine?` at no argument
(`eval_shortMA` at `Nat.succ`). -/
theorem evalMA_succConst_eta (hT : TableOK σ) {us : List Level} {w : Lean.Expr}
    (h : SrcEvalMA σ C (.const ``Nat.succ us) w) : σ.etaSpine? ``Nat.succ us List.nil = some w := by
  obtain ⟨cv, hcv, hind⟩ := hT.succ
  have hsa : specialArity σ ``Nat.succ = some (cv.numParams + cv.numFields) := by
    unfold specialArity; rw [hcv]
  generalize hx : Lean.Expr.const ``Nat.succ us = x at h
  cases h with
  | eta he =>
    obtain ⟨rfl, h1, rfl⟩ := SrcDefeq.spine_const hx.symm
    rw [← h1]; exact he
  | constAtom ha =>
    cases hx
    rw [(SimIota.isAtom_spec ha).2] at hsa; cases hsa
  | kernelConst hk => cases hx; exact absurd rfl (kernelOp_ne hk).2
  | delta _ hu =>
    cases hx
    obtain ⟨d, hd⟩ := SrcDefeq.unfold?_defn hu
    rw [hcv] at hd; cases hd
  | ctor hc hnN =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    rw [hcv] at hc; cases hc; exact absurd hind hnN
  | casesIota hcs | casesLitZero hcs | casesLitSucc hcs | casesProof hcs =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs
    rw [hcv] at hd; cases hd
  | quotMk | quotLift | recIota | recIotaMut | recIotaNested | recProof =>
    exact absurd (SrcDefeq.spine_const hx.symm).1 (by simp)
  | deltaRec _ _ _ _ _ _ _ hpos hlen =>
    obtain ⟨rfl, -, -⟩ := SrcDefeq.spine_const hx.symm
    simp only [List.length_nil] at hlen
    omega
  | kernelOp hk =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    exact absurd rfl (kernelOp_ne hk).2
  | atom ha' => subst hx; simp [SrcAtom] at ha'
  | natZero =>
    have h1 := congrArg (fun e => e.constName!) hx
    simp [Lean.Expr.constName!] at h1
  | beta | zeta | proj | projProp | lit | appCong | mdata | natSucc | kernelOpApp => cases hx

end EraseProof.Machine
