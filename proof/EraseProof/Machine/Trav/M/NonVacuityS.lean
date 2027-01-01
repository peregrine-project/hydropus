import EraseProof.Machine.Trav.M.FragSWf
import EraseProof.Machine.Trav.M.NonVacuityZ
import EraseProof.Test.NVAModel

/-!
# Non-vacuity of the structures of the `.machine` induction

* `FragSM` together with `CoreEnvM`, the environment conditions on mutual blocks (at `NatAx`),`FrameM.DeclsOK`, `FragCasesM`,
  `FragLetM` on the empty program, with the nonempty fragment `PureLamL` (constant-free λ-terms
  and the literal `1`): `fragS_conditions_nil`.
* `NatEnvM` on the test environment `E13`/`B13` (`EraseProof/Test/NVAModel.lean`), which binds
  `Nat`, `Nat.zero`, `Nat.succ` as the literal extension reads them: `natEnvM_13`.
* `StepsMI` at `I := NatDepsReg`, `X := NatAx`: no open step, `stepsMI_ofS` gives it from the
  conditions (whose joint witness is the remark below).

Not instantiated together: `CondSM` on one nonempty program. `AxDeclOKM` needs the four
operations in the closure and `NatEnvM` the bindings of `Nat`, so the empty program is excluded;
a program with both (the closures of the test programs) has declarations whose values use
`Nat.rec` or `Nat.casesOn` (`Nat.mul`, `Nat.pred`), outside this fragment.
-/

open Lean Erasure EraseProof

namespace EraseProof.Machine.Trav.M

/-- Constant-free λ-terms with the literal `1` as a leaf. -/
def PureLamL : Lean.Expr → Prop
  | .bvar _ | .fvar _ | .sort _ => True
  | .lit (.natVal k) => k = 1
  | .app f a => PureLamL f ∧ PureLamL a
  | .lam _ t b _ | .forallE _ t b _ => PureLamL t ∧ PureLamL b
  | _ => False

theorem pureLamL_inst {y : FVarId} : ∀ {b : Lean.Expr} {d : Nat}, PureLamL b →
    PureLamL (b.instantiate1' (.fvar y) d)
  | .bvar i, d, _ => by
    simp only [Lean.Expr.instantiate1']
    split
    · trivial
    · split
      · simp [Lean.Expr.liftLooseBVars', PureLamL]
      · trivial
  | .fvar _, _, _ | .sort _, _, _ => by simp [Lean.Expr.instantiate1', PureLamL]
  | .lit (.natVal _), _, h => by simpa [Lean.Expr.instantiate1', PureLamL] using h
  | .app f a, _, h => by
    simp only [Lean.Expr.instantiate1', PureLamL] at h ⊢
    exact ⟨pureLamL_inst h.1, pureLamL_inst h.2⟩
  | .lam _ t b _, _, h => by
    simp only [Lean.Expr.instantiate1', PureLamL] at h ⊢
    exact ⟨pureLamL_inst h.1, pureLamL_inst h.2⟩
  | .forallE _ t b _, _, h => by
    simp only [Lean.Expr.instantiate1', PureLamL] at h ⊢
    exact ⟨pureLamL_inst h.1, pureLamL_inst h.2⟩
  | .const .., _, h | .lit (.strVal _), _, h | .mvar _, _, h | .mdata .., _, h | .proj .., _, h
  | .letE .., _, h => h.elim

theorem pureLamL_getAppFn : ∀ {e : Lean.Expr} {c : Name} {us : List Level}, PureLamL e →
    e.getAppFn ≠ .const c us
  | .app f _, c, us, h => by
    simp only [Lean.Expr.getAppFn]
    exact pureLamL_getAppFn h.1
  | .bvar _, _, _, _ | .fvar _, _, _, _ | .sort _, _, _, _ | .lam .., _, _, _
  | .forallE .., _, _, _ | .lit _, _, _, _ => by simp [Lean.Expr.getAppFn]
  | .const .., _, _, h | .mvar _, _, _, h | .mdata .., _, _, h | .proj .., _, _, h
  | .letE .., _, _, h => h.elim

theorem fragSM_pureLamL : FragSM List.nil PureLamL where
  mdataQ h := h.elim
  lamQ h := pureLamL_inst h.2
  projQ h := h.elim
  appQ _ _ h := h
  fvarQ _ := trivial
  lit1 := rfl
  natCtors _ _ h := nomatch h
  zeroAr _ h := nomatch h
  succAr _ h := nomatch h

theorem fragCasesM_pureLamL : FragCasesM PureLamL where
  fvApp _ _ h := ⟨h, trivial⟩
  notNatInt c us xs0 h := absurd (Pipeline.Spec.getAppFn_mkAppN_const' c us xs0)
    (pureLamL_getAppFn h)

theorem fragLetM_pureLamL {cfg : ErasureConfig} : FragLetM List.nil cfg PureLamL where
  letV h := h.elim
  letB h := h.elim
  noRec h happ _ := absurd happ (pureLamL_getAppFn h)

/-- **The closure and fragment conditions of `erasePureD_erasesM_fragS` but `NatEnvM` and
`AxDeclOKM` hold together** on the empty program with the fragment `PureLamL`. -/
theorem fragS_conditions_nil {view : EnvView} {cfg : ErasureConfig} :
    CoreEnvM (ζ := .nil) .nil (fun _ => none) List.nil List.nil view cfg ∧
      MutEnvMR (ζ := .nil) .nil (fun _ => none) List.nil List.nil view cfg NatAx PureLamL ∧
      FrameM.DeclsOK ⟨List.nil, view⟩ cfg ∧ FragSM List.nil PureLamL ∧ FragCasesM PureLamL ∧
      FragLetM List.nil cfg PureLamL :=
  ⟨coreEnvM_nil, MutEnvM.toR (show MutEnvM (ζ := .nil) .nil (fun _ => none) List.nil List.nil view cfg
    PureLamL from ⟨fun _ _ h => (by simp [findDecl] at h),
    ⟨singleBlocks_of_C (by decide), fun P₁ _ _ _ h => (by cases P₁ <;> simp at h)⟩, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩) _,
    declsOKM_nil, fragSM_pureLamL, fragCasesM_pureLamL, fragLetM_pureLamL⟩

/-- **`NatEnvM` on `E13`/`B13`**: the bindings of `Nat`, `Nat.zero`, `Nat.succ` (`B13_N`,
`B13_z`, `B13_s`) and `Nat`'s level `1`. -/
theorem natEnvM_13 : NatEnvM EraseProof.Test.NVA.E13 EraseProof.Test.NVA.B13 where
  binds := ⟨_, _, _, EraseProof.Test.NVA.B13_N, EraseProof.Test.NVA.B13_z,
    EraseProof.Test.NVA.B13_s⟩
  lev _ h := by
    rw [EraseProof.Test.NVA.B13_N] at h
    cases h
    exact (show Metalean.InstLevel.inst ![] (Metalean.Level.succ Metalean.Level.zero) ≠
      Metalean.Level.zero by simp)

end EraseProof.Machine.Trav.M
