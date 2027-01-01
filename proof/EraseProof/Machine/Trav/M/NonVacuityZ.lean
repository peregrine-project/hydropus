import EraseProof.Machine.Trav.M.NatReg
import Pipeline.Spec.RiskInv

/-!
# Non-vacuity of the fragment conditions of `erasePureD_erasesM_fragZ`

The closure conditions `CoreEnvM`, `MutEnvM`, `FrameM.DeclsOK` and the fragment conditions
`FragZM`, `FragCasesM`, `FragLetM` hold together on the empty program and closure with a
nonempty fragment: the constant-free λ-terms (`PureLam`: variables, sorts, applications, λs and
Πs), which is closed under opening a binder with a free variable (`pureLam_inst`).
-/

open Lean Erasure EraseProof

namespace EraseProof.Machine.Trav.M

/-- Constant-free λ-terms: variables, sorts, applications, λs and Πs. -/
def PureLam : Lean.Expr → Prop
  | .bvar _ | .fvar _ | .sort _ => True
  | .app f a => PureLam f ∧ PureLam a
  | .lam _ t b _ | .forallE _ t b _ => PureLam t ∧ PureLam b
  | _ => False

theorem pureLam_inst {y : FVarId} : ∀ {b : Lean.Expr} {d : Nat}, PureLam b →
    PureLam (b.instantiate1' (.fvar y) d)
  | .bvar i, d, _ => by
    simp only [Lean.Expr.instantiate1']
    split
    · trivial
    · split
      · simp [Lean.Expr.liftLooseBVars', PureLam]
      · trivial
  | .fvar _, _, _ | .sort _, _, _ => by simp [Lean.Expr.instantiate1', PureLam]
  | .app f a, _, h => by
    simp only [Lean.Expr.instantiate1', PureLam] at h ⊢
    exact ⟨pureLam_inst h.1, pureLam_inst h.2⟩
  | .lam _ t b _, _, h => by
    simp only [Lean.Expr.instantiate1', PureLam] at h ⊢
    exact ⟨pureLam_inst h.1, pureLam_inst h.2⟩
  | .forallE _ t b _, _, h => by
    simp only [Lean.Expr.instantiate1', PureLam] at h ⊢
    exact ⟨pureLam_inst h.1, pureLam_inst h.2⟩
  | .const .., _, h | .lit _, _, h | .mvar _, _, h | .mdata .., _, h | .proj .., _, h
  | .letE .., _, h => h.elim

theorem pureLam_getAppFn : ∀ {e : Lean.Expr} {c : Name} {us : List Level}, PureLam e →
    e.getAppFn ≠ .const c us
  | .app f _, c, us, h => by
    simp only [Lean.Expr.getAppFn]
    exact pureLam_getAppFn h.1
  | .bvar _, _, _, _ | .fvar _, _, _, _ | .sort _, _, _, _ | .lam .., _, _, _ | .forallE .., _, _, _ =>
    by simp [Lean.Expr.getAppFn]
  | .const .., _, _, h | .lit _, _, _, h | .mvar _, _, _, h | .mdata .., _, _, h | .proj .., _, _, h
  | .letE .., _, _, h => h.elim

theorem fragZM_pureLam : FragZM List.nil PureLam where
  mdataQ h := h.elim
  lamQ h := pureLam_inst h.2
  projQ h := h.elim
  appQ _ _ h := h
  fvarQ _ := trivial
  ctorQ _ _ _ h hfn := absurd hfn (pureLam_getAppFn h)
  natCtors _ _ h := nomatch h
  zeroAr _ h := nomatch h

theorem fragCasesM_pureLam : FragCasesM PureLam where
  fvApp _ _ h := ⟨h, trivial⟩
  notNatInt c us xs0 h := absurd (Pipeline.Spec.getAppFn_mkAppN_const' c us xs0)
    (pureLam_getAppFn h)

theorem fragLetM_pureLam {cfg : ErasureConfig} : FragLetM List.nil cfg PureLam where
  letV h := h.elim
  letB h := h.elim
  noRec h happ _ := absurd happ (pureLam_getAppFn h)

/-- `CoreEnvM` on the empty program and closure. -/
theorem coreEnvM_nil {view : EnvView} {cfg : ErasureConfig} :
    CoreEnvM (ζ := .nil) .nil (fun _ => none) List.nil List.nil view cfg where
  prog := .nil
  wf := Metalean.EnvWF.nil
  sub := fun _ h => nomatch h
  deps := fun _ h => nomatch h
  bn := fun _ _ ⟨_, h, _⟩ => nomatch h
  phase := fun _ h => nomatch h
  irr := fun _ ⟨_, h, _⟩ => nomatch h
  arity := fun _ ⟨_, h, _⟩ => nomatch h
  idx := fun n _ _ h => by rw [casesInfo?_nil] at h; cases h

/-- **The closure and fragment conditions of `erasePureD_erasesM_fragZ` hold together** on the
empty program with the fragment `PureLam`. -/
theorem fragZ_conditions_nil {view : EnvView} {cfg : ErasureConfig} :
    CoreEnvM (ζ := .nil) .nil (fun _ => none) List.nil List.nil view cfg ∧
      MutEnvM (ζ := .nil) .nil (fun _ => none) List.nil List.nil view cfg PureLam ∧
      FrameM.DeclsOK ⟨List.nil, view⟩ cfg ∧ FragZM List.nil PureLam ∧ FragCasesM PureLam ∧
      FragLetM List.nil cfg PureLam :=
  ⟨coreEnvM_nil, ⟨fun _ _ h => (by simp [findDecl] at h), ⟨fun _ h => (nomatch h), fun P₁ _ _ _ h => (by cases P₁ <;> simp at h)⟩,
    fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, declsOKM_nil, fragZM_pureLam, fragCasesM_pureLam,
    fragLetM_pureLam⟩

end EraseProof.Machine.Trav.M
