import EraseProof.Machine.DeclareDeps
import EraseProof.Machine.Trav.Steps
import EraseProof.Core.StepsAssemble
import EraseProof.Core.StepsCasesCase
import EraseProof.Test.NV1Collect
import Asm.Nat.CaseRun

/-!
# Lookups in a growing λ□ environment

The traversal extends its λ□ environment by entries with fresh kernames (`LenvExt`).
`lookupConst_of_lenvExt`: such an extension preserves every successful lookup of a constant.

Counterpart: the monotonicity of MetaRocq's `erase_global_deps` (`MR E/ErasureFunction.v:1602`),
whose environment only grows by fresh declarations (MetaRocq's `fresh_global`).
-/

open Lean Erasure EraseProof AsmNat AsmNat.NonVacuity
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav

/-! ## Lookups along a fresh extension -/

/-- A lookup in an environment is kept in a fresh extension (`LenvExt`). -/
theorem lookupConst_of_lenvExt {L L' : GlobalDeclarations} (h : LenvExt L L') {kn : Kername}
    {cb : ConstantBody} (hl : lookupConst L kn = some cb) : lookupConst L' kn = some cb := by
  obtain ⟨new, rfl, hf⟩ := h
  unfold lookupConst at hl ⊢
  have hnew : new.find? (·.1 == kn) = none := by
    rw [List.find?_eq_none]
    intro x hx hxk
    have hm : kn ∈ new.map (·.1) := by
      rw [List.mem_map]
      exact ⟨x, hx, StateLemmas.kername_eq_of_beq hxk⟩
    have := hf kn hm
    rw [this] at hl
    cases hl
  rw [List.find?_append, hnew, Option.none_or]
  exact hl

/-! ## The stated form is false -/

/-- `Bool` as a Lean expression. -/
def tB : Lean.Expr := Lean.Expr.const ``Bool List.nil

/-- `Nat.sub` as a definition `fun x : Bool => x`. -/
def subDef : ConstantInfo :=
  ConstantInfo.defnInfo
    { name := ``Nat.sub, levelParams := List.nil,
      type := Lean.Expr.forallE (Name.mkSimple "x") tB tB BinderInfo.default,
      value := Lean.Expr.lam (Name.mkSimple "x") tB (Lean.Expr.bvar 0) BinderInfo.default,
      hints := ReducibilityHints.opaque, safety := DefinitionSafety.safe,
      all := List.cons ``Nat.sub List.nil }

/-- The declarations `DC` with that definition in place of the axiom `Nat.sub`. -/
def DS : List ConstantInfo := subDef :: DC.filter (·.name != ``Nat.sub)

/-- The view over `DS` (no extern constant). -/
def viewS : EnvView where
  find? := findConst DS
  isExtern _ := false
  inlineAttr? _ := none
  implementedBy? _ := none

/-- A state holding the axiom entry of `Nat.sub` and no registered constant. -/
def s0 : ErasureState := { gdecls := List.cons (axEntry ``Nat.sub) List.nil }

/-- The lookup of `Nat.sub` after the traversal of `Nat.sub` from `s0`. -/
def subAfter : Option ConstantBody :=
  match (visitExpr (m := PureM) travFuel (Lean.Expr.const ``Nat.sub List.nil)).runPure s0
      { «config» := cfgM } ⟨DS, viewS⟩ {} with
  | .ok ((_, s), _) => lookupConst s.gdecls (toKername ``Nat.sub)
  | .error _ => none

theorem subAfter_eq :
    subAfter = some ⟨some (.lambda (.named "x") (.bvar 0))⟩ := by
  krfl

theorem kernS : KernameInj DS := EraseProof.Test.kernameInj_of (by krfl)

/-- **`TravKeepsAx` is false**: from a state with the axiom entry of `Nat.sub` but without its
registration, the traversal of `Nat.sub` over a closure where `Nat.sub` is a definition puts the
definition's body on top. -/
theorem not_travKeepsAx : ¬ TravKeepsAx := by
  intro h
  have hs := subAfter_eq
  unfold subAfter at hs
  split at hs
  · rename_i t s ps hr
    have := h { «config» := cfgM } ⟨DS, viewS⟩ _ s0 t s kernS ⟨{}, ps, hr⟩ ``Nat.sub
      (by simp [natAxNames]) (by rfl)
    rw [this] at hs
    cases hs
  · cases hs

/-! ## The corrected form on the fragment of the `.peano` proof -/

open Steps in
/-- The steps of the `.peano` proof's special cases, assembled as in `erasePure_erases`. -/
theorem stepsB_all : StepsB :=
  ⟨Steps.stepsB_ctor,
    Steps.stepsB_cases_of_sat fun hG ih hci =>
      StepsCases.casesSatSpec_of_case StepsCases.casesCaseSpec hG ih hci,
    Steps.stepsB_quot, Steps.stepsB_rec, Steps.stepsB_proj, Steps.stepsB_lit⟩

open Steps in
/-- **The traversal keeps every lookup** of its start state, on the fragment of the `.peano` proof:
over a closure with `CoreEnv`, from a state with `StateOK`, on a translated, typed term that is
`MachineFree`, `NatPlain` and `RecShaped` (at any `nat` setting, `.machine` included). The
corrected `TravKeepsAx`, with the state invariant `StateOK` (registered constants own their
entries) in place of an arbitrary state. -/
theorem travKeeps_core {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    (hG : CoreEnv E B P decls view cfg) {fuel : Nat} {e : Lean.Expr} {lps : List Name} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {S : Name → Prop}
    {t : Metalean.Expr ζ lps.length n} {st : ErasureState} {tc : TravCtx} {ps : PureState}
    {r : LBTerm} {st' : ErasureState} {ps' : PureState}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d us, OccursAt d us e → InScope tc lps S d us)
    (hmf : MachineFree cfg e) (hnp : NatPlain cfg e) (hrf : RecShaped cfg decls e)
    (hok : StateOK E B (evalEnvOf view cfg decls) st) (he : TrM E B lps Γ Δ e t)
    (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitExpr (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps'))
    {kn : Kername} {cb : ConstantBody} (hl : lookupConst st.gdecls kn = some cb) :
    lookupConst st'.gdecls kn = some cb :=
  lookupConst_of_lenvExt
    ((stepIH_of_stepsB stepsB_all hG fuel).expr fuel (Nat.le_refl _) e hctx hsc hocc hmf hnp hrf
      hok he ht hrun).2.2.ext hl

end EraseProof.Machine.Trav
