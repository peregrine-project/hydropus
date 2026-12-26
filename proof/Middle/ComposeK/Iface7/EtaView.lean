import Middle.ComposeK.Iface6.PassFN

/-!
# The view of the program after the η-expansion pass

`etaSuccProg p t'` passes the declarations `P` and the main term through `etaSucc` and
keeps the view `p.view`. `FrontHyp` of the passed program asks `ViewAgrees p.view (P.map etaSuccCI)`:
the view must find the passed declarations. A view that agrees with the original `P` does not, as
soon as the pass changes a declaration (`not_viewAgrees_kept`). So over an original program with
`FrontHyp p`, the program of the compiler composed with the pass passes the view as well:

* `etaSuccView`: the view whose `find?` returns the passed declarations;
* `name_etaSuccCI`, `type_etaSuccCI`, `levelParams_etaSuccCI`: the pass keeps the name, the type
  and the universe parameters;
* `viewAgrees_etaSucc`: `ViewAgrees` of the passed view and declarations from the original's;
* `etaSuccProgV`: the passed program with the passed view;
* `not_viewAgrees_kept`: the kept view does not agree with the passed declarations when the pass
  changes one of them; `etaWitnessVal`, `etaWitnessCI`, `etaSuccCI_etaWitness_ne`: a declaration
  the pass changes (a `Nat.casesOn` spine whose successor alternative is the constant `Nat.succ`);
  `not_viewAgrees_witness`: no view that agrees with `[etaWitnessCI]` agrees with its pass.

Counterpart: none (MetaRocq η-expands in λ□, `MR E/EEtaExpanded.v`).
-/

open Lean Erasure EraseProof Pipeline Pipeline.Spec

namespace Middle.ComposeK.Iface7

open EraseProof.Machine.Iface6

/-- **The view of the passed program**: the declarations the view finds, passed through
`etaSuccCI`; the other fields kept. Counterpart: none. -/
def etaSuccView (view : EnvView) : EnvView :=
  { view with find? := fun n => (view.find? n).map etaSuccCI }

/-- The pass keeps a declaration's name. -/
theorem name_etaSuccCI : ∀ ci : ConstantInfo, (etaSuccCI ci).name = ci.name
  | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ | .quotInfo _ | .inductInfo _
  | .ctorInfo _ | .recInfo _ => rfl

/-- The pass keeps a declaration's type. -/
theorem type_etaSuccCI : ∀ ci : ConstantInfo, (etaSuccCI ci).type = ci.type
  | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ | .quotInfo _ | .inductInfo _
  | .ctorInfo _ | .recInfo _ => rfl

/-- The pass keeps a declaration's universe parameters. -/
theorem levelParams_etaSuccCI : ∀ ci : ConstantInfo,
    (etaSuccCI ci).levelParams = ci.levelParams
  | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ | .quotInfo _ | .inductInfo _
  | .ctorInfo _ | .recInfo _ => rfl

/-- **`ViewAgrees` of the passed view and declarations** from the original's. Counterpart:
`abstract_env_ext_rel` (`MR E/ErasureFunctionProperties.v:657`). -/
theorem viewAgrees_etaSucc {view : EnvView} {P : List ConstantInfo} (h : ViewAgrees view P) :
    ViewAgrees (etaSuccView view) (P.map etaSuccCI) := by
  intro ci' hci'
  obtain ⟨ci, hci, rfl⟩ := List.mem_map.1 hci'
  show (view.find? (etaSuccCI ci).name).map etaSuccCI = some (etaSuccCI ci)
  rw [name_etaSuccCI, h ci hci]
  rfl

/-- **The program of the compiler composed with the pass, with the view passed**:
`etaSuccProg` with `etaSuccView`. Counterpart: none. -/
def etaSuccProgV (p : FrontProg) (t' : Metalean.Expr p.ζ p.lps.length 0) : FrontProg :=
  { p with P := p.P.map etaSuccCI, view := etaSuccView p.view, e := etaSucc p.e, t := t' }

/-- `ViewAgrees` of `etaSuccProgV` from `FrontHyp` of the original program. Counterpart: none. -/
theorem viewAgrees_etaSuccProgV (p : FrontProg) (t' : Metalean.Expr p.ζ p.lps.length 0)
    (h : FrontHyp p) : ViewAgrees (etaSuccProgV p t').view (etaSuccProgV p t').P :=
  viewAgrees_etaSucc h.hview

/-- **The kept view does not agree with the passed declarations** when the pass changes one of
them (the premise `hview` of `FrontHyp (etaSuccProg p t')` then fails at a view that agrees with
`P`). Counterpart: none. -/
theorem not_viewAgrees_kept {view : EnvView} {P : List ConstantInfo} (h : ViewAgrees view P)
    {ci : ConstantInfo} (hci : ci ∈ P) (hne : etaSuccCI ci ≠ ci) :
    ¬ ViewAgrees view (P.map etaSuccCI) := by
  intro h'
  have h1 := h' (etaSuccCI ci) (List.mem_map_of_mem hci)
  rw [name_etaSuccCI, h ci hci] at h1
  exact hne (Option.some.inj h1).symm

/-- A `Nat.casesOn` spine whose successor alternative is the constant `Nat.succ`, no λ. -/
def etaWitnessVal : Lean.Expr :=
  Lean.mkApp4 (Lean.Expr.const ``Nat.casesOn (List.cons Level.zero List.nil)) (.bvar 0)
    (.lit (.natVal 0)) (.lit (.natVal 1)) (.const ``Nat.succ List.nil)

/-- A declaration whose value is `etaWitnessVal`: the pass changes it. Counterpart: none. -/
def etaWitnessCI : ConstantInfo :=
  .defnInfo { name := `etaWitness, levelParams := List.nil, type := .const ``Nat List.nil,
              value := etaWitnessVal, hints := .abbrev, safety := .safe,
              all := List.cons `etaWitness List.nil }

/-- **The pass changes `etaWitnessCI`**: its value fails `succLamB` (kernel evaluation), the
passed value satisfies it (`succLamB_etaSucc`). Counterpart: none. -/
theorem etaSuccCI_etaWitness_ne : etaSuccCI etaWitnessCI ≠ etaWitnessCI := by
  intro h
  have hv := congrArg (fun ci : ConstantInfo => ci.value? (allowOpaque := true)) h
  simp only [value?_etaSuccCI] at hv
  have hb : succLamB etaWitnessVal = false := by decide +kernel
  have he : etaSucc etaWitnessVal = etaWitnessVal := Option.some.inj hv
  have h1 := succLamB_etaSucc etaWitnessVal
  rw [he, hb] at h1
  cases h1

/-- **No view that agrees with `[etaWitnessCI]` agrees with its pass**: `FrontHyp` of
`etaSuccProg` fails at every such view. Counterpart: none. -/
theorem not_viewAgrees_witness {view : EnvView} (h : ViewAgrees view (List.cons etaWitnessCI List.nil)) :
    ¬ ViewAgrees view ((List.cons etaWitnessCI List.nil).map etaSuccCI) :=
  not_viewAgrees_kept h List.mem_cons_self etaSuccCI_etaWitness_ne

end Middle.ComposeK.Iface7
