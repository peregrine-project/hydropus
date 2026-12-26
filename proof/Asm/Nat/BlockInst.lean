import Asm.Nat.Block

/-!
# The hypotheses of the `Nat` block are satisfiable

A concrete program environment `Lnat` (the axioms `Nat.add`, `Nat.sub`, `Nat.beq`, `Bool` as the
eraser registers it, and `Nat.rec` linked to `recT`) satisfies `NatEnv` and the linking condition
on `Nat.rec`
(`natEnv_inst`, `recLinked_inst`). With them, `Nat.rec 0 (fun _ c => c + 2) n`, the doubling
function by the recursor, is realised by the λ□ term the eraser emits for it under
`nat := .machine` (with the minor `λ m c. Nat.add c 2`) for every `n` (`double_realises`), and
the realiser is `enc (2 * n)` (`double_value`).
-/

open Lean EraseProof LcnfProof.Sim
open ZFSet NaturalModel.SetModel NaturalModel.Asm
open NaturalModel.SetModel.Real (RParams)

namespace AsmNat.Inst

/-- `Bool` as the eraser registers it. -/
def bodyBool : OneInductiveBody :=
  { name := "Bool", propositional := false, ctors := [⟨"false", 0⟩, ⟨"true", 0⟩], projs := [] }

/-- The environment. -/
def Lnat : GlobalDeclarations :=
  [(kNat ``Nat.rec, .constantDecl ⟨some recT⟩), (kNat ``Nat.add, .constantDecl ⟨none⟩),
   (kNat ``Nat.sub, .constantDecl ⟨none⟩), (kNat ``Nat.beq, .constantDecl ⟨none⟩),
   (boolInd.mutualBlockName, .inductiveDecl ⟨.finite, 0, [bodyBool]⟩)]

/-- The parameters: `defaultFlags` over `Lnat` (pairs and W-nodes are not used). -/
def ρN : RParams := ⟨defaultFlags, Lnat, fun _ _ => .box, fun _ _ => .box⟩

theorem natEnv_inst : NatEnv ρN where
  block := rfl
  guarded := rfl
  add := rfl
  sub := rfl
  beq := rfl
  bool b := by cases b <;> exact ⟨_, rfl, rfl⟩

theorem recLinked_inst : RecLinked ρN := rfl

/-- The minor premise `λ m c. Nat.add c 2`. -/
def sv2 : LBTerm := .lambda (.named "m") (.lambda (.named "c") (app2 ``Nat.add (.bvar 0) (primN 2)))

theorem sv2_eval : EvR ρN RNat sv2 sv2 := .atom (by simp [sv2, lbAtom])

theorem sv2_closed : closedn 0 sv2 = true := by simp [sv2, app2, closedn, primN]

theorem sv2_app (m k : Nat) :
    EvR ρN RNat (.app (.app sv2 (enc m)) (enc k)) (enc (k + 2)) := by
  have h1 : EvR ρN RNat (.app sv2 (enc m))
      (.lambda (.named "c") (app2 ``Nat.add (.bvar 0) (primN 2))) := by
    refine .beta sv2_eval (enc_evalD m) ?_
    simp only [csubst, app2, primN]
    exact .atom rfl
  refine .beta h1 (enc_evalD k) ?_
  have : csubst (enc k) 0 (app2 ``Nat.add (.bvar 0) (primN 2)) = app2 ``Nat.add (enc k) (enc 2) := by
    simp [csubst, app2, primN, enc_small (show 2 ≤ Erasure.machineMaxLiteral by decide)]
  rw [this]
  exact LBEvalD.ax2 natEnv_inst.add RNat_add (enc_evalD k) (enc_evalD 2) (opAdd_enc k 2)

/-- The doubling function by the recursor, in the model. -/
noncomputable def double (n : Nat) : AEl anat.{u} :=
  Nat.rec (motive := fun _ => AEl anat) (natEl 0) (fun _ c => natEl (snatEquiv c + 2)) n

theorem double_value (n : Nat) : snatEquiv (double.{u} n) = 2 * n := by
  induction n with
  | zero =>
    show snatEquiv (natEl 0) = _
    simp [natEl]
  | succ m ih =>
    show snatEquiv (natEl (snatEquiv (double m) + 2)) = _
    simp [natEl, ih]
    omega

/-- **Non-vacuity of the block**: every hypothesis discharged, the constant `Nat.rec` applied to
`□`, `0`, `λ m c. Nat.add c 2` and `enc n` realises the doubling of `n`, for every `n`. -/
theorem double_realises (n : Nat) :
    CompR ρN RNat anat.{u} (double n)
      (mkApps (LBTerm.const (kNat ``Nat.rec)) ([.box, primN 0, sv2, enc n])) := by
  have h0 : primN 0 = enc 0 := (enc_small (by decide)).symm
  rw [h0]
  refine recConst_realises (C := fun _ => anat) natEnv_inst recLinked_inst (enc_evalD 0)
    (enc_closed0 0) ((anat_rel 0 _).mpr rfl) sv2_eval sv2_closed (fun m c vc hc _ _ => ?_) n
  cases hc
  exact compR_of (sv2_app m _) (enc_evalD _) (enc_closed0 _) ((anat_rel _ _).mpr (by
    simp))

end AsmNat.Inst
