import Asm.Nat.CasesVar
import Asm.Nat.BlockInst

/-!
# `Nat.rec` under `nat := .machine`: the constant with body `recT`

For `Nat.rec (motive := fun _ => Nat) 7 (fun n ih => Nat.add ih 2) 3` over Lean's `Nat.rec`, the
pure eraser emits the constant `Nat.rec` applied to `□`, the minor premises and the major premise,
and declares `Nat.rec` with the body `natRecMachineBody` (`Erasure.ensureNatRecMachine`),
which is the fixpoint `recT` (`natRecMachineBody_eq`), after `Nat.beq`, `Nat.sub` and
`Bool` (`hpureR`, a kernel run). The environment links `Nat.rec` to `recT` (`recLinked_LR`) and
satisfies `NatEnv` (`natEnv_LR`); the program evaluates under `evalD RNat` to `enc 13`, the Lean
value (`hrunR`, kernel), and realises it (`recR_realises`, through the realisation lemma for a
constant with body `recT`).
`LBEvalD.not_head_unrealised` (a term headed by a bodiless constant that the realizer does not
realise has no derivation) is what the program had before the eraser change: `RNat` has no entry for
`Nat.rec` (`RNat_rec`).
-/

open Lean Erasure EraseProof LcnfProof.Sim
open NaturalModel.SetModel NaturalModel.Asm
open NaturalModel.SetModel.Real (RParams)

namespace AsmNat

/-- **The emitted body is `recT`**: `natRecMachineBody` at the kernames of `Nat.beq` and
`Nat.sub` and the λ□ inductive `Bool`. -/
theorem natRecMachineBody_eq :
    natRecMachineBody (toKername ``Nat.beq) (toKername ``Nat.sub) boolInd = recT := rfl

end AsmNat

namespace AsmNat.NonVacuity

open EraseProof.Test.NVL (tN)

/-- `Nat.rec (motive := fun _ => Nat) 7 (fun n ih => Nat.add ih 2) 3`. -/
def recE : Expr :=
  mkAppN (.const ``Nat.rec (List.cons (.succ .zero) List.nil))
    #[.lam `x tN tN .default, .lit (.natVal 7),
      .lam `n tN (.lam `ih tN (Expr.app (Expr.app (.const ``Nat.add List.nil) (.bvar 0))
        (.lit (.natVal 2))) .default) .default,
      .lit (.natVal 3)]

/-- `Bool` as `register_inductive` emits it. -/
def bodyBoolR : OneInductiveBody :=
  { name := "Bool", propositional := false, ctors := ([⟨"Bool.false", 0⟩, ⟨"Bool.true", 0⟩]),
    projs := List.nil }

/-- The λ□ environment emitted: `Nat.beq`, `Nat.sub` as axioms, `Bool`, `Nat.rec` with body
`recT`, `Nat.add` as an axiom. -/
def LR : GlobalDeclarations :=
  [(kN "add", .constantDecl ⟨none⟩), (kN "rec", .constantDecl ⟨some recT⟩),
    (boolInd.mutualBlockName, .inductiveDecl ⟨.finite, 0, ([bodyBoolR])⟩),
    (kN "sub", .constantDecl ⟨none⟩), (kN "beq", .constantDecl ⟨none⟩)]

/-- The minor premise as emitted: `λ n ih. Nat.add ih 2`. -/
def svR : LBTerm := .lambda (.named "n") (.lambda (.named "ih") (binT "add" (.bvar 0) (primN 2)))

/-- The λ□ term emitted. -/
def TR : LBTerm :=
  .app (.app (.app (.app (.const (kN "rec")) .box) (primN 7)) svR) (primN 3)

/-- The eraser's run (kernel evaluation). -/
theorem hpureR : erasePure viewC cfgM DC recE = .ok (.untyped LR (some TR), List.nil) := by krfl

/-- `RNat` does not realise `Nat.rec`. -/
theorem RNat_rec : RNat (toKername ``Nat.rec) = none := by krfl

/-- The evaluator's run (kernel evaluation): `7 + 2 * 3`. -/
theorem hrunR : evalD RNat 40 LR TR = some (enc 13) := by krfl

/-- The Lean value. -/
theorem recR_lean : (Nat.rec (motive := fun _ => Nat) 7 (fun _ ih => Nat.add ih 2) 3 : Nat) = 13 :=
  rfl

/-- **The emitted `Nat.rec` program evaluates** under `LBEvalP RNat` to `enc` of the Lean value,
and every `LBEvalD RNat` result is that one. -/
theorem recR_value :
    erasePure viewC cfgM DC recE = .ok (.untyped LR (some TR), List.nil) ∧
    LBEvalP RNat defaultFlags LR TR
      (enc (Nat.rec (motive := fun _ => Nat) 7 (fun _ ih => Nat.add ih 2) 3)) ∧
    ∀ w, LBEvalD RNat defaultFlags LR TR w → w = enc 13 :=
  ⟨hpureR, recR_lean ▸ (evalD_sound hrunR).toP,
    fun _ hw => LBEvalD.deterministic hw (evalD_sound hrunR)⟩

/-- The parameters over the emitted environment. -/
def ρR : RParams := ⟨defaultFlags, LR, fun _ _ => .box, fun _ _ => .box⟩

theorem natEnv_LR : NatEnv ρR where
  block := rfl
  guarded := rfl
  add := rfl
  sub := rfl
  beq := rfl
  bool b := by cases b <;> exact ⟨_, rfl, rfl⟩

theorem recLinked_LR : RecLinked ρR := rfl

theorem svR_eval : EvR ρR RNat svR svR := .atom (by simp [svR, lbAtom])

theorem svR_closed : closedn 0 svR = true := by simp [svR, binT, closedn, primN]

theorem svR_app (m k : Nat) :
    EvR ρR RNat (.app (.app svR (enc m)) (enc k)) (enc (k + 2)) := by
  have h1 : EvR ρR RNat (.app svR (enc m))
      (.lambda (.named "ih") (binT "add" (.bvar 0) (primN 2))) := by
    refine .beta svR_eval (enc_evalD m) ?_
    simp only [csubst, binT, primN]
    exact .atom rfl
  refine .beta h1 (enc_evalD k) ?_
  have : csubst (enc k) 0 (binT "add" (.bvar 0) (primN 2)) = app2 ``Nat.add (enc k) (enc 2) := by
    simp [csubst, binT, app2, primN, kN, enc_small (show 2 ≤ Erasure.machineMaxLiteral by decide)]
    rfl
  rw [this]
  exact LBEvalD.ax2 natEnv_LR.add RNat_add (enc_evalD k) (enc_evalD 2) (opAdd_enc k 2)

/-- The program's function in the model: `n ↦ Nat.rec 7 (fun _ c => c + 2) n`. -/
noncomputable def recF (n : Nat) : AEl anat.{u} :=
  Nat.rec (motive := fun _ => AEl anat) (natEl 7) (fun _ c => natEl (snatEquiv c + 2)) n

theorem recF_value (n : Nat) : snatEquiv (recF.{u} n) = 7 + 2 * n := by
  induction n with
  | zero =>
    show snatEquiv (natEl 7) = _
    simp [natEl]
  | succ m ih =>
    show snatEquiv (natEl (snatEquiv (recF m) + 2)) = _
    simp [natEl, ih]
    omega

/-- **Realisation through the eraser's `Nat.rec`**: in the emitted environment, the constant
`Nat.rec` applied to `□`, the emitted `7`, the emitted minor and `enc n` realises
`Nat.rec 7 (fun _ c => c + 2) n`, for every `n`; at `n = 3` it is the emitted program `TR`. -/
theorem recR_realises (n : Nat) :
    CompR ρR RNat anat.{u} (recF n)
      (mkApps (LBTerm.const (kNat ``Nat.rec)) ([.box, primN 7, svR, enc n])) := by
  have h7 : primN 7 = enc 7 := (enc_small (by decide)).symm
  rw [h7]
  refine recConst_realises (C := fun _ => anat) natEnv_LR recLinked_LR (enc_evalD 7)
    (enc_closed0 7) ((anat_rel 7 _).mpr rfl) svR_eval svR_closed (fun m c vc hc _ _ => ?_) n
  cases hc
  exact compR_of (svR_app m _) (enc_evalD _) (enc_closed0 _) ((anat_rel _ _).mpr (by simp))

theorem TR_eq : TR = mkApps (LBTerm.const (kNat ``Nat.rec)) ([.box, primN 7, svR, enc 3]) := by
  simp [TR, mkApps, kN, enc_small (show 3 ≤ Erasure.machineMaxLiteral by decide), primN]
  rfl

/-- The emitted program `TR` realises the Lean value `13`. -/
theorem TR_realises : CompR ρR RNat anat.{u} (natEl 13) TR := by
  have h := recR_realises.{u} 3
  have hv : recF.{u} 3 = natEl 13 := by
    apply snatEquiv.injective
    rw [recF_value]
    simp [natEl]
  rw [hv, ← TR_eq] at h
  exact h

end AsmNat.NonVacuity

namespace AsmNat

open LcnfProof.Sim (Realizer)

/-- **No evaluation for an unrealised axiom**: a term headed by a constant that `lenv` declares
without a body and that `R` does not realise has no `LBEvalD R` derivation. -/
theorem LBEvalD.not_head_unrealised {R : Realizer} {fl : WcbvFlags} {lenv : GlobalDeclarations}
    {c : Kername} (hl : lookupConst lenv c = some ⟨none⟩) (hR : R c = none) :
    ∀ {t v : LBTerm}, LBEvalD R fl lenv t v → headOf t ≠ .const c := by
  intro t v h
  induction h with
  | box _ _ ih _ => exact fun he => ih (by simpa only [headOf] using he)
  | beta _ _ _ ih _ _ => exact fun he => ih (by simpa only [headOf] using he)
  | zeta => intro he; simp only [headOf] at he; cases he
  | iota => intro he; simp only [headOf] at he; cases he
  | iotaSing => intro he; simp only [headOf] at he; cases he
  | fix _ _ _ _ _ ih _ _ => exact fun he => ih (by simpa only [headOf] using he)
  | fixValue _ _ _ _ _ ih _ => exact fun he => ih (by simpa only [headOf] using he)
  | fix' _ _ _ _ _ ih _ _ => exact fun he => ih (by simpa only [headOf] using he)
  | delta hl' hb _ _ =>
    intro he
    simp only [headOf] at he
    cases he
    rw [hl] at hl'
    cases hl'
    simp at hb
  | proj => intro he; simp only [headOf] at he; cases he
  | projProp => intro he; simp only [headOf] at he; cases he
  | construct _ _ _ _ _ ih _ => exact fun he => ih (by simpa only [headOf] using he)
  | appCong _ _ _ ih _ => exact fun he => ih (by simpa only [headOf] using he)
  | prim => intro he; simp only [headOf] at he; cases he
  | atom ha =>
    intro he
    rename_i t'
    cases t' <;> simp_all [headOf, lbAtom]
  | axConst _ hR' _ =>
    intro he
    simp only [headOf] at he
    cases he
    rw [hR] at hR'
    cases hR'
  | axPartial _ _ _ _ _ ih _ => exact fun he => ih (by simpa only [headOf, headOf_mkApps] using he)
  | axFull _ _ _ _ _ _ ih _ => exact fun he => ih (by simpa only [headOf, headOf_mkApps] using he)

end AsmNat
