import Asm.Model
import LcnfProof.PassB5.ModelAdd
import LcnfProof.PassB.Example
import LcnfProof.PassB.FuelMono
import NaturalModel.LBEvalFuel.Sound
import EraseProof.Test.LBEval

/-!
# A function-typed program: `add 2 : Nat → Nat`

The Lean term `add 2` (`add` of `PassB5/InstanceSrc.lean`, with the numeral as a constructor
term), over the program `PAN` (`add` and an inductive `Nat`), and its Metalean model (`EA`, `BA` of
`PassB5/ModelAdd.lean`).

* The eraser (kernel runs of `collectDeps`, `erasePure`) emits `(L2, T2)`; every side condition of
  the morphisms holds by `erase_side` from the model (`side2`).
* `T2` evaluates in λ□ to the closed λ-value `f2` (`f2_run`, kernel run of `lbEvalFuel`); pass B
  compiles `(L2, T2)` (`out2_eq`); the λpure program evaluates to `w2` (`w2_run`); `main_image`
  gives `γ f2 w2` (`add2_main`), the image of a function value.
* Application by kernel runs: `f2 · 1 ⇓ 3` in λ□ (`app_run`), `w2 · ⌜1⌝ = ⌜3⌝` in λpure
  (`pure_app_run`); the compatibility of the composite morphism predicts the λpure result
  (`add2_apply`: every result that `compat` provides is `⌜3⌝`).
* The assembly model (`add2_asm`): with `ρ2 = (defaultFlags, L2, …)`, the codes `natC k`
  (carrier `sfin k`, realizers the numerals) and `F : api ρ2 (natC 2) (fun _ => natC 4)`,
  `x ↦ x + 2`, `T2` realises `F` (`comp_T2`: `Comp ρ2 (api …) F T2`, by kernel runs on the two
  arguments); `program_image_pi` with every hypothesis discharged: the λpure value realises
  `funOf F` between the image assemblies in `Asm(λpure)`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof LcnfProof.LBEnv LcnfProof.PassB LcnfProof.Impure
open Metalean (Defeq)
open NaturalModel.Asm NaturalModel.SetModel
open NaturalModel.SetModel.Real (RParams Ev Final)

namespace AsmF.AddTwo

open EraseProof.Test.NV1 (typed_of_eq app_typed notSpecial_const trLevels_nil const_typed)
open EraseProof.Test.NVL (iidN)
open LcnfProof.PassB5.InstanceSrc (viewOf cfg lenvOf tbOf resOf natE natEV natEV_fo hpre_of)
open LcnfProof.PassB5.ModelAdd (PAN EA BA ζA ηAA ηNA henvA wfA hviewAN nopreAN BA_add tr_natE
  natMA natMA_typed hdA)
open LcnfProof.PassB.Instance3 (outOf eq_ok_outOf)

/-! ## The program -/

/-- `add 2`. -/
def e2 : Lean.Expr := .app (.const ``LcnfProof.PassB5.InstanceSrc.add List.nil) (natE 2)

@[irreducible] def D2 : List ConstantInfo := (match collectDeps (viewOf PAN) cfg e2 with
  | .ok d => d
  | .error _ => List.nil)

theorem frag2 : collectDeps (viewOf PAN) cfg e2 = .ok D2 := by krfl

@[irreducible] def r2 : Program × List Kername := resOf (erasePure (viewOf PAN) cfg D2 e2)

theorem pure2 : erasePure (viewOf PAN) cfg D2 e2 = .ok r2 := by krfl

theorem hp2 : r2.1 = .untyped (lenvOf r2.1) (some (tbOf r2.1)) := by krfl

/-- The emitted environment and main term. -/
abbrev L2 : GlobalDeclarations := lenvOf r2.1
abbrev T2 : LBTerm := tbOf r2.1

theorem hrun2 : eraseEntry (viewOf PAN) cfg e2 = pure (.untyped L2 (some T2), r2.2) := by
  have h : eraseEntry (viewOf PAN) cfg e2 = pure (r2.1, r2.2) := by
    simp only [eraseEntry, route, frag2, pure2]
  exact h.trans (congrArg (fun p => pure (p, r2.2)) hp2)

/-- The Metalean form of `add 2`. -/
def tE2 : Metalean.Expr ζA 0 0 := .app (.const ηAA Fin.elim0) (natMA 2)

theorem tr_e2 : TrM EA BA List.nil .nil List.nil e2 tE2 :=
  TrM.app (notSpecial_const BA_add ⟨_, rfl⟩) (TrM.const BA_add trLevels_nil) (tr_natE 2)

theorem tE2_typed : EA[.nil] ⊢ tE2 : .forallE (EraseProof.Test.NVL.mN ηNA)
    (EraseProof.Test.NVL.mN ηNA) := by
  have h0 : EA[(.nil : Metalean.Ctx ζA 0 0 0)] ⊢ .const ηAA Fin.elim0 :
      .forallE (EraseProof.Test.NVL.mN ηNA) (.forallE (EraseProof.Test.NVL.mN ηNA)
        (EraseProof.Test.NVL.mN ηNA)) :=
    const_typed LcnfProof.PassB5.ModelAdd.wfA ηAA Fin.elim0
      (by rw [hdA]; rsimp [Metalean.Expr.wkClosed])
  exact typed_of_eq (app_typed h0 (natMA_typed 2)) (by rsimp [Metalean.Expr.inst])

/-- **Every side condition of the morphisms**, from the eraser's theorems on the model. -/
theorem side2 : BodiesClosedL L2 ∧ G0.LenvWfix L2 ∧ closedn 0 T2 = true ∧ G0.wfix T2 = true ∧
    inputCheck L2 T2 = true :=
  erase_side henvA wfA hviewAN (hpre_of nopreAN (by decide)) tr_e2 ⟨_, tE2_typed⟩ frag2 hrun2

@[irreducible] def out2 : PassBOut := outOf (passBOut L2 T2)

theorem out2_eq : passBOut L2 T2 = .ok out2 := by
  unfold out2
  exact eq_ok_outOf (by decide +kernel)

/-- The λpure program. -/
abbrev P2 : IProg := progOfDecls out2.decls

/-- The composite morphism of this program. -/
abbrev m2 : AppMor (lboxStr L2) (pureStr P2) :=
  morAB side2.1 side2.2.1 out2_eq side2.2.2.2.2

/-! ## The value of the main term -/

/-- The λ□ value of `add 2` (a closed λ). -/
@[irreducible] def f2 : LBTerm := (NaturalModel.LBEvalFuel.lbEvalFuel 1000 L2 T2).getD .box

theorem f2_run : NaturalModel.LBEvalFuel.lbEvalFuel 1000 L2 T2 = some f2 := by
  unfold f2
  krfl

theorem f2_ref : IRSem.LBox.Ref L2 T2 f2 := NaturalModel.LBEvalFuel.lbEvalFuel_sound f2_run

/-- The λpure value of the main term. -/
@[irreducible] def w2 : IVal :=
  match LcnfProof.Impure.evalDecl P2 1000 LcnfProof.PassB.mainName with
  | .ok w => w
  | _ => .pap Name.anonymous List.nil

theorem w2_run : LcnfProof.Impure.evalDecl P2 1000 LcnfProof.PassB.mainName = .ok w2 := by
  unfold w2
  krfl

/-- **The function value is carried**: the λpure value of the program is a `γ`-image of the λ□
value `f2` of `add 2`. -/
theorem add2_main : LcnfProof.Impure.evalDecl P2 1000 LcnfProof.PassB.mainName = .ok w2 ∧
    m2.γ f2 w2 := by
  obtain ⟨n, w, hrun, hγ⟩ :=
    main_image side2.1 side2.2.1 side2.2.2.1 side2.2.2.2.1 out2_eq side2.2.2.2.2 f2_ref
  have e : w = w2 := IRSem.Pure.ref_det ⟨n, hrun⟩ ⟨1000, w2_run⟩
  subst e
  exact ⟨w2_run, hγ⟩

/-! ## Numerals -/

/-- The λpure numerals (the representation `W` of `natEV k`). -/
def natW : Nat → IVal
  | 0 => .ctor (ctorInfo iidN 0 0) List.nil List.nil
  | k + 1 => .ctor (ctorInfo iidN 1 1) (List.cons (natW k) List.nil) List.nil

/-- The λ□ numerals. -/
abbrev natL (k : Nat) : LBTerm := rbE (natEV k)

theorem W_natW_lt : ∀ k : Fin 5, W L2 (originOf out2) (natEV k.val) (natW k.val) := by
  intro k
  apply wB_sound
  revert k
  decide +kernel

theorem natL_dom (k : Nat) (hk : k < 5) : m2.Dom (natL k) :=
  ⟨natW k, image_of_fo (natEV_fo k) (W_natW_lt ⟨k, hk⟩)⟩

theorem natL_run : ∀ k, k < 5 →
    NaturalModel.LBEvalFuel.lbEvalFuel 100 L2 (natL k) = some (natL k)
  | 0, _ => by krfl
  | 1, _ => by krfl
  | 2, _ => by krfl
  | 3, _ => by krfl
  | 4, _ => by krfl
  | _ + 5, h => absurd h (by omega)

/-! ## Application, by kernel runs -/

theorem app_run :
    NaturalModel.LBEvalFuel.lbEvalFuel 1000 L2 (.app f2 (natL 1)) = some (natL 3) := by
  unfold f2
  krfl

theorem pure_app_run :
    LcnfProof.Impure.applyVal P2 1000 w2 (List.cons (natW 1) List.nil) = .ok (natW 3) := by
  unfold w2
  krfl

/-- **Application through the morphism**: `f2 · 1 ⇓ 3` in λ□; the compatibility of the composite
morphism gives a λpure result of `w2 · ⌜1⌝` that represents `3`, and every such result is the
value `⌜3⌝` of the kernel run. -/
theorem add2_apply :
    (lboxStr L2).app f2 (natL 1) (natL 3) ∧
    (∃ r, (pureStr P2).app w2 (natW 1) r ∧ m2.γ (natL 3) r) ∧
    (pureStr P2).app w2 (natW 1) (natW 3) ∧
    ∀ r, m2.γ (natL 3) r → r = natW 3 := by
  have h1 : (lboxStr L2).app f2 (natL 1) (natL 3) :=
    NaturalModel.LBEvalFuel.lbEvalFuel_sound app_run
  have hone : m2.γ (natL 1) (natW 1) := image_of_fo (natEV_fo 1) (W_natW_lt ⟨1, by decide⟩)
  refine ⟨h1, m2.compat add2_main.2 hone h1, ⟨1000, pure_app_run⟩, fun r hr => ?_⟩
  obtain ⟨rv, hfo, hrb, hrel⟩ := fo_image (FOVal.foTerm (natEV_fo 3)) hr
  have e : rv = natEV 3 := hfo.rbE_inj (natEV_fo 3) hrb
  subst e
  exact (hrel.2 _ _ (W_natW_lt ⟨3, by decide⟩)).symm


/-! ## The assembly model -/

/-- The parameters of the assembly model: λ□ under `defaultFlags` over `L2` (pairs and W-type
nodes are not used). -/
abbrev ρ2 : RParams := ⟨defaultFlags, L2, fun _ _ => .box, fun _ _ => .box⟩

/-- `Fin k`, realised by the numerals. -/
noncomputable abbrev natC (k : Nat) : AU.{0} 1 :=
  ⟨sfin k, fun x v => v = natL (sfinEquiv k x).val⟩

/-- The element `x ↦ x + 2` of `Fin 2 → Fin 4`. -/
noncomputable def g2 (x : SEl (sfin.{0} 2)) : SEl (sfin.{0} 4) :=
  (sfinEquiv 4).symm ⟨(sfinEquiv 2 x).val + 2, by
    have := (sfinEquiv 2 x).isLt
    omega⟩

noncomputable def F2 : AEl (api ρ2 (natC 2) fun _ => natC 4) :=
  (spiEquiv (natC 2).car (fun _ => (natC 4).car)).symm g2

theorem F2_apply (x : AEl (natC 2)) :
    (sfinEquiv 4 (spiEquiv (natC 2).car (fun _ => (natC 4).car) F2 x)).val =
      (sfinEquiv 2 x).val + 2 := by
  have h : spiEquiv (natC 2).car (fun _ => (natC 4).car) F2 x = g2 x :=
    congrFun (Equiv.apply_symm_apply (spiEquiv (natC 2).car (fun _ => (natC 4).car)) g2) x
  rw [h]
  unfold g2
  rw [Equiv.apply_symm_apply]

theorem ev_det {t v w : LBTerm} (h : Ev ρ2 t v) (h' : Ev ρ2 t w) : v = w :=
  EraseProof.Test.LBEval.deterministic h h'

theorem final_of_run {n : Nat} {t : LBTerm}
    (h : NaturalModel.LBEvalFuel.lbEvalFuel n L2 t = some t) : Final ρ2 t :=
  ⟨NaturalModel.LBEvalFuel.lbEvalFuel_sound h,
    fun _ hw => ev_det hw (NaturalModel.LBEvalFuel.lbEvalFuel_sound h)⟩

theorem natL_final {k : Nat} (hk : k < 5) : Final ρ2 (natL k) := final_of_run (natL_run k hk)

theorem natL_closed {k : Nat} (hk : k < 5) : closedn 0 (natL k) = true :=
  let ⟨_, _, r, _⟩ := natL_dom k hk
  G0.ReprG.closed r

theorem f2_self : NaturalModel.LBEvalFuel.lbEvalFuel 1000 L2 f2 = some f2 := by
  unfold f2
  krfl

theorem f2_closed : closedn 0 f2 = true :=
  let ⟨_, r, _⟩ := add2_main.2
  G0.ReprG.closed r

theorem app_run' : ∀ j, j < 2 →
    NaturalModel.LBEvalFuel.lbEvalFuel 1000 L2 (.app f2 (natL j)) = some (natL (j + 2))
  | 0, _ => by unfold f2; krfl
  | 1, _ => app_run
  | _ + 2, h => absurd h (by omega)

/-- `f2` realises `x ↦ x + 2` in the assembly model. -/
theorem f2_rel : (api ρ2 (natC 2) fun _ => natC 4).rel F2 f2 := by
  refine ⟨final_of_run f2_self, f2_closed, fun x vx _ _ hx => ?_⟩
  have hj := (sfinEquiv 2 x).isLt
  have hrun := app_run' _ hj
  change vx = natL (sfinEquiv 2 x).val at hx
  subst hx
  refine ⟨⟨_, NaturalModel.LBEvalFuel.lbEvalFuel_sound hrun⟩, fun w hw => ?_⟩
  have e := ev_det hw (NaturalModel.LBEvalFuel.lbEvalFuel_sound hrun)
  subst e
  refine ⟨natL_final (by omega), natL_closed (by omega), ?_⟩
  show natL ((sfinEquiv 2 x).val + 2) = natL (sfinEquiv 4 _).val
  rw [F2_apply]

/-- **`T2` realises `x ↦ x + 2`** in the assembly model (the hypothesis of
`program_image_pi`). -/
theorem comp_T2 : Comp ρ2 (api ρ2 (natC 2) fun _ => natC 4) F2 T2 := by
  refine ⟨⟨f2, f2_ref⟩, fun w hw => ?_⟩
  have e := ev_det hw f2_ref
  subst e
  exact ⟨final_of_run f2_self, f2_closed, f2_rel⟩

/-- The realised elements of `natC k` (`k ≤ 5`) are covered by the composite morphism. -/
theorem covered_natC {k : Nat} (hk : k ≤ 5) : m2.Covered (codeAsm ρ2 (natC k)) := by
  intro x
  have hj := (sfinEquiv k x.1).isLt
  exact ⟨natL (sfinEquiv k x.1).val, ⟨rfl, natL_final (by omega), natL_closed (by omega)⟩,
    natL_dom _ (by omega)⟩

/-- **`add 2` in `Asm(λpure)`**: the λpure value `w2` of the program realises the map
`x ↦ x + 2` between the images of the assemblies of `Fin 2` and `Fin 4` (numerals) under the
composite morphism; every hypothesis of `program_image_pi` is discharged. -/
theorem add2_asm : ∃ (hF : (api ρ2 (natC 2) fun _ => natC 4).rel F2 f2),
    Asm.Realizes (m2.asm (codeAsm ρ2 (natC 2)) (covered_natC (by omega)))
      (m2.asm (codeAsm ρ2 (natC 4)) (covered_natC (by omega))) (funOf F2 f2 hF) w2 := by
  have hA : m2.Covered (codeAsm ρ2 (natC 2)) := covered_natC (by omega)
  have hB : m2.Covered (codeAsm ρ2 (natC 4)) := covered_natC (by omega)
  have key := program_image_pi (ρ := ρ2) (tb := T2) (out := out2)
    side2.1 side2.2.1 side2.2.2.1 side2.2.2.2.1 out2_eq side2.2.2.2.2 ⟨rfl, rfl⟩ hA hB comp_T2
  refine Exists.elim key (fun n key => ?_)
  refine Exists.elim key (fun w key => ?_)
  refine Exists.elim key (fun f key => ?_)
  refine Exists.elim key (fun hF key => ?_)
  have hf := key.1
  have hrun := key.2.1
  have hR := key.2.2
  have ef : f = f2 := ev_det hf f2_ref
  subst ef
  have e : w = w2 := IRSem.Pure.ref_det ⟨n, hrun⟩ ⟨1000, w2_run⟩
  subst e
  exact ⟨hF, hR⟩

end AsmF.AddTwo
