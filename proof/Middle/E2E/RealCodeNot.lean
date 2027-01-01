import Middle.E2E.RealCode
import Asm.AddTwo
import EraseProof.Test.NVFData
import PureVeir.WeakForm.ExampleRun

/-!
# `not`, from a Lean term to the emitted code

The Lean term `fun b : Bool => Bool.casesOn b true false`. No premise is left in the theorems of this file. `RealCodeNotRun.lean` shows that
the runs return.

* `erased`: the eraser gives `(LN, TN)`, by a run in the kernel. `side`: the side conditions of the passes, by computed checks.
* `comp_TN`: `TN` computes a realizer of `FN : Fin 2 → Fin 2`, `x ↦ 1 - x`, in the assembly model. `Fin 2` stands for `Bool`, with the
  constructors of `Bool` as realizers.
* `notDs`, `decls_eq`: the declarations that pass B returns, written out, and the kernel's check that they are the ones.
* `linked`: the checks on the program that the end theorem asks for.
* `boolData_separates`: a word represents the value of at most one element of `Bool`.
* `not_code_model`: `realizable_code_data` at this program. All its premises are proved. The codes of the assembly model use the axiom
  on inaccessible cardinals.
* `not_code`: the same conclusion over `Fin 2`, from `code_data` and runs of `TN` in λ□, without that axiom.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure LcnfProof.LBEnv LcnfProof.PassB
open NaturalModel.Asm NaturalModel.SetModel
open NaturalModel.SetModel.Real (RParams Ev Final)
open LcnfProof.PassB5.InstanceSrc (viewOf cfg lenvOf tbOf resOf)
open LcnfProof.PassB.Instance3 (outOf eq_ok_outOf)
open EraseProof.Test.NVF (Bool_casesOn Bool_rec Boolf_ctor Boolt_ctor Bool_ind tBool bF bT)
open Veir (MemoryState RuntimeValue)
open PureVeir.Compiler (sym mangle nameStr)
open PureVeir.WeakForm
open PureVeir.WeakForm.Example (TE rtE)
open PureVeir.Proof (costF PapBudget Extends)
open PureVeir.Proof.RcMain (fueled progC arC tableC rcFragB compB)
open PureVeir.Proof.RcMain.Free (LiveB knotRC cntMode)
open PureVeir.Proof.Mpn (checkedRun_ok)
open PureVeir.Proof.Mpn.Cnt (cntStart rtCnt_cntRuntime)
open PureVeir.Proof.Loop (idealK_runs idealK_arrRuns)

namespace RealCode.Not

attribute [local instance] cntStart cntMode

/-! ## The program and the eraser -/

/-- The constants that the term uses: `Bool` and its eliminators. -/
def PN : List ConstantInfo :=
  [.defnInfo Bool_casesOn, .recInfo Bool_rec, .ctorInfo Boolf_ctor, .ctorInfo Boolt_ctor, .inductInfo Bool_ind]

/-- `fun b : Bool => Bool.casesOn (motive := fun _ => Bool) b true false`. -/
def notE : Lean.Expr :=
  .lam `b tBool (.app (.app (.app (.app (.const `Bool.casesOn (List.cons (.succ .zero) List.nil)) (.lam `t tBool tBool .default))
    (.bvar 0)) bT) bF) .default

open Elab Term in
/- `notE` is what Lean elaborates. -/
run_meta do
  let e ← TermElabM.run' do
    let e ← elabTerm (← `(fun b : Bool => Bool.casesOn (motive := fun _ => Bool) b true false)) none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  unless e == notE do throwError "not the elaborated term: {e}"

@[irreducible] def DN : List ConstantInfo := (match collectDeps (viewOf PN) cfg notE with
  | .ok d => d
  | .error _ => List.nil)

theorem frag_src : collectDeps (viewOf PN) cfg notE = .ok DN := by krfl

@[irreducible] def rN : Program × List Kername := resOf (erasePure (viewOf PN) cfg DN notE)

theorem pure_src : erasePure (viewOf PN) cfg DN notE = .ok rN := by krfl

theorem hpN : rN.1 = .untyped (lenvOf rN.1) (some (tbOf rN.1)) := by krfl

/-- The emitted environment and main term. -/
abbrev LN : GlobalDeclarations := lenvOf rN.1
abbrev TN : LBTerm := tbOf rN.1

/-- **The eraser returns `(LN, TN)`.** -/
theorem erased : eraseEntry (viewOf PN) cfg notE = pure (.untyped LN (some TN), rN.2) := by
  have h : eraseEntry (viewOf PN) cfg notE = pure (rN.1, rN.2) := by simp only [eraseEntry, route, frag_src, pure_src]
  exact h.trans (congrArg (fun p => pure (p, rN.2)) hpN)

/-- The side conditions of the passes. -/
theorem side : (BodiesClosedL LN ∧ G0.LenvWfix LN) ∧ closedn 0 TN = true ∧ G0.wfix TN = true ∧ inputCheck LN TN = true :=
  ⟨AsmF.checkA_spec (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

@[irreducible] def outN : PassBOut := outOf (passBOut LN TN)

theorem outN_eq : passBOut LN TN = .ok outN := by
  unfold outN
  exact eq_ok_outOf (by decide +kernel)

/-! ## The assembly model -/

abbrev ρN : RParams := ⟨defaultFlags, LN, fun _ _ => .box, fun _ _ => .box⟩

def iidB : InductiveId := ⟨mutualBlockKername (List.cons `Bool List.nil), 0⟩

/-- The constructor `c` of `Bool`, as a value of λ□env, a λ□ term and a λpure value. -/
def bEV (c : Nat) : EVal := .con iidB c List.nil
abbrev bL (c : Nat) : LBTerm := rbE (bEV c)
def bW (c : Nat) : LcnfProof.Impure.IVal := .ctor (ctorInfo iidB c 0) List.nil List.nil

theorem bEV_fo (c : Nat) : FOVal (bEV c) := .con fun w hw => by simp at hw

theorem bW_rep : ∀ k : Fin 2, W LN (originOf outN) (bEV k.val) (bW k.val) := by
  intro k
  apply wB_sound
  revert k
  decide +kernel

/-- `Bool`, as `Fin 2` with the constructors of `Bool` as realizers. -/
noncomputable abbrev boolC : AU.{0} 1 := ⟨sfin 2, fun x v => v = bL (sfinEquiv 2 x).val⟩

/-- The element `x ↦ 1 - x` of `Fin 2 → Fin 2`. -/
noncomputable def FN : AEl (api ρN boolC fun _ => boolC) :=
  (spiEquiv boolC.car (fun _ => boolC.car)).symm fun x => (sfinEquiv 2).symm ⟨1 - (sfinEquiv 2 x).val, by omega⟩

theorem FN_apply (x : AEl boolC) : (sfinEquiv 2 (fn FN x)).val = 1 - (sfinEquiv 2 x).val := by
  have h := congrFun (Equiv.apply_symm_apply (spiEquiv boolC.car (fun _ => boolC.car))
    fun x => (sfinEquiv 2).symm ⟨1 - (sfinEquiv 2 x).val, by omega⟩) x
  exact (congrArg (fun y => (sfinEquiv 2 y).val) h).trans (by rw [Equiv.apply_symm_apply])

theorem ev_det {t v w : LBTerm} (h : Ev ρN t v) (h' : Ev ρN t w) : v = w := EraseProof.Test.LBEval.deterministic h h'

theorem run_ev {n : Nat} {t v : LBTerm} (h : NaturalModel.LBEvalFuel.lbEvalFuel n LN t = some v) : Ev ρN t v :=
  NaturalModel.LBEvalFuel.lbEvalFuel_sound h

theorem final_of_run {n : Nat} {t : LBTerm} (h : NaturalModel.LBEvalFuel.lbEvalFuel n LN t = some t) : Final ρN t :=
  ⟨run_ev h, fun _ hw => ev_det hw (run_ev h)⟩

theorem TN_run : NaturalModel.LBEvalFuel.lbEvalFuel 100 LN TN = some TN := by krfl

theorem bL_run : ∀ c, c < 2 → NaturalModel.LBEvalFuel.lbEvalFuel 100 LN (bL c) = some (bL c)
  | 0, _ => by krfl
  | 1, _ => by krfl
  | _ + 2, h => absurd h (by omega)

theorem app_run : ∀ c, c < 2 → NaturalModel.LBEvalFuel.lbEvalFuel 100 LN (.app TN (bL c)) = some (bL (1 - c))
  | 0, _ => by krfl
  | 1, _ => by krfl
  | _ + 2, h => absurd h (by omega)

theorem bL_final (x : AEl boolC) : Final ρN (bL (sfinEquiv 2 x).val) := final_of_run (bL_run _ (sfinEquiv 2 x).isLt)

/-- **`TN` computes a realizer of `x ↦ 1 - x`.** -/
theorem comp_TN : Comp ρN (api ρN boolC fun _ => boolC) FN TN := by
  refine ⟨⟨TN, run_ev TN_run⟩, fun w hw => ?_⟩
  obtain rfl := ev_det hw (run_ev TN_run)
  refine ⟨final_of_run TN_run, side.2.1, final_of_run TN_run, side.2.1, fun x vx _ _ hx => ?_⟩
  obtain rfl : vx = bL (sfinEquiv 2 x).val := hx
  have hrun := run_ev (app_run _ (sfinEquiv 2 x).isLt)
  refine ⟨⟨_, hrun⟩, fun w hw => ?_⟩
  obtain rfl := ev_det hw hrun
  have e : bL (1 - (sfinEquiv 2 x).val) = bL (sfinEquiv 2 (fn FN x)).val := by rw [FN_apply]
  exact ⟨e ▸ bL_final _, G0.ReprG.closed (AsmF.FOVal.reprG (bEV_fo _)), e⟩

/-- `Bool` is first-order data. -/
noncomputable def boolData : FoData ρN outN boolC where
  val x := bEV (sfinEquiv 2 x).val
  img x := bW (sfinEquiv 2 x).val
  fo _ := bEV_fo _
  real _ := rfl
  final := bL_final
  rep x := bW_rep (sfinEquiv 2 x)

theorem boolData_exact : boolData.Exact := fun _ _ h => h.1

/-! ## The output of pass B -/

def pb (n : Nat) : FVarId := ⟨.num `_pb n⟩
def ty : Lean.Expr := .const `tobj List.nil
def par (n : Nat) : Param .impure := { fvarId := pb n, binderName := `x, type := ty, borrow := false }
def dec (f : Name) (ps : Array Nat) (b : Code .impure) : Decl .impure :=
  { name := f, levelParams := List.nil, type := ty, params := (ps.toList.map par).toArray, value := .code b, inlineAttr? := none }
def letV (x : Nat) (v : LetValue .impure) (k : Code .impure) : Code .impure :=
  .let { fvarId := pb x, binderName := `x, type := ty, value := v } k
def ci (c : Nat) : CtorInfo := ctorInfo iidB c 0
def lamN : Name := .num `passB.lam 0

/-- The declarations that pass B returns. -/
def notDs : List (Decl .impure) :=
  [dec lamN #[0] (.jp (.mk (pb 1) `jp #[par 2] ty (.return (pb 2))) (.cases ⟨`passB, ty, pb 0,
      #[.ctorAlt (ci 0) (letV 3 (.ctor (ci 1) #[]) (.jmp (pb 1) #[.fvar (pb 3)])) rfl,
        .ctorAlt (ci 1) (letV 4 (.ctor (ci 0) #[]) (.jmp (pb 1) #[.fvar (pb 4)])) rfl]⟩)),
   dec `passB.main #[] (letV 5 (.pap lamN #[]) (.return (pb 5))),
   dec `passB.box #[6] (letV 7 (.pap `passB.box #[]) (.return (pb 7)))]

/-- **`notDs` is the output of pass B**, by evaluation of pass B in the kernel. -/
theorem decls_eq : outN.decls.toList = notDs := by
  unfold outN
  krfl

/-- The declarations of which the program makes closures. -/
def Cs : List Name := List.cons lamN (List.cons `passB.box List.nil)

theorem frag : rcFragB notDs Cs List.nil = true := by decide +kernel
theorem comp : compB notDs = true := by decide_cbv

/-- **All premises on the program hold.** `F` is the fuel of the number runtime. -/
theorem linked (F : Nat) : letI := rtE F; CntLinked TE outN.decls.toList Cs List.nil mainName :=
  letI := rtE F
  decls_eq ▸ { tptr := ⟨default, rfl⟩, tint := fun _ => ⟨_, rfl⟩, frag := frag, comp := comp, tags := fun _ => by decide +kernel
               big := fun _ => by decide +kernel
               rt := rtCnt_cntRuntime (T := TE) (checkedRun_ok TE) (fun _ => ⟨_, rfl⟩) ⟨default, rfl⟩ F idealK_runs idealK_arrRuns
               mem := by decide +kernel, ar := by decide +kernel }

/-! ## The end theorem at this program -/

/-- The λpure value of the constructor `c` of `Bool`. -/
def bV (c : Nat) : PureVeir.Impure.IVal := .ctor (ci c) List.nil List.nil

theorem enc_eq (x : AEl boolC) : boolData.enc x = bV (sfinEquiv 2 x).val := E2E.toPV_ctor _ _ _

/-- **`boolData` separates the values**: a word represents the value of at most one element. -/
theorem boolData_separates [LiveB] {ds : List (Decl .impure)} {Cs : List Name} {w : CW} {p : Nat}
    (x y : AEl boolC) (hx : CVal ds Cs w (boolData.enc x) p) (hy : CVal ds Cs w (boolData.enc y) p) : x = y := by
  rw [enc_eq] at hx hy
  have h3 : (sfinEquiv 2 x).val = (sfinEquiv 2 y).val := by
    have h := (read_tag hx ⟨rfl, rfl, rfl⟩).symm.trans (read_tag hy ⟨rfl, rfl, rfl⟩)
    simp only [PureVeir.Compiler.boxWord, ci, ctorInfo] at h
    omega
  exact (sfinEquiv 2).injective (Fin.ext h3)

/-- **`not`, from the assembly model to the emitted code.** `realizable_code_data` applies to this program with all premises proved. There is
    a closure `g` that maps `x` to `1 - x`. Each run of the emitted `main` from a world with the stated room that succeeds returns a
    reference to `g`, and each such run of an application of it, by a client, to `x` returns a reference to `1 - x`. -/
theorem not_code_model [LiveB] (F fi fuel n : Nat) :
    letI := rtE F
    let K := knotRC TE fi (fueled fuel (tableC notDs Cs List.nil)) n
    ∃ g, (pureRun (progC notDs) mainName).Res g ∧
      (∀ x : AEl boolC, (pureStr (progC notDs)).app g (bV (sfinEquiv 2 x).val) (bV (1 - (sfinEquiv 2 x).val))) ∧
      (∀ {w : CW} {k : Nat} {r : MemoryState × Array RuntimeValue}, w.b = costF (progC notDs) mainName List.nil + k →
        K (sym (mangle (nameStr mainName))) #[] w.m = .ok r →
        ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: w.T ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
          Extends w.view w'.view ∧ CVal notDs Cs w' g p) ∧
      ∀ (x : AEl boolC) {w : CW} {c y k : Nat} {Tx : List Nat} {r : MemoryState × Array RuntimeValue},
        CVal notDs Cs w g c → CVal notDs Cs w (bV (sfinEquiv 2 x).val) y → w.T = c :: y :: Tx →
        w.b = PapBudget (arC notDs) (costF (progC notDs)) g (bV (sfinEquiv 2 x).val) + k →
        K (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat y⟩)] w.m = .ok r →
        ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: Tx ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
          Extends w.view w'.view ∧ CVal notDs Cs w' (bV (1 - (sfinEquiv 2 x).val)) p := by
  letI := rtE F
  have h := realizable_code_data (ρ := ρN) ⟨rfl, rfl⟩ side.1.1 side.1.2 side.2.1 side.2.2.1 outN_eq side.2.2.2 comp_TN
    boolData (fun _ => boolData) (fun _ => boolData_exact) (linked F) fi fuel n
  simp only [enc_eq, FN_apply, decls_eq] at h
  exact h

/-! ## The same without the codes of the assembly model -/

/-- The passes from λ□ to the source of the counted route, at this program. -/
abbrev chN := chain (tb := TN) side.1.1 side.1.2 side.2.1 side.2.2.1 outN_eq side.2.2.2

theorem toPV_bW (c : Nat) : E2E.toPV (bW c) = bV c := E2E.toPV_ctor _ _ _

/-- The passes reach the constructor `c` of `Bool`. -/
theorem reachN (c : Fin 2) : ∃ a, a = bL c.val ∧ chN.γ a (bV c.val) :=
  ⟨_, rfl, chain_γ.mpr ⟨_, AsmF.image_of_fo (bEV_fo _) (bW_rep c), (toPV_bW c.val).symm⟩⟩

/-- The passes determine the value of the constructor `c` of `Bool`. -/
theorem uniqueN (c : Fin 2) (t : LBTerm) (v : PureVeir.Impure.IVal) (ht : t = bL c.val) (hγ : chN.γ t v) : v = bV c.val := by
  obtain ⟨w, h1, rfl⟩ := chain_γ.mp hγ
  subst ht
  obtain ⟨rv, hfo, hrb, hrel⟩ := AsmF.fo_image (AsmF.FOVal.foTerm (bEV_fo _)) h1
  obtain rfl : rv = bEV c.val := hfo.rbE_inj (bEV_fo _) hrb
  obtain rfl := hrel.2 _ _ (bW_rep c)
  exact toPV_bW _

/-- `not` on `Fin 2`. -/
def neg (c : Fin 2) : Fin 2 := ⟨1 - c.val, by omega⟩

/-- **The λ□ side**: `TN` returns a term that maps the constructor `c` to the constructor `1 - c`. -/
theorem mapsN : ∃ t, (strPV (AsmF.lboxRun LN TN)).Res t ∧
    Maps (strPV (AsmF.lboxRun LN TN)).str (fun (c : Fin 2) t => t = bL c.val) (fun _ (c : Fin 2) t => t = bL c.val) neg t :=
  ⟨TN, NaturalModel.LBEvalFuel.lbEvalFuel_sound TN_run, fun c _ ha =>
    ⟨_, ha ▸ NaturalModel.LBEvalFuel.lbEvalFuel_sound (app_run c.val c.isLt), rfl⟩⟩

/-- **`not`, from the λ□ term to the emitted code, with no premise, for runs from a world with the stated room.** There is a closure `g` that
    maps `c` to `1 - c`. Each such run of the emitted `main` that succeeds returns a reference to `g`, and each such run that succeeds of an
    application of it, by a client, to `c` returns a reference to `1 - c`. -/
theorem not_code [LiveB] (F fi fuel n : Nat) :
    letI := rtE F
    let K := knotRC TE fi (fueled fuel (tableC notDs Cs List.nil)) n
    ∃ g, (pureRun (progC notDs) mainName).Res g ∧
      (∀ c : Fin 2, (pureStr (progC notDs)).app g (bV c.val) (bV (1 - c.val))) ∧
      (∀ {w : CW} {k : Nat} {r : MemoryState × Array RuntimeValue}, w.b = costF (progC notDs) mainName List.nil + k →
        K (sym (mangle (nameStr mainName))) #[] w.m = .ok r →
        ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: w.T ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
          Extends w.view w'.view ∧ CVal notDs Cs w' g p) ∧
      ∀ (c : Fin 2) {w : CW} {q y k : Nat} {Tx : List Nat} {r : MemoryState × Array RuntimeValue},
        CVal notDs Cs w g q → CVal notDs Cs w (bV c.val) y → w.T = q :: y :: Tx →
        w.b = PapBudget (arC notDs) (costF (progC notDs)) g (bV c.val) + k →
        K (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat q⟩), .addr (.val ⟨UInt64.ofNat y⟩)] w.m = .ok r →
        ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: Tx ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
          Extends w.view w'.view ∧ CVal notDs Cs w' (bV (1 - c.val)) p := by
  letI := rtE F
  have h := code_data chN (linked F) fi fuel n (F := neg) (fun c => bV c.val) (fun _ c => bV c.val) reachN (fun _ => uniqueN) mapsN
  simp only [decls_eq] at h
  exact h

end RealCode.Not
