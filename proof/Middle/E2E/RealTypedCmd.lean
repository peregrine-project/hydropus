import Middle.E2E.RealCodeTyped
import NaturalModel.Er.Gen.KernelData
import PureVeir.WeakForm.ExampleRun
import PureVeir.WeakForm.EmitOk

/-!
# The command `#realize`

`#realize x := c`, for a Lean constant `c : Nat → Nat`, writes the program of `c` from Lean's environment and proves that the emitted code computes
`c`. It defines

* `x_P`, `x_view`: the declarations that `c` needs, as declarations of the model, and the view of the eraser on Lean's declarations;
* `x_out`: the output of the eraser, with the declaration of `Nat`;
* `x_accept`: the check `realAccept` accepts, by evaluation in the kernel; `x_compiled`: so does the check of the passes;
* `x_runs`: the source semantics computes `c` (`RunsTo`), if a computation with a free number proves it, as for a function without recursion on its
  argument;
* `x_code`: **the end theorem.** Its premise is the tower of inaccessible cardinals. The proof also uses the axiom
  `Cardinal.exists_inaccessibles`, from which this premise follows. If the command does not find `x_runs`, `RunsTo x_P c c` is a premise too, to be proved
  by induction (`RealRunsRec.lean`).

**Trusted**: that `x_P` is the program of `c` in Lean's environment. The code that reads the environment is `GenWalkBuildTest.progOf`, the
instances of `ToExpr` for declarations, and `modelDecl`. The kernel checks everything after it.
-/

set_option autoImplicit false

namespace KleeneReal
universe u
open Lean Elab Command Erasure EraseProof LcnfProof.PassB
open NaturalModel.E4.Gen NaturalModel.LBEvalFuel
open NaturalModel.E4.Gen.KernelRun (viewOf cfgK)
open EraseProof.ProgModel.Gen (evalRC)
open PureVeir.WeakForm
open PureVeir.WeakForm.Example (TE rtE)
open PureVeir.Proof.RcMain (progC rcFragB namesC arC)
open PureVeir.Proof.RcMain.Free (LiveB cntMode)
open PureVeir.Proof.Mpn (checkedRun_ok)
open PureVeir.Proof.Mpn.Cnt (cntStart rtCnt_cntRuntime)
open PureVeir.Proof.Loop (idealK_runs idealK_arrRuns)

attribute [local instance] cntStart cntMode

/-! ## The checks on the output of pass B, as one computation -/

/-- The declarations that pass B returns. -/
def declsOf (lenv : GlobalDeclarations) (tb : LBTerm) : List (Compiler.LCNF.Decl .impure) := (Instance3.outOf (passBOut lenv tb)).decls.toList

/-- The declarations with parameters: those of which the program can make closures. -/
def closuresOf (ds : List (Compiler.LCNF.Decl .impure)) : List Name := (ds.filter fun d => d.params.size != 0).map (·.name)

/-- The premises `CntLinked` on the declarations. -/
def linkedB (ds : List (Compiler.LCNF.Decl .impure)) : Bool :=
  rcFragB ds (closuresOf ds) .nil &&
    (ds.all fun d => EmitOk.emitDeclB (PureVeir.Compiler.RC.rcProg (progC ds) true) (PureVeir.Compiler.RC.rcDecl (progC ds) d true)) &&
    PureVeir.Proof.RcBig.tagsNB ds && decide ("pg_free_big" ∉ namesC ds (closuresOf ds) .nil) && decide (mainName ∈ ds.map (·.name)) &&
    decide (arC ds mainName = 0)

theorem linked_of_check {ds : List (Compiler.LCNF.Decl .impure)} (h : linkedB ds = true) (F : Nat) :
    letI := rtE F; CntLinked TE ds (closuresOf ds) .nil mainName := by
  letI := rtE F
  simp only [linkedB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact { tptr := ⟨default, rfl⟩, tint := fun _ => ⟨_, rfl⟩, frag := h1, comp := EmitOk.compB_of_emitB h2, tags := fun _ => h3, big := fun _ => h4
          rt := rtCnt_cntRuntime (T := TE) (checkedRun_ok TE) (fun _ => ⟨_, rfl⟩) ⟨default, rfl⟩ F idealK_runs idealK_arrRuns
          mem := h5, ar := h6 }

/-- All checks after the eraser. -/
def compiledB (o : GlobalDeclarations × LBTerm × InductiveId) : Bool := passesB o.1 o.2.1 o.2.2 && linkedB (declsOf o.1 o.2.1)

/-- **The emitted code of the output `o` of the eraser computes `f`**, with the counted runtime with fuel `F`, for all bounds on the run. -/
def Emits [LiveB] (o : GlobalDeclarations × LBTerm × InductiveId) (f : ℕ → ℕ) : Prop :=
  ∀ F fi fuel n : Nat, letI := rtE F
    Computes TE (declsOf o.1 o.2.1) (closuresOf (declsOf o.1 o.2.1)) .nil o.2.2 f fi fuel n

/-- `code_of_runs` with all checks computed: the form for users. -/
theorem code_of_checks [LiveB] {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {k₀ : Nat} {P : List ConstantInfo}
    {view : EnvView} {cfg : ErasureConfig} {c : Name} {o : GlobalDeclarations × LBTerm × InductiveId} {f : ℕ → ℕ}
    (hacc : realAccept k₀ P view cfg (.const c .nil) NTy.fn = .ok o) (hrun : RunsTo P c f) (hc : compiledB o = true) : Emits o f := by
  intro F fi fuel n
  letI := rtE F
  rw [compiledB, Bool.and_eq_true] at hc
  exact code_of_runs hm hi hacc hrun (.of_check hc.1) (linked_of_check hc.2 F) fi fuel n

/-! ## The command -/

/-- Adds the definition `n`, with a compiled value. -/
def addData (n : Name) (type value : Lean.Expr) : CommandElabM Unit :=
  liftCoreM <| addAndCompile <| .defnDecl { name := n, levelParams := .nil, type, value, hints := .abbrev, safety := .safe }

/-- Defines `x_P`, `x_view` and `x_out` for the constant `c`, with the output `out` of a check, which is given the program and the view. The literal
data are `x_decls`, `x_ext` and `x_inl`. The program has the constants `more` too, with the declarations that they need. -/
def realizeOut {α : Type} [ToExpr α] (x : Lean.Ident) (c : Name) (check : List ConstantInfo → EnvView → Except String α) (more : List Name := .nil) :
    CommandElabM Unit := do
  let (_, D) ← liftTermElabM <| GenWalkBuildTest.progOf c cfgK
  let env ← getEnv
  let D := if more.isEmpty then D else
    let view := EnvView.ofEnvironment env
    let ((), (_, order)) := ((D.map (·.name)).reverse ++ more).forM (GenWalkBuildTest.visit view) |>.run ({}, #[])
    order.toList.reverse.filterMap view.find?
  let names := D.map (·.name)
  if let some n := names.find? fun n => (Compiler.getImplementedBy? env n).isSome then throwError "{n} has implemented_by"
  let ext := names.filter (Lean.isExtern env)
  let inl := names.filterMap fun m => (Compiler.getInlineAttribute? env m).map (m, ·)
  let out ← match check (D.map modelDecl) (viewOf D ext inl) with
    | .ok o => pure o
    | .error m => throwError "{c}: {m}"
  let ns ← getCurrNamespace
  let id (s : String) := mkIdent (x.getId.appendAfter s)
  addData (ns ++ (id "_decls").getId) (toTypeExpr (List ConstantInfo)) (toExpr D)
  addData (ns ++ (id "_ext").getId) (toTypeExpr (List Name)) (toExpr ext)
  addData (ns ++ (id "_inl").getId) (toTypeExpr (List (Name × Compiler.InlineAttributeKind))) (toExpr inl)
  addData (ns ++ (id "_out").getId) (toTypeExpr α) (toExpr out)
  let (P, view, decls, xs, is) := (id "_P", id "_view", id "_decls", id "_ext", id "_inl")
  elabCommand (← `(/-- The program, as declarations of the model. -/ abbrev $P : List ConstantInfo := List.map modelDecl $decls))
  elabCommand (← `(/-- The view of the eraser. -/ abbrev $view : EnvView := viewOf $decls $xs $is))

/-- `realizeOut` with the check at the type `σ`. -/
def realizeData (x : Lean.Ident) (c : Name) (σ : NTy) : CommandElabM Unit :=
  realizeOut x c fun P view => realAccept 300 P view cfgK (.const c .nil) σ

/-- The proof that a value of the source at the number `m` is a numeral, with `m` replaced by the variable `k`. -/
def numProof (m : ℕ) (k : Lean.Ident) : Lean.Expr → Option (CommandElabM Term)
  | .lit (.natVal j) =>
    let j' : Term := quote j
    some (if j = m then `(IsNum.lit $k) else `(IsNum.lit $j'))
  | .const ``Nat.zero _ => some `(IsNum.zero)
  | .app (.const ``Nat.succ _) v => (numProof m k v).map fun p => do
    let p ← p
    `(IsNum.succ $p)
  | _ => none

elab "#realize " x:ident " := " c:ident : command => do
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  realizeData x cn NTy.fn
  let id (s : String) := mkIdent (x.getId.appendAfter s)
  let (P, view, out) := (id "_P", id "_view", id "_out")
  let (accept, compiled, runs, code) := (id "_accept", id "_compiled", id "_runs", id "_code")
  let q : Term := quote cn
  elabCommand (← `(theorem $accept : realAccept 300 $P $view cfgK (.const $q .nil) NTy.fn = .ok $out := by krfl))
  elabCommand (← `(theorem $compiled : compiledB $out = true := by decide +kernel))
  -- a run at a large number gives the form of the value
  let (_, D) ← liftTermElabM <| GenWalkBuildTest.progOf cn cfgK
  let k := mkIdent `k
  let v := evalRC (srcEnv (D.map modelDecl)) (fun _ _ _ => false) 300 (.app (.const cn .nil) (.lit (.natVal 1000)))
  let s ← get
  modify ({ · with messages := {} })
  if let some p := v.bind (numProof 1000 k) then
    let p ← p
    elabCommand (← `(theorem $runs : RunsTo $P $q $c := ⟨by krfl, fun $k => ⟨_, .of_eval (n := 300) (by krfl), $p⟩⟩))
  if (← getEnv).contains ((← getCurrNamespace) ++ runs.getId) && !(← get).messages.hasErrors then
    modify ({ · with messages := s.messages })
    elabCommand (← `(theorem $code [LiveB] {κ : ℕ → Cardinal.{0}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) : Emits $out $c :=
      code_of_checks hm hi $accept $runs $compiled))
  else
    set s
    elabCommand (← `(theorem $code [LiveB] {κ : ℕ → Cardinal.{0}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
      (hrun : RunsTo $P $q $c) : Emits $out $c := code_of_checks hm hi $accept hrun $compiled))
    logInfo m!"{cn}: `RunsTo {P.getId} {cn} {cn}` is a premise of `{code.getId}`"

end KleeneReal
