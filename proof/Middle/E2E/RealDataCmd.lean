import Middle.E2E.RealTypedCmd
import Middle.E2E.RealData
import Middle.E2E.RealRunsList

/-!
# The end theorem for functions between types of data, and `#realize` for them

* `code_of_runsD`: **the end theorem for users**, for a constant `c : A → B` with `A` and `B` built from `Nat`, `Bool`, `List`, pairs and subtypes.
  `code_of_runsD_nat`: its instance at `Nat → Nat`.
* `#realize x := c` at these types without subtypes. It defines the same names as at `Nat → Nat`: `x_P`, `x_view`, `x_out`, `x_accept`, `x_compiled`
  and `x_code`. For an argument of the type `Bool` it proves the runs of the source too, by evaluation at the two arguments (`x_runs`); else, or if
  that fails, `RunsToD x_P c A B c` is a premise of `x_code`.
* `#realize x := c : a → b` with the types of data `a` and `b` as terms, also with subtypes. `src% p` is a predicate as a source term.
-/

set_option autoImplicit false

namespace KleeneReal
universe u
open Lean Elab Command Erasure EraseProof LcnfProof.PassB
open NaturalModel.E4.Gen
open NaturalModel.E4.Gen.KernelRun (viewOf cfgK)
open PureVeir.WeakForm
open PureVeir.WeakForm.Example (TE rtE)
open PureVeir.Proof.RcMain.Free (LiveB cntMode NumM NumRt)
open PureVeir.Proof.Mpn.Cnt (cntStart)
open Veir (TypeAttr)
open PureVeir.Compiler (MTy)

variable {X Y : Type}

section
variable [NumM] [LiveB] [NumRt] {T : MTy → TypeAttr} {Cs Bs : List Name}

/-- **From a typed Lean program to the emitted code: the end theorem for a constant `c : A → B` between types of data.** The emitted code computes the
Lean function `f` that the source semantics computes.

Premises:
* `hm hi`: a tower of inaccessible cardinals, for the set model. The proof also uses the axiom `Cardinal.exists_inaccessibles`, which states that
  there is such a tower; so `hm hi` follow from it, and the instances in `RealDataInst.lean` do not have them.
* `hacc`: the check `realAcceptD` accepts `c` at the type `A → B`. It builds and type-checks the environment of the program `P`, finds the blocks of the
  types of data, runs the shipped eraser, and checks its output and the slots of the parameters and proofs of constructors. A computation.
* `hrun`: the source semantics takes `c x` to a value of `f x`, for each `x`, and it decides the predicates of subtypes (`RunsToD`).
* `hp`: the conditions of the passes, and `out` is the output of pass B. A computation (`PassesD.of_check`).
* `H`: the checks on the declarations of `out`, and the runtime.

If the output of the eraser does not declare a type of data that occurs in `A` or `B`, `lenv` has its declaration in addition (`withTys`), and the
theorem is about the code for this `lenv`.

As for `code_of_runs`, that `P` holds the declarations of Lean's environment is not part of the statement. -/
theorem code_of_runsD {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {k₀ : Nat} {P : List ConstantInfo}
    {view : EnvView} {cfg : ErasureConfig} {c : Name} {lenv : GlobalDeclarations} {tb : LBTerm} {out : PassBOut} {a : DTy X} {b : DTy Y} {f : X → Y}
    (hacc : realAcceptD k₀ P view cfg (.const c .nil) (two a b) fnTy = .ok (lenv, tb)) (hrun : RunsToD P c a b f)
    (hp : PassesD lenv tb (idOf P) (headsOf (two a b)) out) (H : CntLinked T out.decls.toList Cs Bs mainName) (fi fuel n : Nat) :
    ComputesD T out.decls.toList Cs Bs (idOf P) a b f fi fuel n :=
  code_of_denotesD hm hi hacc (fun h h1 h2 h3 => RunsToD.dec (ts := two a b) hrun h h1 h2 h3)
    (fun _ _ _ h _ h1 h2 h3 h4 h5 => denotes_of_runsD (ts := two a b) hrun h h1 h2 h3 h4 h5) hp H fi fuel n

/-- **The instance at `Nat → Nat`**, with the conclusion and the premise on runs of `code_of_runs`. -/
theorem code_of_runsD_nat {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {k₀ : Nat} {P : List ConstantInfo}
    {view : EnvView} {cfg : ErasureConfig} {c : Name} {lenv : GlobalDeclarations} {tb : LBTerm} {out : PassBOut} {f : ℕ → ℕ}
    (hacc : realAcceptD k₀ P view cfg (.const c .nil) (two .nat .nat) fnTy = .ok (lenv, tb)) (hrun : RunsTo P c f)
    (hp : PassesD lenv tb (idOf P) (headsOf (two .nat .nat)) out) (H : CntLinked T out.decls.toList Cs Bs mainName) (fi fuel n : Nat) :
    Computes T out.decls.toList Cs Bs (idOf P ``Nat) f fi fuel n :=
  computesD_nat.1 (code_of_runsD hm hi hacc hrun.toD hp H fi fuel n)

end

attribute [local instance] cntStart cntMode

/-- All checks after the eraser. -/
def compiledDB (P : List ConstantInfo) (a : DTy X) (b : DTy Y) (o : GlobalDeclarations × LBTerm) : Bool :=
  passesDB o.1 o.2 (idOf P) (headsOf (two a b)) && linkedB (declsOf o.1 o.2)

/-- **The emitted code of `o` computes `f`**, with the counted runtime with fuel `F`, for all bounds on the run. `o` is the result of the check
`realAcceptD`: the output of the eraser, with the declarations of the types of data in `a` and `b` that it does not declare. -/
def EmitsD [LiveB] (P : List ConstantInfo) (o : GlobalDeclarations × LBTerm) (a : DTy X) (b : DTy Y) (f : X → Y) : Prop :=
  ∀ F fi fuel n : Nat, letI := rtE F
    ComputesD TE (declsOf o.1 o.2) (closuresOf (declsOf o.1 o.2)) .nil (idOf P) a b f fi fuel n

/-- `code_of_runsD` with all checks computed: the form for users. -/
theorem code_of_checksD [LiveB] {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {k₀ : Nat} {P : List ConstantInfo}
    {view : EnvView} {cfg : ErasureConfig} {c : Name} {o : GlobalDeclarations × LBTerm} {a : DTy X} {b : DTy Y} {f : X → Y}
    (hacc : realAcceptD k₀ P view cfg (.const c .nil) (two a b) fnTy = .ok o) (hrun : RunsToD P c a b f) (hc : compiledDB P a b o = true) :
    EmitsD P o a b f := by
  intro F fi fuel n
  letI := rtE F
  rw [compiledDB, Bool.and_eq_true] at hc
  exact code_of_runsD hm hi hacc hrun (.of_check hc.1) (linked_of_check hc.2 F) fi fuel n

/-! ## The command -/

/-- The constants of the predicates. -/
def DTy.csts : {X : Type} → DTy X → List Name
  | _, .nat => .nil
  | _, .bool => .nil
  | _, .list a => a.csts
  | _, .prod a b => a.csts ++ b.csts
  | _, .sub a s _ _ => s.dec :: s.yes :: s.no :: a.csts

/-- The type of data that a type of Lean without subtypes is, as syntax. -/
partial def dtyStx (e : Lean.Expr) : Option (CommandElabM Term) := match e.getAppFnArgs with
  | (``Nat, _) => some `(DTy.nat)
  | (``Bool, _) => some `(DTy.bool)
  | (``List, #[a]) => (dtyStx a).map fun s => do
    let s ← s
    `(DTy.list $s)
  | (``Prod, #[a, b]) => match dtyStx a, dtyStx b with
    | some s, some s' => some do
      let s ← s
      let s' ← s'
      `(DTy.prod $s $s')
    | _, _ => none
  | _ => none

/-- `src% t`: the term `t` as an expression, as it is in the declarations of the model. -/
elab "src% " t:term : term => do
  let e ← Term.elabTermAndSynthesize t none
  let e ← instantiateMVars e
  if e.hasMVar || e.hasFVar then throwError "the term is not closed"
  return toExpr (modelDecl (.defnInfo { name := .anonymous, levelParams := .nil, type := e, value := e, hints := .abbrev, safety := .safe })).type

/-- The check of a program, and the constants that it needs. -/
abbrev CheckD : Type := (List ConstantInfo → EnvView → Except String (GlobalDeclarations × LBTerm)) × List Name

unsafe def evalCheckU (t : Term) : CommandElabM CheckD := liftTermElabM <| Term.evalTerm CheckD (mkConst ``CheckD) t

@[implemented_by evalCheckU] opaque evalCheck (t : Term) : CommandElabM CheckD

/-- Proves that a term of the source, with constructors at the head, is a value of an element of a type of data without subtypes. -/
macro "is_val" : tactic => `(tactic| repeat' first
  | exact IsNum.lit _
  | exact IsNum.zero
  | apply IsNum.succ
  | exact ListVal.nil
  | apply ListVal.cons
  | refine Exists.intro _ (Exists.intro _ (And.intro rfl (And.intro ?_ ?_)))
  | rfl)

/-- `#realize` at the types of data `sa` and `sb`. `runsB`: the argument has the type `Bool`; try to prove the runs by evaluation at both arguments. -/
def realizeAt (x c : Lean.Ident) (cn : Name) (sa sb : Term) (runsB : Bool) : CommandElabM Unit := do
  let q : Term := quote cn
  let (check, more) ← evalCheck (← `((fun P view => realAcceptD 300 P view cfgK (.const $q .nil) (two $sa $sb) fnTy, DTy.csts $sa ++ DTy.csts $sb)))
  realizeOut x cn check more
  let id (s : String) := mkIdent (x.getId.appendAfter s)
  let (P, view, out) := (id "_P", id "_view", id "_out")
  let (accept, compiled, runs, code) := (id "_accept", id "_compiled", id "_runs", id "_code")
  elabCommand (← `(theorem $accept : realAcceptD 300 $P $view cfgK (.const $q .nil) (two $sa $sb) fnTy = .ok $out := by krfl))
  elabCommand (← `(theorem $compiled : compiledDB $P $sa $sb $out = true := by decide +kernel))
  let s ← get
  if runsB then
    modify ({ · with messages := {} })
    let (_, D) ← liftTermElabM <| GenWalkBuildTest.progOf cn cfgK
    let ev (b : Bool) := EraseProof.ProgModel.Gen.evalRC (srcEnv (D.map modelDecl)) (fun _ _ _ => false) 300 (.app (.const cn .nil) (boolE b))
    if let (some v, some v') := (ev false, ev true) then
      let (vF, vT) := (id "_valF", id "_valT")
      for (n, v) in [(vF, v), (vT, v')] do addData ((← getCurrNamespace) ++ n.getId) (mkConst ``Lean.Expr) (toExpr v)
      elabCommand (← `(theorem $runs : RunsToD $P $q $sa $sb $c := { check := by krfl, run := fun x => match x with
        | false => ⟨$vF, .of_eval (n := 300) (by krfl), by is_val⟩
        | true => ⟨$vT, .of_eval (n := 300) (by krfl), by is_val⟩ }))
  if (← getEnv).contains ((← getCurrNamespace) ++ runs.getId) && !(← get).messages.hasErrors then
    modify ({ · with messages := s.messages })
    elabCommand (← `(theorem $code [LiveB] {κ : ℕ → Cardinal.{0}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) : EmitsD $P $out $sa $sb $c :=
      code_of_checksD hm hi $accept $runs $compiled))
  else
    set s
    elabCommand (← `(theorem $code [LiveB] {κ : ℕ → Cardinal.{0}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
      (hrun : RunsToD $P $q $sa $sb $c) : EmitsD $P $out $sa $sb $c := code_of_checksD hm hi $accept hrun $compiled))
    logInfo m!"{cn}: `RunsToD {P.getId} {cn}` is a premise of `{code.getId}`"

/-- `#realize` at the types of data without subtypes. At `Nat → Nat` the command of `RealTypedCmd.lean` runs. -/
@[command_elab «command#realize_:=_»] def elabRealizeD : CommandElab := fun stx => do
  let x : Lean.Ident := ⟨stx[1]⟩
  let c : Lean.Ident := ⟨stx[3]⟩
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  let some ci := (← getEnv).find? cn | throwUnsupportedSyntax
  let .forallE _ A B' _ := ci.type | throwUnsupportedSyntax
  if A.isConstOf ``Nat && B'.isConstOf ``Nat then throwUnsupportedSyntax
  let (some sa, some sb) := (dtyStx A, dtyStx B') | throwUnsupportedSyntax
  realizeAt x c cn (← sa) (← sb) (A.isConstOf ``Bool)

/-- `#realize` at given types of data. -/
elab "#realize " x:ident " := " c:ident " : " a:term:26 " → " b:term:25 : command => do
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  realizeAt x c cn a b false

end KleeneReal
