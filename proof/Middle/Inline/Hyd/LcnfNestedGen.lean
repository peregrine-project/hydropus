import Middle.ComposeK.NestFront.Source
import Middle.ComposeK.NestFront.Trace
import Middle.ComposeK.NestFront.TreeGen
import Middle.Inline.Hyd.LcnfNested
import Middle.Inline.Hyd.LcnfEta
import Middle.Inline.Hyd.Statement

/-!
# The hypotheses of the compiler front for a program with nested types, computed

`LcnfPure.nested`: the translation of the source, which an untrusted generator makes (`NestFront.generate`), and the checks of `NestedRun`. The generator
and the data of the comparisons are those of the kernel front; the source is read in unary arithmetic, as `lcnfInput` reads it.
-/

open Lean Meta Erasure EraseProof
open Middle.AllProg Middle.LcnfSim Middle.HeadlineL
open E2E.NatW (wcheck)
open Middle.FrontProg.Closed (FrontSrc viewNamesB)
open Middle.NestFront Middle.NestErase
open NaturalModel.AdeqUni.Eval (natDeclB)

namespace Middle.Inline.Hyd

/-- The source of a closed term in unary arithmetic, as `lcnfInput` makes it. -/
def unarySource (view : EnvView) (e : Lean.Expr) : FrontSrc :=
  let ((), (_, order)) := (e.getUsedConstants.toList.forM (SourceOrder.visitSrc view)).run ({}, #[])
  LcnfGen.Lit.withLits ⟨order.toList.reverse, view, { nat := .peano, extern := .preferLogical }, e⟩

/-- The constants of a term outside the types of its binders. -/
partial def valueConsts (e : Lean.Expr) (acc : NameSet) : NameSet := match e with
  | .const c _ => acc.insert c
  | .app f a => valueConsts a (valueConsts f acc)
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => valueConsts b acc
  | .letE _ _ v b _ => valueConsts b (valueConsts v acc)
  | _ => acc

/-- The constants that the evaluation of `e` can reach: a recursive function counts with its compiled body and not with its kernel value. -/
partial def reachedFrom (σ : EvalEnv) (e : Lean.Expr) (acc : NameSet) : NameSet :=
  (valueConsts e {}).toList.foldl (init := acc) fun acc c =>
    if acc.contains c then acc else
      let acc := acc.insert c
      if σ.isAtom c then acc else
        let step (b : Option (ConstantInfo × Lean.Expr)) (acc : NameSet) : NameSet := match b with
          | some (_, v) => reachedFrom σ v acc
          | none => acc
        step (recBody? σ c) (step (σ.unfold? c) acc)

/-- The data without the defined constants that the evaluation does not reach. Only kernel values of recursive functions mention these, for example
`Nat.below`, and there the two programs need not correspond. Not trusted: `corrUnaryB` checks what stays. -/
def CorrData.reached (D : CorrData) (σ : EvalEnv) (e : Lean.Expr) : CorrData :=
  let r := reachedFrom σ e {}
  { D with heads := D.heads.filter fun h => !(h.k matches .con) || r.contains h.c }

/-- What a check that fails names: the first pair of constants for which the two Lean programs differ. -/
def corrFailure (D : CorrData) (k : Nat) (s s' : FrontSrc) : String :=
  let (σ, σ') := (envOf s, envOf s')
  let T := D.tab σ
  if !corrB T k s.e s'.e then "the main term" else match D.heads.find? fun h => !headOkB true T σ σ' k h with
    | some h => s!"`{h.c}`"
    | none => "the table of the constants"

/-- The fuel of the two comparisons, and that of the check of the recursive functions, as on the kernel front. -/
def nestedFuel : Nat := 1000
def nestedRecFuel : Nat := 100

/-- `LcnfPure.nested`, with an exception where the generator has one. -/
def LcnfPure.nestedOf {x : AllInL} {bo : Middle.Red.BoxOpts} (b : LcnfPure x bo) (fuel : Option Nat) : MetaM (Except String (NestedRun b)) := do
  let saved ← getEnv
  try
    if hv : viewNamesB x.s.view x.s.names = true then
    if hE : eqnsB x.s = true then
    let g ← withCurrHeartbeats <| generate x.s.e
    let env ← getEnv
    let s' := (Statement.sourceByStatement fuel (unarySource (g.view (EnvView.ofEnvironment env)) g.main)).source.user
    -- as the source `x.s` of `lcnfRoute`
    let s' ← expandSource s'
    let fs := List.cons x.k List.nil
    if hw : wcheck b.ds = true then
      if hN : natDeclB s'.P = true then
        match lcnfTyped { x with s := s' } (old := false) with
        | .error w => return .error s!"the translated program: {w}"
        | .ok t => match boxN x.s with
          | .error w => return .error s!"frontCompile: {w.describe}"
          | .ok q => match ← certComparison x.p q.1 q.2 with
            | .error w => return .error s!"{notRelated}. The search stops here: {w}"
            | .ok cmp =>
              if hr : cmp.chk q.1 q.2 x.p.toProg = true then
                let σ := envOf x.s
                let σ' := envOf s'
                let D := CorrData.reached (dataOf true σ σ' (g.pairs env s'.names)) σ x.s.e
                if hD : corrUnaryB D nestedFuel x.s s' = true then
                  let N := { g.data env q.1 t.lenvE with una := true }
                  if hB : unaryB N nestedFuel q (t.lenvE, t.tb) = true then
                    let (trees, bad) := treesOf true t.a.2.2.2.2.2.henv t.a.2.2.2.2.2.hwf fs nestedRecFuel 4 (D.tab σ) σ'
                      (tracedTrees x.s (Thunk.mk fun _ => callsOf x.s traceFuel))
                    if hR : recsB true t.a.2.2.2.2.2.henv t.a.2.2.2.2.2.hwf fs nestedRecFuel (D.tab σ) σ' (treesFn trees) = true then
                      return .ok ⟨s', t, q, cmp, D, N, trees, nestedFuel, nestedRecFuel, fs, hr, hN, hD, hB, hR, hE, hv, hw⟩
                    else return .error s!"recsB: {match bad with
                      | (f, w) :: _ => s!"the recursive function `{f}`: {w}"
                      | _ => "the equation of a recursive function"}"
                  else return .error "unaryB: the λ□ programs of the program and of the translated program do not correspond"
                else return .error s!"corrUnaryB: the program and the translated program differ in {corrFailure D nestedFuel x.s s'}"
              else return .error s!"{notRelated}. The search gives one that `certB` does not accept"
      else return .error "natDeclB"
    else return .error "wcheck"
    else return .error (eqnsWhy x.s)
    else return .error "viewNamesB: a declaration has another name"
  finally setEnv saved

/-- **The computed hypotheses for a program with nested types**, or the first that fails. The declarations of the generator do not stay in the environment.
`fuel` is that of the rule by which a theorem of the translated program enters by its statement, if the typed environment refuses its proof.
A generator that uses up its heartbeats is a failure like any other (`catch` alone does not see it). -/
def LcnfPure.nested {x : AllInL} {bo : Middle.Red.BoxOpts} (b : LcnfPure x bo) (fuel : Option Nat) : MetaM (Except String (NestedRun b)) :=
  let failed (ex : Exception) : MetaM (Except String (NestedRun b)) := do
    return .error s!"the translation to a program without nested types: {← ex.toMessageData.toString}"
  tryCatchRuntimeEx (b.nestedOf fuel) failed

end Middle.Inline.Hyd
