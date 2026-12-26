import Hydropus.Correct
import Middle.FrontProg.Closed.InstData

/-!
# The correctness theorem at one program

`hydropus_theorem name : t` proves the instance of `Middle.Inline.Hyd.Prep.prep_value_all` at the term `t : Nat`, under the name
`name`. The three computed premises are evaluated by the kernel of Lean. The declarations that `t` uses become data, in the
constant `name.source`, with the new values of the preparation, in `name.new`, and the new main term, in `name.main`.

This module imports the proofs, and with them notations that change how Lean reads some terms (`insert 3 [2]` is a syntax
error). So a program and its theorem belong in two files. The evaluation by the kernel takes much more time and memory than
`#hydropus validate`. Nearly all of it is the generation of the typed environment. A program that compares numbers with `≤` or
`=` uses proofs of Lean's library and needs more; the examples in `Middle/ComposeK/Iface18` split its checks over modules.
-/

open Lean Elab Command Erasure Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV Middle.ComposeK.Iface15
open Middle.Inline.Hyd (Route)
open Middle.Inline.Hyd.Prep (prepSrc prepCheckD SlotsOK EqNum)

namespace Hydropus

/-- What the theorem says about the user's program `u`, whose definitions get the values `new` and whose main term becomes `main` before the
compilation: `p` is the program `u` and `p'` the one after this step. If `p'` evaluates to the number `m`, then the main term of `p` is `m` by
definition and no other number, and each text that the compiler writes at the default options is that of a module whose run returns `m` and
frees its memory, or the model of the run-time system fails. -/
def CorrectAt (u : FrontSrc) (new : Name → Option Lean.Expr) (main : Lean.Expr) : Prop :=
  ∃ p p' : Pipeline.FrontProg,
    (p.P = u.P ∧ p.view = u.view ∧ p.cfg = u.cfg ∧ p.lps = List.nil ∧ p.e = u.e ∧ Pipeline.FrontHyp p) ∧
    (p'.P = (prepSrc u new main).P ∧ p'.view = (prepSrc u new main).view ∧ p'.cfg = u.cfg ∧ p'.e = main ∧ Pipeline.FrontHyp p') ∧
      SlotsOK p.E p.B p.view p'.view p.cfg p.P ∧ (∀ n, Pipeline.Spec.LeanMN.Eval p n → EqNum p n) ∧
        ∀ m, Pipeline.Spec.LeanMN.Eval p' m → (EqNum p m ∧ ∀ n, EqNum p n → n = m) ∧
          ∀ (ds : Array (Lean.Compiler.LCNF.Decl .impure)) (txt : String), Route.frontText {} (prepSrc u new main) = .ok (ds, txt) →
            Middle.RouteRR.RcR.BudgetR (Route.ds {} ds) →
              ∃ q : Middle.RouteRR.RcM.VBuilt, txt = q.C.module.print ∧ Route.Correct {} ds q m

/-- The source with the declarations `names` of the view and the main term `e`. -/
def source (names : List Name) (view : EnvView) (e : Lean.Expr) : FrontSrc := ⟨names, view, cfgK, e⟩

/-- The new values as a function. -/
def newOf (l : List (Name × Lean.Expr)) (n : Name) : Option Lean.Expr := (l.find? (·.1 == n)).map (·.2)

/-- The check of the user's program and of the step, at the lists of the driver. -/
def prepB (u : FrontSrc) (l : List (Name × Lean.Expr)) (main : Lean.Expr) : Bool :=
  prepCheckD Lazy.driverFuels Lazy.driverParams u (newOf l) main

/-- The two checks that need no typed environment, of the program that is compiled. -/
def frontB (u : FrontSrc) (l : List (Name × Lean.Expr)) (main : Lean.Expr) : Bool :=
  let s := prepSrc u (newOf l) main
  Middle.ComposeK.Iface9.frontEndB s && Middle.ComposeK.Iface15.frontChecksCB s

/-- The theorem at a program, from the evaluation of `prepB`. The checks `frontB` say that `Route.frontText` does not refuse the program for
one of them (`frontText_of_checks`). -/
theorem correctAt_of_checks {names : List Name} {view : EnvView} {e : Lean.Expr} {l : List (Name × Lean.Expr)} {main : Lean.Expr}
    (h : prepB (source names view e) l main = true) : CorrectAt (source names view e) (newOf l) main := by
  obtain ⟨p, p', hp, hp', hS, hE, H⟩ := Middle.Inline.Hyd.Prep.prep_value_all (u := source names view e) rfl h
  exact ⟨p, p', hp, hp', hS, hE, fun m hm => ⟨(H m hm).1, (H m hm).2 {}⟩⟩

/-- What the checks `frontB` give: the texts of the theorem are those of the compiler `runKE 3` with `Route.text`. -/
theorem frontText_of_checks {u : FrontSrc} {l : List (Name × Lean.Expr)} {main : Lean.Expr} (h : frontB u l main = true)
    {ds : Array (Lean.Compiler.LCNF.Decl .impure)} {txt : String} (hr : runKE 3 (prepSrc u (newOf l) main) = some ds)
    (ht : Route.text {} ds = .ok txt) : Route.frontText {} (prepSrc u (newOf l) main) = .ok (ds, txt) := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
  simp only [Route.frontText, h₁, h₂, hr, ht, ite_true]

/-- The declarations that the view of a source needs: those of the program, those of the two tests of the fragment, the
compiled forms of recursive functions, and the definitions that these inline. -/
def viewNames (s : FrontSrc) : List Name :=
  let view := s.view
  let dM := match collectDepsMachine view s.cfg s.e with | .ok d => d | .error _ => List.nil
  let dP := match collectDeps view { s.cfg with nat := .peano } s.e with | .ok d => d | .error _ => List.nil
  let names := (s.names ++ (dM ++ dP).map (·.name)).eraseDups
  let extra := names.filterMap fun m => let u := m ++ `_unsafe_rec; if (view.find? u).isSome then some u else none
  let comps := extra.filterMap fun u => match view.find? u with
    | some (.defnInfo d) => some d.value
    | _ => none
  names ++ extra ++ (macroInlineClosure view 10000 comps List.nil).filter fun m => !names.contains m

/-- Adds the user's program `u` and the step as data, in constants below `name`, and gives the program, the new values and the new main
term as terms. -/
def addSource (name : Name) (u : Middle.Inline.Hyd.Prep.UserSource) : CommandElabM (Array Lean.Expr) := do
  let env ← getEnv
  let s := u.user
  let all := (viewNames s ++ viewNames u.src).eraseDups
  let add (suffix : Name) (type value : Lean.Expr) : CommandElabM Unit := liftCoreM <| addDecl <| .defnDecl
    { name := name ++ suffix, levelParams := List.nil, type, value, hints := .abbrev, safety := .safe }
  add `names (toTypeExpr (List Name)) (toExpr s.names)
  add `decls (toTypeExpr (List ConstantInfo)) (toExpr (all.filterMap s.view.find?))
  add `ext (toTypeExpr (List Name)) (toExpr (all.filter s.view.isExtern))
  add `inl (toTypeExpr (List (Name × Compiler.InlineAttributeKind)))
    (toExpr (all.filterMap fun m => (Compiler.getInlineAttribute? env m).map (m, ·)))
  add `term (mkConst ``Lean.Expr) (toExpr s.e)
  add `new (toTypeExpr (List (Name × Lean.Expr))) (toExpr (u.changed.filterMap fun n => (u.new n).map (n, ·)))
  add `main (mkConst ``Lean.Expr) (toExpr u.main)
  let c := fun (n : Name) => mkConst (name ++ n)
  add `view (mkConst ``EnvView) (mkApp3 (mkConst ``viewOf) (c `decls) (c `ext) (c `inl))
  add `source (mkConst ``FrontSrc) (mkApp3 (mkConst ``Hydropus.source) (c `names) (c `view) (c `term))
  return #[c `source, c `new, c `main]

/-- Adds a theorem. The proof goes to the kernel as a term: the elaborator would unfold the data when it compares the statements. -/
def addTheorem (name : Name) (type value : Lean.Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .thmDecl { name, levelParams := List.nil, type, value }

/-- Adds the theorem that the Boolean term `b` is true, by evaluation in the kernel. -/
def proveTrue (name : Name) (b : Lean.Expr) : CommandElabM Unit :=
  addTheorem name (mkApp3 (mkConst ``Eq (List.cons 1 List.nil)) (mkConst ``Bool) b (mkConst ``Bool.true))
    (mkApp2 (mkConst ``Eq.refl (List.cons 1 List.nil)) (mkConst ``Bool) (mkConst ``Bool.true))

/-- `hydropus_theorem name : t` proves that the compiler is correct at the term `t : Nat`. `name.prep` and `name.front` are the evaluations
of the checks. -/
elab "hydropus_theorem " x:ident " : " t:term : command => do
  let name := (← getCurrNamespace) ++ x.getId
  let e ← liftTermElabM do
    let e ← Term.elabTermEnsuringType t (mkConst ``Nat)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar || e.hasFVar then throwErrorAt t "a closed term of type `Nat` is needed"
    return e
  let o ← liftTermElabM <| sourceOf {} e
  for k in checks none o.toUserSource do unless k.holds do throwErrorAt t "The correctness theorem does not apply. {k.name}: {k.detail}"
  unless o.panics.isEmpty do
    logInfoAt t "The program that is compiled has `default` for a panic in {showDefs o.panics}. The theorem speaks about both programs."
  let args ← addSource name o.toUserSource
  let c := fun (n : Name) => mkConst (name ++ n)
  proveTrue (name ++ `prep) (mkAppN (mkConst ``prepB) args)
  proveTrue (name ++ `front) (mkAppN (mkConst ``frontB) args)
  addTheorem name (mkApp3 (mkConst ``CorrectAt) (c `source) (mkApp (mkConst ``newOf) (c `new)) (c `main))
    (mkAppN (mkConst ``correctAt_of_checks) #[c `names, c `view, c `term, c `new, c `main, c `prep])
  liftTermElabM <| Term.addTermInfo' x (mkConst name) (isBinder := true)

end Hydropus
