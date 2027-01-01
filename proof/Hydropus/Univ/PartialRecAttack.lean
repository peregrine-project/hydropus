import Hydropus.Univ.PartialWriter

/-!
# Calls that a certificate must not have

The functions `down` and `const` with other emitted bodies. A call on the same argument has no certificate, neither in the branch of `n + 1` nor in
the branch of 0. For `down` it has another value; for `const` the value is right, and only the check of the argument refuses the body, which has no
end. A call at `n` in a branch that is never taken has a certificate: the equations of the branch give `x ≡ n + 1` there. The last test asks the
check of a call itself, with the true judgements for the wrong argument.
-/

set_option linter.auxLemma false

open Lean Hydropus Hydropus.Univ Erasure EraseProof _root_.NaturalModel.E4.Gen _root_.NaturalModel.E4.Gen.Mach GenMachTest
open Pm.NaturalModel.E4.Gen Pm.Metalean.StructSemantics.Cert Pm.Metalean.StructSemantics.Cert.Gen

namespace Hydropus.Univ.RecAttack

def down : Nat → Nat
  | 0 => 0
  | n + 1 => down n
def const (_ : Nat) : Nat := 0
def pDown : Nat := const (down 2)

/-- The call in a tree with one call. -/
def callOf {ζ : Metalean.Sigs} : Tr ζ → Option (List ℕ × List ℕ × SubStep ζ × List (SubStep ζ))
  | .rcall _ _ _ is ps _ d ds _ _ _ => some (is, ps, d, ds)
  | .head _ _ _ t | .fix _ _ _ _ _ _ _ _ t | .convG _ _ _ t | .run _ _ t | .conv _ _ t => callOf t
  | .cas _ _ _ _ _ _ _ k _ _ ts => (List.finRange k).findSome? fun i => callOf (ts i)
  | _ => none

run_elab do
  let e ← valueOf ``pDown
  discard <| Meta.getUnfoldEqnFor? ``down
  let s := (← Hydropus.sourceOf {} e).toUserSource.src
  let P := let v := classView (EnvView.ofEnvironment (← getEnv)) s; classP v (classNames v s.cfg s.e)
  let some (decls, lenv, tb) := runM s.view s.cfg s.e | throwError "front"
  let some lu := decEnv (natTest? lenv) lenv | throwError "decoding"
  let some ub := decC (natTest? lenv) tb | throwError "decoding of the term"
  let .ok g := buildEnvL 300 P.length P | throwError "no environment"
  let some p := natTermAt g 300 300 s.e | throwError "no term"
  let (η, t) := p.1
  let ds := _root_.NaturalModel.E4.Gen.declsIn P decls
  -- the program with other branches: under the binder of a branch, 0 is its variable, 1 the argument of the function, and 2 the function
  let call (i : ℕ) : LBTerm := .app (.bvar 2) (.bvar i)
  let mat (d : ℕ) (a b : LBTerm) : LBTerm :=
    mkApps (.const (toKername ``down.match_1)) ([.box, .bvar d, .lambda .anon a, .lambda .anon b])
  let zero : LBTerm := .construct ⟨toKername ``Nat, 0⟩ 0 .nil
  let fixAt (c : Name) (b : LBTerm) : GlobalDeclarations := lu.map fun (k, d) =>
    if k == toKername c then (k, .constantDecl ⟨some (.fix (.cons ⟨.anon, .lambda .anon b, 0⟩ .nil) 0)⟩) else (k, d)
  let prog (a b : LBTerm) := fixAt ``down (mat 0 a b)
  let run (lu : GlobalDeclarations) : Except String (JCert g.E) := findJ (.cons ``down (.cons ``const .nil)) false g.E g.B P ds lu η t ub.1
  let accepts (lu : GlobalDeclarations) (c : JCert g.E) : Bool := c.ok 7 P g.B ds lu η t ub.1
  let good := prog zero (call 0)
  let .ok c := run good | throwError "no certificate for the function"
  unless accepts good c do throwError "the function is refused"
  let bad := [("different values", prog zero (call 1)), ("different values", prog (call 1) (call 0)), ("no path", fixAt ``const (.app (.bvar 1) (.bvar 0))),
    ("no path", fixAt ``const (mat 0 zero (call 1))), ("no path", fixAt ``const (mat 0 (call 1) zero))]
  let refused := bad.map fun (m, lu) => Task.spawn (prio := .dedicated) fun _ =>
    (match run lu with | .ok _ => false | .error m' => (m'.splitOn m).length > 1) && !accepts lu c
  for (r, i) in refused.zipIdx do unless r.get do throwError "the bad body {i} is accepted, or refused for another reason"
  -- the constant function with a call at `n`: more work, but it ends
  let more := fixAt ``const (mat 0 zero (call 0))
  match run more with
  | .ok c => unless accepts more c do throwError "the call at n is refused"
  | .error m => throwError "no certificate for the call at n: {m}"
  -- in the branch of 0, a second `match` on the same argument
  let dead := prog (mat 1 zero (.app (.bvar 3) (.bvar 0))) (call 0)
  match run dead with
  | .ok c => unless accepts dead c do throwError "the call in a dead branch is refused"
  | .error m => throwError "no certificate for the call in a dead branch: {m}"
  -- the check of a call itself, in the branch of `n + 1`
  let some (k, is, ps, d, ds) := c.kept.findSome? fun k => (callOf k.tree).map (k, ·) | throwError "no call"
  let js := (k.cert.map (·.1.concl)).toArray
  let N : Metalean.Expr g.ζ 0 0 := .ind η 0 Fin.elim0 Fin.elim0 Fin.elim0
  let Γ : Metalean.Ctx g.ζ 0 0 2 := (Metalean.Ctx.nil.snoc N).snoc N.wk
  let l : StrLab g.ζ := ⟨η, Fin.elim0, fun _ => 1, fun _ => Metalean.Ctx.nil.snoc N, fun _ => 0, fun _ => Fin.elim0, fun _ => Fin.elim0, fun _ => .var 0⟩
  let suc : Metalean.Expr g.ζ 0 2 := .succ η (.var 1)
  let dc (y : Metalean.Expr g.ζ 0 2) (is : List ℕ) : Bool := 
    dcB g.E js Γ (.cons (.var 0, suc) .nil) ⟨.str l, 0, 1, .nil, 0, .cons (.var 0) .nil⟩ (.cons y .nil) is ps d ds
  let some i := (List.range js.size).find? fun i => (eqAt js i Γ (.var 0) (.var 0)).isSome | throwError "no judgement for the argument"
  unless subB js (.cons i .nil) (l.Θ 0) Γ (rdL (.cons (.var 0) .nil)) do throwError "the argument has another type"
  unless dc (.var 1) is do throwError "the call at n is refused"
  if dc (.var 0) (.cons i .nil) || dc (.var 0) is then throwError "the call on the same argument is accepted"

end Hydropus.Univ.RecAttack
