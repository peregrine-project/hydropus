import Hydropus.IO.ClassCut
import Hydropus.IO.InstanceData
import Hydropus.IO.CodeRight
import Hydropus.Univ.PartialTreeQuote

/-!
# A program with its number, checked by the kernel: the commands

The program is the value of a constant `c : Nat`, such as `def downZero : Nat := down .zero`. For a name `x`:

* `#prog_data x := c`: the source (`xU`), the declarations of the model (`x.model`) and the literals of its environment (`xE`).
* `#prog_cut x := c, m, N at p`: the typing of the proof at the head `m`, in parts (`cutThm`).
* `#prog_cert x := c, i keep (f, …)`: the certificates as data (`xC`): of the environment, of `c ≡ i`, and of the erasure of `c`, where the compiler keeps the
  constants `f …`. All are at the same instances, so the environment is checked once. The kernel checks the pieces by `#pieces_check`.
* `#prog_is x, i`: the pieces together: `x_is : IsNatB …` and `x_derived : DerivedJ …`.
* `#prog_end x, i`: **the theorem on the compiled module**, `x_end`.

`#prog_modules` (`ProgPrint.lean`) writes the modules with these commands, so a program needs no module written by hand but the one with its definition.

## Which premises are left

For a program whose value is certified in this way, `x_end` has one premise. It says: *if* the compiler gives a module for the program (`emit c ds = .ok o`),
then this module returns the number `i`, or its model fails, as when memory is refused; and `i` is the value of the program in Lean's theory. So what is left is that the compiler does give a module; the premise
`out` of the checker of `compiled_nbe` (`Middle/E2E/NbeTac.lean`) says the same of that program. Anyone can see that it holds by running the compiler, and
`#prog_data` does run it, but the kernel of Lean cannot repeat this run, because the compiler uses hash tables and functions written with `partial`, and the kernel does not
see how these compute (`Middle/E2E/OutLeaves.lean`). If `out` were false, nothing wrong would be proved about a module: there would be no module to speak of. The other premise of `compiled_nbe`, `tower`,
is **not** needed here. It says that there are infinitely many inaccessible cardinals, that is, that set theory has as many universes as Lean's theory may use. The checker
is a program for all inputs, and nobody has listed the universes that its correctness needs; for a single program the certificate lists them, there are at most
eight, and Lean proves that so many exist.
-/

set_option autoImplicit false

open Lean Elab Command Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.EnvLit Middle.E2E.EnvSteps
open Hydropus.IO Hydropus.IO.Instance NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach GenMachTest
open Pm.Metalean.StructSemantics.Cert Pm.Metalean.StructSemantics.Cert.Gen Pm.NaturalModel.E4.Gen Pm.NaturalModel.E4.Gen.Raw

namespace Hydropus.Univ.Prog

/-- The source of the value of `c`, and the declarations of the model, the newest first. -/
def progData (c : TSyntax `ident) : TermElabM (Middle.Inline.Hyd.Prep.UserSource × List ConstantInfo) := do
  let e ← valueOf (← realizeGlobalConstNoOverload c)
  -- the unfolding equations have to be in the environment before the view is taken
  for f in e.getUsedConstants do discard <| Meta.getUnfoldEqnFor? f
  let u := (← Hydropus.sourceOf {} e).toUserSource
  let v := classView (EnvView.ofEnvironment (← getEnv)) u.src
  return (u, (classNames v u.src.cfg u.src.e).filterMap v.find?)

/-- The program of the class. -/
def progP (D : List ConstantInfo) : List ConstantInfo := classP (modelView D) (modelNames D)

elab "#prog_data " x:ident " := " c:ident : command => do
  let (u, D) ← liftTermElabM <| progData c
  let out := match kernelPure ({} : Hydropus.Config).route.box u.src with
    | .ok ds => (emit {} ds).toBool
    | .error _ => false
  unless out do throwErrorAt c "the compiler gives no module"
  let s := (storedOf (← getEnv) u (modelNames D)).src
  if let .error m := acceptK (opsKB 300) 300 (progP D) s.view s.cfg s.e then throwErrorAt c "the class refuses: {m}"
  let y := (← getCurrNamespace) ++ x.getId
  let id := fun (s : Name) => mkIdent (x.getId ++ s)
  liftCoreM do
    addSourceWith y u (modelNames D)
    discard <| Steps.addData (y ++ `model) (toTypeExpr (List ConstantInfo)) (toExpr D)
  let (U, a, b, m) := (mkIdent (x.getId.appendAfter "U"), id `source, id `new, id `main)
  elabCommand (← `(noncomputable abbrev $U : Middle.Inline.Hyd.Prep.UserSource := userOf $a $b $m))
  liftTermElabM <| addLits (y.appendAfter "E") (progP D)

elab "#prog_cut " x:ident " := " c:ident ", " m:num ", " N:num " at " p:str : command => do
  cutThm (x.getId.appendAfter "E") (progP (← liftTermElabM <| progData c).2) m.getNat N.getNat p.getString

/-- The certificates for `c ≡ i` and for the erasure of `c`, as data below `x`. -/
def addCert (x : Name) (c : TSyntax `ident) (i : ℕ) (keep : List Name) (add : Bool) : TermElabM (Array (Name × Array ℕ)) := do
  let (u, D) ← progData c
  let (P, s) := (progP D, u.src)
  let .ok g := buildEnvL 300 P.length P | throwError "no environment"
  let some p := natTermAt g 300 300 s.e | throwError "no term"
  let some (decls, lenv, tb) := runM s.view s.cfg s.e | throwError "the front refuses"
  let some lu := decEnv (natTest? lenv) lenv | throwError "decoding"
  let some ub := decC (natTest? lenv) tb | throwError "decoding of the term"
  let (η, t) := p.1
  let nat := EraseProof.Test.NVL.mN η
  let get {α : Type} : Except String α → TermElabM α := fun | .ok a => pure a | .error m => throwError m
  -- each certificate has its own count of heartbeats: the searches allocate, and that counts too
  let q ← get <| find 400000 P g.E g.B t (natLitM η i) nat
  let ds := declsIn P decls
  let j ← get <| findJ keep add g.E g.B P ds lu η t ub.1
  -- the environment at the instances of both
  let (env, L) ← get <| (findEnv 400000 (valsOf P g.B g.E) g.E).run (q.L ++ j.main.L.filter (!q.L.contains ·))
  let y := x.appendAfter "C"
  let LE ← addDef (y ++ `L) (toTypeExpr Adm) (toExpr L)
  let l := mkConst (x.appendAfter "E" ++ `at0)
  let (E, Z) := (Lean.mkApp (mkConst ``CLit.E) l, Lean.mkApp (mkConst ``CLit.ζ) l)
  let mut out ← withCurrHeartbeats <| addEnvPieces y E LE 7 160 L env 0
  let part (z : Name) (c : List (Step g.E 0 × List ℕ)) (need : List ℕ) := withCurrHeartbeats <| addPieces z E LE 7 .nil 160 c need
  out := out ++ (← part (y ++ `main) q.main (.cons (q.main.length - 1) .nil))
  let withTree (z : Name) (c : List (Step g.E 0 × List ℕ)) (t : Tr g.ζ) (more : List ℕ) := withCurrHeartbeats do
    let need := (t.uses.1 ++ more).eraseDups
    let T ← (do Middle.FrontProg.EnvLit.Gen.initSigs g.ζ Z; trE Z (t.map need.idxOf) : Middle.FrontProg.EnvLit.Gen.M Lean.Expr).run' {}
    discard <| addDef (z ++ `tree) (Lean.mkApp (mkConst ``Tr) Z) T
    part z c need
  let place (c : List (Step g.E 0 × List ℕ)) (i : Jd g.ζ 0) : TermElabM ℕ := do
    let some k := c.findIdx? fun s => s.1.concl.same i | throwError "a judgement that is not in the certificate"
    return k
  out := out ++ (← withTree (y ++ `erase) j.main.main j.tree (.cons (← place j.main.main (.ty .nil t nat)) .nil))
  discard <| addDef (y ++ `kept) (toTypeExpr (List At)) (toExpr j.S₀)
  for (k, n) in j.kept.zipIdx do
    let z := nm y "k" n
    discard <| addDef (z ++ `name) (mkConst ``Name) (toExpr k.c)
    discard <| addDef (z ++ `us) (toTypeExpr (List ℕ)) (toExpr k.us)
    out := out ++ (← withTree z k.cert k.tree .nil)
  let r : Rd g.ζ := ⟨P, g.B, ds, lu, j.S₀ ++ j.toC.S₁, #[], 0⟩
  for ((c, q), n) in j.ops.zipIdx do
    let some es := (cst0 g.B c).bind fun θ => opE g.E r η θ.2 c | throwError "the operation {c}"
    discard <| addDef (nm y "o" n ++ `name) (mkConst ``Name) (toExpr c)
    out := out ++ (← part (nm y "o" n) q (← es.mapM (place q)).eraseDups)
  return out

/-- The constants that the compiler keeps, with `add` for `Nat.add`. -/
syntax progKeep := &" keep" " (" ident,* ")" (&" add")?

def keepOf (k : TSyntax ``progKeep) : CommandElabM (List Name × Bool) :=
  return (← liftCoreM <| k.raw[2].getSepArgs.toList.mapM fun k => realizeGlobalConstNoOverload k, !k.raw[4].isNone)

elab "#prog_cert " x:ident " := " c:ident ", " i:num k:progKeep : command => do
  let (keep, add) ← keepOf k
  discard <| liftTermElabM <| addCert ((← getCurrNamespace) ++ x.getId) c i.getNat keep add

/-- The names for `x`, and its program and source as terms. -/
def names (x : TSyntax `ident) : CommandElabM ((String → TSyntax `ident) × (Name → TSyntax `ident) × Term × Term) := do
  let id := fun (s : String) => mkIdent (x.getId.appendAfter s)
  let (D, U) := (mkIdent (x.getId ++ `model), id "U")
  return (id, fun s => mkIdent (x.getId.appendAfter "C" ++ s), ← `(classP (modelView $D) (modelNames $D)), ← `(Middle.Inline.Hyd.Prep.UserSource.src $U))

elab "#prog_is " x:ident ", " i:num : command => do
  let y := (← getCurrNamespace) ++ x.getId
  let z := y.appendAfter "C"
  let e ← getEnv
  let n := headsOf e (y.appendAfter "E")
  let count := fun (s : String) => (List.range 1000).takeWhile fun n => e.contains (nm z s n ++ `name)
  let (ks, os) := (count "k", count "o")
  liftTermElabM do
    joinEnv z (.app (mkConst ``CLit.E) (mkConst (y.appendAfter "E" ++ `at0))) (mkConst (z ++ `L)) 7 n
    for s in [`main, `erase] do joinPieces (z ++ s)
    for k in ks do joinPieces (nm z "k" k)
    for o in os do joinPieces (nm z "o" o)
  let (id, c, P, s) ← names x
  let (E, at0, L, env, cert) := (mkIdent (x.getId.appendAfter "E" ++ `built), mkIdent (x.getId.appendAfter "E" ++ `at0), c `L, c `env0, c `cert)
  let held := fun (p : Name) => do
    let (js, h) := (c (p ++ `need), c (p ++ `all))
    `((⟨$js, $h⟩ : Held (CLit.E $at0) 7 $L))
  let kept ← ks.mapM fun k => do
    let p := Name.mkSimple s!"k{k}"
    let (n, us, q, t) := (c (p ++ `name), c (p ++ `us), ← held p, c (p ++ `tree))
    `(KeptC.mk $n $us $q $t)
  let ops ← os.mapM fun k => do
    let p := Name.mkSimple s!"o{k}"
    let (n, q) := (c (p ++ `name), ← held p)
    `(($n, $q))
  let list := fun (l : List Term) => do l.foldrM (fun x r => `(List.cons $x $r)) (← `(List.nil))
  let (q, t, S, kept, ops) := (← held `erase, c (`erase ++ `tree), c `kept, ← list kept, ← list ops)
  elabCommand (← `(noncomputable def $cert : TreeC (CLit.ζ $at0) (Held (CLit.E $at0) 7 $L) := ⟨$L, $q, $t, $S, $kept, $ops⟩))
  let (is, derived, all) := (id "_is", id "_derived", c (`main ++ `all))
  elabCommand (← `(theorem $is : IsNatB 7 300 $P (FrontSrc.e $s) $i :=
    isNatB_of_built $E (by decide +kernel) $env ($all _ (List.mem_cons_self ..)) (by kernel_rfl)))
  elabCommand (← `(theorem $derived : DerivedJ 7 300 $P $s := derivedJ_of_built $E (by decide +kernel) $env $cert rfl (by kernel_rfl)))

elab "#prog_end " x:ident ", " i:num : command => do
  let (id, _, P, s) ← names x
  let (box, front, kernel, e) := (id "_box", id "_pure", id "_kernel", id "_end")
  let (cls, derived, is) := (id "_class_built", id "_derived", id "_is")
  elabCommand (← `(theorem $box : boxB $s = true := by kernel_rfl))
  elabCommand (← `(theorem $front : pureB $s = true := by kernel_rfl))
  elabCommand (← `(theorem $kernel : KernelIs $P (FrontSrc.e $s) $i := IsNatB.kernel $cls $is))
  elabCommand (← `(theorem $e (c : Hydropus.Config) : ∃ ds, kernelPure c.route.box $s = .ok ds ∧ ∀ o, emit c ds = .ok o →
      o.Correct c $i ∧ KernelIs $P (FrontSrc.e $s) $i ∧ KernelNatB 7 $P (FrontSrc.e $s) $i :=
    have ⟨ds, h⟩ := pure_of_B $front c.route.box
    ⟨ds, h, fun _ ho => given_is $box $cls $derived $is h ho⟩))

end Hydropus.Univ.Prog
