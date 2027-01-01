import LcnfProof.KlSim.PUnwindP
import LcnfProof.KlSim.Strict
import LcnfProof.KlSim.Builtin
import LcnfProof.Keq.SimData
import NaturalModel.LBEvalFuel.Basic
import Middle.KlSim.Builtin
import Middle.LcnfCert.Lit.Bin

/-!
# The relation of a λ□ term and LCNF code

The checker `Middle/LcnfCert/Cert.lean` follows these rules. The theorem that related programs have the same value is in
`Middle/LcnfCert/Sound.lean`.
-/

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof LcnfProof.KlSim LcnfProof.KlSim.UnwindP NaturalModel.Unwind

set_option linter.unusedVariables false
set_option autoImplicit false

namespace LcnfGen

/-! ## 1. Type codes and values -/

/-- Run-time types. `var i` is a type parameter; `mu bl j` is sort `j` of the inductive block `bl`
(for each sort the constructors with their field types), in which a field `self k` is an element of
sort `k`. A nested occurrence is unfolded into the block, as the kernel does. `self` has a meaning
only as a whole field: a field `a ⇒ self k` (an infinitary type) has none. -/
inductive RT where
  | top
  | erased
  | nat
  | var (i : Nat)
  | self (k : Nat)
  | arr (a b : RT)
  | mu (bl : List (List (Name × List RT))) (j : Nat)
  deriving Inhabited

abbrev Block := List (List (Name × List RT))

mutual
/-- Substitution of type parameters. -/
def RT.subst (τ : Nat → RT) : RT → RT
  | .top => .top
  | .erased => .erased
  | .nat => .nat
  | .var i => τ i
  | .self k => .self k
  | .arr a b => .arr (a.subst τ) (b.subst τ)
  | .mu bl j => .mu (substB τ bl) j
def substL (τ : Nat → RT) : List RT → List RT
  | [] => []
  | a :: as => a.subst τ :: substL τ as
def substC (τ : Nat → RT) : List (Name × List RT) → List (Name × List RT)
  | [] => []
  | (n, fs) :: cs => (n, substL τ fs) :: substC τ cs
def substB (τ : Nat → RT) : Block → Block
  | [] => []
  | cs :: bl => substC τ cs :: substB τ bl
end

/-- The type of a field of the block `bl`. -/
def fldTy (bl : Block) : RT → RT
  | .self k => .mu bl k
  | A => A

/-- `A₁ ⇒ … ⇒ Aₙ ⇒ B`. -/
def arrs (As : List RT) (B : RT) : RT := As.foldr .arr B

/-- A closed λ□ value. -/
def KVal (T : Tab) (v : LBTerm) : Prop :=
  closedn 0 v = true ∧ (∀ y, hasFVar y v = false) ∧ LBEval defaultFlags T.lenv v v

abbrev SemR := LBTerm → Val → Prop

mutual
/-- The values of sort `j` of the block `bl`, the other field types interpreted by `I`. -/
inductive MuR (T : Tab) (I : RT → SemR) (bl : Block) : Nat → LBTerm → Val → Prop
  | ctor {j : Nat} {cs : List (Name × List RT)} {name : Name} {Fs : List RT} {ind : InductiveId}
      {c np nf : Nat} {args : List LBTerm} {ws : List Val} {m : MutualInductiveBody}
      {i : OneInductiveBody} {cd : ConstructorBody} :
      bl[j]? = some cs → (name, Fs) ∈ cs → ind ≠ T.iid → T.cn ind c = some name →
      name ≠ ``Nat.zero → name ≠ ``Nat.succ → T.P.ctor? name = some (np, nf) → Fs.length = np + nf →
      lookupCtor T.lenv ind c = some (m, i, cd) → m.npars = np → cd.nargs = nf →
      i.propositional = false →
      /- `Fs` has the types of all arguments, the parameters first (`erased` for a type, `top` else): `Fin.mk n v □` keeps `n`. -/
      FldsR T I bl Fs args ws →
      MuR T I bl j (mkApps (.construct ind c List.nil) args) (.ctor name ws)
inductive FldsR (T : Tab) (I : RT → SemR) (bl : Block) : List RT → List LBTerm → List Val → Prop
  | nil : FldsR T I bl List.nil List.nil List.nil
  | self {k : Nat} {Fs : List RT} {v : LBTerm} {w : Val} {vs : List LBTerm} {ws : List Val} :
      MuR T I bl k v w → FldsR T I bl Fs vs ws → FldsR T I bl (.self k :: Fs) (v :: vs) (w :: ws)
  | ty {A : RT} {Fs : List RT} {v : LBTerm} {w : Val} {vs : List LBTerm} {ws : List Val} :
      (∀ k, A ≠ .self k) → I A v w → FldsR T I bl Fs vs ws →
      FldsR T I bl (A :: Fs) (v :: vs) (w :: ws)
end

/-- **The relation of λ□ values and LCNF values at a type code**, the type parameters interpreted
by `σ`. `top` relates every value to everything: a value at `top` can be moved only. -/
def VRT (T : Tab) (σ : Nat → SemR) : RT → LBTerm → Val → Prop
  | .top, v, _ => KVal T v
  | .erased, v, w => v = .box ∧ w = .erased
  | .nat, v, w => ∃ n, v = LM.Init.numL T.iid n ∧ w = .nat n
  | .var i, v, w => σ i v w
  | .self _, _, _ => False
  | .arr a b, f, w => KVal T f ∧ ∀ x u, VRT T σ a x u →
      ∀ r, LBEval defaultFlags T.lenv (.app f x) r →
        ∃ n r', applyVal T.P n w (List.cons u List.nil) = .ok r' ∧ VRT T σ b r r'
  | .mu bl j, v, w =>
      MuR T (fun A v w => if _h : sizeOf A < sizeOf bl then VRT T σ A v w else False) bl j v w
termination_by A => sizeOf A
decreasing_by all_goals (simp_wf <;> omega)

/-- A closed term without a value. -/
def omegaC : LBTerm := .case (default, 0) .box List.nil

/-- `omegaC` in place of the free variable `omegaT` that the approximations `apxDefs` contain (an
approximation is then a `KVal`). -/
def closeΩ (t : LBTerm) : LBTerm :=
  fsub (List.cons ((⟨.str .anonymous "_lbomega"⟩ : FVarId), omegaC) List.nil) t

/-- Closure under the unwinding of a fixpoint, in the form that `simP` gives: if for every level
`k` an approximation of `v` of level `k` is related to `w`, so is `v`. (Without `closeΩ` the
condition holds for every relation.) -/
def Adm (T : Tab) (R : SemR) : Prop :=
  ∀ (defs : List (@FixDef LBTerm)) (v : LBTerm) (w : Val), UHypsP defaultFlags T.lenv defs →
    (∀ d ∈ defs, ∀ y, hasFVar y d.body = false) → KVal T v →
    (∀ k, ∃ S, hge k S = true ∧ fill (fixG defs) S = v ∧ R (closeΩ (fill (apxG defs) S)) w) → R v w

/-- The relations that a type parameter may stand for. -/
structure Cand (T : Tab) (R : SemR) : Prop where
  val : ∀ v w, R v w → KVal T v
  adm : Adm T R

/-- What the relation needs of the two programs. -/
structure TabOK (T : Tab) : Prop where
  nat : LcnfProof.KlSim.NatOK T
  closed : LenvClosed T.lenv
/-! ## 2. Rewriting of the kernel front's term -/

/-- A join point: its parameters with their types, and the λ□ term that it computes. -/
structure JP where
  ps : List FVarId
  As : List RT
  t : LBTerm

/-- `D`: the LCNF variables with their types. `V`: variables of the λ□ side only, with their types
(`top` when nothing is known). `K`: known equations `x = s` (`x` stands for the value of `s`).
`J`: the join points. -/
structure Ctx where
  D : List (FVarId × RT) := List.nil
  V : List (FVarId × RT) := List.nil
  K : List (FVarId × LBTerm) := List.nil
  J : List (FVarId × JP) := List.nil

/-- All variables with their types. -/
def Ctx.all (Γ : Ctx) : List (FVarId × RT) := Γ.D ++ Γ.V

/-- The names in scope, with the left sides of the equations (so a name with an equation is never
bound again). -/
def Ctx.vars (Γ : Ctx) : List FVarId := Γ.all.map (·.1) ++ Γ.K.map (·.1)

/-- `s` has no loose index and its free variables are in scope. -/
def Scoped (Γ : Ctx) (s : LBTerm) : Prop :=
  closedn 0 s = true ∧ ∀ y, hasFVar y s = true → y ∈ Γ.vars

/-- Terms that are values as soon as their variables are values. -/
inductive VForm (T : Tab) (Γ : Ctx) : LBTerm → Prop
  | fvar {x : FVarId} : x ∈ Γ.vars → VForm T Γ (.fvar x)
  | box : VForm T Γ .box
  | lambda {na : BinderName} {b : LBTerm} : Scoped Γ (.lambda na b) → VForm T Γ (.lambda na b)
  | fix {defs : List (@FixDef LBTerm)} {i : Nat} : Scoped Γ (.fix defs i) → VForm T Γ (.fix defs i)
  | ctor {ind : InductiveId} {c : Nat} {args : List LBTerm} {m : MutualInductiveBody}
      {i : OneInductiveBody} {cd : ConstructorBody} : lookupCtor T.lenv ind c = some (m, i, cd) →
      args.length ≤ m.npars + cd.nargs → (∀ a ∈ args, VForm T Γ a) →
      VForm T Γ (mkApps (.construct ind c List.nil) args)

/-- A lemma on numbers: for all numerals `ps`, every value of `s` is a value of `s'`. -/
structure Lem where
  ps : List FVarId
  s : LBTerm
  s' : LBTerm

/-- `t` has no loose index and no free variable outside `ps`. -/
def ScopedIn (ps : List FVarId) (t : LBTerm) : Prop :=
  closedn 0 t = true ∧ ∀ y, hasFVar y t = true → y ∈ ps

def LemOK (T : Tab) (l : Lem) : Prop :=
  l.ps.Nodup ∧ ScopedIn l.ps l.s ∧ ScopedIn l.ps l.s' ∧
  ∀ ns : List Nat, ns.length = l.ps.length → ∀ r,
    LBEval defaultFlags T.lenv (fsub (l.ps.zip (ns.map (LM.Init.numL T.iid))) l.s) r →
    LBEval defaultFlags T.lenv (fsub (l.ps.zip (ns.map (LM.Init.numL T.iid))) l.s') r

/-- An argument of a number lemma: a numeral, or a variable of type `nat`. -/
inductive NumArg (T : Tab) (Γ : Ctx) : LBTerm → Prop
  | lit {n : Nat} : NumArg T Γ (LM.Init.numL T.iid n)
  | fvar {x : FVarId} : (x, RT.nat) ∈ Γ.all → NumArg T Γ (.fvar x)

-- `Γ` is an index (`letBody` adds a variable to it); it is bound automatically in each rule.
set_option autoImplicit true in
inductive KStep (T : Tab) (L : List Lem) : Ctx → LBTerm → LBTerm → Prop
  | refl {t : LBTerm} : KStep T L Γ t t
  | trans {t u v : LBTerm} : KStep T L Γ t u → KStep T L Γ u v → KStep T L Γ t v
  /-- in a strict context -/
  | strict {z : FVarId} {E s s' : LBTerm} : StrictAt z E → KStep T L Γ s s' →
      KStep T L Γ (fsub (List.cons (z, s) List.nil) E) (fsub (List.cons (z, s') List.nil) E)
  | beta {na : BinderName} {b a : LBTerm} : VForm T Γ a →
      KStep T L Γ (.app (.lambda na b) a) (csubst a 0 b)
  | betaLet {na : BinderName} {b a : LBTerm} :
      KStep T L Γ (.app (.lambda na b) a) (.letIn na a b)
  | zeta {na : BinderName} {b a : LBTerm} : VForm T Γ a → KStep T L Γ (.letIn na a b) (csubst a 0 b)
  /-- A name for the term at a strict position (with `letBody`, `letDrop`, `letId`). In a `do` block
  `if c then r := …; rest`, the kernel term has `rest` in both arguments of `ite`; so at the two jumps to the join point the
  live copy of `rest` is under different strict contexts `(λ a b. case d of …) A [·]`, and no other step leads to a common term. -/
  | name {z : FVarId} {E s b : LBTerm} {na : BinderName} : StrictAt z E → closedn 1 b = true →
      hasFVar z b = false → csubst (.fvar z) 0 b = E →
      KStep T L Γ (fsub (List.cons (z, s) List.nil) E) (.letIn na s b)
  /-- Steps in the body of a `let`, for any value `y` of the variable. `y` is not in the terms of the
  equations either; without it the rule is false (`Sound.lean`, `letBody_old_false`). `Scoped Γ a`: the value of `a` is a
  closed value, as every value of a variable. -/
  | letBody {y : FVarId} {na : BinderName} {a b b' : LBTerm} : Scoped Γ a → y ∉ Γ.vars →(∀ e ∈ Γ.K, hasFVar y e.2 = false) →
      hasFVar y b = false →
      hasFVar y b' = false → closedn 1 b' = true →
      KStep T L { Γ with V := (y, RT.top) :: Γ.V } (csubst (.fvar y) 0 b) (csubst (.fvar y) 0 b') →
      KStep T L Γ (.letIn na a b) (.letIn na a b')
  /-- A `let` whose variable is not used. In this direction only: `a` may have no value. -/
  | letDrop {na : BinderName} {a b : LBTerm} : closedn 0 b = true → KStep T L Γ (.letIn na a b) b
  /-- `let x := a; x` -/
  | letId {na : BinderName} {a : LBTerm} : KStep T L Γ (.letIn na a (.bvar 0)) a
  | delta {kn : Kername} {cb : ConstantBody} {b : LBTerm} : lookupConst T.lenv kn = some cb →
      cb.cst_body = some b → KStep T L Γ (.const kn) b
  | fix {defs : List (@FixDef LBTerm)} {i narg : Nat} {fn : LBTerm} {as : List LBTerm} :
      cunfoldFix defs i = some (narg, fn) → as.length = narg + 1 → (∀ a ∈ as, VForm T Γ a) →
      KStep T L Γ (mkApps (.fix defs i) as) (mkApps fn as)
  | iota {ind : InductiveId} {pars c : Nat} {args : List LBTerm}
      {brs : List (List BinderName × LBTerm)} {br : List BinderName × LBTerm} :
      VForm T Γ (mkApps (.construct ind c List.nil) args) → brs[c]? = some br →
      KStep T L Γ (.case (ind, pars) (mkApps (.construct ind c List.nil) args) brs)
        (iotaRed pars args br)
  | iotaBox {ip : InductiveId × Nat} {ns : List BinderName} {b : LBTerm} :
      KStep T L Γ (.case ip .box (List.cons (ns, b) List.nil))
        (substl (List.replicate ns.length .box) b)
  | proj {p : ProjectionInfo} {args : List LBTerm} {a : LBTerm} :
      VForm T Γ (mkApps (.construct p.indType 0 List.nil) args) →
      args[p.paramCount + p.fieldIdx]? = some a →
      KStep T L Γ (.proj p (mkApps (.construct p.indType 0 List.nil) args)) a
  | projBox {p : ProjectionInfo} : KStep T L Γ (.proj p .box) .box
  | appBox {a : LBTerm} : KStep T L Γ (.app .box a) .box
  /-- a `case` out of a strict context -/
  | float {z : FVarId} {E s : LBTerm} {ip : InductiveId × Nat}
      {brs : List (List BinderName × LBTerm)} : StrictAt z E → closedn 0 E = true →
      KStep T L Γ (fsub (List.cons (z, .case ip s brs) List.nil) E)
        (.case ip s (brs.map fun br => (br.1, fsub (List.cons (z, br.2) List.nil) E)))
  /-- a known equation in both directions -/
  | eqL {x : FVarId} {s : LBTerm} : (x, s) ∈ Γ.K → KStep T L Γ (.fvar x) s
  | eqR {x : FVarId} {s : LBTerm} : (x, s) ∈ Γ.K → KStep T L Γ s (.fvar x)
  /-- two variables with the same value, at any position (also under a binder) -/
  | eqAny {x y z : FVarId} {s E : LBTerm} : (x, s) ∈ Γ.K → KStep T L Γ s (.fvar y) →
      KStep T L Γ (fsub (List.cons (z, .fvar x) List.nil) E) (fsub (List.cons (z, .fvar y) List.nil) E)
  /-- a variable and its value, at any position -/
  | eqValL {x z : FVarId} {s E : LBTerm} : (x, s) ∈ Γ.K → VForm T Γ s →
      KStep T L Γ (fsub (List.cons (z, .fvar x) List.nil) E) (fsub (List.cons (z, s) List.nil) E)
  | eqValR {x z : FVarId} {s E : LBTerm} : (x, s) ∈ Γ.K → VForm T Γ s →
      KStep T L Γ (fsub (List.cons (z, s) List.nil) E) (fsub (List.cons (z, .fvar x) List.nil) E)
  /-- A closed term and its value. `LBEval`, and not the evaluator with fuel: a call of a builtin on numerals
  has the value that its entry in `C0` gives; the evaluator substitutes and takes exponential time on `brecOn` (`Nat.mod`). -/
  | run {s v : LBTerm} : closedn 0 s = true → (∀ y, hasFVar y s = false) →
      LBEval defaultFlags T.lenv s v → KStep T L Γ s v
  /-- The other direction, from a value to a closed term that computes it. The kernel term of `#[1, 2]` is the
  finished array, and LCNF calls `Array.push` for each element. -/
  | back {s v : LBTerm} : closedn 0 s = true → (∀ y, hasFVar y s = false) →
      LBEval defaultFlags T.lenv s v → KStep T L Γ v s
  | lemma {l : Lem} {as : List LBTerm} : l ∈ L → as.length = l.ps.length →
      (∀ a ∈ as, NumArg T Γ a) → KStep T L Γ (fsub (l.ps.zip as) l.s) (fsub (l.ps.zip as) l.s')

/-- `t` has no value, by its form. -/
inductive NoEval : LBTerm → Prop
  | boxCase {ip : InductiveId × Nat} {brs : List (List BinderName × LBTerm)} : brs.length ≠ 1 →
      NoEval (.case ip .box brs)
  | strict {z : FVarId} {E s : LBTerm} : StrictAt z E → NoEval s →
      NoEval (fsub (List.cons (z, s) List.nil) E)

/-- `s` has a value if `t` has one. -/
inductive Evals (T : Tab) (L : List Lem) (Γ : Ctx) (t : LBTerm) : LBTerm → Prop
  | strict {z : FVarId} {E s : LBTerm} : StrictAt z E → t = fsub (List.cons (z, s) List.nil) E →
      Evals T L Γ t s
  | vform {s : LBTerm} : VForm T Γ s → Evals T L Γ t s
  | known {x : FVarId} {s : LBTerm} : (x, s) ∈ Γ.K → Evals T L Γ t s
  /-- For a builtin on numerals the tables must say that its λ□ call has a value (see `KStep.run`). -/
  | run {s v : LBTerm} : closedn 0 s = true → (∀ y, hasFVar y s = false) →
      LBEval defaultFlags T.lenv s v → Evals T L Γ t s
  /-- closed under rewriting -/
  | step {s s' : LBTerm} : Evals T L Γ t s → Scoped Γ s → KStep T L Γ s s' → Evals T L Γ t s'
  /-- A part of `s` at a strict position. From the precondition `(decLt n 2).decide = false` a body
  learns that `decLt n 2` has a value, although its own λ□ term does not compute it. -/
  | sub {z : FVarId} {E s u : LBTerm} : Evals T L Γ t s → StrictAt z E → s = fsub (List.cons (z, u) List.nil) E →
      Evals T L Γ t u

/-- The substitution `θ` on the λ□ side. -/
structure KInvG (T : Tab) (Γ : Ctx) (θ : List (FVarId × LBTerm)) : Prop where
  vals : ∀ x v, tfind θ x = some v → KVal T v
  dom : ∀ x ∈ Γ.vars, (tfind θ x).isSome
  eqs : ∀ x s, (x, s) ∈ Γ.K → ∃ v, tfind θ x = some v ∧ LBEval defaultFlags T.lenv (fsub θ s) v
  nats : ∀ x, (x, RT.nat) ∈ Γ.all → ∃ n, tfind θ x = some (LM.Init.numL T.iid n)
/-! ## 3. The relation on code -/

/-- **An entry**: the call of `g` on the parameters `ps` computes the λ□ term `t`. The term may
have fixed arguments (a specialisation) or be any other term; the type parameters of `As` and `B`
are free.

`pre` is the precondition. For each pair `(s, s')` of terms over `ps` the caller shows that they have
a common value. Lean's compiler specialises a loop for one call and uses in its body what holds at that call: `isPrime`
replaces `false` by the variable `decide (n < 2)`. -/
structure Ent where
  g : Name
  ps : List FVarId
  As : List RT
  B : RT
  t : LBTerm
  pre : List (LBTerm × LBTerm) := List.nil

/-- The precondition mentions the parameters only. -/
def PreScoped (e : Ent) : Prop := ∀ p ∈ e.pre, ScopedIn e.ps p.1 ∧ ScopedIn e.ps p.2

/-- The caller shows the precondition of `e` on the arguments `as`: the left side has a value, and steps to the right side. -/
def PreR (T : Tab) (L : List Lem) (Γ : Ctx) (t : LBTerm) (e : Ent) (as : List LBTerm) : Prop :=
  ∀ p ∈ e.pre, Evals T L Γ t (fsub (e.ps.zip as) p.1) ∧
    KStep T L Γ (fsub (e.ps.zip as) p.1) (fsub (e.ps.zip as) p.2)

/-- In the body the precondition is known: a variable `z` of the λ□ side for each pair, with two equations. -/
def Ctx.pre (Γ : Ctx) (zs : List FVarId) (pre : List (LBTerm × LBTerm)) : Ctx :=
  { Γ with V := zs.map (·, RT.top) ++ Γ.V
           K := (zs.zip pre).flatMap (fun q => List.cons (q.1, q.2.1) (List.cons (q.1, q.2.2) List.nil)) ++ Γ.K }

/-- The names for the precondition of `e`: new ones, one for each pair. -/
def PreNames (e : Ent) (rs zs : List FVarId) : Prop :=
  zs.length = e.pre.length ∧ zs.Nodup ∧ ∀ z ∈ zs, z ∉ e.ps ∧ z ∉ rs

/-- The builtin `getObjTagNat` of the program returns `i` on every value of the constructor `n`. (`Prog.withNat` has no such
builtin; `withTag` below has it.) -/
def TagOf (P : Prog) (n : Name) (i : Nat) : Prop :=
  P.ctor? `getObjTagNat = none ∧ P.decl? `getObjTagNat = none ∧
    ∃ f, P.prim? `getObjTagNat = some (2, f) ∧
      ∀ u ws, f (List.cons u (List.cons (.ctor n ws) List.nil)) = some (.nat i)

/-- `P` with the builtin `getObjTagNat`: the index of the constructor, from the table `ci`. Its first argument is the type. -/
def withTag (ci : Name → Option Nat) (P : Prog) : Prog :=
  { P with prim? := fun g => if g == `getObjTagNat then some (2, fun
      | [_, .ctor n _] => (ci n).map .nat
      | _ => none) else P.prim? g }

/-- `g` is not a constructor and runs on `n` arguments, not on fewer. -/
def ArityOf (P : Prog) (g : Name) (n : Nat) : Prop :=
  P.ctor? g = none ∧
    ((∃ d body, P.decl? g = some d ∧ d.value = .code body ∧ d.params.size = n) ∨
      (P.decl? g = none ∧ ∃ f, P.prim? g = some (n, f)))

/-- Arguments at a type; the LCNF variables are looked up in `Δ`. An argument at `top` need not
agree. -/
inductive ArgR (T : Tab) (Δ : List (FVarId × RT)) (Γ : Ctx) : LBTerm → Arg .pure → RT → Prop
  | fvar {y : FVarId} {A : RT} : (y, A) ∈ Δ → ArgR T Δ Γ (.fvar y) (.fvar y) A
  /-- also for a variable of type `erased` (a type variable `α`: the λ□ side has `□`, not `α`) -/
  | erased {a : Arg .pure} : (∀ y, a = .fvar y → (y, .erased) ∈ Δ) → ArgR T Δ Γ .box a .erased
  | top {s : LBTerm} {a : Arg .pure} : VForm T Γ s → (∀ y, a = .fvar y → y ∈ Δ.map (·.1)) →
      ArgR T Δ Γ s a .top

inductive ArgsR (T : Tab) (Δ : List (FVarId × RT)) (Γ : Ctx) :
    List LBTerm → List (Arg .pure) → List RT → Prop
  | nil : ArgsR T Δ Γ List.nil List.nil List.nil
  | cons {s : LBTerm} {a : Arg .pure} {A : RT} {ss : List LBTerm} {as : List (Arg .pure)}
      {As : List RT} : ArgR T Δ Γ s a A → ArgsR T Δ Γ ss as As →
      ArgsR T Δ Γ (s :: ss) (a :: as) (A :: As)

/-- `x` is new: not in scope and not in the terms of the context, of the entries, or in `t`. -/
def Fresh (C : List Ent) (Γ : Ctx) (t : LBTerm) (x : FVarId) : Prop :=
  x ∉ Γ.vars ∧ x ∉ Γ.J.map (·.1) ∧ hasFVar x t = false ∧ (∀ e ∈ Γ.K, hasFVar x e.2 = false) ∧
    /- `∨ x ∈ e.ps`: LCNF's names are local to a declaration, so a variable may have the name of a
    parameter of another declaration; the parameters of `e.t` are substituted before the context is. -/
    (∀ e ∈ Γ.J, hasFVar x e.2.t = false ∨ x ∈ e.2.ps) ∧ ∀ e ∈ C, hasFVar x e.t = false ∨ x ∈ e.ps

/-- The LCNF variable `x` of type `A` with the equation `x = s`. -/
def Ctx.bind (Γ : Ctx) (x : FVarId) (A : RT) (s : LBTerm) : Ctx :=
  { Γ with D := (x, A) :: Γ.D, K := (x, s) :: Γ.K }

/-- A variable of the λ□ side only, with an equation. -/
def Ctx.ghost (Γ : Ctx) (z : FVarId) (A : RT) (s : LBTerm) : Ctx :=
  { Γ with V := (z, A) :: Γ.V, K := (z, s) :: Γ.K }

/-- Parameters. -/
def Ctx.pars (Γ : Ctx) (ps : List FVarId) (As : List RT) : Ctx := { Γ with D := ps.zip As ++ Γ.D }

def Ctx.eqn (Γ : Ctx) (x : FVarId) (s : LBTerm) : Ctx := { Γ with K := (x, s) :: Γ.K }

/-- Fields of an alternative: LCNF variables when the alternative binds them (`ps`), else variables
of the λ□ side. -/
def Ctx.fields (Γ : Ctx) (ps qs : List FVarId) (As : List RT) : Ctx :=
  if ps.isEmpty then { Γ with V := qs.zip As ++ Γ.V } else Γ.pars qs As

/-- The parameters of a constructor in an alternative: `□` at the type `erased`, else a variable. -/
def parTerms : List FVarId → List RT → List LBTerm
  | v :: vs, .erased :: As => .box :: parTerms vs As
  | v :: vs, _ :: As => .fvar v :: parTerms vs As
  | _, _ => List.nil

/-- The variables of `parTerms` with their types. -/
def parVars : List FVarId → List RT → List (FVarId × RT)
  | v :: vs, .erased :: As => parVars vs As
  | v :: vs, A :: As => (v, A) :: parVars vs As
  | _, _ => List.nil

/-- **A `let` value and a λ□ term**: under a λ□ term `t` that has a value, the LCNF value `lv`
(its variables in `Δ`) runs to a value of type `A` related to the value of `s`. -/
inductive LetR (T : Tab) (L : List Lem) (C : List Ent) (Δ : List (FVarId × RT)) (Γ : Ctx)
    (t : LBTerm) : LetValue .pure → RT → LBTerm → Prop
  | lit {n : Nat} : LetR T L C Δ Γ t (.lit (.nat n)) .nat (LM.Init.numL T.iid n)
  /-- A literal is any closed term with this value. For a number too large for `numL` it is a constant of the λ□ program whose body is `binT n`, of the
  size of `log n` (`Lit/Bin.lean`), or operations on such terms, where Lean's compiler has computed the result. -/
  | litE {n : Nat} {s : LBTerm} : closedn 0 s = true → (∀ y, hasFVar y s = false) →
      LBEval defaultFlags T.lenv s (LM.Init.numL T.iid n) → LetR T L C Δ Γ t (.lit (.nat n)) .nat s
  | erased : LetR T L C Δ Γ t .erased .erased .box
  | zero {us : List Level} :
      LetR T L C Δ Γ t (.const ``Nat.zero us #[]) .nat (.construct T.iid 0 List.nil)
  | ctor {us : List Level} {name : Name} {args : Array (Arg .pure)} {as : List LBTerm} {bl : Block}
      {j np nf c : Nat} {cs : List (Name × List RT)} {Fs : List RT} {ind : InductiveId}
      {m : MutualInductiveBody} {i : OneInductiveBody} {cd : ConstructorBody} :
      bl[j]? = some cs → (name, Fs) ∈ cs → ind ≠ T.iid →
      T.cn ind c = some name → name ≠ ``Nat.zero → name ≠ ``Nat.succ →
      -- `Fs` has the parameters too (see `MuR.ctor`)
      T.P.ctor? name = some (np, nf) → Fs.length = np + nf → lookupCtor T.lenv ind c = some (m, i, cd) →
      m.npars = np → cd.nargs = nf → i.propositional = false →
      ArgsR T Δ Γ as args.toList (Fs.map (fldTy bl)) →
      LetR T L C Δ Γ t (.const name us args) (.mu bl j) (mkApps (.construct ind c List.nil) as)
  /-- a call (also of a builtin: `Nat.succ`, `Nat.add` are entries), with more arguments `as'` when
  the result is a function -/
  | call {us : List Level} {args : Array (Arg .pure)} {as as' : List LBTerm} {e : Ent}
      {τ : Nat → RT} {As' : List RT} {A : RT} :
      e ∈ C → (∀ i j, τ i ≠ .self j) → as.length = e.ps.length → e.As.length = e.ps.length →
      e.B.subst τ = arrs As' A → (as' = List.nil ∨ T.P.ctor? e.g = none) →
      ArgsR T Δ Γ (as ++ as') args.toList (e.As.map (·.subst τ) ++ As') →
      Evals T L Γ t (mkApps (fsub (e.ps.zip as) e.t) as') →
      -- the precondition of the entry
      PreR T L Γ t e as →
      LetR T L C Δ Γ t (.const e.g us args) A (mkApps (fsub (e.ps.zip as) e.t) as')
  /-- A partial application: a function value `s` that computes the entry on the other parameters
  `qs` (new variables). `Evals T L Γ t s`, and not `VForm T Γ s` (which gives it by `Evals.vform`):
  a call `fix iter f 2` with its principal argument is no `VForm`; after a step to one the call of the entry is gone.
  Only for an entry without a precondition (it may speak of the parameters that are still to come). -/
  | pap {us : List Level} {args : Array (Arg .pure)} {as : List LBTerm} {s : LBTerm} {e : Ent}
      {τ : Nat → RT} {qs : List FVarId} :
      e ∈ C → e.pre = List.nil →ArityOf T.P e.g e.ps.length → (∀ i j, τ i ≠ .self j) →
      as.length + qs.length = e.ps.length → e.As.length = e.ps.length → qs ≠ List.nil → qs.Nodup →
      (∀ q ∈ qs, Fresh C Γ t q ∧ hasFVar q s = false) →
      ArgsR T Δ Γ as args.toList ((e.As.take as.length).map (·.subst τ)) → Evals T L Γ t s →
      KStep T L (Γ.pars qs ((e.As.drop as.length).map (·.subst τ))) (mkApps s (qs.map .fvar))
        (fsub (e.ps.zip (as ++ qs.map .fvar)) e.t) →
      LetR T L C Δ Γ t (.const e.g us args)
        (arrs ((e.As.drop as.length).map (·.subst τ)) (e.B.subst τ)) s
  /-- the application of a variable -/
  | app {f : FVarId} {args : Array (Arg .pure)} {as : List LBTerm} {As : List RT} {A : RT} :
      (f, arrs As A) ∈ Δ → ArgsR T Δ Γ as args.toList As → Evals T L Γ t (mkApps (.fvar f) as) →
      LetR T L C Δ Γ t (.fvar f args) A (mkApps (.fvar f) as)
  | proj {tn name : Name} {i j np nf : Nat} {y : FVarId} {hp : Purity.pure = Purity.pure} {bl : Block}
      {Fs : List RT} {F : RT} {ind : InductiveId} :
      (y, RT.mu bl j) ∈ Δ → bl[j]? = some (List.cons (name, Fs) List.nil) → Fs[np + i]? = some F →
      T.cn ind 0 = some name → (∀ ind' c, T.cn ind' c = some name → ind' = ind ∧ c = 0) →
      T.P.ctor? name = some (np, nf) → Fs.length = np + nf →
      LetR T L C Δ Γ t (.proj tn i y hp) (fldTy bl F) (.proj ⟨ind, np, i⟩ (.fvar y))
  /-- The index of a constructor (`deriving DecidableEq` on an enumeration). The λ□ side has the
  definition of `T.ctorIdx`, a `case` with the number of each constructor. -/
  | tag {us : List Level} {args : Array (Arg .pure)} {a : Arg .pure} {y : FVarId} {bl : Block} {j np : Nat}
      {ctors : List (Name × List RT)} {ind : InductiveId} {ci : Name → Nat}
      {brs : List (List BinderName × LBTerm)} :
      args.toList = List.cons a (List.cons (.fvar y) List.nil) → (∀ x, a = .fvar x → x ∈ Δ.map (·.1)) →
      (y, RT.mu bl j) ∈ Δ → bl[j]? = some ctors →
      (∀ n Fs, (n, Fs) ∈ ctors → ∃ nf ns, T.P.ctor? n = some (np, nf) ∧ T.cn ind (ci n) = some n ∧
        (∀ ind' c, T.cn ind' c = some n → ind' = ind ∧ c = ci n) ∧ TagOf T.P n (ci n) ∧
        brs[ci n]? = some (ns, LM.Init.numL T.iid (ci n)) ∧ ns.length = nf) →
      LetR T L C Δ Γ t (.const `getObjTagNat us args) .nat (.case (ind, np) (.fvar y) brs)

/-- **The relation of a λ□ term and LCNF code** at the result type `B`. The λ□ term changes by
`KStep` only; each LCNF binding adds a known equation, and each LCNF `cases` adds the equation of the
discriminant in the alternative. -/
inductive CRel (T : Tab) (L : List Lem) (C : List Ent) : Ctx → RT → LBTerm → Code .pure → Prop
  | conv {Γ : Ctx} {B : RT} {t t' : LBTerm} {c : Code .pure} : KStep T L Γ t t' → Scoped Γ t' →
      CRel T L C Γ B t' c → CRel T L C Γ B t c
  /-- a name for a subterm that LCNF does not compute here -/
  | ghost {Γ : Ctx} {B : RT} {t s : LBTerm} {z : FVarId} {c : Code .pure} : Evals T L Γ t s →
      Scoped Γ s → Fresh C Γ t z → CRel T L C (Γ.ghost z .top s) B t c → CRel T L C Γ B t c
  /-- the same with a type, from an LCNF value that is not in the code -/
  | ghostLet {Γ : Ctx} {B A : RT} {t s : LBTerm} {z : FVarId} {lv : LetValue .pure}
      {c : Code .pure} : LetR T L C Γ.all Γ t lv A s → Scoped Γ s → Fresh C Γ t z →
      CRel T L C (Γ.ghost z A s) B t c → CRel T L C Γ B t c
  /-- the same for a function value, from an LCNF function `d` that is not in the code -/
  | ghostFun {Γ : Ctx} {B A : RT} {t s : LBTerm} {z : FVarId} {d : FunDecl .pure}
      {c : Code .pure} {As : List RT} :
      VForm T Γ s → funParams d ≠ List.nil → (funParams d).Nodup → As.length = (funParams d).length →
      (∀ p ∈ funParams d, Fresh C Γ s p) →
      CRel T L C ({ Γ with D := Γ.all, V := List.nil, J := List.nil }.pars (funParams d) As) A
        (mkApps s ((funParams d).map .fvar)) d.value →
      Fresh C Γ t z → CRel T L C (Γ.ghost z (arrs As A) s) B t c → CRel T L C Γ B t c
  | absurd {Γ : Ctx} {B : RT} {t : LBTerm} {c : Code .pure} : NoEval t → CRel T L C Γ B t c
  /-- Two equations give `x` different constructors. LCNF may have `cases x` below an alternative of `cases x`;
  one of the inner alternatives is never reached, and `t` need not show it. -/
  | clash {Γ : Ctx} {B : RT} {t : LBTerm} {c : Code .pure} {x : FVarId} {ind ind' : InductiveId} {i j : Nat}
      {as bs : List LBTerm} : (x, mkApps (.construct ind i List.nil) as) ∈ Γ.K →
      (x, mkApps (.construct ind' j List.nil) bs) ∈ Γ.K → i ≠ j → CRel T L C Γ B t c
  | ret {Γ : Ctx} {B : RT} {x : FVarId} : (x, B) ∈ Γ.D → CRel T L C Γ B (.fvar x) (.return x)
  /-- `Scoped Γ s` here, in `ghostLet` and in `func` (as in `ghost`): the new variable is not in `s`. For
  `pap` and `func` the term `s` is any term with `Evals`, and nothing else excludes it. -/
  | letv {Γ : Ctx} {B A : RT} {t s : LBTerm} {d : LetDecl .pure} {k : Code .pure} :
      LetR T L C Γ.D Γ t d.value A s → Scoped Γ s → Fresh C Γ t d.fvarId →
      CRel T L C (Γ.bind d.fvarId A s) B t k → CRel T L C Γ B t (.let d k)
  /-- A local function: the λ□ term `s`, whose application to the parameters is related
  to the body. `Evals T L Γ t s`, and not `VForm T Γ s`, as in `LetR.pap`: for
  `let q := if b then f else g`, LCNF has one local function with `cases b` in its body, and the λ□ term
  computes `ite b f g` before the call. -/
  | func {Γ : Ctx} {B A : RT} {t s : LBTerm} {d : FunDecl .pure} {k : Code .pure} {As : List RT}
      {hp : Purity.pure = Purity.pure} :
      Evals T L Γ t s → Scoped Γ s → funParams d ≠ List.nil → (funParams d).Nodup → As.length = (funParams d).length →
      (∀ p ∈ funParams d, Fresh C Γ s p) →
      CRel T L C ({ Γ with J := List.nil }.pars (funParams d) As) A
        (mkApps s ((funParams d).map .fvar)) d.value →
      Fresh C Γ t d.fvarId → CRel T L C (Γ.bind d.fvarId (arrs As A) s) B t k →
      CRel T L C Γ B t (.fun d k hp)
  /-- a join point: any λ□ term `tj` over its parameters -/
  | jp {Γ : Ctx} {B : RT} {t tj : LBTerm} {d : FunDecl .pure} {k : Code .pure} {As : List RT} :
      (funParams d).Nodup → As.length = (funParams d).length →
      (∀ p ∈ funParams d, Fresh C Γ t p) → Scoped (Γ.pars (funParams d) As) tj →
      CRel T L C (Γ.pars (funParams d) As) B tj d.value → Fresh C Γ t d.fvarId →
      hasFVar d.fvarId tj = false →
      CRel T L C { Γ with J := (d.fvarId, ⟨funParams d, As, tj⟩) :: Γ.J } B t k →
      CRel T L C Γ B t (.jp d k)
  | jmp {Γ : Ctx} {B : RT} {j : FVarId} {J : JP} {args : Array (Arg .pure)} {as : List LBTerm} :
      (j, J) ∈ Γ.J → ArgsR T Γ.D Γ as args.toList J.As →
      CRel T L C Γ B (fsub (J.ps.zip as) J.t) (.jmp j args)
  | casesNat {Γ : Ctx} {B : RT} {t : LBTerm} {cs : Cases .pure} {psz ps : List FVarId}
      {cz c' : Code .pure} {p : FVarId} :
      (cs.discr, RT.nat) ∈ Γ.D → altFor cs.alts.toList ``Nat.zero = some (psz, cz) →
      altFor cs.alts.toList ``Nat.succ = some (ps, c') → (ps = List.nil ∨ ps = List.cons p List.nil) →
      Fresh C Γ t p → CRel T L C (Γ.eqn cs.discr (.construct T.iid 0 List.nil)) B t cz →
      CRel T L C ((Γ.fields ps (List.cons p List.nil) (List.cons .nat List.nil)).eqn cs.discr
        (.app (.construct T.iid 1 List.nil) (.fvar p))) B t c' →
      CRel T L C Γ B t (.cases cs)
  /-- `cases` on data: for every constructor of the type, the same λ□ term with the equation of the
  discriminant -/
  | cases {Γ : Ctx} {B : RT} {t : LBTerm} {cs : Cases .pure} {bl : Block} {j : Nat}
      {ctors : List (Name × List RT)} {ps qs vs : Name → List FVarId} {code : Name → Code .pure}
      {np : Name → Nat} {ind : Name → InductiveId} {ci : Name → Nat} :
      (cs.discr, RT.mu bl j) ∈ Γ.D → bl[j]? = some ctors → (ctors.map (·.1)).Nodup →
      /- The parameters are `Fs.take (np n)`; one of type `erased` is `□`, for another there is a variable
      of the λ□ side (`vs n`, one name for each parameter; the names at erased ones are not used). -/
      (∀ n Fs, (n, Fs) ∈ ctors → altFor cs.alts.toList n = some (ps n, code n) ∧
        (ps n = List.nil ∨ ps n = qs n) ∧ np n + (qs n).length = Fs.length ∧ (vs n ++ qs n).Nodup ∧
        (vs n).length = np n ∧
        (∀ q ∈ vs n ++ qs n, Fresh C Γ t q) ∧ T.P.ctor? n = some (np n, (qs n).length) ∧
        T.cn (ind n) (ci n) = some n ∧
        ∀ ind' c, T.cn ind' c = some n → ind' = ind n ∧ c = ci n) →
      (∀ n Fs, (n, Fs) ∈ ctors → CRel T L C
        -- `fldTy` also at the parameters (`VRT` at the raw type `self k` is empty)
        ((({ Γ with V := parVars (vs n) ((Fs.take (np n)).map (fldTy bl)) ++ Γ.V } : Ctx).fields (ps n) (qs n)
            ((Fs.drop (np n)).map (fldTy bl))).eqn cs.discr
          (mkApps (.construct (ind n) (ci n) List.nil)
            (parTerms (vs n) ((Fs.take (np n)).map (fldTy bl)) ++ (qs n).map .fvar))) B t (code n)) →
      CRel T L C Γ B t (.cases cs)
  /-- A case distinction of the λ□ side only: for every constructor of the type of `x`, the same LCNF code. LCNF
  replaces `match x with | error e => error e | ok a => ok a` (`x >>= pure`) by `x`. -/
  | split {Γ : Ctx} {B : RT} {t : LBTerm} {c : Code .pure} {x : FVarId} {bl : Block} {j : Nat}
      {ctors : List (Name × List RT)} {qs vs : Name → List FVarId}
      {np : Name → Nat} {ind : Name → InductiveId} {ci : Name → Nat} :
      (x, RT.mu bl j) ∈ Γ.all → bl[j]? = some ctors → (ctors.map (·.1)).Nodup →
      (∀ n Fs, (n, Fs) ∈ ctors → np n + (qs n).length = Fs.length ∧ (vs n ++ qs n).Nodup ∧ (vs n).length = np n ∧
        (∀ q ∈ vs n ++ qs n, Fresh C Γ t q) ∧ T.P.ctor? n = some (np n, (qs n).length) ∧
        T.cn (ind n) (ci n) = some n ∧ ∀ ind' c, T.cn ind' c = some n → ind' = ind n ∧ c = ci n) →
      (∀ n Fs, (n, Fs) ∈ ctors → CRel T L C
        ((({ Γ with V := parVars (vs n) ((Fs.take (np n)).map (fldTy bl)) ++ Γ.V } : Ctx).fields List.nil (qs n)
            ((Fs.drop (np n)).map (fldTy bl))).eqn x
          (mkApps (.construct (ind n) (ci n) List.nil)
            (parTerms (vs n) ((Fs.take (np n)).map (fldTy bl)) ++ (qs n).map .fvar))) B t c) →
      CRel T L C Γ B t c
  /-- `cases` on an erased value -/
  | casesErased {Γ : Ctx} {B : RT} {t : LBTerm} {cs : Cases .pure} {ps : List FVarId}
      {code : Code .pure} : (cs.discr, RT.erased) ∈ Γ.D → onlyAlt cs.alts.toList = some (ps, code) →
      ps.Nodup → (∀ p ∈ ps, Fresh C Γ t p) →
      CRel T L C (Γ.pars ps (ps.map fun _ => .erased)) B t code → CRel T L C Γ B t (.cases cs)

/-! ## 4. Declarations -/

/-- The declaration of the entry `e`, with its code. -/
def HasCode (P : Prog) (e : Ent) (body : Code .pure) : Prop :=
  P.ctor? e.g = none ∧ ∃ d, P.decl? e.g = some d ∧ d.value = .code body ∧ declParams d = e.ps ∧
    e.ps.Nodup ∧ e.As.length = e.ps.length

/-- An entry whose term calls the fixpoint `defs` at member `i` on the arguments `tm` (the fixed
arguments of a specialisation, at any position, and parameters). -/
structure RecEnt where
  e : Ent
  i : Nat
  tm : List LBTerm

/-- **The entries of a program**, from the builtins `C0`: a declaration that is not recursive, or a
block of declarations against a block of fixpoints. In the bodies of a block the recursive
references are opened to variables `rs`, and only a call through such a variable is an entry: an
unfolding on the λ□ side stands behind every recursive call of LCNF. -/
inductive Ents (T : Tab) (L : List Lem) (C0 : List Ent) : List Ent → Prop
  | base : Ents T L C0 C0
  | decl {C : List Ent} {e : Ent} {body : Code .pure} {zs : List FVarId} : Ents T L C0 C → HasCode T.P e body →
      ScopedIn e.ps e.t → PreScoped e → PreNames e List.nil zs →
      CRel T L C ((Ctx.pars {} e.ps e.As).pre zs e.pre) e.B e.t body →
      Ents T L C0 (e :: C)
  | block {C : List Ent} {es : List RecEnt} {defs : List (@FixDef LBTerm)} {rs : List FVarId}
      {body : Name → Code .pure} : Ents T L C0 C → UHypsP defaultFlags T.lenv defs →
      (∀ d ∈ defs, ∀ y, hasFVar y d.body = false) → rs.length = defs.length → rs.Nodup →
      (∀ q ∈ es, HasCode T.P q.e (body q.e.g) ∧ (∀ r ∈ rs, r ∉ q.e.ps) ∧
        q.e.t = mkApps (.fix defs q.i) q.tm ∧ (∀ a ∈ q.tm, VForm T (Ctx.pars {} q.e.ps q.e.As) a) ∧
        PreScoped q.e ∧
        ∃ d zs, defs[q.i]? = some d ∧ d.principalArgIdx < q.tm.length ∧ PreNames q.e rs zs ∧
          CRel T L
            (es.map (fun q => { q.e with t := mkApps (.fvar (rs.getD q.i default)) q.tm }) ++ C)
            (({ Ctx.pars {} q.e.ps q.e.As with V := rs.map (·, .top) } : Ctx).pre zs q.e.pre) q.e.B
            (mkApps (substl (rs.reverse.map .fvar) d.body) q.tm) (body q.e.g)) →
      Ents T L C0 (es.map (·.e) ++ C)


end LcnfGen
