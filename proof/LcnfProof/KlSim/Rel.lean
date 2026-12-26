import LcnfProof.KlSim.Strict
import LcnfProof.Semantics
import LcnfProof.Total.RTy
import LM.Init.Numeral

/-!
# The relation between the kernel front's λ□ terms and LCNF code

The kernel front (`erasePure`, unary `Nat`) produces a λ□ term; the LCNF front reads the
compiler's LCNF code of the same constant. `ECode` relates the two **directly on λ□ terms** (not as
the relation `VCode` composed with the erasure: the source side of this simulation is λ□ evaluation
`LBEval`, and a relation on kernel `Expr`s would need, besides `VCode`, the erasure's simulation
in the direction from λ□ back to the kernel, which does not exist).

The λ□ term is opened at LCNF's variables: where LCNF binds a variable `x` (the fields of an
alternative), the kernel term's binder is instantiated with `.fvar x` (`substl`); where LCNF binds
an intermediate value `let x := v` that the kernel term has in place, the kernel term is
`fsub [(x, s)] t'` (the subterm `s` at the occurrence of `x` in `t'`). The run-time environment of
LCNF corresponds to a substitution `θ` of closed λ□ values for the free variables (`Inv`).

* `Tab`: the kernel front's environment `lenv`, the LCNF program `P`, the λ□ inductive of `Nat`
  (`iid`) and the correspondence of constructors (`cn ind c`: the LCNF name of constructor `c` of
  the λ□ inductive `ind`).
* `VRelE T v w`: the λ□ value `v` and the LCNF value `w` agree: `□` and an erased value, the unary
  numeral of `n` and `.nat n`, a constructor applied to related arguments (parameters included).
* `EArg`: an argument of a λ□ application and an LCNF argument: the same variable, or `□` and a
  non-variable argument (erased or a type).
* `EVal T D N s lv`: a `let` value of LCNF that is a value: `□`, a literal (the unary numeral), a
  constructor application. `N` lists the LCNF variables that hold numbers (needed by `Nat.succ`).
* `ECode T C N t c`: the relation on code. Rules: `ret` (`return x` / `x`), `letV` (a value),
  `letC` (a call of a declaration `g` whose λ□ counterpart is the constant `kn`, at a strict
  position of the kernel term; `(kn, g, b) ∈ C` names the call), `cases` (on a constructor of an
  inductive other than `Nat`), `casesNat` (on `Nat`), the head steps `unfold` (δ), `beta` and `zeta`, `reuse` (a call shared by
CSE), and
  `closedR` (a closed subterm at a strict position replaced by a closed term with the same
  values: instance literals and instance applications).
* Run-time types (`RTy`: `Nat`, `List`, `Prod`, erased): `T.ty x` is a type of the
  LCNF variable `x` of the code being related (`none`: no assumption), `T.tyd g x` that of a
  variable of the declaration `g`; a declaration's code is related under
  `{T with ty := T.tyd g}` (`KlSim/Decl.lean`). `TInv T D ρ`: each variable of `D` with a type holds a
  value of that type. The rules that bind a variable check its type (`LetTy` for a value, the
  callee's returns `retTyK` for a call, the discriminant's field types `RTy.fields` for the fields
  of `cases`), and a field of type `Nat` holds a number (`natF`). `CallOK` takes the types of the
  callee's typed parameters (`SigArgs`) and gives the type of every return of its code
  (`SigRes`). With `T.ty = fun _ => none` every type premise holds trivially.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof
open LcnfProof.Total (RTy HasTy)

/-- The two programs and the correspondence of their constructors. -/
structure Tab where
  /-- The kernel front's λ□ environment. -/
  lenv : GlobalDeclarations
  /-- The LCNF program. -/
  P : Prog
  /-- The λ□ inductive of `Nat`. -/
  iid : InductiveId
  /-- The LCNF name of constructor `c` of the λ□ inductive `ind`. -/
  cn : InductiveId → Nat → Option Name
  /-- A run-time type of an LCNF variable of the code being related (`none`: no assumption). -/
  ty : FVarId → Option RTy
  /-- The run-time types of the variables of each declaration (LCNF's variable names are local to
  a declaration). -/
  tyd : Name → FVarId → Option RTy

mutual
/-- A λ□ value and an LCNF value agree. -/
inductive VRelE (T : Tab) : LBTerm → Val → Prop
  | box : VRelE T .box .erased
  | zero : VRelE T (.construct T.iid 0 List.nil) (.nat 0)
  | succ {v : LBTerm} {n : Nat} : VRelE T v (.nat n) →
      VRelE T (.app (.construct T.iid 1 List.nil) v) (.nat (n + 1))
  | ctor {ind : InductiveId} {c : Nat} {name : Name} {np nf : Nat} {args : List LBTerm}
      {ws : List Val} {mdecl : MutualInductiveBody} {idecl : OneInductiveBody}
      {cdecl : ConstructorBody} :
      ind ≠ T.iid → T.cn ind c = some name → name ≠ ``Nat.zero → name ≠ ``Nat.succ →
      T.P.ctor? name = some (np, nf) → lookupCtor T.lenv ind c = some (mdecl, idecl, cdecl) →
      mdecl.npars = np → cdecl.nargs = nf → idecl.propositional = false →
      args.length = np + nf → VRelEL T args ws → (∀ a ∈ args.take np, a = .box) →
      VRelE T (mkApps (.construct ind c List.nil) args) (.ctor name ws)
/-- `VRelE` argument by argument. -/
inductive VRelEL (T : Tab) : List LBTerm → List Val → Prop
  | nil : VRelEL T List.nil List.nil
  | cons {v : LBTerm} {w : Val} {vs : List LBTerm} {ws : List Val} :
      VRelE T v w → VRelEL T vs ws → VRelEL T (v :: vs) (w :: ws)
end

/-- `Nat`'s constructors in both programs; in LCNF, `Nat.succ` is the builtin successor (as in
`progOfComps … |>.withSucc`). -/
def NatOK (T : Tab) : Prop :=
  ∃ m0 i0 c0 m1 i1 c1, lookupCtor T.lenv T.iid 0 = some (m0, i0, c0) ∧
    lookupCtor T.lenv T.iid 1 = some (m1, i1, c1) ∧ m0.npars = 0 ∧ m1.npars = 0 ∧
    c0.nargs = 0 ∧ c1.nargs = 1 ∧ i0.propositional = false ∧ i1.propositional = false ∧
    T.P.ctor? ``Nat.zero = some (0, 0) ∧ T.P.ctor? ``Nat.succ = none ∧ T.P.decl? ``Nat.succ = none ∧
    ∃ f, T.P.prim? ``Nat.succ = some (1, f) ∧ ∀ m, f [.nat m] = some (.nat (m + 1))

/-- An argument of a λ□ application and an LCNF argument. -/
inductive EArg (D : List FVarId) : LBTerm → Arg .pure → Prop
  | fvar {y : FVarId} : y ∈ D → EArg D (.fvar y) (.fvar y)
  | box {a : Arg .pure} : (∀ y, a ≠ .fvar y) → EArg D .box a

/-- A `let` value that is a value. The Boolean says that it is a number. -/
inductive EVal (T : Tab) (D N : List FVarId) : LBTerm → LetValue .pure → Bool → Prop
  | erased : EVal T D N .box .erased false
  | lit {n : Nat} : EVal T D N (LM.Init.numL T.iid n) (.lit (.nat n)) true
  | zero {us : List Level} : EVal T D N (.construct T.iid 0 List.nil) (.const ``Nat.zero us #[]) true
  | succ {us : List Level} {y : FVarId} : y ∈ N →
      EVal T D N (.app (.construct T.iid 1 List.nil) (.fvar y)) (.const ``Nat.succ us #[Arg.fvar y]) true
  | ctor {ind : InductiveId} {c : Nat} {name : Name} {np nf : Nat} {as : List LBTerm}
      {args : Array (Arg .pure)} {us : List Level} {mdecl : MutualInductiveBody}
      {idecl : OneInductiveBody} {cdecl : ConstructorBody} :
      ind ≠ T.iid → T.cn ind c = some name → name ≠ ``Nat.zero → name ≠ ``Nat.succ →
      T.P.ctor? name = some (np, nf) → lookupCtor T.lenv ind c = some (mdecl, idecl, cdecl) →
      mdecl.npars = np → cdecl.nargs = nf → idecl.propositional = false →
      as.length = np + nf → List.Forall₂ (EArg D) as args.toList → (∀ a ∈ as.take np, a = .box) →
      EVal T D N (mkApps (.construct ind c List.nil) as) (.const name us args) false

/-- The numeric variables after binding `x` (a number when `b`). -/
def bindN (N : List FVarId) (x : FVarId) (b : Bool) : List FVarId :=
  if b then x :: N else N.filter fun y => !(y == x)

/-- `x` is not free in the heads of the calls `C`. -/
def FreshC (C : List (LBTerm × Name × Bool × List Bool)) (x : FVarId) : Prop :=
  ∀ e ∈ C, hasFVar x e.1 = false

/-- An argument `a` of a β-redex of the kernel term that evaluates, under every substitution of
related values, to `w` (with the substitution applied): a variable of `D`, `□`, a λ, a unary
numeral, a constructor without arguments (`w = a`), or a constant whose body is one of these
without free variables (`w` its body; `Unit.unit` in the matchers). -/
inductive EArgV (T : Tab) (D : List FVarId) : LBTerm → LBTerm → Prop
  | fvar {y : FVarId} : y ∈ D → EArgV T D (.fvar y) (.fvar y)
  | box : EArgV T D .box .box
  | lambda {na : BinderName} {b : LBTerm} : EArgV T D (.lambda na b) (.lambda na b)
  | numL {n : Nat} : EArgV T D (LM.Init.numL T.iid n) (LM.Init.numL T.iid n)
  | ctor0 {ind : InductiveId} {c : Nat} : (lookupCtor T.lenv ind c).isSome = true →
      EArgV T D (.construct ind c List.nil) (.construct ind c List.nil)
  | const {kn : Kername} {cb : ConstantBody} {B : LBTerm} : lookupConst T.lenv kn = some cb →
      cb.cst_body = some B → (∀ x, hasFVar x B = false) → EArgV T D B B →
      EArgV T D (.const kn) B

/-- The known equations without those that mention `x` (rebound). -/
def dropK (K : List (FVarId × LBTerm)) (x : FVarId) : List (FVarId × LBTerm) :=
  K.filter fun e => !(e.1 == x) && !hasFVar x e.2

/-- `dropK` for each of `ps`. -/
def dropKs (K : List (FVarId × LBTerm)) (ps : List FVarId) : List (FVarId × LBTerm) :=
  ps.foldl dropK K

/-- The known equations in the alternative of constructor `c` of `cases x` with fields `ps`: when
the constructor has no field, `x` is the constructor applied to `□` for each parameter (`return x`
of LCNF against the constructor of λ□, `retK`); else the equations without the fields. -/
def altK (K : List (FVarId × LBTerm)) (x : FVarId) (ind : InductiveId) (pars c : Nat)
    (ps : List FVarId) : List (FVarId × LBTerm) :=
  if ps.isEmpty then (x, mkApps (.construct ind c List.nil) (List.replicate pars .box)) :: K
  else dropKs K ps

/-- The known equations after `let x := s`. -/
def addK (K : List (FVarId × LBTerm)) (x : FVarId) (s : LBTerm) : List (FVarId × LBTerm) :=
  if hasFVar x s then dropK K x else (x, s) :: dropK K x

/-! ## Run-time types -/

/-- `y` holds a value of type `u`: a variable of `D` of type `u`, or a number of `N`. -/
def TyVar (T : Tab) (D N : List FVarId) (y : FVarId) (u : RTy) : Prop :=
  y ∈ D ∧ (T.ty y = some u ∨ (u = .nat ∧ y ∈ N))

/-- A `let` value that is a value (`EVal`, a number when `b`) has type `t`: a number, `◾`, `List.nil`,
`List.cons` of typed variables, `Prod.mk` of typed variables. -/
def LetTy (T : Tab) (D N : List FVarId) (lv : LetValue .pure) (b : Bool) : RTy → Prop
  | .nat => b = true
  | .erased => lv = .erased
  | .list u => (∃ us args, lv = .const ``List.nil us args) ∨
      ∃ us args a h tl, lv = .const ``List.cons us args ∧
        args.toList = List.cons a (List.cons (.fvar h) (List.cons (.fvar tl) List.nil)) ∧
        TyVar T D N h u ∧ TyVar T D N tl (.list u)
  | .prod a b' => ∃ us args x y p q, lv = .const ``Prod.mk us args ∧
      args.toList = List.cons x (List.cons y (List.cons (.fvar p) (List.cons (.fvar q) List.nil))) ∧
      TyVar T D N p a ∧ TyVar T D N q b'

/-- The fields among `ps` of type `Nat`. -/
def natF (T : Tab) (ps : List FVarId) : List FVarId :=
  ps.filter fun p => T.ty p == some .nat

/-- The code of an alternative. -/
def altCode : Alt .pure → Code .pure
  | .alt _ _ code _ => code
  | .default code => code

/-- Every `return` of the code (fuel `f`) returns a variable of type `t` under the types `ty`. -/
def retTyK (ty : FVarId → Option RTy) : Nat → Code .pure → RTy → Bool
  | 0, _, _ => false
  | _ + 1, .return x, t => ty x == some t
  | f + 1, .let _ k, t => retTyK ty f k t
  | f + 1, .cases cs, t => cs.alts.toList.all fun a => retTyK ty f (altCode a) t
  | _ + 1, _, _ => false

/-- `y` holds one of the closed values `V`: a known equation `y = s0` whose every value, under a
closed substitution with unary numerals for the numeric variables `N` that satisfies the known
equations `K`, is in `V` (`V` the two values of `Bool` for a call of a builtin with a `Bool`
result; the projection of a variable with finitely many values). -/
def FinVarK (T : Tab) (N : List FVarId) (K : List (FVarId × LBTerm)) (y : FVarId)
    (V : List LBTerm) : Prop :=
  ∃ s0, (y, s0) ∈ K ∧ ∀ (θ : List (FVarId × LBTerm)) (r : LBTerm),
    (∀ x v, tfind θ x = some v → closedn 0 v = true) →
    (∀ x ∈ N, ∃ n, tfind θ x = some (LM.Init.numL T.iid n)) →
    (∀ z s, (z, s) ∈ K → ∃ v, tfind θ z = some v ∧ LBEval defaultFlags T.lenv (fsub θ s) v) →
    LBEval defaultFlags T.lenv (fsub θ s0) r → r ∈ V

/-- The relation on code. `C` lists the calls `(h, g, b, nb)`: the head `h` of the λ□ call (a
constant, or a free variable for a recursive reference) and the LCNF declaration `g` (whose
result is a number when `b`, and whose parameter `i` is a number when `nb[i]? = some true`).
`K` lists known equations `x = s` (from value `let`s, calls, and the alternatives of `cases` on
`Nat`): `return x` is related to `s` (`retK`; LCNF returns a variable whose value the kernel term
recomputes), and a strict occurrence of `s` may be replaced by `x` (`reuse`). -/
inductive ECode (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) :
    Bool → List FVarId → List FVarId → List (FVarId × LBTerm) → LBTerm → Code .pure → Prop
  | ret {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {x : FVarId} : x ∈ D →
      (R = true → x ∈ N) → ECode T C R D N K (.fvar x) (.return x)
  | retK {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {x : FVarId} {s : LBTerm} :
      (x, s) ∈ K → x ∈ D → (R = true → x ∈ N) → ECode T C R D N K s (.return x)
  | letV {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t t' s : LBTerm}
      {d : LetDecl .pure} {k : Code .pure} {b : Bool} :
      EVal T D N s d.value b → FreshC C d.fvarId →
      (∀ u, T.ty d.fvarId = some u → LetTy T D N d.value b u) →
      ECode T C R (d.fvarId :: D) (bindN N d.fvarId b) (addK K d.fvarId s) t' k →
      t = fsub (List.cons (d.fvarId, s) List.nil) t' → ECode T C R D N K t (.let d k)
  | letC {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t t' : LBTerm}
      {d : LetDecl .pure} {k : Code .pure} {h : LBTerm}
      {g : Name} {us : List Level} {as : List LBTerm} {args : Array (Arg .pure)} {b : Bool}
      {nb : List Bool} :
      d.value = .const g us args → (h, g, b, nb) ∈ C → List.Forall₂ (EArg D) as args.toList →
      as.length = nb.length →
      (∀ i : Nat, nb[i]? = some true → ∃ y, as[i]? = some (LBTerm.fvar y) ∧ y ∈ N) →
      FreshC C d.fvarId → StrictAt d.fvarId t' →
      (∀ u, T.ty d.fvarId = some u → (u = .nat ∧ b = true) ∨
        ∃ dg body f, T.P.decl? g = some dg ∧ dg.value = .code body ∧
          retTyK (T.tyd g) f body u = true) →
      (∀ dg, T.P.decl? g = some dg → ∀ (i : Nat) (p : FVarId) (u : RTy),
        (declParams dg)[i]? = some p → T.tyd g p = some u →
        ∃ y, args.toList[i]? = some (.fvar y) ∧ TyVar T D N y u) →
      ECode T C R (d.fvarId :: D) (bindN N d.fvarId b) (addK K d.fvarId (mkApps h as)) t' k →
      t = fsub (List.cons (d.fvarId, mkApps h as) List.nil) t' → ECode T C R D N K t (.let d k)
  | cases {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {ind : InductiveId}
      {pars : Nat} {brs : List (List BinderName × LBTerm)} {cs : Cases .pure} :
      cs.discr ∈ D → ind ≠ T.iid → indIsPropAndPars T.lenv ind = some (false, pars) →
      (∀ c br, brs[c]? = some br → ∃ name ps code, T.cn ind c = some name ∧
        altFor cs.alts.toList name = some (ps, code) ∧ ps.length = br.1.length ∧ ps.Nodup ∧
        (∀ p ∈ ps, hasFVar p br.2 = false) ∧ (∀ p ∈ ps, p ∉ N) ∧ (∀ p ∈ ps, FreshC C p) ∧
        (∀ (i : Nat) (p : FVarId) (u : RTy), ps[i]? = some p → T.ty p = some u →
          ∃ td fts, T.ty cs.discr = some td ∧ td.fields name = some (pars, fts) ∧
            fts[i]? = some u)) →
      (∀ c br name ps code, brs[c]? = some br → T.cn ind c = some name →
        altFor cs.alts.toList name = some (ps, code) →
        ECode T C R (ps ++ D) (natF T ps ++ N) (altK K cs.discr ind pars c ps)
          (substl (ps.map .fvar).reverse br.2) code) →
      ECode T C R D N K (.case (ind, pars) (.fvar cs.discr) brs) (.cases cs)
  /-- `cases` on `Nat`. In the alternative of zero (of the successor of `p`), the discriminant is
  `0` (`succ p`): a known equation, and the kernel term may have the discriminant in place of the
  numeral (`z = fsub [(discr, 0)] z0`). -/
  | casesNat {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {nz ns : List BinderName}
      {z z0 s s0 : LBTerm}
      {cs : Cases .pure} {psz : List FVarId} {cz : Code .pure} {p : FVarId} {cs' : Code .pure} :
      cs.discr ∈ D → altFor cs.alts.toList ``Nat.zero = some (psz, cz) →
      altFor cs.alts.toList ``Nat.succ = some (List.cons p List.nil, cs') → hasFVar p s = false →
      p ≠ cs.discr → FreshC C p → (∀ u, T.ty p = some u → u = .nat) →
      z = fsub (List.cons (cs.discr, .construct T.iid 0 List.nil) List.nil) z0 →
      substl (List.cons (.fvar p) List.nil) s =
        fsub (List.cons (cs.discr, .app (.construct T.iid 1 List.nil) (.fvar p)) List.nil) s0 →
      ECode T C R D N ((cs.discr, .construct T.iid 0 List.nil) :: K) z0 cz →
      ECode T C R (p :: D) (p :: N)
        ((cs.discr, .app (.construct T.iid 1 List.nil) (.fvar p)) :: dropK K p) s0 cs' →
      ECode T C R D N K (.case (T.iid, 0) (.fvar cs.discr) (List.cons (nz, z) (List.cons (ns, s) List.nil))) (.cases cs)
  /-- A projection of LCNF against a λ□ `case` with one branch on an inductive other than `Nat`
  (`if` on `Decidable`: LCNF projects the field `decide`, λ□ matches `Decidable.intro`). The λ□
  fields are bound to the variables `ps`; the projected field `i` is the LCNF variable, the others
  are not variables of `D` or `N`. -/
  | caseProj {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {ind : InductiveId}
      {pars : Nat} {ns : List BinderName} {br : LBTerm} {d : LetDecl .pure} {k : Code .pure}
      {tn : Name} {i : Nat} {x : FVarId} {hp : Purity.pure = Purity.pure} {name : Name} {np nf : Nat}
      {ps : List FVarId} :
      d.value = .proj tn i x hp → x ∈ D → ind ≠ T.iid → indIsPropAndPars T.lenv ind = some (false, pars) →
      T.cn ind 0 = some name → T.P.ctor? name = some (np, nf) → ps.length = ns.length → ps.Nodup →
      ps[i]? = some d.fvarId → (∀ p ∈ ps, hasFVar p br = false) → (∀ p ∈ ps, FreshC C p) →
      (∀ p ∈ ps, p ≠ d.fvarId → p ∉ D ∧ p ∉ N) → T.ty d.fvarId = none →
      ECode T C R (d.fvarId :: D) (bindN N d.fvarId false) (dropKs K ps)
        (substl (ps.map .fvar).reverse br) k →
      ECode T C R D N K (.case (ind, pars) (.fvar x) (List.cons (ns, br) List.nil)) (.let d k)
  /-- A projection of LCNF against a λ□ subterm `s` at a strict position that evaluates as the
  projection `p` of the value of `x` (`proj p x`, or a projection function such as
  `Decidable.decide □ x`; the check decides the premise). -/
  | letProj {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t t' s : LBTerm}
      {d : LetDecl .pure} {k : Code .pure} {tn : Name} {i : Nat} {x : FVarId}
      {hp : Purity.pure = Purity.pure} {p : ProjectionInfo} :
      d.value = .proj tn i x hp → x ∈ D → p.fieldIdx = i → p.indType ≠ T.iid →
      (∀ pr n, indIsPropAndPars T.lenv p.indType = some (pr, n) → pr = false) →
      (∀ (θ : List (FVarId × LBTerm)) (v r : LBTerm), tfind θ x = some v → closedn 0 v = true →
        (∀ v', LBEval defaultFlags T.lenv v v' → v' = v) →
        LBEval defaultFlags T.lenv (fsub θ s) r → LBEval defaultFlags T.lenv (.proj p v) r) →
      FreshC C d.fvarId → StrictAt d.fvarId t' → T.ty d.fvarId = none →
      ECode T C R (d.fvarId :: D) (bindN N d.fvarId false) (addK K d.fvarId s) t' k →
      t = fsub (List.cons (d.fvarId, s) List.nil) t' → ECode T C R D N K t (.let d k)
  /-- A `case` applied to closed values (`ite`, `dite`: `(case c [λ_. e, λ_. t]) □`) against the
  `case` whose branches are applied to them. -/
  | caseApp {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {ip : InductiveId × Nat}
      {dt : LBTerm} {brs : List (List BinderName × LBTerm)} {as : List LBTerm} {c : Code .pure} :
      (∀ a ∈ as, closedn 0 a = true ∧ ∀ x, hasFVar x a = false) →
      (∀ pr n, indIsPropAndPars T.lenv ip.1 = some (pr, n) → pr = false) →
      ECode T C R D N K (.case ip dt (brs.map fun b => (b.1, mkApps b.2 as))) c →
      ECode T C R D N K (mkApps (.case ip dt brs) as) c
  /-- δ: a constant of the kernel front's environment (a matcher, an auxiliary definition)
  applied to arguments, unfolded to its closed body. -/
  | unfold {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {kn : Kername}
      {cb : ConstantBody} {B : LBTerm} {as : List LBTerm} {c : Code .pure} :
      lookupConst T.lenv kn = some cb → cb.cst_body = some B → (∀ x, hasFVar x B = false) →
      ECode T C R D N K (mkApps B as) c → ECode T C R D N K (mkApps (.const kn) as) c
  /-- A closed subterm `s` at a strict position replaced by a closed term `s'` with the same values
  (an instance application such as `OfNat.ofNat □ n (instOfNatNat n)` or `HAdd.hAdd □ □ □ inst` by
  its value). -/
  | closedR {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t t' s s' : LBTerm}
      {x : FVarId} {c : Code .pure} :
      (∀ y, hasFVar y s = false) → (∀ y, hasFVar y s' = false) →
      (∀ v, LBEval defaultFlags T.lenv s v → LBEval defaultFlags T.lenv s' v) → StrictAt x t' →
      ECode T C R D N K (fsub (List.cons (x, s') List.nil) t') c →
      t = fsub (List.cons (x, s) List.nil) t' → ECode T C R D N K t c
  /-- A known equation `x = s` (a call bound earlier by `letC`, shared by CSE): an occurrence of
  `s` at a strict position of the kernel term is replaced by `x`. -/
  | reuse {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t t' s : LBTerm}
      {x y : FVarId} {c : Code .pure} :
      (x, s) ∈ K → x ∈ D → StrictAt y t' →
      ECode T C R D N K (fsub (List.cons (y, .fvar x) List.nil) t') c →
      t = fsub (List.cons (y, s) List.nil) t' → ECode T C R D N K t c
  /-- ζ at the head (a kernel `let`), with a bound value that is a value. -/
  | zeta {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {na : BinderName}
      {b a w : LBTerm} {as : List LBTerm} {c : Code .pure} :
      EArgV T D a w → ECode T C R D N K (mkApps (csubst w 0 b) as) c →
      ECode T C R D N K (mkApps (.letIn na a b) as) c
  /-- β at the head, with an argument that is a value. -/
  | beta {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {na : BinderName}
      {b a w : LBTerm} {as : List LBTerm} {c : Code .pure} :
      EArgV T D a w → ECode T C R D N K (mkApps (csubst w 0 b) as) c →
      ECode T C R D N K (mkApps (.app (.lambda na b) a) as) c
  /-- β at the head with an argument that is not a value (call by value evaluates it first): the
  argument's value is bound to a variable `z` of the substitution only (not of LCNF's environment:
  `z ∉ D`), with the known equation `z = a`. LCNF computes the argument later (after inlining the
  callee) or not at all; `unK` puts `a` back at a strict position. -/
  | betaK {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {na : BinderName}
      {b a : LBTerm} {as : List LBTerm} {c : Code .pure} {z : FVarId} :
      LenvClosed T.lenv → closedn 0 a = true → z ∉ D → z ∉ N → hasFVar z a = false →
      hasFVar z b = false → (∀ a' ∈ as, hasFVar z a' = false) → FreshC C z →
      ECode T C R D N (addK K z a) (mkApps (csubst (.fvar z) 0 b) as) c →
      ECode T C R D N K (mkApps (.app (.lambda na b) a) as) c
  /-- A known equation `z = s` used backwards: the variable `z` at a strict position of the
  kernel term is replaced by `s` (the reverse of `reuse`; LCNF computes `s` here). -/
  | unK {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t t' s : LBTerm}
      {y z : FVarId} {c : Code .pure} :
      (z, s) ∈ K → StrictAt y t' →
      ECode T C R D N K (fsub (List.cons (y, s) List.nil) t') c →
      t = fsub (List.cons (y, .fvar z) List.nil) t' → ECode T C R D N K t c
  /-- A subterm `s` at a strict position that stands for the variable `y` (the discriminant
  `Decidable.decide □ (instDecidableEqBool y true)` of `if y then …` against LCNF's `cases y`): `y`
  holds one of the values `V` (`FinVarK`), `s` with `y` set to each of them evaluates to it, and
  `s` has no other free variable. The occurrence of `s` is replaced by `y`. -/
  | caseB {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t t' s : LBTerm}
      {x y : FVarId} {V : List LBTerm} {c : Code .pure} :
      FinVarK T N K y V → (∀ z, z ≠ y → hasFVar z s = false) →
      (∀ v ∈ V, LBEval defaultFlags T.lenv (fsub (List.cons (y, v) List.nil) s) v) →
      StrictAt x t' → ECode T C R D N K (fsub (List.cons (x, .fvar y) List.nil) t') c →
      t = fsub (List.cons (x, s) List.nil) t' → ECode T C R D N K t c
  /-- ι: a `case` on a closed constructor value `d` (it evaluates to itself only) reduces
  to the branch of its constructor. -/
  | iotaC {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {ind : InductiveId}
      {pars c0 : Nat} {d : LBTerm} {args : List LBTerm} {brs : List (List BinderName × LBTerm)}
      {br : List BinderName × LBTerm} {c : Code .pure} :
      d = mkApps (.construct ind c0 List.nil) args → (∀ x, hasFVar x d = false) →
      (∀ a ∈ args, ∀ x, hasFVar x a = false) →
      (∀ r, LBEval defaultFlags T.lenv d r → r = d) →
      (∀ pr n, indIsPropAndPars T.lenv ind = some (pr, n) → pr = false) →
      brs[c0]? = some br → ECode T C R D N K (iotaRed pars args br) c →
      ECode T C R D N K (.case (ind, pars) d brs) c
  /-- A case split on a variable with finitely many values: LCNF's `cases y` where `y`
  holds one of the closed constructor values `V` (`FinVarK`; the values of `Bool`); for each value,
  the kernel term with `y` set to it is related to the LCNF alternative of its constructor (no
  field), with the known equation `y = v` (`if !y then …`: the discriminant becomes closed). -/
  | caseV {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm}
      {cs : Cases .pure} {V : List LBTerm} :
      cs.discr ∈ D → FinVarK T N K cs.discr V →
      (∀ v ∈ V, ∃ ind c name code, v = .construct ind c List.nil ∧ ind ≠ T.iid ∧
        T.cn ind c = some name ∧ altFor cs.alts.toList name = some (List.nil, code)) →
      (∀ v ind c name code, v ∈ V → v = .construct ind c List.nil → T.cn ind c = some name →
        altFor cs.alts.toList name = some (List.nil, code) →
        ECode T C R D N ((cs.discr, v) :: K) (fsub (List.cons (cs.discr, v) List.nil) t) code) →
      ECode T C R D N K t (.cases cs)
  /-- A strict subterm bound to a variable of the substitution only: as `betaK`, for a
  subterm `s` at a strict position (a call that LCNF does not compute in this alternative: the
  right operand of `&&` after `false`); its value is bound to `z ∉ D` with the known equation
  `z = s`. -/
  | ghostS {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t t' s : LBTerm}
      {x z : FVarId} {c : Code .pure} :
      LenvClosed T.lenv → closedn 0 s = true → z ∉ D → z ∉ N → hasFVar z s = false →
      hasFVar z t' = false → z ≠ x → FreshC C z → StrictAt x t' →
      ECode T C R D N (addK K z s) (fsub (List.cons (x, .fvar z) List.nil) t') c →
      t = fsub (List.cons (x, s) List.nil) t' → ECode T C R D N K t c
  /-- A strict subterm `s` whose only free variable `y` holds one of the values `V` (`FinVarK`), and
  whose value is the same closed `u` for each of them (as in `false && z`), replaced by `u`. -/
  | caseC {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t t' s u : LBTerm}
      {x y : FVarId} {V : List LBTerm} {c : Code .pure} :
      FinVarK T N K y V → (∀ z, z ≠ y → hasFVar z s = false) → (∀ z, hasFVar z u = false) →
      (∀ v ∈ V, LBEval defaultFlags T.lenv (fsub (List.cons (y, v) List.nil) s) u) →
      StrictAt x t' → ECode T C R D N K (fsub (List.cons (x, u) List.nil) t') c →
      t = fsub (List.cons (x, s) List.nil) t' → ECode T C R D N K t c
  /-- β at a strict position, with an argument that is a value (`EArgV`): the value of a
  closed instance application (`BEq.beq □ (instBEqOfDecidableEq □ inst)`, a λ) applied to the
  operands of `==`. -/
  | betaS {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t t' : LBTerm}
      {na : BinderName} {b a w : LBTerm} {x : FVarId} {c : Code .pure} :
      EArgV T D a w → StrictAt x t' →
      ECode T C R D N K (fsub (List.cons (x, csubst w 0 b) List.nil) t') c →
      t = fsub (List.cons (x, .app (.lambda na b) a) List.nil) t' → ECode T C R D N K t c
  /-- A `case` at a strict position moved out of its context (LCNF floats the context
  `E` into the alternatives of `cases`: `(if c then 1 else 0) + n` becomes `cases c` with `+ n` in
  both alternatives): `E[case s brs]` is related as `case s [E[b_i]]`. The branches bind no
  field (the `case` on `Bool`); λ□'s evaluation is big-step and deterministic, so both evaluate
  `s` and then `E` at the value of the branch (`strict_eval`). -/
  | caseFloat {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t' : LBTerm}
      {x : FVarId} {ip : InductiveId × Nat} {s : LBTerm} {brs : List (List BinderName × LBTerm)}
      {c : Code .pure} :
      StrictAt x t' → (∀ br ∈ brs, br.1 = List.nil) →
      ECode T C R D N K
        (.case ip s (brs.map fun br => (br.1, fsub (List.cons (x, br.2) List.nil) t'))) c →
      ECode T C R D N K (fsub (List.cons (x, .case ip s brs) List.nil) t') c
  /-- `caseFloat` for branches that bind fields: the context `E = t'` is closed, so the
  fields substituted into a branch commute with it (`substl_fsub_strict`). -/
  | caseFloatF {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t' : LBTerm}
      {x : FVarId} {ip : InductiveId × Nat} {s : LBTerm} {brs : List (List BinderName × LBTerm)}
      {c : Code .pure} :
      StrictAt x t' → closedn 0 t' = true →
      ECode T C R D N K
        (.case ip s (brs.map fun br => (br.1, fsub (List.cons (x, br.2) List.nil) t'))) c →
      ECode T C R D N K (fsub (List.cons (x, .case ip s brs) List.nil) t') c
  /-- A strict subterm `s` replaced by `s'` that has every value of `s` under each closed
  substitution with unary numerals at `N` that satisfies the known equations `K` (the
  semantic premise is decided by a check per instance: `Nat.add 0 y` by `y`;
  `Decidable.decide □ y` by the projection of `y`). -/
  | replS {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t t' s s' : LBTerm}
      {x : FVarId} {c : Code .pure} :
      (∀ (θ : List (FVarId × LBTerm)) (r : LBTerm),
        (∀ y v, tfind θ y = some v → closedn 0 v = true) →
        (∀ y ∈ N, ∃ n, tfind θ y = some (LM.Init.numL T.iid n)) →
        (∀ y s0, (y, s0) ∈ K → ∃ v, tfind θ y = some v ∧
          LBEval defaultFlags T.lenv (fsub θ s0) v) →
        LBEval defaultFlags T.lenv (fsub θ s) r → LBEval defaultFlags T.lenv (fsub θ s') r) →
      StrictAt x t' → ECode T C R D N K (fsub (List.cons (x, s') List.nil) t') c →
      t = fsub (List.cons (x, s) List.nil) t' → ECode T C R D N K t c

/-- The known equations hold under `θ`: `x` stands for a value of `s`. -/
def KInv (T : Tab) (K : List (FVarId × LBTerm)) (θ : List (FVarId × LBTerm)) : Prop :=
  ∀ x s, (x, s) ∈ K → ∃ v, tfind θ x = some v ∧ LBEval defaultFlags T.lenv (fsub θ s) v

/-- The substitution corresponds to the run-time environment: each variable of `θ` stands for a
λ□ value related to its LCNF value, and each variable of `N` holds a number. -/
def Inv (T : Tab) (D N : List FVarId) (θ : List (FVarId × LBTerm)) (ρ : Env) : Prop :=
  (∀ x ∈ D, ∃ v w, tfind θ x = some v ∧ ρ.find? x = some w ∧ VRelE T v w) ∧
  (∀ x ∈ N, ∃ n v, tfind θ x = some v ∧ ρ.find? x = some (.nat n) ∧ VRelE T v (.nat n))

/-- The typed variables of `D` hold values of their types. -/
def TInv (T : Tab) (D : List FVarId) (ρ : Env) : Prop :=
  ∀ x ∈ D, ∀ u, T.ty x = some u → ∃ w, ρ.find? x = some w ∧ HasTy u w

/-- The arguments `ws` of a call of `g` have the types of `g`'s typed parameters. -/
def SigArgs (T : Tab) (g : Name) (ws : List Val) : Prop :=
  ∀ d, T.P.decl? g = some d → ∀ (i : Nat) (p : FVarId) (u : RTy) (w : Val),
    (declParams d)[i]? = some p → T.tyd g p = some u → ws[i]? = some w → HasTy u w

/-- The result `w` of a call of `g` has every type `u` of all the returns of `g`'s code. -/
def SigRes (T : Tab) (g : Name) (w : Val) : Prop :=
  ∀ d body f u, T.P.decl? g = some d → d.value = .code body → retTyK (T.tyd g) f body u = true →
    HasTy u w

/-- A call is simulated: if the closed λ□ head `hd` applied to the values `as` evaluates to `v`,
the LCNF call of `g` on related values (of the types of `g`'s typed parameters) returns a related
value (a number when `b`, of the type of `g`'s returns). -/
def CallOK (T : Tab) (hd : LBTerm) (g : Name) (b : Bool) (nb : List Bool) : Prop :=
  ∀ (ρ : Env) (us : List Level) (args : Array (Arg .pure)) (as : List LBTerm) (ws : List Val)
    (v : LBTerm), argVals ρ args = .ok ws → VRelEL T as ws → as.length = nb.length →
    (∀ i : Nat, nb[i]? = some true → ∃ m, ws[i]? = some (Val.nat m)) →
    LBEval defaultFlags T.lenv (mkApps hd as) v → SigArgs T g ws →
    ∃ n w, evalLet T.P n ρ (.const g us args) = .ok w ∧ VRelE T v w ∧
      (b = true → ∃ m, w = .nat m) ∧ SigRes T g w

end LcnfProof.KlSim
