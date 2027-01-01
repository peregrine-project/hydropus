import Hydropus.Univ.PartialRawCert
import Hydropus.Univ.PartialIs
import Hydropus.Univ.PartialWriterSearch
import NaturalModel.Er.Gen.MachAccTest

/-!
# A program that writes the certificates of a compiled program

It writes the trees of `PartialTreeCert.lean` with their certificates. **Nothing is proved about it**: `JCert.ok` checks its output, and `cert_is`
holds for each such program. Only tests import this file. `reportE` prints a certificate as numbers, in the format of `PartialRawCert.lean`, with the
levels as they are written, since the kernel compares them so.
-/

set_option autoImplicit false
set_option Elab.async false

open Metalean EraseProof
open Pm.NaturalModel.E4.Gen
open _root_.NaturalModel.Struct3 (ν0 headPos)
open _root_.NaturalModel.Struct3.EmitTLP (lbEqB)
open _root_.NaturalModel.Struct3.Anon (an mapLenvA)
open _root_.NaturalModel.E4.Gen (Cx Lab At wkF fieldIndex fieldNode)
open EraseProof.Test.NVL (mN nSig)

namespace Pm.Metalean.StructSemantics.Cert.Gen

variable {ζ : Sigs} {E : Env ζ}

def pj {n : ℕ} (Γ : HC ζ 0 n) (a b t : Expr ζ 0 n) : ℕ := (jdH Γ ⟨Γ.Γ, a, b, t⟩).toNat

def spine : LBTerm → List LBTerm → LBTerm × List LBTerm
  | .app f a, as => spine f (a :: as)
  | t, as => (t, as)

def sameTm {n : ℕ} (a b : Expr ζ 0 n) : Bool := (force a).2 == (force b).2

/-- One step of reduction at the head, or one unfolding. -/
def red1 {n : ℕ} (Γ : HC ζ 0 n) (a : Expr ζ 0 n) : G E 0 (Option (Expr ζ 0 n)) := do
  match a with
  | .sort _ | .forallE _ _ | .lam _ _ | .ind .. | .ctor .. | .var _ => return none
  | _ => match ← stepCore Γ a with
    | some b => return some b
    | none => if (headDef a).isSome then delta Γ a else return none

/-- `a ≡ b : t`, where `a` is unfolded until it has the constant at the head of `b`. The search would unfold the newer of the two constants, and so
the one of `b` too early. -/
def toward {n : ℕ} (Γ : HC ζ 0 n) (a b t : Expr ζ 0 n) : G E 0 Unit := do
  let c ← whnfCore Γ b
  let some k := headDef c | eqAt Γ a b t
  let a' ← loop Γ a (mixL [77, hash k]) fun a => if headDef a = some k then return none else red1 Γ a
  castJ Γ a a' (← infer Γ a) t
  castJ Γ b c (← infer Γ b) t
  sy Γ b c t
  eqAt Γ a' c t
  tr Γ a a' c t
  tr Γ a c b t

/-- The places for `T` as an arity. -/
partial def arity {n : ℕ} (Γ : HC ζ 0 n) (T : Expr ζ 0 n) : G E 0 (Expr ζ 0 n × List ℕ) := do
  match ← whnf Γ T with
  | .sort l => return (.sort l, [])
  | .forallE A B => do
    let l ← sortOf Γ A
    let (B', is) ← arity (Γ.snoc A) B
    return (.forallE A B', pj Γ A A (.sort l) :: is)
  | _ => throw "no arity"

def hcOf : {a b : ℕ} → (h : a = 0) → Ctx ζ 0 a b → HC ζ 0 b
  | _, _, h, .nil => by subst h; exact .nil
  | _, _, h, .snoc Γ t => (hcOf h Γ).snoc t

/-! ### Recursion -/

/-- The function and the arguments of a term. -/
def spE {m : ℕ} : Expr ζ 0 m → List (Expr ζ 0 m) → Expr ζ 0 m × List (Expr ζ 0 m)
  | .app f a, as => spE f (a :: as)
  | e, as => (e, as)

/-! ### Values by the recursion equations -/

/-- `a ≡ b` for functions, from the equation of their bodies. -/
partial def eqnJ {n : ℕ} (Γ : HC ζ 0 n) (a b : Expr ζ 0 n) : G E 0 Unit := do
  let T ← infer Γ a
  match a, b with
  | .lam A a', .lam B b' =>
    unless sameTm A B do throw "an equation with two domains"
    eqnJ (Γ.snoc A) a' b'
    castJ Γ a b (← rule Γ a b) T
  | a, b => do check Γ b T; toward Γ a b T

/-- The values of the variables of the pattern `p`, by position, for which it is `v`. -/
partial def pat {m : ℕ} (p : Expr ζ 0 m) (v : Expr ζ 0 0) (σ : Std.HashMap ℕ (Expr ζ 0 0)) : Option (Std.HashMap ℕ (Expr ζ 0 0)) :=
  match p, v with
  | .lam _ p, v => pat p v σ
  | .var i, v => some (σ.insert i.val v)
  | .const η _, .const η' _ => if η.position = η'.position then some σ else none
  | .app f a, .app f' a' => (pat f f' σ).bind (pat a a')
  | .ctor η s c _ _ fs rs, .ctor η' s' c' _ _ fs' rs' =>
    if η.position = η'.position ∧ s.val = s'.val ∧ c.val = c'.val then
      ((List.ofFn fs ++ List.ofFn rs).zip (List.ofFn fs' ++ List.ofFn rs')).foldlM (fun σ x => pat x.1 x.2 σ) σ
    else none
  | _, _ => none

/-- **The value of a closed term**, with `e ≡ v`. The arguments of a function with equations `eqs` are evaluated first. An equation is derived once,
with variables; each use of it takes an application and `β`, where the search would unfold the recursion again. -/
partial def value (eqs : List (Expr ζ 0 0 × Expr ζ 0 0)) (e : Expr ζ 0 0) : G E 0 (Expr ζ 0 0) := do
  let T ← infer .nil e
  -- from `e ≡ x : t` to the value of `x`
  let next (x t : Expr ζ 0 0) : G E 0 (Expr ζ 0 0) := do
    castJ .nil e x t T
    let v ← value eqs x
    castJ .nil x v (← infer .nil x) T
    tr .nil e x v T
    return v
  let cong (x : Expr ζ 0 0) : G E 0 (Option (Expr ζ 0 0)) := do if sameTm e x then return none else some <$> next x (← rule .nil e x)
  match e with
  | .ctor (ι := ι) η s c ls ps fs rs =>
    let ys ← (List.ofFn fs ++ List.ofFn rs).mapM (value eqs)
    return (← cong (.ctor η s c ls ps (fun i => ys.getD i.val .prop) fun i => ys.getD ((ι.ctors s c).nfields + i.val) .prop)).getD e
  | .recr (ι := ι) η s ls l ps ms cs is x =>
    if ι.nctors s ≠ 1 then
      if let some v ← cong (.recr η s ls l ps ms cs is (← value eqs x)) then return v
  | _ =>
    let (f, as) := spE e .nil
    if let .const η _ := f then
      let of (p : Expr ζ 0 0) : Bool := headDef (body p) = some η.position
      if eqs.any fun q => of q.1 then
        if let some v ← cong ((← as.mapM (value eqs)).foldl .app f) then return v
        for (a, b) in eqs do
          if let some σ := if of a then pat a e {} else none then
            let vs := (List.range σ.size).map fun i => σ.getD i .prop
            eqnJ .nil a b
            let (x, y) := (vs.foldl .app a, vs.foldl .app b)
            let t ← infer .nil x
            unless vs.isEmpty do castJ .nil x y (← rule .nil x y) t
            let (x', y') := (← betas vs.length x, ← betas vs.length y)
            unless sameTm x' e do throw "an equation at other arguments"
            castJ .nil y y' (← infer .nil y) t
            sy .nil x e t
            tr .nil e x y t
            tr .nil e y y' t
            return ← next y' t
  match ← red1 .nil e with
  | some x => next x T
  | none => return e
where
  body {m : ℕ} : Expr ζ 0 m → Expr ζ 0 0
    | .lam _ e => body e
    | .app f _ => body f
    | .const η ls => .const η ls
    | _ => .prop
  /-- `β` for a function at `k` arguments, with `x ≡ y : infer x`. The first step is for all arguments but the last. -/
  betas (k : ℕ) (x : Expr ζ 0 0) : G E 0 (Expr ζ 0 0) := do
    let t ← infer .nil x
    let mut y := x
    for _ in [0:min k 2] do
      let some z ← stepCore .nil y | throw "no step"
      castJ .nil y z (← infer .nil y) t
      tr .nil x y z t
      y := z
    return y

/-- `e` in the scope of the source, if each variable of `e` is the value of one there. -/
def upTm {m n : ℕ} (C : Cx ζ (Lab ζ) m n) (e : Expr ζ 0 n) : G E 0 (Expr ζ 0 m) := do
  let σ : Subst ζ 0 n m := fun w => (((List.finRange m).find? fun v => sameTm (C.s v) (.var w)).map .var).getD .prop
  let e' := e.subst σ
  unless sameTm (e'.subst C.s) e do throw "a term that is not in the scope of the source"
  return e'

/-- A term with the erasure `t`: variables, kept constants without levels, constructors, and closed parts by their values. `T` is the type, from
which the parameters of a constructor are read. A closed part may be an operation as a function: the arguments of `HAdd.hAdd □ □ □ i` are no
values, so there is no step of reduction, but `HAdd.hAdd □ □ □ i` has a value. -/
partial def rb (r : Rd ζ) {m n : ℕ} (C : Cx ζ (Lab ζ) m n) (Γ : HC ζ 0 n) (t : LBTerm) (T : Option (Expr ζ 0 n)) : G E 0 (Expr ζ 0 m) := do
  let (f, as) := spine t .nil
  match f with
  | .bvar i => if h : m - 1 - i < m then return ← app (.var ⟨m - 1 - i, h⟩) as
  | .const kn =>
    if let some c := r.S.find? fun c => toKername c.1 == kn then
      if let some θ := cst0 r.B c.1 then return ← app (.const θ.2 Fin.elim0) as
  | .construct ind tag .nil =>
    for ci in r.P do
      let some (.ctor (ι := ι) η s k _) := r.B ci.name | continue
      let some nm := ctorAt? r true ci.name (headPos η) s.val k.val | continue
      unless nm.ind == ind && nm.tag == tag && as.length = nm.npars + nm.order.length do continue
      let (ls, ps) ← if ι.nparams = 0 && ι.nlevels = 0 then pure (.nil, .nil) else do
        let some T := T | throw "a constructor with parameters of an unknown type"
        let .ind _ _ ls ps _ := ← whnf Γ T | throw "a constructor of another type"
        pure (List.ofFn ls, List.ofFn ps)
      let ls : Fin ι.nlevels → Level 0 := fun i => ls.getD i.val .zero
      let ps : Fin ι.nparams → Expr ζ 0 n := fun i => ps.getD i.val .prop
      let D := (E.get η).block.ctors s k
      let mut fs : Array (Expr ζ 0 m) := #[]
      for f in List.finRange (ι.ctors s k).nfields do
        let A := D.ordinaryFieldExpr ls ps (fun i => (fs.getD i.val .prop).subst C.s) f
        fs := fs.push (← rb r C Γ (as.getD (nm.npars + nm.order.idxOf f.val) .box) (some A))
      let fds := fun i : Fin (ι.ctors s k).nfields => fs.getD i.val .prop
      let rs ← (List.finRange (ι.ctors s k).nrecFields).mapM fun f =>
        rb r C Γ (as.getD (nm.npars + nm.order.idxOf ((ι.ctors s k).nfields + f.val)) .box)
          (some (D.recursiveFieldExpr η ls ps (fun i => (fds i).subst C.s) f))
      let qs ← (List.ofFn ps).mapM (upTm C)
      return .ctor η s k ls (fun p => qs.getD p.val .prop) fds fun f => rs.getD f.val .prop
  | _ => pure ()
  for k in (List.range (as.length + 1)).reverse do
    let p := mkApps f (as.take k)
    if closedn 0 p then
      if let some v := LcnfProof.PassB.N.evalS R0 400 (mapLenvA r.lu) p then
        if lbEqB v p then throw "a value that is not read"
        let g ← match v with
          | .lambda _ (.lambda _ b) => do
            let some (.ind η s) := r.B ``Nat | throw "Nat"
            let N {n : ℕ} : Expr ζ 0 n := .ind η s (fun _ => .zero) (fun _ => .prop) fun _ => .prop
            pure (.lam N (.lam N (← rb r ((C.ext N).ext N) ((Γ.snoc N).snoc N) b none)))
          | v => rb r C Γ v (if k = as.length then T else none)
        return ← app g (as.drop k)
  throw "no term"
where app (f : Expr ζ 0 m) (as : List LBTerm) : G E 0 (Expr ζ 0 m) := as.foldlM (fun f a => do
  let g := f.subst C.s
  let (A, _) ← asPi Γ g (← infer Γ g)
  return .app f (← rb r C Γ a (some A))) f

/-- `k` definitions `tv i` with their types around `b`. -/
def letsE {m : ℕ} (tv : ℕ → Expr ζ 0 m × Expr ζ 0 m) : (k : ℕ) → Expr ζ 0 (m + k) → Expr ζ 0 m
  | 0, b => b
  | k + 1, b => letsE tv k (.letE ((tv k).1.wkN k) ((tv k).2.wkN k) b)

/-- The equations `eqs`, used once at each place of `a` that is an argument of a function or of a constructor. -/
partial def useG {n : ℕ} (Γ : HC ζ 0 n) (eqs : _root_.NaturalModel.E4.Gen.Guards ζ n) (a : Expr ζ 0 n) : G E 0 (Cvt ζ × Expr ζ 0 n × Bool) := do
  if let some ((_, q), k) := eqs.zipIdx.find? fun x => sameTm x.1.1 a then return (.guard false k, q, true)
  let refl : G E 0 (Cvt ζ × Expr ζ 0 n × Bool) := do return (.eq false a (pj Γ a a (← infer Γ a)), a, false)
  match a with
  | .app f x => do
    let (cf, f', bf) ← useG Γ eqs f
    let (cx, x', bx) ← useG Γ eqs x
    if bf || bx then return (.app cf cx, .app f' x', true) else refl
  | .ctor (ι := ι) η s c ls ps fs rs => do
    let ys ← (List.ofFn ps ++ List.ofFn fs ++ List.ofFn rs).mapM (useG Γ eqs)
    unless ys.any (·.2.2) do return ← refl
    let y (i : ℕ) : Expr ζ 0 n := (ys.map (·.2.1)).getD i .prop
    return (.cong (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) fun i => (ys.map (·.1)).getD i.val (.guard false 0),
      .ctor η s c ls (fun i => y i.val) (fun i => y (ι.nparams + i.val)) fun i => y (ι.nparams + (ι.ctors s c).nfields + i.val), true)
  | _ => refl

/-- A conversion from `a` to `b` under the equations `eqs`. -/
def convTo {n : ℕ} (Γ : HC ζ 0 n) (eqs : _root_.NaturalModel.E4.Gen.Guards ζ n) (a b : Expr ζ 0 n) : G E 0 (Cvt ζ) := do
  let (c, a', _) ← useG Γ eqs a
  let mut c := c
  let mut a' := a'
  for _ in [0:8] do
    let (c₁, a₁, b₁) ← useG Γ eqs a'
    unless b₁ do break
    c := .trans c c₁
    a' := a₁
  let T ← infer Γ a'
  check Γ b T
  toward Γ a' b T
  return .trans c (.eq false b (pj Γ a' b T))

/-- The places for a substitution (`subB`). -/
def places {k n : ℕ} (Γ : HC ζ 0 n) (Θ : Ctx ζ 0 0 k) (σ : Subst ζ 0 k n) : G E 0 (List ℕ) := (List.finRange k).mapM fun v => do
  let t := (Θ.get v).subst σ
  check Γ (σ v) t
  return pj Γ (σ v) (σ v) t

/-- The places for an application (`spB`). -/
def spP {n : ℕ} (Γ : HC ζ 0 n) (f : Expr ζ 0 n) (as : List (Expr ζ 0 n)) : G E 0 (List ℕ) := do
  let mut (g, out) := (f, [])
  for a in as do
    let (A, B) ← asPi Γ g (← infer Γ g)
    check Γ a A
    -- the last argument was put first, and its function has the place after it
    out := pj Γ a a A :: put (pj Γ g g (.forallE A B)) out
    g := .app g a
  return put (pj Γ g g (← infer Γ g)) out
where put (p : ℕ) : List ℕ → List ℕ
  | .nil => [p]
  | q :: ps => q :: p :: ps

/-- The steps from `y` to its part `x`, by the equations `eqs`. -/
partial def path (d : ℕ) {n : ℕ} (Γ : HC ζ 0 n) (eqs : _root_.NaturalModel.E4.Gen.Guards ζ n) (y x : Expr ζ 0 n) : G E 0 (List (SubStep ζ)) := do
  if d = 0 then throw "no path to the argument of a call"
  for ((p, q), k) in eqs.zipIdx do
    if sameTm p y then
      if let .ctor (ι := ι) η s c ls ps fs rs := q then
        for f in List.finRange (ι.ctors s c).nrecFields do
          let rest ← if sameTm (rs f) x then pure (some .nil) else try some <$> path (d - 1) Γ eqs (rs f) x catch _ => pure none
          if let some rest := rest then
            unless ι.nindices s = 0 && (ι.ctors s c).recursiveArity f = 0 do throw "a call at an index, or at a value of a field"
            let D := (E.get η).block
            let T ← infer Γ q
            let l ← sortOf Γ T
            let is ← places Γ ((D.params ++ (D.ctors s c).ordinaryTele){ls}) (Fin.append ps fs)
            let is' ← places Γ ((D.params ++ (D.ctors s c).ordinaryTele ++ ((D.ctors s c).recursive f).tele){ls})
              (Fin.append (Fin.append ps fs) fun _ => .prop)
            return ⟨c.val, f.val, fun i => (List.ofFn fs).getD i .prop, fun i => (List.ofFn rs).getD i .prop, fun _ => .prop, .guard false k,
              fun _ => .guard false 0, pj Γ q q T, pj Γ T T (.sort l), is, is'⟩ :: rest
  throw "no path to the argument of a call"

/-- A type as a telescope of `k` entries, with its result and the places for `tlB`. -/
structure Tel (ζ : Sigs) (n : ℕ) where
  k : ℕ
  Δ : Ctx ζ 0 n (n + k)
  Γ : HC ζ 0 (n + k)
  B : Expr ζ 0 (n + k)
  is : List ℕ

def tel {n : ℕ} : ℕ → Tel ζ n → G E 0 (Tel ζ n)
  | 0, T => return T
  | j + 1, ⟨k, Δ, Γ, B, is⟩ => do match ← whnf Γ B with
    | .forallE A B => do
      let A ← whnf Γ A
      tel j ⟨k + 1, Δ.snoc A, Γ.snoc A, B, pj Γ A A (.sort (← sortOf Γ A)) :: is⟩
    | _ => throw "a fixpoint with too many arguments"

def lamsOf : LBTerm → ℕ × LBTerm
  | .lambda _ b => ((lamsOf b).1 + 1, (lamsOf b).2)
  | t => (0, t)

/-- How the writer finds the steps from the argument of the current call to that of a new one. -/
abbrev PathF (E : Env ζ) := {n : ℕ} → HC ζ 0 n → _root_.NaturalModel.E4.Gen.Guards ζ n → Expr ζ 0 n → Expr ζ 0 n → G E 0 (List (SubStep ζ))

section
-- the tests of the checker replace this by steps that are false
variable (pth : PathF E)

/-- The tree for the erasure `t` of `e`, with hashes in place of the places. A `case` comes from a recursor at a neutral term: in each branch the
equations of the branch make it a recursor at a constructor, which has a step of reduction. In the body of a fixpoint the source is the function at
the variables; at a `case` it stays as it is, and in a branch the emitted term is read back, and is equal to the source by the equations. -/
partial def wr (r : Rd ζ) (d : ℕ) {m n : ℕ} (C : Cx ζ (Lab ζ) m n) (Γ : HC ζ 0 n) (e : Expr ζ 0 m) (t : LBTerm) (canRun : Bool := true) :
    G E 0 (Tr ζ) := do
  if d = 0 then throw "depth"
  let es := e.subst C.s
  let inFix := (List.finRange m).any fun v => (C.mk v).isSome
  if inFix && !(t matches .box) then
    let L := mapLenvA r.lu
    let kept := match t with
      | .const kn => r.S.any fun c => toKername c.1 == kn
      | _ => false
    if closedn 0 t && !kept then
      if let some v := LcnfProof.PassB.N.evalS R0 400 L t then
        unless lbEqB v t do return .run 400 t (← wr r (d - 1) C Γ e v)
    let ks := L.filterMap fun (k, x) => match x with
      | .constantDecl ⟨some _⟩ => if r.S.any fun c => toKername c.1 == k then none else some k
      | _ => none
    let v := hn L ks m 50 t
    unless lbEqB v t do return .head 50 ks t (← wr r (d - 1) C Γ e v)
    if let some e' ← (try some <$> rb r C Γ t (some (← infer Γ es)) catch _ => pure none) then
      unless sameTm e e' do
        let b := e'.subst C.s
        let c ← convTo Γ C.eqs es b
        return .convG e' (pj Γ b b (← infer Γ b)) c (← wr r (d - 1) C Γ e' t)
  let T ← infer Γ es
  let l ← sortOf Γ T
  let i := pj Γ es es T
  let j := pj Γ T T (.sort l)
  if l.eval ν0 = 0 then
    match t, e with
    | .box, _ => return .proof i j
    | .lambda _ tb, .lam _ _ => return .lamP i j tb
    | _, _ => pure ()
  if t matches .box then
    let (T', is) ← arity Γ T
    castJ Γ es es T T'
    return .arity (pj Γ es es T') is
  let direct : G E 0 (Tr ζ) := do
    if let (.var v, as) := spE e .nil then
      if let some μ := C.mk v then
        let .str l := μ.lab | throw "a measure from a relation"
        let ts := (spine t .nil).2
        unless as.length = μ.nargs && ts.length = μ.nargs do throw "a call with other arguments"
        let bs := as.map (·.subst C.s)
        let σ' : Subst ζ 0 (l.k μ.mem) n := rdL (μ.prm ++ bs)
        let σ : Subst ζ 0 (l.k μ.curMem) n := rdL (μ.prm ++ μ.cur)
        let ps ← (List.finRange l.ι.nparams).mapM fun p => do
          let (a, b) := ((l.par μ.mem p).subst σ', (l.par μ.curMem p).subst σ)
          let T ← infer Γ a
          eqAt Γ a b T
          return pj Γ a b T
        let d₀ :: ds ← pth Γ C.eqs ((l.maj μ.curMem).subst σ) ((l.maj μ.mem).subst σ') | throw "no path"
        let ts ← (as.zip ts).mapM fun (a, t) => wr r (d - 1) C Γ a t
        return .rcall v.val i j (← places Γ (l.Θ μ.mem) σ') ps (← spP Γ (C.s v) bs) d₀ ds μ.nargs (fun a => as.getD a.val .prop)
          fun a => ts.getD a.val .var
    match e, t with
    | .var _, .bvar _ => return .var
    | .lam A b, .lambda _ tb => do
      let A := A.subst C.s
      let bs := b.subst C.s.lift
      let Γ' := Γ.snoc A
      let T' ← infer Γ' bs
      let l' ← sortOf Γ' T'
      return .lam i j (pj Γ' bs bs T') (pj Γ' T' T' (.sort l')) (← wr r (d - 1) (C.ext A) Γ' b tb)
    | .app f a, .app tf ta => do
      let fs := f.subst C.s
      let as := a.subst C.s
      let (A, B) ← asPi Γ fs (← infer Γ fs)
      check Γ as A
      return .app i j (pj Γ fs fs (.forallE A B)) (pj Γ as as A) (← wr r (d - 1) C Γ f tf) (← wr r (d - 1) C Γ a ta)
    | .letE _ v b, .letIn _ tv tb => do
      let vs := v.subst C.s
      let C' := C.letv vs
      let bs := b.subst C'.s
      return .letE (pj Γ vs vs (← infer Γ vs)) (pj Γ bs bs (← infer Γ bs)) (← wr r (d - 1) C Γ v tv) (← wr r (d - 1) C' Γ b tb)
    | .recr (ι := ι) η s ls lv ps ms mins is x, .letIn .. => do
      -- the emitted term names the minor premises first, and is then a function of the scrutinee
      let qs := (List.finRange ι.nsorts).flatMap fun q => (List.finRange (ι.nctors q)).map fun k => (q.val, k.val, mins q k)
      let ts ← qs.mapM fun q => do upTm C (← infer Γ (q.2.2.subst C.s))
      let N := qs.length
      let mv (q k : ℕ) : Expr ζ 0 (m + N + 1) := .var (Fin.ofNat _ (m + qs.findIdx fun z => z.1 = q && z.2.1 = k))
      let f : Expr ζ 0 (m + N) := .lam ((Expr.ind η s ls ps is).wkN N) (.recr η s ls lv (fun p => (ps p).wkN (N + 1)) (fun q => (ms q).wkN (N + 1))
        (fun q k => mv q.val k.val) (fun q => (is q).wkN (N + 1)) (.var (Fin.last _)))
      let e' := letsE (fun i => (ts.getD i .prop, (qs.map (·.2.2)).getD i .prop)) N (.app f (x.wkN N))
      let b := e'.subst C.s
      eqAt Γ es b T
      return .conv e' (pj Γ es b T) (← wr r (d - 1) C Γ e' t)
    | .const η ls, .const kn => do
      for (c, _) in r.S do
        if toKername c == kn && cstB r c (headPos η) (List.ofFn (_root_.NaturalModel.E4.zpat ls)) then return .const c i j
      throw s!"constant {repr kn}"
    | .ctor η s c _ ps fs rs, t => do
      let some (cn, nm) := r.P.findSome? fun ci => (ctorAt? r true ci.name (headPos η) s.val c.val).map fun nm => (ci.name, nm) | throw "constructor"
      let (.construct ind tag .nil, args) := spine t .nil | throw "no constructor"
      unless ind == nm.ind && tag == nm.tag && args.length = nm.npars + nm.order.length do throw "other constructor"
      let mut is : Array ℕ := #[]
      let mut ts : Array (Tr ζ) := #[]
      let fields := (List.ofFn fs ++ List.ofFn rs).zipIdx.map fun (a, i) => (a, nm.npars + nm.order.idxOf i)
      for (a, q) in (List.ofFn ps).zipIdx ++ fields do
        let as := a.subst C.s
        is := is.push (pj Γ as as (← infer Γ as))
        ts := ts.push (← wr r (d - 1) C Γ a (args.getD q .box))
      return .ctor cn ts.size (fun k => is.getD k.val 0) fun k => ts.getD k.val .var
    | .recr (ι := ι) η s ls lv ps ms mins is x, .case _ tx brs => do
      let ps := fun p => (ps p).subst C.s
      let is := fun q => (is q).subst C.s
      let xs := x.subst C.s
      let I : Expr ζ 0 n := .ind η s ls ps is
      check Γ xs I
      let jI := pj Γ I I (.sort (← sortOf Γ I))
      let mut cs : Array Lean.Name := #[]
      let mut js : Array ℕ := #[]
      let mut ts : Array (Tr ζ) := #[]
      for c in List.finRange (ι.nctors s) do
        let some (cn, nm) := r.P.findSome? fun ci => (ctorAt? r false ci.name (headPos η) s.val c.val).map fun nm => (ci.name, nm)
          | throw "constructor of a case"
        let some (_, tb) := brs[nm.tag]? | throw "branch"
        let Γ' : HC ζ 0 (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) :=
          hcOf rfl (Γ.Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps)
        let a := wkF s c es
        cs := cs.push cn
        js := js.push (pj Γ' a a (← infer Γ' a))
        let C' := C.branch E η s c ls ps is xs nm.order
        let a' : Expr ζ 0 (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) :=
          .recr η s ls lv (fun p => wkF s c (ps p)) (fun q => wkF s c ((ms q).subst C.s)) (fun q k => wkF s c ((mins q k).subst C.s))
            (fun q => fieldIndex E η s c ls ps q) (fieldNode η s c ls ps)
        let some b ← red1 Γ' a' | throw "no step in a branch"
        let p := pj Γ' a' b (← infer Γ' a')
        let q := pj Γ' b b (← infer Γ' b)
        let k := ι.nindices s
        if h : m + nm.order.length = n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields then
          let b' : Expr ζ 0 (m + nm.order.length) := h ▸ b
          unless sameTm (b'.subst C'.s) b do throw "the scope of a branch is not its context"
          ts := ts.push (.convG b' q (.trans (.cong (k + 1) fun i => .guard false (if i.val < k then i.val + 1 else 0)) (.eq false b p))
            (← wr r (d - 1) C' Γ' b' tb))
        else throw "the scope of a branch"
      let (cs', js', ts') := (cs, js, ts)
      return .cas x i j (pj Γ xs xs I) jI jI (← wr r (d - 1) C Γ x tx) ts'.size (fun k => cs'.getD k.val .anonymous) (fun k => js'.getD k.val 0)
        fun k => ts'.getD k.val .var
    | e, .case _ tx brs => do
      let x ← rb r C Γ tx none
      let xs := x.subst C.s
      let Tx ← infer Γ xs
      let I ← whnf Γ Tx
      castJ Γ xs xs Tx I
      let .ind (ι := ι) η s ls ps is := I | throw "type of a scrutinee"
      let jI := pj Γ I I (.sort (← sortOf Γ I))
      let bs ← (List.finRange (ι.nctors s)).mapM fun c => do
        let some (cn, nm) := r.P.findSome? fun ci => (ctorAt? r false ci.name (headPos η) s.val c.val).map fun nm => (ci.name, nm)
          | throw "constructor of a case"
        let some (_, tb) := brs[nm.tag]? | throw "branch"
        let Γ' : HC ζ 0 (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) := hcOf rfl (Γ.Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps)
        let a := wkF s c es
        return (cn, pj Γ' a a (← infer Γ' a), ← wr r (d - 1) (C.branch E η s c ls ps is xs nm.order) Γ' (e.wkN nm.order.length) tb)
      return .cas x i j (pj Γ xs xs I) jI jI (← wr r (d - 1) C Γ x tx) bs.length (fun k => (bs.map (·.1)).getD k.val .anonymous)
        (fun k => (bs.map (·.2.1)).getD k.val 0) fun k => (bs.map (·.2.2)).getD k.val .var
    | e, .fix (.cons f .nil) 0 => do
      let (k, tb) := lamsOf f.body
      let ⟨k, Δ, Γ', B, is⟩ ← tel k ⟨0, .nil, Γ, T, []⟩
      castJ Γ es es T (Δ.pi B)
      let b := es.applyBound k
      check Γ' b B
      let ra := f.principalArgIdx
      if hp : n + ra < n + k then
        let .ind η si ls ps ix := (C.Γ ++ Δ).get ⟨n + ra, hp⟩ | throw "recursion on a variable of another type"
        let l : _root_.NaturalModel.E4.Gen.StrLab ζ :=
          ⟨η, ls, fun _ => n + k, fun _ => C.Γ ++ Δ, fun _ => si, fun _ => ps, fun _ => ix, fun _ => .var ⟨n + ra, hp⟩⟩
        let C' := C.fixBody (Ns := 1) (.str l) (List.ofFn fun v => .var v) (fun _ => e) (fun _ => k) (fun _ => Δ) 0
        return .fix Δ B ra (n + ra) (pj Γ es es (Δ.pi B)) is (pj Γ' b b B) (pj Γ' B B (.sort (← sortOf Γ' B)))
          (← wr r (d - 1) C' Γ' ((e.wkN 1).applyBound k) tb)
      else throw "the argument of the recursion"
    | _, _ => throw s!"shapes at {repr t}"
  if inFix then return ← direct
  let e1 ← try return ← direct catch x => pure x
  if canRun && closedn 0 t then
    if let some v := LcnfProof.PassB.N.evalS R0 400 (mapLenvA r.lu) t then
      unless lbEqB v t do
        if let some x ← (try some <$> wr r (d - 1) C Γ e v false catch _ => pure none) then return .run 400 t x
  if h : m = n then
    if sameTm (h ▸ e : Expr ζ 0 n) es then
      if let some e' ← red1 Γ es then
        let e'' : Expr ζ 0 m := h ▸ e'
        let p := pj Γ es e' T
        return .conv e'' p (← wr r (d - 1) C Γ e'' t canRun)
  throw e1

end

/-- Changes the places with `f`, and the numbers of the equations with `g`. -/
def _root_.Pm.NaturalModel.E4.Gen.Cvt.map (f g : ℕ → ℕ) : Cvt ζ → Cvt ζ
  | .eq flip b i => .eq flip b (f i)
  | .guard flip k => .guard flip (g k)
  | .trans s t => .trans (s.map f g) (t.map f g)
  | .app s t => .app (s.map f g) (t.map f g)
  | .lam i j k l gs t => .lam (f i) (f j) (f k) (f l) (gs.map fun x => (g x.1, f x.2.1, f x.2.2)) (t.map f g)
  | .proofs b i i' j j' => .proofs b (f i) (f i') (f j) (f j')
  | .eqn η pr α b p q i j k t => .eqn η pr α b (f p) (f q) (f i) (f j) (f k) (t.map f g)
  | .cong k ts => .cong k fun i => (ts i).map f g

/-- The places of a conversion. -/
def _root_.Pm.NaturalModel.E4.Gen.Cvt.uses : Cvt ζ → List ℕ
  | .eq _ _ i => [i]
  | .guard _ _ => []
  | .trans s t => s.uses ++ t.uses
  | .app s t => s.uses ++ t.uses
  | .lam i j k l gs t => i :: j :: k :: l :: ((gs.map fun x => [x.2.1, x.2.2]).flatten ++ t.uses)
  | .proofs _ i i' j j' => [i, i', j, j']
  | .eqn _ _ _ _ p q i j k t => p :: q :: i :: j :: k :: t.uses
  | .cong k ts => ((List.finRange k).map fun i => (ts i).uses).flatten

/-- Changes the places with `f`, and the numbers of the equations with `g`. -/
def _root_.Pm.NaturalModel.E4.Gen.Tr.map (f : ℕ → ℕ) (g : ℕ → ℕ := id) : Tr ζ → Tr ζ
  | .proof i j => .proof (f i) (f j)
  | .arity i is => .arity (f i) (is.map f)
  | .conv e i t => .conv e (f i) (t.map f g)
  | .run n tb t => .run n tb (t.map f g)
  | .var => .var
  | .app i j k l a b => .app (f i) (f j) (f k) (f l) (a.map f g) (b.map f g)
  | .lam i j k l b => .lam (f i) (f j) (f k) (f l) (b.map f g)
  | .lamP i j tb => .lamP (f i) (f j) tb
  | .letE i j v b => .letE (f i) (f j) (v.map f g) (b.map f g)
  | .const c i j => .const c (f i) (f j)
  | .ctor c k is ts => .ctor c k (fun i => f (is i)) fun i => (ts i).map f g
  | .convG e i c t => .convG e (f i) (c.map f g) (t.map f g)
  | .cas x i j i' j' s tm k cs is ts => .cas x (f i) (f j) (f i') (f j') (f s) (tm.map f g) k cs (fun i => f (is i)) fun i => (ts i).map f g
  | .head n ks tb t => .head n ks tb (t.map f g)
  | .fix Δ B ra p i is iv iB t => .fix Δ B ra p (f i) (is.map f) (f iv) (f iB) (t.map f g)
  | .rcall v i j is ps sp d ds k as ts =>
    let st (d : SubStep ζ) : SubStep ζ := { d with cv := d.cv.map f g, i := f d.i, j := f d.j, is := d.is.map f, is' := d.is'.map f }
    .rcall v (f i) (f j) (is.map f) (ps.map f) (sp.map f) (st d) (ds.map st) k as fun i => (ts i).map f g

/-- The places of a tree, and its number of nodes. -/
def _root_.Pm.NaturalModel.E4.Gen.Tr.uses : Tr ζ → List ℕ × ℕ
  | .proof i j => ([i, j], 1)
  | .arity i is => (i :: is, 1)
  | .conv _ i t => (i :: t.uses.1, t.uses.2 + 1)
  | .run _ _ t => (t.uses.1, t.uses.2 + 1)
  | .var => ([], 1)
  | .app i j k l a b => (i :: j :: k :: l :: (a.uses.1 ++ b.uses.1), a.uses.2 + b.uses.2 + 1)
  | .lam i j k l b => (i :: j :: k :: l :: b.uses.1, b.uses.2 + 1)
  | .lamP i j _ => ([i, j], 1)
  | .letE i j v b => (i :: j :: (v.uses.1 ++ b.uses.1), v.uses.2 + b.uses.2 + 1)
  | .const _ i j => ([i, j], 1)
  | .ctor _ k is ts => (List.ofFn is ++ ((List.finRange k).map fun i => (ts i).uses.1).flatten, ((List.finRange k).map fun i => (ts i).uses.2).sum + 1)
  | .convG _ i c t => (i :: (c.uses ++ t.uses.1), t.uses.2 + 1)
  | .cas _ i j i' j' s tm k _ is ts => (i :: j :: i' :: j' :: s :: (tm.uses.1 ++ List.ofFn is ++ ((List.finRange k).map fun i => (ts i).uses.1).flatten),
    tm.uses.2 + ((List.finRange k).map fun i => (ts i).uses.2).sum + 1)
  | .head _ _ _ t => (t.uses.1, t.uses.2 + 1)
  | .fix _ _ _ _ i is iv iB t => (i :: iv :: iB :: (is ++ t.uses.1), t.uses.2 + 1)
  | .rcall _ i j is ps sp d ds k _ ts => (i :: j :: (is ++ ps ++ sp ++ ((d :: ds).map fun d => d.i :: d.j :: (d.is ++ d.is' ++ d.cv.uses)).flatten ++
    ((List.finRange k).map fun i => (ts i).uses.1).flatten), ((List.finRange k).map fun i => (ts i).uses.2).sum + 1)

/-- The number of case distinctions in a tree. -/
def _root_.Pm.NaturalModel.E4.Gen.Tr.cases : Tr ζ → ℕ
  | .proof .. | .arity .. | .var | .lamP .. | .const .. => 0
  | .conv _ _ t | .run _ _ t | .lam _ _ _ _ t | .convG _ _ _ t | .head _ _ _ t | .fix _ _ _ _ _ _ _ _ t => t.cases
  | .app _ _ _ _ a b | .letE _ _ a b => a.cases + b.cases
  | .ctor _ k _ ts | .rcall _ _ _ _ _ _ _ _ k _ ts => ((List.finRange k).map fun i => (ts i).cases).sum
  | .cas _ _ _ _ _ _ tm k _ _ ts => tm.cases + ((List.finRange k).map fun i => (ts i).cases).sum + 1

/-- A tree for `e : a` with the erasure `t`, and its certificate. -/
def tree (fuel : ℕ) (r : Rd ζ) (e : Expr ζ 0 0) (a : Expr ζ 0 0) (t : LBTerm) :
    StateT Adm (Except String) (Tr ζ × List (Step E 0 × List ℕ)) := do
  let x : G E 0 (Tr ζ) := do check .nil e a; wr (path 8) r 200 Cx.nil .nil e t
  let (y, s) ← resultOf fuel false x fun y => jdH .nil (.ty .nil e a) :: y.uses.1.map fun i => UInt64.ofNat i
  let c ← certAt [[]] (.ok s)
  let places : Std.HashMap ℕ ℕ := (c.zipIdx.map fun (st, i) => ((jdH (hcOf rfl st.1.concl.Γ) st.1.concl).toNat, i)).foldl
    (fun M x => M.insert x.1 x.2) {}
  return (y.map fun h => places.getD h 1000000000, c)

/-- A certificate for the judgements `es`, such as those for a kept operation (`opE`). -/
def opC (fuel : ℕ) (es : List (Jd ζ 0)) : StateT Adm (Except String) (List (Step E 0 × List ℕ)) :=
  certAt [[]] (result fuel false (es.forM fun i => do
    let Γ := hcOf rfl i.Γ
    check Γ i.a i.t
    check Γ i.b i.t
    toward Γ i.a i.b i.t) (es.map fun i => jdH (hcOf rfl i.Γ) i))

/-- The value of the constant at a position, over a prefix of the signature (as in `find`). -/
def valsOf (P : List Lean.ConstantInfo) (B : EraseProof.Binds ζ) (E : Env ζ) (p nl : ℕ) (ζ' : Sigs) : Except String (Expr ζ' nl 0) := do
  let here (ci : Lean.ConstantInfo) : Bool := match B ci.name with
    | some (.const η) => η.position == p
    | _ => false
  let some ci := P.find? here | throw s!"value at {p}"
  let some v := ci.value? (allowOpaque := true) | throw s!"value of {ci.name}"
  match EraseProof.ProgModel.trGen E B ci.levelParams (EraseProof.ProgModel.largeOf E B) (n := 0) .nil v with
  | some e => if h : ci.levelParams.length = nl then return h ▸ lower ζ' e else throw "levels"
  | none => throw s!"translation of {ci.name}"

open Lean Meta in
/-- The recursion equations of the functions `fs`, with constructors on the left side, as pairs of functions of their variables. -/
partial def eqnsOf (fs : List Name) : MetaM (List (Lean.Expr × Lean.Expr)) := do
  let mut out := #[]
  for f in fs do
    for th in (← getEqnsFor? f).getD #[] do
      out := out.push (← forallTelescope (← getConstInfo th).type fun xs b => do
        let some (_, l, r) := b.eq? | throwError "an equation with premises: {th}"
        return (← mkLambdaFVars xs (mkAppN l.getAppFn (← l.getAppArgs.mapM ctorForm)), ← mkLambdaFVars xs r))
  return out.toList
where ctorForm (e : Lean.Expr) : MetaM Lean.Expr := do match ← constructorApp'? e with
  | some (c, as) =>
    return mkAppN (.const c.name (if c.levelParams.isEmpty then .nil else e.getAppFn.constLevels!)) (← as.mapIdxM fun i a => if i < c.numParams then pure a else ctorForm a)
  | none => return e

/-- The value of `t` by the equations `qs`, before the search. -/
def byEqns (B : EraseProof.Binds ζ) (qs : List (Lean.Expr × Lean.Expr)) (t : Expr ζ 0 0) : G E 0 Unit := do
  let tr := EraseProof.ProgModel.trGen E B .nil (EraseProof.ProgModel.largeOf E B) (n := 0) .nil
  let eqs ← qs.mapM fun q => match tr q.1, tr q.2 with
    | some a, some b => pure (a, b)
    | _, _ => throw "translation of an equation"
  discard <| value eqs t

/-! ### Certificates as numbers (`PartialRawCert.lean`) -/

abbrev En := OptionT (StateM (Std.HashMap H ℕ × Array (List ℕ)))

def rawNum {ℓ : ℕ} : RawLevel ℓ → Option ℕ
  | .zero => some 0
  | .succ l => (rawNum l).map (· + 1)
  | _ => none

/-- The code of a level as it is written (`Raw.levC`). -/
def rawCode {ℓ : ℕ} : RawLevel ℓ → Option ℕ
  | .param p => if p.val < 29 then some (64 + 35 + p.val) else none
  | .succ l => (((rawNum l).filter (· < 63)).map (· + 1)) <|> ((rawCode l).map fun c => 64 * (c + 1) + 32)
  | .max a b => do two 33 (← rawCode a) (← rawCode b)
  | .imax a b => do match (rawNum a).filter (· < 32) with
    | some a => return 64 * ((← rawCode b) + 1) + a
    | none => two 34 (← rawCode a) (← rawCode b)
  | .zero => some 0
where two (k a b : ℕ) : Option ℕ := 
  let w := a.log2 + 1
  if w < 1024 then some (64 * (1024 * (a + 2 ^ w * b) + w + 1) + k) else none

unsafe def codeImpl {ℓ : ℕ} (l : Level ℓ) : Option ℕ := rawCode (Quot.unquot l)

/-- The code of the representative of a level. -/
@[implemented_by codeImpl] opaque code {ℓ : ℕ} (l : Level ℓ) : Option ℕ

/-- The code of a level; without one, the number with the same value, which compiled code accepts and the kernel does not. -/
def lvN {ℓ : ℕ} (l : Level ℓ) : En ℕ := match code l with
  | some n => pure n
  | none =>
    let n := l.eval fun _ => 0
    if l = Pm.NaturalModel.E4.Gen.Raw.lev n then pure n else failure

/-- A hash that tells levels apart as they are written. -/
partial def written {ℓ n : ℕ} (e : Expr ζ ℓ n) : H :=
  let ls {m : ℕ} (f : Fin m → Level ℓ) : H := mixL ((List.ofFn f).map fun l => hash (code l))
  let es {m : ℕ} (f : Fin m → Expr ζ ℓ n) : H := mixL ((List.ofFn f).map written)
  match e with
  | .sort l => hash (code l)
  | .const _ us => ls us
  | .ind _ _ us ps is => mixL (.cons (ls us) (.cons (es ps) (.cons (es is) .nil)))
  | .ctor _ _ _ us ps fs rs => mixL (.cons (ls us) (.cons (es ps) (.cons (es fs) (.cons (es rs) .nil))))
  | .app a b => mixL (.cons (written a) (.cons (written b) .nil))
  | .lam a b | .forallE a b => mixL (.cons (written a) (.cons (written b) .nil))
  | .recr _ _ us l ps ms cs is x =>
    mixL (.cons (ls us) (.cons (hash (code l)) (.cons (es ps) (.cons (es ms) (.cons (mixL ((List.ofFn fun t => es (cs t)))) (.cons (es is) (.cons (written x) .nil)))))))
  | _ => 0

/-- The minor premises of a recursor in a row. -/
def minors {ℓ n k : ℕ} {m : Fin k → ℕ} (cs : (t : Fin k) → Fin (m t) → Expr ζ ℓ n) : List (Expr ζ ℓ n) :=
  (List.finRange k).flatMap fun t => List.ofFn (cs t)

partial def encE {ℓ n : ℕ} (e : Expr ζ ℓ n) : En ℕ := do
  let k := mixL (.cons n.toUInt64 (.cons (force e).2 (.cons (written e) .nil)))
  if let some i := (← get).1[k]? then return i
  let fins {m : ℕ} (f : Fin m → Expr ζ ℓ n) : En (List ℕ) := (List.ofFn f).mapM encE
  let ls {m : ℕ} (f : Fin m → Level ℓ) : En (List ℕ) := (List.ofFn f).mapM lvN
  let x : List ℕ ← match e with
    | .var v => pure (.cons 0 (.cons v.val .nil))
    | .sort l => return ← put' k n (.cons 1 (.cons (← lvN l) .nil))
    | .const η us => pure (.cons 2 (.cons η.position (← ls us)))
    | .ind η s us ps is => pure (.cons 3 (.cons η.position (.cons s.val ((← ls us) ++ (← fins ps) ++ (← fins is)))))
    | .ctor η s c us ps fs rs =>
      pure (.cons 4 (.cons η.position (.cons s.val (.cons c.val ((← ls us) ++ (← fins ps) ++ (← fins fs) ++ (← fins rs))))))
    | .app f a => pure (.cons 5 (.cons (← encE f) (.cons (← encE a) .nil)))
    | .lam t b => pure (.cons 6 (.cons (← encE t) (.cons (← encE b) .nil)))
    | .forallE t b => pure (.cons 7 (.cons (← encE t) (.cons (← encE b) .nil)))
    | .recr η s us l ps ms cs is x => pure (.cons 8 (.cons η.position (.cons s.val (.cons (← lvN l) ((← ls us) ++ (← fins ps) ++ (← fins ms) ++
        (← (minors cs).mapM encE) ++ (← fins is) ++ .cons (← encE x) .nil)))))
    | _ => failure
  put' k n x
where
  put' (k : H) (n : ℕ) (x : List ℕ) : En ℕ := do
    let i := (← get).2.size
    modify fun s => (s.1.insert k i, s.2.push (.cons n x))
    return i

def encC {ℓ : ℕ} : {a b : ℕ} → Ctx ζ ℓ a b → En (List ℕ)
  | _, _, .nil => return .nil
  | _, _, .snoc Γ t => return .cons (← encE t) (← encC Γ)

def encStep {ζ : Sigs} {E : Env ζ} {ℓ : ℕ} (s : Step E ℓ) : En (List ℕ × List ℕ) := do
  let Γ ← encC s.concl.Γ
  let all (xs : List (En ℕ)) : En (List ℕ) := xs.mapM id
  let es {n m : ℕ} (f : Fin m → Expr ζ ℓ n) : List (En ℕ) := (List.ofFn f).map encE
  let us {m : ℕ} (f : Fin m → Level ℓ) : List (En ℕ) := (List.ofFn f).map lvN
  let p {α : Type} (x : α) : En α := pure x
  -- the right side `bs`, if it is not the left one
  let right {n : ℕ} (as bs : List (Expr ζ ℓ n)) : List (En ℕ) :=
    if (as.zip bs).all fun x => (force x.1).2 == (force x.2).2 then .nil else bs.map encE
  let r ← match s with
    | .var _ v l => all (.cons (p 0) (.cons (p v.val) (.cons (lvN l) .nil)))
    | .symm _ a b t => all (.cons (p 1) (.cons (encE a) (.cons (encE b) (.cons (encE t) .nil))))
    | .trans _ a b c t => all (.cons (p 2) (.cons (encE a) (.cons (encE b) (.cons (encE c) (.cons (encE t) .nil)))))
    | .sort _ l => all (.cons (p 3) (.cons (lvN l) .nil))
    | .const _ η ls l => all (.cons (p 4) (.cons (p η.position) (.cons (lvN l) (us ls))))
    | .ind _ η s ls ps ps' is is' => all (.cons (p 5) (.cons (p η.position) (.cons (p s.val)
        (us ls ++ es ps ++ es is ++ right (List.ofFn ps ++ List.ofFn is) (List.ofFn ps' ++ List.ofFn is')))))
    | .ctor _ η s c ls ps ps' fs fs' rs rs' fl rl =>
      all (.cons (p 6) (.cons (p η.position) (.cons (p s.val) (.cons (p c.val) (us ls ++ es ps ++ es fs ++ es rs ++ us fl ++ us rl ++
        right (List.ofFn ps ++ List.ofFn fs ++ List.ofFn rs) (List.ofFn ps' ++ List.ofFn fs' ++ List.ofFn rs'))))))
    | .recr _ η s ls l ps ps' ms ms' cs cs' is is' x x' _ => all (.cons (p 13) (.cons (p η.position) (.cons (p s.val) (.cons (lvN l)
        (us ls ++ es ps ++ es ms ++ (minors cs).map encE ++ es is ++ .cons (encE x) (es ps' ++ es ms' ++ (minors cs').map encE ++ es is' ++
          .cons (encE x') .nil))))))
    | .iota _ η s c ls l ps ms cs fs rs _ => all (.cons (p 14) (.cons (p η.position) (.cons (p s.val) (.cons (lvN l) (.cons (p c.val)
        (us ls ++ es ps ++ es ms ++ (minors cs).map encE ++ es fs ++ es rs))))))
    | .eta _ l l' e t t' => all (.cons (p 15) (.cons (lvN l) (.cons (lvN l') (.cons (encE e) (.cons (encE t) (.cons (encE t') .nil))))))
    | .app _ l l' f f' a a' t t' =>
      all (.cons (p 7) (.cons (lvN l) (.cons (lvN l') (.cons (encE f) (.cons (encE f') (.cons (encE a) (.cons (encE a') (.cons (encE t) (.cons (encE t') .nil)))))))))
    | .lam _ l l' t u e e' t' =>
      all (.cons (p 8) (.cons (lvN l) (.cons (lvN l') (.cons (encE t) (.cons (encE u) (.cons (encE e) (.cons (encE e') (.cons (encE t') .nil))))))))
    | .pi _ l l' t u b b' =>
      all (.cons (p 9) (.cons (lvN l) (.cons (lvN l') (.cons (encE t) (.cons (encE u) (.cons (encE b) (.cons (encE b') .nil)))))))
    | .conv _ l a b t u => all (.cons (p 10) (.cons (lvN l) (.cons (encE a) (.cons (encE b) (.cons (encE t) (.cons (encE u) .nil))))))
    | .beta _ l l' e t e' t' =>
      all (.cons (p 11) (.cons (lvN l) (.cons (lvN l') (.cons (encE e) (.cons (encE t) (.cons (encE e') (.cons (encE t') .nil)))))))
    | .delta _ η ls u => all (.cons (p 12) (.cons (p η.position) (.cons (lvN u) (us ls))))
    | _ => failure
  return (Γ, r)

def encSteps {ζ : Sigs} {E : Env ζ} {ℓ : ℕ} (c : List (Step E ℓ × List ℕ)) : Option Pm.NaturalModel.E4.Gen.Raw.Steps :=
  let x : En (List (List ℕ × List ℕ × List ℕ)) := c.mapM fun s => do let r ← encStep s.1; return (r.1, r.2, s.2)
  let (r, s) := (x.run.run ({}, #[]) : Option _ × _)
  r.map fun r => (s.2.toList, r)

def encEnv : {ζ : Sigs} → {E : Env ζ} → EnvCert E → Option (List (ℕ × Pm.NaturalModel.E4.Gen.Raw.Steps))
  | _, _, .nil => some .nil
  | _, _, .defn (ζ := ζ) c q => do if q.isEmpty then encEnv c else return .cons (ζ.length, ← encSteps q) (← encEnv c)
  | _, _, .opaq c _ q => if q.isEmpty then encEnv c else none
  | _, _, .ax c => encEnv c
  | _, _, .quot c => encEnv c
  | _, _, .ind (ζ := ζ) c q => do if q.isEmpty then encEnv c else return .cons (ζ.length, ← encSteps q) (← encEnv c)

def _root_.Pm.NaturalModel.E4.Gen.Tr.show : Tr ζ → String
  | .proof i j => s!"(.proof {i} {j})"
  | .arity i is => s!"(.arity {i} {is})"
  | .conv _ i t => s!"(.conv ? {i} {t.show})"
  | .run n tb t => s!"(.run {n} {repr tb} {t.show})"
  | .var => ".var"
  | .app i j k l a b => s!"(.app {i} {j} {k} {l} {a.show} {b.show})"
  | .lam i j k l b => s!"(.lam {i} {j} {k} {l} {b.show})"
  | .lamP i j tb => s!"(.lamP {i} {j} {repr tb})"
  | .letE i j v b => s!"(.letE {i} {j} {v.show} {b.show})"
  | .const c i j => s!"(.const ``{c} {i} {j})"
  | .ctor c k is ts => s!"(.ctor ``{c} {k} ![{", ".intercalate ((List.ofFn is).map toString)}] ![{", ".intercalate (List.ofFn fun i => (ts i).show)}])"
  | .convG _ i _ t => s!"(.convG ? {i} ? {t.show})"
  | .cas _ i j i' j' s tm k _ is ts => s!"(.cas ? {i} {j} {i'} {j'} {s} {tm.show} {k} ? {List.ofFn is} ![{
      ", ".intercalate (List.ofFn fun i => (ts i).show)}])"
  | .head n _ _ t => s!"(.head {n} ? ? {t.show})"
  | .fix _ _ ra p i is iv iB t => s!"(.fix ? ? {ra} {p} {i} {is} {iv} {iB} {t.show})"
  | .rcall v i j is ps sp _ ds k _ ts => s!"(.rcall {v} {i} {j} {is} {ps} {sp} ? ({ds.length} more steps) {k} ? ![{
      ", ".intercalate (List.ofFn fun i => (ts i).show)}])"

open Lean Hydropus Erasure EraseProof _root_.NaturalModel.E4.Gen _root_.NaturalModel.E4.Gen.Mach in
/-- The writer with the type that `cert_correct` asks for. -/
def findJ (keep : List Name) (add : Bool) {ζ : Sigs} (E : Env ζ) (B : EraseProof.Binds ζ) (P ds : List ConstantInfo)
    (lu : GlobalDeclarations) (η : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0) (ub : LBTerm) : Except String (JCert E) := do
  let fuel := 400000
  -- a kept constant is at levels that are not 0
  let isOp (c : Name) : Bool := (opsAt lu).contains (c, .nil)
  let S₀ : List At := (keep.filter (!isOp ·)).map fun c => (c, match B c with
    | some (.const (nl := nl) _) => List.replicate nl false
    | _ => .nil)
  let ops := (if add then .cons ``Nat.add .nil else .nil) ++ keep.filter isOp
  let r : Rd ζ := ⟨P, B, ds, lu, S₀ ++ ops.map fun c => (c, .nil), #[], 0⟩
  let (main, L) ← (tree (E := E) fuel r t (mN η) (an ub)).run .nil
  let mut L := L
  let mut kept : List (Pm.NaturalModel.E4.Gen.Kept E) := .nil
  for (c, _) in S₀ do
    match B c, lookupConst (mapLenvA lu) (toKername c) with
    | some (.const (kind := .def) (nl := nl) θ), some ⟨some body⟩ =>
      for x in L do
        if x.1 = θ.position && x.2.all (· ≠ 0) then
          let ls : Fin nl → Metalean.Level 0 := fun i => lvl (x.2.getD i.val 0)
          let (k, L') ← (tree (E := E) fuel { r with lo := headPos θ + 1 } ((E.get θ).defValue{ls}) ((E.get θ).constType{ls}) body).run L
          kept := .cons ⟨c, x.2, k.2, k.1⟩ kept
          L := L'
    | _, _ => throw s!"kind or body of {c}"
  let mut os : List (Name × List (Step E 0 × List ℕ)) := .nil
  -- the operations at the same time, each with its own instances
  let ts := ops.map fun c => (c, Task.spawn (prio := .dedicated) fun _ => match (cst0 B c).bind fun θ => opE E r η θ.2 c with
    | some es => (opC (E := E) fuel es).run .nil
    | none => .error s!"the operation {c}")
  for (c, t) in ts do
    let (q, L') ← t.get
    os := .cons (c, q) os
    L := L'.filter (!L.contains ·) ++ L
  let (env, L') ← (findEnv fuel (valsOf P B E) E).run L
  return ⟨⟨L', env, main.2⟩, main.1, S₀, kept, os.reverse⟩

unsafe def againImpl {F : {ζ : Sigs} → Env ζ → Type} {ζ : Sigs} {E : Env ζ} (c : F E) {ζ' : Sigs} (E' : Env ζ') : Except String (F E') :=
  .ok (unsafeCast c)

/-- The certificate `c` over `E'`, which the caller got from the same call as `E`, so that it is `E`. The test checks it over `E'`. -/
@[implemented_by againImpl] opaque again {F : {ζ : Sigs} → Env ζ → Type} {ζ : Sigs} {E : Env ζ} (c : F E) {ζ' : Sigs} (E' : Env ζ') :
    Except String (F E')

open Lean Hydropus Hydropus.Univ Erasure EraseProof _root_.NaturalModel.E4.Gen _root_.NaturalModel.E4.Gen.Mach GenMachTest in
/-- **All premises of `cert_is` and `cert_eq` for the term `e` and the number `i`**; `keep` are the kept constants and operations, `add` adds `Nat.add`
to them. It is an error if one does not hold, or if a changed certificate or the number `i + 1` is accepted. With `dump` it prints the certificates as numbers. -/
def premises (e : Lean.Expr) (i : ℕ) (keep : List Name) (add : Bool) (dump : Bool := false) (fuel : ℕ := 400000) : Elab.TermElabM Unit := do
  -- the class reads the unfolding equations of recursive definitions, and Lean makes them only when they are asked for
  for c in e.getUsedConstants do discard <| Meta.getUnfoldEqnFor? c
  let s := (← Hydropus.sourceOf {} e).toUserSource.src
  let v := classView (EnvView.ofEnvironment (← getEnv)) s
  let ns := classNames v s.cfg s.e
  let P := classP v ns
  let out := match kernelPure ({} : Hydropus.Config).route.box s with
    | .ok ds => (Hydropus.emit {} ds).toBool
    | .error _ => false
  unless boxB s && inClass 300 ns v s && out do throwError "boxB {boxB s}, inClass {inClass 300 ns v s}, module {out}"
  let spawn {α : Type} (f : Unit → α) : Task α := Task.spawn f .dedicated
  let qs ← eqnsOf (.cons ``Nat.add keep)
  let good₃ := spawn fun _ => isEqB (fun E B T => findRefl fuel P E B T (byEqns B qs)) 7 300 i P s.e
  -- the certificates at hand, to change them
  let some (decls, lenv, tb) := runM s.view s.cfg s.e | throwError "front"
  let some lu := decEnv (natTest? lenv) lenv | throwError "decoding"
  let some ub := decC (natTest? lenv) tb | throwError "decoding of the term"
  let .ok g := buildEnvL 300 P.length P | throwError "no environment"
  let some p := natTermAt g 300 300 s.e | throwError "no term"
  let ds := _root_.NaturalModel.E4.Gen.declsIn P decls
  let (η, t) := p.1
  let q := spawn fun _ => find fuel P g.E g.B t (natLitM η i) (mN η) (byEqns g.B qs t)
  let c ← match findJ keep add g.E g.B P ds lu η t ub.1 with
    | .ok c => pure c
    | .error m => throwError "{m}"
  let q ← match q.get with
    | .ok q => pure q
    | .error m => throwError "{m}"
  let good₁ := spawn fun _ => derivedJB (fun E _ _ _ _ _ _ _ => again (F := JCert) c E) 7 300 P s
  let good₂ := spawn fun _ => isNatB (fun E _ _ _ _ => again (F := ProgCert) q E) 7 300 i P s.e
  let envSteps (c : EnvCert g.E) : ℕ := ((lens c).map (·.2.size)).sum
  logInfo m!"erasure: {c.main.main.length} steps, kept {c.kept.map fun k => (k.c, k.us, k.cert.length, k.tree.cases)} (levels, steps, cases), {c.main.L.length} instances, environment {envSteps c.main.env} steps, operations {
    c.ops.map fun p => (p.1, p.2.length)}; number {i}: {q.main.length} steps, {q.L.length} instances, environment {envSteps q.env} steps"
  let good (c : JCert g.E) : Bool := c.ok 7 P g.B ds lu η t ub.1
  let num (c : ProgCert g.E) (j : ℕ) : Bool := jdIn 7 c ⟨.nil, t, natLitM η j, mN η⟩
  let changed : List (String × (Unit → Bool)) :=
    .cons ("the places in the tree one too high", fun _ => good { c with tree := c.tree.map (· + 1) }) <|
    .cons ("the tree is a proof", fun _ => good { c with tree := .proof 0 1 }) <|
    .cons ("no instance", fun _ => good { c with main := { c.main with L := .nil } }) <|
    .cons ("no certificate for a kept constant", fun _ => !c.S₀.isEmpty && good { c with kept := .nil }) <|
    .cons ("the equations of the branches are other ones", fun _ => c.kept.any (·.tree.cases ≠ 0) &&
      good { c with kept := c.kept.map fun k => { k with tree := k.tree.map id (· + 1) } }) <|
    .cons ("the places in the trees of the kept constants one too high", fun _ => !c.S₀.isEmpty &&
      good { c with kept := c.kept.map fun k => { k with tree := k.tree.map (· + 1) } }) <|
    .cons ("no kept constant", fun _ => !c.S₀.isEmpty && good { c with S₀ := .nil }) <|
    .cons ("the first operation is not kept", fun _ => !c.ops.isEmpty && good { c with ops := c.ops.drop 1 }) <|
    .cons ("the last step for an operation is removed", fun _ => c.ops.any fun o =>
      good { c with ops := c.ops.map fun p => if p.1 = o.1 then (p.1, p.2.dropLast) else p }) <|
    .cons ("the operations have the certificates of others", fun _ => c.ops.length > 1 &&
      good { c with ops := (c.ops.map (·.1)).zip ((c.ops.map (·.2)).rotateLeft 1) }) <|
    .cons ("another number", fun _ => num q (i + 1)) <|
    .cons ("the last step for the number is removed", fun _ => num { q with main := q.main.dropLast } i) <|
    .cons ("no instance for the number", fun _ => num { q with L := .nil } i) <|
    .cons ("the certificates at hand are refused", fun _ => !(good c && num q i)) .nil
  -- seven threads
  let threads := (List.range 7).map fun k => spawn fun _ =>
    (changed.zipIdx.filter fun (x, j) => j % 7 = k && x.2 ()).map (·.1.1)
  unless good₁.get do throwError "the certificate of the erasure"
  unless good₂.get do throwError "the certificate of the number"
  unless good₃.get do throwError "the proof by reflexivity"
  for r in threads do
    unless r.get.isEmpty do throwError "a changed certificate is accepted, or the original refused: {r.get}"
  if dump then
    let some main := encSteps c.main.main | throwError "a rule or term that the format does not have"
    let some env := encEnv c.main.env | throwError "environment: a rule or term that the format does not have"
    let some ks := c.kept.mapM fun k => (encSteps k.cert).map (k.c, k.us, ·, k.tree) | throwError "kept: a rule or term that the format does not have"
    IO.println s!"L {c.main.L}\nenv {env}\nmain {main}\ntree {c.tree.show}"
    for k in ks do IO.println s!"kept {k.1} {k.2.1} {k.2.2.1}\ntree {k.2.2.2.show}"
    let some main := encSteps q.main | throwError "number: a rule or term that the format does not have"
    let some env := encEnv q.env | throwError "number, environment: a rule or term that the format does not have"
    IO.println s!"number {i}: L {q.L}\nenv {env}\nmain {main}"

/-- The value of a definition. -/
def valueOf (n : Lean.Name) : Lean.Elab.TermElabM Lean.Expr := do
  let some e := ((← Lean.getEnv).find? n).bind (·.value?) | throwError "no value"
  return e

end Pm.Metalean.StructSemantics.Cert.Gen
