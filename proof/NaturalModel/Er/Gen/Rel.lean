import NaturalModel.Er.Names
import NaturalModel.Struct3.SK.GenParamCase

/-!
# The erasure relation for general programs

`ErG X C e tb`: the λ□ term `tb` is an erasure of the term `e` in the context `C`. It extends
`Er` (`Er/Rel.lean`) by the forms that the shipped eraser emits for real programs.

* `Cx m n`, the context of a node: the typing context `Γ` with `n` variables; the scope of `e` and
  `tb` with `m` variables and its substitution `s` into `Γ`; the *guards* `eqs`, equations between
  terms of `Γ` that hold in the branch where the node stands; and for each variable of the scope an
  optional *mark*.
* `cas`: a `case` on data. The branch of a constructor stands in `Γ` extended by the fields, with the
  guards "the scrutinee is this constructor applied to the fields" and "its indices are those of the
  constructor". No motive and no induction
  hypothesis occur: the recursion is in `fix`. A branch binds the fields in the emitted order.
* `fix`, `recCall`: a local or global fixpoint. In its bodies the variables of the fixpoint are
  marked; a marked variable may only be used in a call with all its arguments, at arguments that are
  smaller than those of the current call by the oracle `Dc`.
* `run`: administrative steps of λ□ (inlined matchers, projections, `let`s of functions), given by
  the oracle `Sim`.
* `ctor`: the parameters are emitted as erasures of terms, not as boxes.
* `absurd`: a branch whose guards cannot hold, by the oracle `Ab`.
* `const`, `ctor`, `cas` ask `Allow` at the zero pattern of the level arguments.

A recursor is no form of the relation: `conv` and `cas` cover `casesOn`, and `fix` with `conv` (the
computation rule) covers `rec`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.SK.GP (lams)

variable {ζ : Sigs}

/-! ## Contexts -/

/-- An equation between two terms of the context. -/
abbrev Guards (ζ : Sigs) (n : Nat) : Type := List (Expr ζ 0 n × Expr ζ 0 n)

/-- **The mark of a variable that stands for a fixpoint.** `lab` names the measure, `mem` the member
of the mutual fixpoint, `nargs` the number of arguments that every call has; `prm` are the terms the
measure depends on; `curMem`, `cur` are the member and the arguments of the call that is being
computed. -/
structure Mark (ζ : Sigs) (L : Type) (n : Nat) where
  lab : L
  mem : Nat
  nargs : Nat
  prm : List (Expr ζ 0 n)
  curMem : Nat
  cur : List (Expr ζ 0 n)

/-- The mark in a longer context, along a weakening `w`. -/
def Mark.over {L : Type} {n n' : Nat} (μ : Mark ζ L n) (w : Expr ζ 0 n → Expr ζ 0 n') : Mark ζ L n' :=
  { μ with prm := μ.prm.map w, cur := μ.cur.map w }

/-- **The context of a node.** -/
structure Cx (ζ : Sigs) (L : Type) (m n : Nat) where of ::
  Γ : Ctx ζ 0 0 n
  eqs : Guards ζ n
  s : Subst ζ 0 m n
  mk : Fin m → Option (Mark ζ L n)

namespace Cx

variable {L : Type} {m n : Nat}

/-- The typing context extended by `Δ`, along the weakening `w`; the scope stays. -/
def over (C : Cx ζ L m n) {n' : Nat} (Δ : Ctx ζ 0 n n') (w : Expr ζ 0 n → Expr ζ 0 n') :
    Cx ζ L m n' where
  Γ := C.Γ ++ Δ
  eqs := C.eqs.map fun p => (w p.1, w p.2)
  s := fun v => w (C.s v)
  mk := fun v => (C.mk v).map fun μ => μ.over w

/-- `k` unmarked variables of the scope, with values `xs`. -/
def bind (C : Cx ζ L m n) {k : Nat} (xs : Fin k → Expr ζ 0 n) : Cx ζ L (m + k) n where
  Γ := C.Γ
  eqs := C.eqs
  s := Fin.append C.s xs
  mk := Fin.append C.mk fun _ => none

/-- `k` marked variables of the scope, with values `fs`. -/
def bindFix (C : Cx ζ L m n) {k : Nat} (fs : Fin k → Expr ζ 0 n) (μs : Fin k → Mark ζ L n) :
    Cx ζ L (m + k) n where
  Γ := C.Γ
  eqs := C.eqs
  s := Fin.append C.s fs
  mk := Fin.append C.mk fun i => some (μs i)

/-- One more guard. -/
def guard (C : Cx ζ L m n) (a b : Expr ζ 0 n) : Cx ζ L m n := { C with eqs := (a, b) :: C.eqs }

/-- More guards. -/
def guards (C : Cx ζ L m n) (G : Guards ζ n) : Cx ζ L m n := { C with eqs := G ++ C.eqs }

/-- The context under a `λ`. -/
def ext (C : Cx ζ L m n) (t : Expr ζ 0 n) : Cx ζ L (m + 1) (n + 1) where
  Γ := C.Γ.snoc t
  eqs := C.eqs.map fun p => (p.1.wk, p.2.wk)
  s := C.s.lift
  mk := Fin.snoc (α := fun _ => Option (Mark ζ L (n + 1)))
    (fun v => (C.mk v).map fun μ => μ.over Expr.wk) none

/-- The context under a kept `let`. -/
def letv (C : Cx ζ L m n) (v : Expr ζ 0 n) : Cx ζ L (m + 1) n where
  Γ := C.Γ
  eqs := C.eqs
  s := C.s.extend v
  mk := Fin.snoc (α := fun _ => Option (Mark ζ L n)) C.mk none

/-- The context of a closed term. -/
def nil : Cx ζ L 0 0 := ⟨.nil, List.nil, Subst.id, Fin.elim0⟩

end Cx

/-! ## Parameters of the relation -/

/-- The heads that may be kept, at a zero pattern of their level arguments. -/
structure AllowG (ζ : Sigs) where
  const : ∀ {kind : ConstKind} {nl : Nat}, Head ζ (.const kind nl) → ZPat nl → Prop
  ctor : ∀ {ι : IndSig}, Head ζ (.inductive ι) → ZPat ι.nlevels → Prop
  cas : ∀ {ι : IndSig}, Head ζ (.inductive ι) → ZPat ι.nlevels → Prop
  quot : Head ζ .quot → Prop

/-- The names and the oracles.

* `N`: the emitted names; `pf`, `ty`: the oracles for proofs and for terms of an arity;
* `Cv Γ G a b`: `a` may be replaced by `b` where the guards `G` hold;
* `Ab Γ G`: the guards `G` cannot hold;
* `Sim m t t'`: every value of `t'` is a value of `t`, in the scope `m`;
* `Dc Γ G μ as`: the arguments `as` of a call through a variable marked `μ` are smaller than those of
  the current call. -/
structure Sys (ζ : Sigs) (L : Type) where
  N : Names ζ
  pf : ProofOracle ζ
  ty : ProofOracle ζ
  A : AllowG ζ
  Cv : ∀ {n : Nat}, Ctx ζ 0 0 n → Guards ζ n → Expr ζ 0 n → Expr ζ 0 n → Prop
  Ab : ∀ {n : Nat}, Ctx ζ 0 0 n → Guards ζ n → Prop
  Sim : Nat → LBTerm → LBTerm → Prop
  Dc : ∀ {n : Nat}, Ctx ζ 0 0 n → Guards ζ n → Mark ζ L n → List (Expr ζ 0 n) → Prop

/-- The emitted constructor: parameters `tps`, and the fields of `args` in the emitted order. -/
def ctorTerm (nm : CtorName) (tps args : List LBTerm) : LBTerm :=
  mkApps (.construct nm.ind nm.tag List.nil) (tps ++ nm.order.map fun i => args.getD i .box)

/-! ## The branch of a constructor -/

section Branch

variable {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (c : Fin (ι.nctors si))
  (ls : Fin ι.nlevels → Level 0) {n : Nat}

/-- Weakening by the fields of a constructor. -/
def wkF (e : Expr ζ 0 n) : Expr ζ 0 (n + (ι.ctors si c).nfields + (ι.ctors si c).nrecFields) :=
  (e.wkN (ι.ctors si c).nfields).wkN (ι.ctors si c).nrecFields

/-- The constructor applied to the variables of its fields. -/
def fieldNode (ps : Fin ι.nparams → Expr ζ 0 n) :
    Expr ζ 0 (n + (ι.ctors si c).nfields + (ι.ctors si c).nrecFields) :=
  .ctor η si c ls ((ι.ctors si c).fieldParams ps) (ι.ctors si c).fieldOrdinary
    (ι.ctors si c).fieldRecursive

/-- The fields in the emitted order `ord` (positions in "ordinary fields, then recursive fields"). -/
def fieldArg (ord : List Nat) (j : Fin ord.length) :
    Expr ζ 0 (n + (ι.ctors si c).nfields + (ι.ctors si c).nrecFields) :=
  (List.ofFn (ι.ctors si c).fieldOrdinary ++ List.ofFn (ι.ctors si c).fieldRecursive).getD
    (ord.get j) (.sort .zero)

variable {η si c ls}

/-- The index `i` of the constructor applied to the variables of its fields. -/
def fieldIndex (E : Env ζ) (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (c : Fin (ι.nctors si))
    (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n) (i : Fin (ι.nindices si)) :
    Expr ζ 0 (n + (ι.ctors si c).nfields + (ι.ctors si c).nrecFields) :=
  ((E.get η).block.ctors si c).targetIndex ls ((ι.ctors si c).fieldParams ps)
    (ι.ctors si c).fieldOrdinary i

/-- The equations between the indices `is` of the scrutinee and those of the constructor. -/
def indexGuards (E : Env ζ) (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (c : Fin (ι.nctors si))
    (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n)
    (is : Fin (ι.nindices si) → Expr ζ 0 n) :
    Guards ζ (n + (ι.ctors si c).nfields + (ι.ctors si c).nrecFields) :=
  List.ofFn fun i => (wkF si c (is i), fieldIndex E η si c ls ps i)

/-- **The context of the branch of a constructor**: the fields are added to the typing context, the
scope gets them in the emitted order, and the guards say that the scrutinee `maj` is the
constructor applied to the fields and that its indices `is` are those of the constructor. The
equations of the indices do not follow from that of the scrutinee: in a model the types at two
indices may have one code. -/
def Cx.branch {L : Type} {m : Nat} (E : Env ζ) (C : Cx ζ L m n) (η : Head ζ (.inductive ι))
    (si : Fin ι.nsorts) (c : Fin (ι.nctors si)) (ls : Fin ι.nlevels → Level 0)
    (ps : Fin ι.nparams → Expr ζ 0 n) (is : Fin (ι.nindices si) → Expr ζ 0 n) (maj : Expr ζ 0 n)
    (ord : List Nat) :
    Cx ζ L (m + ord.length) (n + (ι.ctors si c).nfields + (ι.ctors si c).nrecFields) :=
  (((C.over (((E.get η).block.ctors si c).fieldTele η ls ps) (wkF si c)).guards
    (indexGuards E η si c ls ps is)).guard
    (wkF si c maj) (fieldNode η si c ls ps)).bind (fieldArg si c ord)

end Branch

/-! ## The body of a fixpoint -/

/-- The context of the body of member `i`: the typing context is extended by the arguments `Δ i`, the
scope by the marked variables of all members and then by the arguments. -/
def Cx.fixBody {L : Type} {m n Ns : Nat} (C : Cx ζ L m n) (lab : L) (prm : List (Expr ζ 0 n))
    (f : Fin Ns → Expr ζ 0 m) (k : Fin Ns → Nat) (Δ : (i : Fin Ns) → Ctx ζ 0 n (n + k i))
    (i : Fin Ns) : Cx ζ L (m + Ns + k i) (n + k i) :=
  ((C.over (Δ i) fun e => e.wkN (k i)).bindFix (fun j => ((f j).subst C.s).wkN (k i))
    (fun j => ⟨lab, j.val, k j, prm.map fun e => e.wkN (k i), i.val,
      List.ofFn fun a : Fin (k i) => .var (Fin.natAdd n a)⟩)).bind fun a => .var (Fin.natAdd n a)

/-! ## The relation -/

variable {L : Type}

/-- **The erasure relation for general programs.** -/
inductive ErG (E : Env ζ) (X : Sys ζ L) :
    {m n : Nat} → Cx ζ L m n → Expr ζ 0 m → LBTerm → Prop
  | box {m n : Nat} {C : Cx ζ L m n} {e : Expr ζ 0 m} :
      (X.pf C.Γ (e.subst C.s) || X.ty C.Γ (e.subst C.s)) = true → ErG E X C e .box
  | conv {m n : Nat} {C : Cx ζ L m n} {e e' : Expr ζ 0 m} {tb : LBTerm} :
      X.Cv C.Γ C.eqs (e.subst C.s) (e'.subst C.s) → ErG E X C e' tb → ErG E X C e tb
  | absurd {m n : Nat} {C : Cx ζ L m n} {e : Expr ζ 0 m} {tb : LBTerm} :
      X.Ab C.Γ C.eqs → closedn m tb = true → ErG E X C e tb
  | run {m n : Nat} {C : Cx ζ L m n} {e : Expr ζ 0 m} {tb tb' : LBTerm} :
      X.Sim m tb tb' → closedn m tb = true → ErG E X C e tb' → ErG E X C e tb
  | var {m n : Nat} {C : Cx ζ L m n} (v : Var m) :
      C.mk v = none → ErG E X C (.var v) (.bvar (m - 1 - v.val))
  | app {m n : Nat} {C : Cx ζ L m n} {f a : Expr ζ 0 m} {tf ta : LBTerm} :
      X.pf C.Γ ((Expr.app f a).subst C.s) = false → ErG E X C f tf → ErG E X C a ta →
      ErG E X C (.app f a) (.app tf ta)
  | lam {m n : Nat} {C : Cx ζ L m n} {t : Expr ζ 0 m} {b : Expr ζ 0 (m + 1)} {tb : LBTerm} :
      X.pf C.Γ ((Expr.lam t b).subst C.s) = false → ErG E X (C.ext (t.subst C.s)) b tb →
      ErG E X C (.lam t b) (.lambda .anon tb)
  | lamP {m n : Nat} {C : Cx ζ L m n} {t : Expr ζ 0 m} {b : Expr ζ 0 (m + 1)} {tb : LBTerm} :
      X.pf C.Γ ((Expr.lam t b).subst C.s) = true → closedn (m + 1) tb = true →
      ErG E X C (.lam t b) (.lambda .anon tb)
  | letE {m n : Nat} {C : Cx ζ L m n} {t v : Expr ζ 0 m} {b : Expr ζ 0 (m + 1)}
      {va tb : LBTerm} :
      ErG E X C v va → ErG E X (C.letv (v.subst C.s)) b tb →
      ErG E X C (.letE t v b) (.letIn .anon va tb)
  | const {m n : Nat} {C : Cx ζ L m n} {kind : ConstKind} {nl : Nat}
      (η : Head ζ (.const kind nl)) (ls : Fin nl → Level 0) :
      X.pf C.Γ (.const η ls) = false → X.A.const η (zpat ls) →
      ErG E X C (.const η ls) (.const (X.N.cst η (zpat ls)))
  | ctor {m n : Nat} {C : Cx ζ L m n} {ι : IndSig}
      (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (c : Fin (ι.nctors si))
      (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 m)
      (fds : Fin (ι.ctors si c).nfields → Expr ζ 0 m)
      (recFds : Fin (ι.ctors si c).nrecFields → Expr ζ 0 m)
      (tf : Fin (ι.ctors si c).nfields → LBTerm) (tr : Fin (ι.ctors si c).nrecFields → LBTerm)
      -- the emitted parameters: erasures of typed terms (in a copied sort, those of the container)
      (qs : Fin (X.N.ctor η si.val c.val).npars → Expr ζ 0 m)
      (Qs : Fin (X.N.ctor η si.val c.val).npars → Expr ζ 0 n)
      (tq : Fin (X.N.ctor η si.val c.val).npars → LBTerm) :
      X.A.ctor η (zpat ls) → (∀ p, E[C.Γ] ⊢ (qs p).subst C.s : Qs p) →
      (∀ p, ErG E X C (qs p) (tq p)) → (∀ f, ErG E X C (fds f) (tf f)) →
      (∀ f, ErG E X C (recFds f) (tr f)) →
      ErG E X C (.ctor η si c ls ps fds recFds)
        (ctorTerm (X.N.ctor η si.val c.val) (List.ofFn tq) (List.ofFn tf ++ List.ofFn tr))
  | quotMk {m n : Nat} {C : Cx ζ L m n} (η : Head ζ .quot) (l : Level 0)
      (α r a : Expr ζ 0 m) {ta : LBTerm} :
      X.A.quot η → ErG E X C a ta → ErG E X C (.quotMk η l α r a) ta
  | quotLift {m n : Nat} {C : Cx ζ L m n} (η : Head ζ .quot)
      (l₁ l₂ : Level 0) (α r β f h a : Expr ζ 0 m) {tf ta : LBTerm} :
      X.pf C.Γ ((Expr.quotLift η l₁ l₂ α r β f h a).subst C.s) = false → X.A.quot η →
      ErG E X C f tf → ErG E X C a ta →
      ErG E X C (.quotLift η l₁ l₂ α r β f h a) (.app tf ta)
  | cas {m n : Nat} {C : Cx ζ L m n} {e maj : Expr ζ 0 m} {ι : IndSig}
      (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (ls : Fin ι.nlevels → Level 0)
      (ps : Fin ι.nparams → Expr ζ 0 n) (is : Fin (ι.nindices si) → Expr ζ 0 n)
      (iid : InductiveId) (np : Nat) (tmaj : LBTerm) (brs : List (List BinderName × LBTerm))
      (nms : Fin (ι.nctors si) → List BinderName) (tb : Fin (ι.nctors si) → LBTerm) :
      X.A.cas η (zpat ls) → X.pf C.Γ (e.subst C.s) = false → X.pf C.Γ (maj.subst C.s) = false →
      E[C.Γ] ⊢ maj.subst C.s : .ind η si ls ps is →
      -- the emitted inductive, and one branch for each constructor
      (∀ c : Fin (ι.nctors si), (X.N.ctor η si.val c.val).ind = iid ∧ (X.N.ctor η si.val c.val).npars = np) →
      (∀ c, brs[(X.N.ctor η si.val c.val).tag]? = some (nms c, tb c)) →
      (∀ br ∈ brs, ∃ c, br = (nms c, tb c)) →
      (∀ c, (nms c).length = (X.N.ctor η si.val c.val).order.length) →
      ErG E X C maj tmaj →
      (∀ c, ErG E X (C.branch E η si c ls ps is (maj.subst C.s) (X.N.ctor η si.val c.val).order)
        (e.wkN (X.N.ctor η si.val c.val).order.length) (tb c)) →
      ErG E X C e (.case (iid, np) tmaj brs)
  | fix {m n : Nat} {C : Cx ζ L m n} {Ns : Nat} (i₀ : Fin Ns) (f : Fin Ns → Expr ζ 0 m)
      (k ra : Fin Ns → Nat) (Δ : (i : Fin Ns) → Ctx ζ 0 n (n + k i))
      (B : (i : Fin Ns) → Expr ζ 0 (n + k i)) (lab : L) (prm : List (Expr ζ 0 n))
      (tb : Fin Ns → LBTerm) :
      -- each member has the type `Π Δ, B`, and its value is no proof
      (∀ i, E[C.Γ] ⊢ (f i).subst C.s : (Δ i).pi (B i)) →
      (∀ i, X.pf (C.Γ ++ Δ i) (((f i).subst C.s).applyBound (k i)) = false) →
      (∀ p ∈ prm, ∃ T, E[C.Γ] ⊢ p : T) → (∀ i, ra i < k i) →
      (∀ i, ErG E X (C.fixBody lab prm f k Δ i) (((f i).wkN Ns).applyBound (k i)) (tb i)) →
      ErG E X C (f i₀) (.fix (List.ofFn fun i => ⟨.anon, lams (k i) (tb i), ra i⟩) i₀.val)
  | recCall {m n : Nat} {C : Cx ζ L m n} (v : Var m) (μ : Mark ζ L n)
      (as : Fin μ.nargs → Expr ζ 0 m) (tas : Fin μ.nargs → LBTerm) :
      C.mk v = some μ → X.pf C.Γ (((Expr.var v).apps as).subst C.s) = false →
      X.Dc C.Γ C.eqs μ (List.ofFn fun a => (as a).subst C.s) → (∀ a, ErG E X C (as a) (tas a)) →
      ErG E X C ((Expr.var v).apps as) (mkApps (.bvar (m - 1 - v.val)) (List.ofFn tas))

/-! ## An erasure has the free variables of the scope -/

theorem closedn_mkApps {k : Nat} {t : LBTerm} {as : List LBTerm} :
    closedn k (mkApps t as) = true ↔ closedn k t = true ∧ ∀ a ∈ as, closedn k a = true :=
  LBEvalFuel.closedn_mkApps'

theorem closedn_lams' : ∀ (n k : Nat) (b : LBTerm), closedn k (lams n b) = closedn (k + n) b
  | 0, _, _ => rfl
  | n + 1, k, b => by
    show closedn (k + 1) (lams n b) = _
    rw [closedn_lams' n (k + 1) b, Nat.add_right_comm, Nat.add_assoc]

theorem closednB_iff {k : Nat} : ∀ {brs : List (List BinderName × LBTerm)},
    closednB k brs = true ↔ ∀ br ∈ brs, closedn (k + br.1.length) br.2 = true
  | []=> by simp [closednB]
  | (ns, b) :: brs => by
    simp only [closednB, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, closednB_iff]

theorem closednD_iff {k : Nat} : ∀ {ds : List (@FixDef LBTerm)},
    closednD k ds = true ↔ ∀ d ∈ ds, closedn k d.body = true
  | [] => by simp [closednD]
  | ⟨na, b, a⟩ :: ds => by
    simp only [closednD, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, closednD_iff]

theorem closedn_ctorTerm {k : Nat} {nm : CtorName} {tps args : List LBTerm}
    (hp : ∀ a ∈ tps, closedn k a = true) (ha : ∀ a ∈ args, closedn k a = true) :
    closedn k (ctorTerm nm tps args) = true := by
  refine closedn_mkApps.2 ⟨rfl, fun a h => ?_⟩
  rcases List.mem_append.1 h with h | h
  · exact hp a h
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    rw [List.getD_eq_getElem?_getD]
    cases hi : args[i]? with
    | none => rfl
    | some b => exact ha b (List.mem_of_getElem? hi)

/-- **An erasure has the free variables of its scope.** -/
theorem ErG.closed {E : Env ζ} {X : Sys ζ L} {m n : Nat} {C : Cx ζ L m n} {e : Expr ζ 0 m}
    {tb : LBTerm} (h : ErG E X C e tb) : closedn m tb = true := by
  induction h with
  | box _ => rfl
  | conv _ _ ih => exact ih
  | absurd _ hc => exact hc
  | run _ hc _ _ => exact hc
  | var v _ => have := v.isLt; simp only [closedn]; exact decide_eq_true (by omega)
  | app _ _ _ ihf iha => simp only [closedn, ihf, iha, Bool.and_self]
  | lam _ _ ih => exact ih
  | lamP _ hb => exact hb
  | letE _ _ ihv ihb => simp only [closedn, ihv, ihb, Bool.and_self]
  | const η ls _ _ => rfl
  | ctor η si c ls ps fds recFds tf tr qs Qs tq _ _ _ _ _ ihq ihf ihr =>
    refine closedn_ctorTerm (fun a ha => ?_) fun a ha => ?_
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact ihq i
    · rcases List.mem_append.1 ha with ha | ha <;> obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exacts [ihf i, ihr i]
  | quotMk _ _ _ _ _ _ _ ih => exact ih
  | quotLift _ _ _ _ _ _ _ _ _ _ _ _ _ ihf iha => simp only [closedn, ihf, iha, Bool.and_self]
  | cas η si ls ps is iid np tmaj brs nms tb _ _ _ _ _ _ hbr hlen _ _ ihmaj ihb =>
    simp only [closedn, ihmaj, Bool.true_and]
    refine closednB_iff.2 fun br hb => ?_
    obtain ⟨c, rfl⟩ := hbr br hb
    rw [hlen c]
    exact ihb c
  | @fix m n C Ns i₀ f k ra Δ B lab prm tb _ _ _ _ _ ih =>
    simp only [closedn]
    refine closednD_iff.2 fun d hd => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    simp only [closedn_lams', List.length_ofFn]
    exact ih i
  | recCall v μ as tas _ _ _ _ iha =>
    refine closedn_mkApps.2 ⟨?_, fun a ha => ?_⟩
    · have := v.isLt; simp only [closedn]; exact decide_eq_true (by omega)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact iha i

end NaturalModel.E4.Gen
