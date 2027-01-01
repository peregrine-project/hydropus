import NaturalModel.Er.Gen.Check
import NaturalModel.Er.Gen.Guarded

/-!
# The checker for a program

`ckG`: the checker of `ErG` (see `Check.lean`). `fixCk`: the body of a recursive definition, by the theorem on
recursion `erG_rec`. `srcTied_of_ck`: **if the checker accepts the declared body of every kept constant, the
declarations are tied to the kernel values**, with no given constant. The kept constants are those of a list, at
level arguments that are `0`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.ProgModel.SlowF (holds_of_toBool checkTypedP)
open EraseProof.ProgModel.SlowW (recSel)
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.SK.GP (lams)
open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)

variable {ζ : Sigs} {E : Env ζ} {ρ : RParams} {N : Names ζ} {A : AllowG ζ}

/-! ## Terms that are erased -/

def synCk {n : Nat} : (T : Expr ζ 0 n) → Ck (SynArity T)
  | .sort u => .ok ⟨.sort u⟩
  | .forallE A B => do let ⟨h⟩ ← synCk B; pure ⟨.forallE A h⟩
  | _ => noCk

theorem pi_of_syn {n : Nat} {T : Expr ζ 0 n} (h : SynArity T) :
    ∃ (k : Nat) (Δ : Ctx ζ 0 n (n + k)) (u : Level 0), T = Ctx.pi (.sort u) Δ := by
  suffices h' : ∃ (m : Nat) (Δ : Ctx ζ 0 n m) (u : Level 0), T = Ctx.pi (.sort u) Δ by
    obtain ⟨m, Δ, u, e⟩ := h'
    obtain ⟨k, rfl⟩ : ∃ k, m = n + k := by
      clear e u
      induction Δ with
      | nil => exact ⟨0, rfl⟩
      | snoc _ _ ih => obtain ⟨k, rfl⟩ := ih; exact ⟨k + 1, rfl⟩
    exact ⟨k, Δ, u, e⟩
  induction h with
  | sort u => exact ⟨_, .nil, u, rfl⟩
  | @forallE n A B _ ih =>
    obtain ⟨m, Δ, u, rfl⟩ := ih
    exact ⟨m, (Tele.nil.snoc A) ++ Δ, u, 
      (show Ctx.pi (.sort u) ((Tele.nil.snoc A) ++ Δ) = _ from Tele.foldr_append _ _ _ _).symm⟩

theorem isArity_of_syn {n : Nat} {Γ : Ctx ζ 0 0 n} {T : Expr ζ 0 n} {l : Level 0} (hT : E[Γ] ⊢ T : .sort l)
    (h : SynArity T) : IsArity E Γ T := by
  obtain ⟨k, Δ, u, e⟩ := pi_of_syn h
  exact ⟨k, Δ, u, e ▸ .single ⟨l, hT⟩⟩

/-- Some steps at the head of a type. -/
def whn (E : Env ζ) {n : Nat} : Nat → Expr ζ 0 n → Expr ζ 0 n
  | 0, T => T
  | f + 1, T => match headStep E T with
    | some T' => whn E f T'
    | none => T

/-- A term of an arity: a type or a type former. -/
def tyArCk (hE : EnvWF E) {n : Nat} (Γ : Ctx ζ 0 0 n) (e : Expr ζ 0 n) : Ck (canonTy E Γ e = true) := do
  let ⟨h⟩ ← ctxCk hE Γ
  let ⟨T, hT⟩ ← (recSel 400).infer hE h e
  let ⟨l, hl⟩ ← (recSel 400).checkIsType hE h T
  let T' := whn E 100 T
  let ⟨hl'⟩ ← checkTypedP (recSel 400) hE h T' (.sort l)
  let ⟨hc⟩ ← (recSel 400).isDefEq hE h (.sort l) T T' hl hl'
  let ⟨hs⟩ ← synCk T'
  pure ⟨canonTy_iff.2 ⟨h, T, hT, isArity_typeEq (.single ⟨l, hc⟩) (isArity_of_syn hl' hs)⟩⟩

def pfCk (E : Env ζ) {n : Nat} (Γ : Ctx ζ 0 0 n) (e : Expr ζ 0 n) (b : Bool) : Ck (pfL2 E Γ e = b) :=
  if h : pfIsG E Γ e b = true then .ok ⟨pf_ofG h⟩ else noCk

section rules

variable (S : CkS E ρ A) {m n : Nat} (C : Cx ζ (Lab ζ) m n)

variable (E ρ N A) in
/-- A checker for smaller terms. -/
abbrev RecT : Type := ∀ {m n : Nat} (C : Cx ζ (Lab ζ) m n) (e : Expr ζ 0 m) (tb : LBTerm),
  Ck (ErG E (genSys E ρ N A) C e tb)

def boxCk (e : Expr ζ 0 m) : Ck (ErG E (genSys E ρ N A) C e .box) :=
  orCk (do
      let ⟨h⟩ ← pfCk E C.Γ (e.subst C.s) true
      pure ⟨.box (by rw [show (genSys E ρ N A).pf = pfL2 E from rfl, h]; rfl)⟩)
    fun _ => do
      let ⟨h⟩ ← tyArCk S.hE C.Γ (e.subst C.s)
      pure ⟨.box (by rw [show (genSys E ρ N A).ty = canonTy E from rfl, h, Bool.or_true])⟩

def varCk (v : Var m) (i : Nat) : Ck (ErG E (genSys E ρ N A) C (.var v) (.bvar i)) :=
  match h : C.mk v with
  | none => do let ⟨e⟩ ← decCk (m - 1 - v.val = i); pure ⟨e ▸ .var v h⟩
  | some _ => noCk

variable (rec : RecT E ρ N A)

def lamCk (t : Expr ζ 0 m) (b : Expr ζ 0 (m + 1)) (tb : LBTerm) :
    Ck (ErG E (genSys E ρ N A) C (.lam t b) (.lambda .anon tb)) :=
  orCk (do
      let ⟨h⟩ ← pfCk E C.Γ ((Expr.lam t b).subst C.s) false
      let ⟨hb⟩ ← rec (C.ext (t.subst C.s)) b tb
      pure ⟨.lam h hb⟩)
    fun _ => do
      let ⟨h⟩ ← pfCk E C.Γ ((Expr.lam t b).subst C.s) true
      let ⟨hc⟩ ← decCk (closedn (m + 1) tb = true)
      pure ⟨.lamP h hc⟩

def letCk (t v : Expr ζ 0 m) (b : Expr ζ 0 (m + 1)) (va tb : LBTerm) :
    Ck (ErG E (genSys E ρ N A) C (.letE t v b) (.letIn .anon va tb)) := do
  let ⟨h₁⟩ ← rec C v va
  let ⟨h₂⟩ ← rec (C.letv (v.subst C.s)) b tb
  pure ⟨.letE h₁ h₂⟩

def constCk {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) (ls : Fin nl → Level 0) (k : Kername) :
    Ck (ErG E (genSys E ρ N A) C (.const η ls) (.const k)) := do
  let ⟨hA⟩ ← S.const η (zpat ls)
  let ⟨hp⟩ ← pfCk E C.Γ (.const η ls) false
  let ⟨e⟩ ← eqLB (.const (N.cst η (zpat ls))) (.const k)
  pure ⟨e ▸ .const (X := genSys E ρ N A) η ls hp hA⟩

def ctorCk {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (c : Fin (ι.nctors si))
    (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 m)
    (fds : Fin (ι.ctors si c).nfields → Expr ζ 0 m) (rs : Fin (ι.ctors si c).nrecFields → Expr ζ 0 m)
    (tb : LBTerm) : Ck (ErG E (genSys E ρ N A) C (.ctor η si c ls ps fds rs) tb) := do
  let nm := N.ctor η si.val c.val
  let args := (unLB tb List.nil).2
  let tps : Fin nm.npars → LBTerm := tup args .box nm.npars
  let rest := args.drop nm.npars
  let tf : Fin (ι.ctors si c).nfields → LBTerm := fun f => rest.getD (nm.order.idxOf f.val) .box
  let tr : Fin (ι.ctors si c).nrecFields → LBTerm := fun f =>
    rest.getD (nm.order.idxOf ((ι.ctors si c).nfields + f.val)) .box
  let qs : Fin nm.npars → Expr ζ 0 m := fun p => if h : p.val < ι.nparams then ps ⟨p.val, h⟩ else .sort .zero
  let ⟨he⟩ ← eqLB (ctorTerm nm (List.ofFn tps) (List.ofFn tf ++ List.ofFn tr)) tb
  let ⟨hA⟩ ← S.ctor η (zpat ls)
  let ⟨hq⟩ ← allCk fun p => typedCk S.hE C.Γ ((qs p).subst C.s)
  let ⟨h₁⟩ ← allCk fun p => rec C (qs p) (tps p)
  let ⟨h₂⟩ ← allCk fun f => rec C (fds f) (tf f)
  let ⟨h₃⟩ ← allCk fun f => rec C (rs f) (tr f)
  pure ⟨he ▸ .ctor (X := genSys E ρ N A) η si c ls ps fds rs tf tr qs (fun p => (hq p).choose) tps hA
    (fun p => (hq p).choose_spec) h₁ h₂ h₃⟩

/-- A kernel term as an application of a variable. -/
def callCk (e : Expr ζ 0 m) (tb : LBTerm) : Ck (ErG E (genSys E ρ N A) C e tb) :=
  match unE e List.nil with
  | (.var v, as) =>
    match hk : C.mk v with
    | some μ => do
      let as' : Fin μ.nargs → Expr ζ 0 m := tup as (.sort .zero) _
      let tas : Fin μ.nargs → LBTerm := tup (unLB tb List.nil).2 .box _
      let ⟨h₁⟩ ← decCk ((Expr.var v).apps as' = e)
      let ⟨h₂⟩ ← eqLB (mkApps (.bvar (m - 1 - v.val)) (List.ofFn tas)) tb
      let ⟨hp⟩ ← pfCk E C.Γ (((Expr.var v).apps as').subst C.s) false
      let ⟨hd⟩ ← dcCk S.hE S.wfs C.Γ C.eqs μ (List.ofFn fun a => (as' a).subst C.s)
      let ⟨ha⟩ ← allCk fun a => rec C (as' a) (tas a)
      pure ⟨h₁ ▸ h₂ ▸ .recCall (X := genSys E ρ N A) v μ as' tas hk hp hd ha⟩
    | none => noCk
  | _ => noCk

def appCk (f a : Expr ζ 0 m) (tf ta : LBTerm) : Ck (ErG E (genSys E ρ N A) C (.app f a) (.app tf ta)) := do
  let ⟨hp⟩ ← pfCk E C.Γ ((Expr.app f a).subst C.s) false
  let ⟨h₁⟩ ← rec C f tf
  let ⟨h₂⟩ ← rec C a ta
  pure ⟨.app hp h₁ h₂⟩

/-- The branch of the constructor `c` in the scope: the alternative at the variables of the fields. -/
def scopeRhs (N : Names ζ) (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts)
    (c : Fin (ι.nctors si)) (ls : Fin ι.nlevels → Level 0) (l : Level 0) (ps : Fin ι.nparams → Expr ζ 0 m)
    (ms : Fin ι.nsorts → Expr ζ 0 m) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 m) :
    Expr ζ 0 (m + (N.ctor η si.val c.val).order.length) :=
  (E.get η).block.iotaRhs η ls l (fun p => (ps p).wkN _) (fun s => (ms s).wkN _)
    (fun s c => (mins s c).wkN _) si c (fun f => scopeField m (N.ctor η si.val c.val).order f.val)
    (fun f => scopeField m (N.ctor η si.val c.val).order ((ι.ctors si c).nfields + f.val))

/-- **The conversion in a branch**, in the scope. -/
theorem cv_branch (hE : EnvWF E) (hΓ : E[C.Γ] ⊢ ok) {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level 0) (l : Level 0) (ps : Fin ι.nparams → Expr ζ 0 m)
    (ms : Fin ι.nsorts → Expr ζ 0 m) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 m)
    (is : Fin (ι.nindices si) → Expr ζ 0 m) (maj : Expr ζ 0 m)
    (ht : Typed E C.Γ ((Expr.recr η si ls l ps ms mins is maj).subst C.s)) (c : Fin (ι.nctors si))
    (ord : List Nat) {b : Expr ζ 0 (n + (ι.ctors si c).nfields + (ι.ctors si c).nrecFields)}
    (h : CvG E (C.branch E η si c ls (fun p => (ps p).subst C.s) (fun i => (is i).subst C.s) (maj.subst C.s) ord).Γ
      (C.branch E η si c ls (fun p => (ps p).subst C.s) (fun i => (is i).subst C.s) (maj.subst C.s) ord).eqs
      (branchRhs E η si c ls l (fun p => (ps p).subst C.s) (fun s => (ms s).subst C.s)
        fun s c => (mins s c).subst C.s) b) :
    CvG E (C.branch E η si c ls (fun p => (ps p).subst C.s) (fun i => (is i).subst C.s) (maj.subst C.s) ord).Γ
      (C.branch E η si c ls (fun p => (ps p).subst C.s) (fun i => (is i).subst C.s) (maj.subst C.s) ord).eqs
      (((Expr.recr η si ls l ps ms mins is maj).wkN ord.length).subst
        (C.branch E η si c ls (fun p => (ps p).subst C.s) (fun i => (is i).subst C.s) (maj.subst C.s) ord).s) b := by
  rw [branch_subst]
  obtain ⟨T, ht⟩ := ht
  exact .trans (cvG_branch hE hΓ ht c _).1 h

def casCk {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (ls : Fin ι.nlevels → Level 0)
    (l : Level 0) (ps : Fin ι.nparams → Expr ζ 0 m) (ms : Fin ι.nsorts → Expr ζ 0 m)
    (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 m) (is : Fin (ι.nindices si) → Expr ζ 0 m)
    (maj : Expr ζ 0 m) (iid : InductiveId) (np : Nat) (tmaj : LBTerm) (brs : List (List BinderName × LBTerm)) :
    Ck (ErG E (genSys E ρ N A) C (.recr η si ls l ps ms mins is maj) (.case (iid, np) tmaj brs)) := do
  let nm := fun c : Fin (ι.nctors si) => N.ctor η si.val c.val
  let br := fun c : Fin (ι.nctors si) => brs.getD (nm c).tag (List.nil, .box)
  let ⟨hA⟩ ← S.cas η (zpat ls)
  let ⟨hok⟩ ← ctxCk S.hE C.Γ
  let ht ← typedCk S.hE C.Γ ((Expr.recr η si ls l ps ms mins is maj).subst C.s)
  let ⟨hp⟩ ← pfCk E C.Γ ((Expr.recr η si ls l ps ms mins is maj).subst C.s) false
  let ⟨hpm⟩ ← pfCk E C.Γ (maj.subst C.s) false
  let ⟨h₁⟩ ← allCk fun c => decCk ((nm c).ind = iid ∧ (nm c).npars = np)
  let ⟨h₂⟩ ← allCk fun c => decCk ((nm c).tag < brs.length)
  let ⟨h₃⟩ ← decCk (∀ i : Fin brs.length, ∃ c, (nm c).tag = i.val)
  let ⟨h₄⟩ ← allCk fun c => decCk ((br c).1.length = (nm c).order.length)
  let ⟨h₅⟩ ← rec C maj tmaj
  let ⟨h₆⟩ ← allCk fun c => do
    let C' := C.branch E η si c ls (fun p => (ps p).subst C.s) (fun i => (is i).subst C.s) (maj.subst C.s)
      (nm c).order
    let e' := scopeRhs N E η si c ls l ps ms mins
    let ⟨hc⟩ ← cvG S.hE C'.Γ C'.eqs (branchRhs E η si c ls l (fun p => (ps p).subst C.s)
      (fun s => (ms s).subst C.s) fun s c => (mins s c).subst C.s) (e'.subst C'.s)
    let ⟨h⟩ ← rec C' e' (br c).2
    pure (PLift.up (show ErG E (genSys E ρ N A) C' ((Expr.recr η si ls l ps ms mins is maj).wkN (nm c).order.length)
      (br c).2 from .conv (cv_branch C S.hE hok η si ls l ps ms mins is maj ht.down c (nm c).order hc) h))
  pure ⟨.cas (X := genSys E ρ N A) η si ls _ _ iid np tmaj brs (fun c => (br c).1) (fun c => (br c).2) hA hp hpm
    (ht.down.elim fun _ ht => (Defeq.recr_typed S.hE ht).2.2.2.2.2) h₁
    (fun c => by
      show brs[(nm c).tag]? = some (br c)
      simp [br, List.getD_eq_getElem?_getD, h₂ c])
    (fun b hb => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      obtain ⟨c, hc⟩ := h₃ ⟨i, hi⟩
      refine ⟨c, ?_⟩
      show _ = br c
      simp only at hc
      simp [br, List.getD_eq_getElem?_getD, hc, hi]) h₄ h₅ h₆⟩

/-- **The rule for the shapes of the two terms.** -/
def shapeCk (e : Expr ζ 0 m) (tb : LBTerm) : Ck (ErG E (genSys E ρ N A) C e tb) :=
  match e, tb with
  | e, .box => boxCk S C e
  | .var v, .bvar i => varCk C v i
  | .lam t b, .lambda .anon tb => lamCk C rec t b tb
  | .letE t v b, .letIn .anon va tb => letCk C rec t v b va tb
  | .app (.lam t b) a, .letIn .anon va tb => do
    let ⟨hc⟩ ← cvG S.hE C.Γ C.eqs ((Expr.app (.lam t b) a).subst C.s) ((Expr.letE t a b).subst C.s)
    let ⟨h⟩ ← letCk C rec t a b va tb
    pure ⟨.conv hc h⟩
  | .app (.lam _ _) _, _ => noCk
  | .const η ls, .const k => constCk S C η ls k
  | .ctor η si c ls ps fds rs, tb => ctorCk S C rec η si c ls ps fds rs tb
  | .quotMk η l α r a, tb => do
    let ⟨hA⟩ ← S.quot η
    let ⟨h⟩ ← rec C a tb
    pure ⟨.quotMk η l α r a hA h⟩
  | .quotLift η l₁ l₂ α r β f h a, .app tf ta => do
    let ⟨hA⟩ ← S.quot η
    let ⟨hp⟩ ← pfCk E C.Γ ((Expr.quotLift η l₁ l₂ α r β f h a).subst C.s) false
    let ⟨h₁⟩ ← rec C f tf
    let ⟨h₂⟩ ← rec C a ta
    pure ⟨.quotLift η l₁ l₂ α r β f h a hp hA h₁ h₂⟩
  | .recr η si ls l ps ms mins is maj, .case (iid, np) tmaj brs =>
    casCk S C rec η si ls l ps ms mins is maj iid np tmaj brs
  | .app f a, .app tf ta =>
    orCk (callCk S C rec (.app f a) (.app tf ta)) fun _ =>
      -- constructors of the kernel are saturated, so an emitted constructor is no application here
      match (unLB tf List.nil).1 with
      | .construct .. => noCk
      | _ => appCk C rec f a tf ta
  | _, _ => noCk

end rules

/-- One node: the head form of the emitted term, then a rule or a step of the kernel term. -/
def ckStep (S : CkS E ρ A) (rec : RecT E ρ N A) {m n : Nat} (C : Cx ζ (Lab ζ) m n) (e : Expr ζ 0 m)
    (tb : LBTerm) : Ck (ErG E (genSys E ρ N A) C e tb) := do
  let ⟨tb', hs⟩ := simHN ρ S.fl S.ev S.inl m 100 tb
  let ⟨hc⟩ ← decCk (closedn m tb = true)
  let ⟨h⟩ ← orCk (shapeCk S C rec e tb') fun _ =>
    match headStep E e with
    | some e' => do
      let ⟨hc⟩ ← cvG S.hE C.Γ C.eqs (e.subst C.s) (e'.subst C.s)
      let ⟨h⟩ ← rec C e' tb'
      pure ⟨.conv hc h⟩
    | none => noCk
  pure ⟨.run hs hc h⟩

/-- **The checker.** -/
def ckG (S : CkS E ρ A) : Nat → RecT E ρ N A
  | 0 => fun _ _ _ => noCk
  | fuel + 1 => ckStep S (ckG S fuel)

/-- Level arguments `0`. -/
abbrev lvs0 (nl : Nat) : Fin nl → Level 0 := fun _ => .zero

/-! ## Recursive definitions -/

/-- The body under `k` abstractions. -/
def unLams : Nat → LBTerm → LBTerm
  | 0, t => t
  | k + 1, .lambda _ b => unLams k b
  | _, t => t

/-- **The fixpoint of a block of recursive definitions.** -/
def fixCk (S : CkS E ρ A) (fuel : Nat) {Ns nl : Nat} (D : RecDef E Ns nl) (lab : Lab ζ) (i₀ : Fin Ns) :
    (tb : LBTerm) → Ck (ErG E (genSys E ρ N A) Cx.nil ((E.get (D.η i₀)).defValue{D.ls}) tb)
  | .fix defs i => do
    let d := fun i : Fin Ns => defs.getD i.val ⟨.anon, .box, 0⟩
    let tb := fun i : Fin Ns => unLams (D.k i) (d i).body
    let ⟨he⟩ ← eqLB (.fix (List.ofFn fun i => ⟨.anon, lams (D.k i) (tb i), (d i).principalArgIdx⟩) i₀.val) (.fix defs i)
    let ⟨hr⟩ ← allCk fun i => decCk ((d i).principalArgIdx < D.k i)
    let ⟨hp⟩ ← allCk fun i => pfCk E ((Ctx.nil : Ctx ζ 0 0 0) ++ D.Δ i)
      ((Expr.const (D.η i) D.ls).applyBound (D.k i)) false
    let ⟨hb⟩ ← allCk fun i => ckG S fuel (D.cx lab i) (D.p i) (tb i)
    pure ⟨he ▸ erG_rec (X := genSys E ρ N A) S.hE (fun h => h) D i₀ lab (fun i => (d i).principalArgIdx) hr hp tb hb⟩
  | _ => noCk

/-! ## A program -/

/-- A kept constant. `recd`: its block of recursive definitions if it is emitted as a fixpoint. `form`: a term
whose erasure is the emitted body, if the kernel value has another form; the checker confirms the conversion.
`wfs`: the proofs for a recursion on a well-founded relation. -/
structure Kept (E : Env ζ) where
  nl : Nat
  η : Head ζ (.const .def nl)
  recd : Option (Σ Ns, RecDef E Ns nl × Lab ζ × Fin Ns) := none
  form : Option (Expr ζ 0 0) := none
  wfs : List (WfData ζ) := List.nil

/-- The constants of the list, at level arguments `0`. -/
def keptSet (K : List (Kept E)) {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) (z : ZPat nl) : Prop :=
  (∀ i, z i = true) ∧ ∃ k ∈ K, headPos k.η = headPos η

instance (K : List (Kept E)) {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) (z : ZPat nl) :
    Decidable (keptSet K η z) := by unfold keptSet; infer_instance

/-- The declarations of the constructors of a block. -/
def declCk (lenv : GlobalDeclarations) (N : Names ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) (prop : Bool) :
    Ck (DeclaredBlock lenv N η prop) :=
  allCk fun si => allCk fun c =>
    match h : ctorIsPropParsDecl lenv (N.ctor η si c).ind (N.ctor η si c).tag with
    | some (b, np, cd) => do
      let ⟨h'⟩ ← decCk (np = (N.ctor η si c).npars ∧ cd.nargs = (N.ctor η si c).order.length ∧
        (b = true → prop = true))
      pure ⟨b, cd, by rw [h'.1], h'.2⟩
    | none => noCk

/-- **What the checker is given for the body of `η`**: the constants of the list that are older than `η`. -/
def CkS.std (hE : EnvWF E) (hfl : ρ.fl = defaultFlags) (hev : EvClosed ρ) (N : Names ζ) (K : List (Kept E))
    (inl : Kername → Bool) {nl : Nat} (η : Head ζ (.const .def nl)) (wfs : List (WfData ζ) := List.nil) :
    CkS E ρ ((declAllow ρ.lenv N (keptSet K)).below η) where
  hE := hE
  fl := hfl
  ev := hev
  const θ z := decCk (keptSet K θ z ∧ headPos η < headPos θ)
  ctor θ _ := declCk ρ.lenv N θ true
  cas θ _ := declCk ρ.lenv N θ false
  quot _ := .ok ⟨trivial⟩
  inl := inl
  wfs := wfs

/-- What `SrcTiedG` asks of a constant at level arguments `0`. -/
def Tied (E : Env ζ) (ρ : RParams) (N : Names ζ) (A : AllowG ζ) {nl : Nat} (η : Head ζ (.const .def nl)) : Prop :=
  ∃ cb body, lookupConst ρ.lenv (N.cst η (zpat (lvs0 nl))) = some cb ∧
    cb.cst_body = some body ∧
    ErG E ((genSys E ρ N A).below η) Cx.nil ((E.get η).defValue{lvs0 nl}) body

/-- **The check of one constant.** -/
def keptCk (hE : EnvWF E) (hfl : ρ.fl = defaultFlags) (hev : EvClosed ρ) (N : Names ζ) (K : List (Kept E))
    (inl : Kername → Bool) (fuel : Nat) (k : Kept E) :
    Ck (Tied E ρ N (declAllow ρ.lenv N (keptSet K)) k.η) :=
  let S := CkS.std hE hfl hev N K inl k.η k.wfs
  match hl : lookupConst ρ.lenv (N.cst k.η (zpat (lvs0 k.nl))) with
  | none => noCk
  | some cb =>
    match hb : cb.cst_body with
    | none => noCk
    | some body =>
      match k.recd with
      | none => do
        let t := k.form.getD ((E.get k.η).defValue{lvs0 k.nl})
        let ⟨hc⟩ ← cvG hE .nil List.nil ((E.get k.η).defValue{lvs0 k.nl}) t
        let ⟨h⟩ ← ckG (N := N) S fuel Cx.nil t body
        pure ⟨cb, body, hl, hb, .conv (by
          rw [show (Cx.nil : Cx ζ (Lab ζ) 0 0).s = Subst.id from rfl, Expr.subst_id, Expr.subst_id]; exact hc) h⟩
      | some ⟨_, D, lab, i₀⟩ => do
        let ⟨e₁⟩ ← decCk (D.η i₀ = k.η)
        let ⟨e₂⟩ ← decCk (D.ls = lvs0 k.nl)
        let ⟨h⟩ ← fixCk (N := N) S fuel D lab i₀ body
        pure ⟨cb, body, hl, hb, by rw [e₁, e₂] at h; exact h⟩

/-- **The declarations of a program are tied to the kernel values if the checker accepts them.** There is no
given constant. -/
theorem srcTied_of_ck (hE : EnvWF E) (hfl : ρ.fl = defaultFlags) (hev : EvClosed ρ) (N : Names ζ)
    (K : List (Kept E)) (inl : Kername → Bool) (fuel : Nat)
    (h : ∀ k ∈ K, (keptCk hE hfl hev N K inl fuel k).toBool = true) :
    SrcTiedG E ρ.lenv (genSys E ρ N (declAllow ρ.lenv N (keptSet K))) (fun _ _ => False) where
  kinds {kind nl} η p hA := by
    obtain ⟨-, k, -, hk⟩ := hA
    cases headPos_inj k.η η hk
    exact .inl rfl
  bodies {nl} η ls hA _ := by
    obtain ⟨hz, k, hK, hk⟩ := hA
    obtain rfl : ls = lvs0 nl := funext fun i => level_eq_zero (by simpa [zpat] using hz i)
    obtain ⟨nl', η', r, t, wfs⟩ := k
    cases headPos_inj η' η hk
    exact holds_of_toBool (h _ hK)

end NaturalModel.E4.Gen
