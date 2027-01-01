import Middle.ComposeK.Word.RecEq
import Middle.ComposeK.Word.OpAlt

/-!
# An entry of the table from a skeleton

`RecEq.lean` gives the value of a function that passes the check of its skeleton. Here:

* the reader: the tests and the proofs in a definition (`reader`), and the recursive function behind an operation (`Inner.fn`). It uses the head
  reduction of the checker and is not trusted.
* `Spec`: an operation with the skeletons of its recursive function and of its own definition, and what the function computes.
* `Spec.run`, `opEqAt_rec`: the check in an environment, and **the equation** from it.
* `Spec.entry`: the entry `OpChk` for the table.

The entries are in `RecTable.lean`. To add an operation, write its two skeletons and prove in Lean that they compute it.

Counterpart: Metalean's `Checker/Fast/Acceleration`, one file for each operation.
-/

set_option autoImplicit false

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Metalean (Head ConstKind EnvWF Defeq Ctx Sigs Env Expr Subst)
open EraseProof.ProgModel EraseProof.ProgModel.SlowC
open EraseProof.ProgModel.SlowF (ctxWF_nil)
open EraseProof.MachineEnv
open EraseProof.MachineEnv.Arith (constHead? boolHead?)
open EraseProof.MachineEnv.DivGo (snocOk tyCheck)
open Middle.Prim.Comp (ctxK litK litK_eq litK_var varsK varsK_subst subst_appList okK appList_ofClosed)
open Middle.Word (OpChk)

namespace Middle.Prim.Rec

variable {ζ : Sigs}

/-! ## The reader -/

/-- `e` under `j` more binders. -/
def up (j : Nat) {n : Nat} (e : Expr ζ 0 n) : Expr ζ 0 (n + j) := e.subst fun i => .var (Fin.castAdd j i)

/-- The constant at the head has the index `i`. -/
def headIs (i : Nat) {n : Nat} : Expr ζ 0 n → Bool
  | .app f _ => headIs i f
  | .const η _ => hidx η == i
  | _ => false

/-- The arguments of the head. -/
def spine {n : Nat} : Expr ζ 0 n → List (Expr ζ 0 n) → List (Expr ζ 0 n)
  | .app f a, as => spine f (a :: as)
  | _, as => as

/-- The head without its arguments. -/
def headOf {n : Nat} : Expr ζ 0 n → Expr ζ 0 n
  | .app f _ => headOf f
  | e => e

section Read
variable (E : Env ζ)

/-- The first of `e` and its unfoldings that `stop` accepts. -/
def unfoldTo {n : Nat} {α : Type} (stop : Expr ζ 0 n → Option α) : Nat → Expr ζ 0 n → Option α
  | 0, _ => none
  | k + 1, e => match stop e with
    | some a => some a
    | none => if (blockHead? (E := E) e).isSome then unfoldTo stop k (unfoldC (E := E) e).1 else none

/-- The number of definitions that are unfolded at one step of a skeleton. -/
def readMax : Nat := 100

/-- The type of the evidence that a motive on `Bool` asks for, over the truth value. -/
def evidence? {n : Nat} : Expr ζ 0 n → Option (Expr ζ 0 (n + 1))
  | .lam _ b => match (whnfC (E := E) stepDepth b).2.1 with
    | .forallE R _ => some R
    | _ => none
  | _ => none

/-- The outermost test at the head whose condition `p` accepts, and that condition: a recursor on `Bool` (the inductive type at the index `bi`) with
the condition as its major premise; with its evidence, if the motive asks for one, and else with the number `zero`. -/
def split? (nat zero : ∀ {n : Nat}, Expr ζ 0 n) (bi : Nat) {n : Nat} (p : Expr ζ 0 n → Bool) : Expr ζ 0 n → Option (Split ζ n × Expr ζ 0 n)
  | .app f a =>
    let deep : Option (Split ζ n × Expr ζ 0 n) := (split? nat zero bi p f).map fun (s, c) => (⟨s.R, .app s.S (up 2 a), s.ev⟩, c)
    match f with
    | .recr η s ls l ps ms mins is maj =>
      if hidx η == bi && p maj then
        match evidence? E (ms s) with
        | some R => some (⟨R, .app (.recr η s ls l (fun i => up 2 (ps i)) (fun i => up 2 (ms i)) (fun i j => up 2 (mins i j)) (fun i => up 2 (is i))
            (.var ⟨n, by omega⟩)) (.var ⟨n + 1, by omega⟩), a⟩, maj)
        | none => deep
      else deep
    | _ => deep
  | .recr η s ls l ps ms mins is maj =>
    let put (R : Expr ζ 0 (n + 1)) (m : Expr ζ 0 (n + 2)) (ev : Expr ζ 0 n) : Split ζ n :=
      ⟨R, .recr η s ls l (fun i => up 2 (ps i)) (fun i => up 2 (ms i)) (fun i j => up 2 (mins i j)) (fun i => up 2 (is i)) m, ev⟩
    if hidx η == bi && p maj then some (put nat (.var ⟨n, by omega⟩) zero, maj)
    else (split? nat zero bi p maj).map fun (s, c) => (put s.R s.S s.ev, c)
  | _ => none

/-- The outermost subterms that `p` accepts, not under binders. -/
def subterms {n : Nat} (p : Expr ζ 0 n → Bool) : Expr ζ 0 n → List (Expr ζ 0 n)
  | .app f a => if p (.app f a) then List.cons (.app f a) .nil else subterms p f ++ subterms p a
  | .ind _ _ _ ps is => (List.ofFn fun i => subterms p (ps i)).flatten ++ (List.ofFn fun i => subterms p (is i)).flatten
  | .ctor _ _ _ _ ps fds recFds => (List.ofFn fun i => subterms p (ps i)).flatten ++ (List.ofFn fun i => subterms p (fds i)).flatten ++
      (List.ofFn fun i => subterms p (recFds i)).flatten
  | _ => .nil

/-- `e` with two variables for the subterms `d` and `d'`, not under binders. -/
def abstract2 {n : Nat} (d d' : Expr ζ 0 n) : Expr ζ 0 n → Expr ζ 0 (n + 2)
  | .app f a => if sameC (.app f a) d then .var ⟨n, by omega⟩ else if sameC (.app f a) d' then .var ⟨n + 1, by omega⟩
      else .app (abstract2 d d' f) (abstract2 d d' a)
  | .ind η s ls ps is => .ind η s ls (fun i => abstract2 d d' (ps i)) (fun i => abstract2 d d' (is i))
  | .ctor η s c ls ps fds recFds => .ctor η s c ls (fun i => abstract2 d d' (ps i)) (fun i => abstract2 d d' (fds i)) (fun i => abstract2 d d' (recFds i))
  | e => up 2 e

/-- A condition as a term over two parts of it, which are applications of the constants at the indices `is`. If the parts are the same term, it is one
variable. -/
def parts? (is : List Nat) {n : Nat} : Expr ζ 0 n → Option (Expr ζ 0 (n + 2) × Expr ζ 0 n × Expr ζ 0 n)
  | .app f a =>
    let p (e : Expr ζ 0 n) : Bool := is.any fun i => headIs i e
    -- the parts are arguments of the condition: its own head does not count
    match (spine (.app f a) .nil).flatMap (subterms p) with
    | d :: ds => let d' := (ds.find? fun e => !sameC e d).getD d
      some ((spine (.app f a) .nil).foldl (fun g x => .app g (abstract2 d d' x)) (up 2 (headOf (.app f a))), d, d')
    | .nil => none
  | _ => none

/-- A term with a function at its head is reduced at the head. -/
def headBeta {n : Nat} (e : Expr ζ 0 n) : Expr ζ 0 n :=
  match headOf e with
  | .lam _ _ => (whnfC (E := E) stepDepth e).2.1
  | _ => e

/-- The last arguments of the applications in a term, not under binders. The call of a recursion is often a function `fun y h => go fuel y (p h)`
with its arguments: it is reduced first. -/
def lasts : Nat → {n : Nat} → Expr ζ 0 n → List (Expr ζ 0 n)
  | 0, _, _ => []
  | k + 1, _, e => match headBeta E e with
    | .app f a => a :: ((spine f List.nil).flatMap (lasts k) ++ lasts k a)
    | .ctor _ _ _ _ _ fds recFds => (List.ofFn fds).flatMap (lasts k) ++ (List.ofFn recFds).flatMap (lasts k)
    | _ => []

/-- The candidates for the proofs in a result, before the function at the index `gi` is unfolded. -/
def proofs? (gi : Nat) {n : Nat} : Nat → Expr ζ 0 n → List (Expr ζ 0 n)
  | 0, _ => []
  | k + 1, e =>
    let e := (whnfC (E := E) stepDepth e).2.1
    lasts E 3 e ++(if headIs gi e || (blockHead? (E := E) e).isNone then [] else proofs? gi k (unfoldC (E := E) e).1)

end Read

/-- The index of a constant that `B` binds. -/
def idx? (B : Binds ζ) (c : Name) : Option Nat :=
  match B c with
  | some (.const η) => some (hidx η)
  | _ => none

variable {B : Binds ζ} (E : Env ζ) (Y : Ty B)

/-- **The reader**, for calls of the function at the index `gi`. -/
def reader (gi : Nat) : Reader ζ where
  split o {_} M := match idx? B o.name with
    | some oi => (unfoldTo E (split? E (.nat Y.ηN) (.zero Y.ηN) (hidx Y.ηB) (headIs oi)) readMax (whnfC (E := E) stepDepth M).2.1).map (·.1)
    | none => none
  first M := unfoldTo E (split? E (.nat Y.ηN) (.zero Y.ηN) (hidx Y.ηB) fun _ => true) readMax (whnfC (E := E) stepDepth M).2.1
  parts os _ c := parts? ((List.cons ``Decidable.decide (os.map (·.name))).filterMap (idx? B)) c
  proofs M := proofs? E gi 8 M

/-! ### The recursive function behind an operation -/

/-- An operation as a function without a proof. -/
def opFn (op : NatOp) : Fn ζ := ⟨op.ar, ((hdE B op.name).appList (varsK op.ar)).subst fun i => .var i.castSucc, .nat Y.ηN⟩

/-- Where the recursion of an operation is. -/
inductive Inner where
  /-- in the operation itself -/
  | self
  /-- in a recursor on `Nat` in its definition: its major premise is the first number of the function, the arguments of the operation are the others -/
  | recr
  /-- in the function `c fuel x p`, perhaps with other arguments before them: `WellFounded.Nat.fix.go`. The fuel is the first number. -/
  | go (c : Name)

/-- The type of the argument after `as` in a function type. -/
def domAt {n : Nat} : Expr ζ 0 n → List (Expr ζ 0 n) → Option (Expr ζ 0 n)
  | .forallE _ b, a :: as => domAt (b.inst a) as
  | .forallE A _, [] => some A
  | _, _ => none

/-- The recursive function, with the index of its head, read from the operation on the variables `1, …, ar`. -/
def Inner.fn (op : NatOp) : Inner → Option (Fn ζ × Nat)
  | .self => (idx? B op.name).map fun i => (opFn Y op, i)
  | .recr =>
    let M : Expr ζ 0 (op.ar + 1) := (hdE B op.name).appList ((List.finRange op.ar).map fun i => .var i.succ)
    unfoldTo E (fun e => match headOf e with
      | .recr η s ls l ps ms mins is (.var _) => if hidx η == hidx Y.ηN then
          some (⟨op.ar + 1, up 1 ((Expr.recr η s ls l ps ms mins is (.var 0)).appList (spine e List.nil)), .nat Y.ηN⟩, 0) else none
      | _ => none) readMax M
  | .go c =>
    let M : Expr ζ 0 (op.ar + 1) := (hdE B op.name).appList ((List.finRange op.ar).map fun i => .var i.succ)
    match idx? B c with
    | none => none
    | some gi => unfoldTo E (fun e => match headOf e, (spine e List.nil).reverse with
      | .const η ls, _ :: x :: _ :: pre => if hidx η == gi then
          let as := pre.reverse ++ [.var 0, x]
          (domAt ((E.get η).constType{ls}.wkClosed) as).map fun P =>
            (⟨op.ar + 1, .app (up 1 ((Expr.const η ls).appList as)) (.var (Fin.last _)), P⟩, gi)
        else none
      | _, _ => none) readMax M

/-! ## The operations of a skeleton -/

def KE.ops : KE → List NatOp
  | .arg _ => []
  | .lit _ => []
  | .succ a => a.ops
  | .un o a => o :: a.ops
  | .bin o a b => o :: (a.ops ++ b.ops)

def TE.ops : TE → List NatOp
  | .num e => e.ops
  | .bool _ => []
  | .self as => as.flatMap (·.ops)
  | .succ a => a.ops
  | .bin o a b => o :: (a.ops ++ b.ops)

def BE.ops : BE → List NatOp
  | .test o a b => o :: (a.ops ++ b.ops)
  | .fn _ p q => p.ops ++ q.ops

def Tree.ops : Tree → List NatOp
  | .leaf e => e.ops
  | .cond c f t => c.ops ++ f.ops ++ t.ops
  | .test o a b f t => o :: (a.ops ++ b.ops ++ f.ops ++ t.ops)

def Top.ops : Top → List NatOp
  | .tree t => t.ops
  | .cases _ z s => z.ops ++ s.ops
  | .absurd => []

/-- The operation has the arity `n` and the kind `k`. -/
def hasKind (n : Nat) (k : ResKind) (o : NatOp) : Bool := decide (o.ar = n) && decide (o.k = k)

/-- Each operation is used at its arity and its kind. -/
def KE.kinds : KE → Bool
  | .arg _ => true
  | .lit _ => true
  | .succ a => a.kinds
  | .un o a => hasKind 1 .nat o && a.kinds
  | .bin o a b => hasKind 2 .nat o && a.kinds && b.kinds

def TE.kinds : TE → Bool
  | .num e => e.kinds
  | .bool _ => true
  | .self as => as.all (·.kinds)
  | .succ a => a.kinds
  | .bin o a b => hasKind 2 .nat o && a.kinds && b.kinds

def BE.kinds : BE → Bool
  | .test o a b => hasKind 2 .bool o && a.kinds && b.kinds
  | .fn _ p q => p.kinds && q.kinds

def Tree.kinds : Tree → Bool
  | .leaf e => e.kinds
  | .cond c f t => c.kinds && f.kinds && t.kinds
  | .test o a b f t => hasKind 2 .bool o && a.kinds && b.kinds && f.kinds && t.kinds

def Top.kinds : Top → Bool
  | .tree t => t.kinds
  | .cases _ z s => z.kinds && s.kinds
  | .absurd => true

section Kinds
variable {R : NatOp → Prop}

theorem hasKind_spec {n : Nat} {k : ResKind} {o : NatOp} (h : hasKind n k o = true) : o.ar = n ∧ o.k = k := by
  simpa [hasKind] using h

theorem KE.all_of : ∀ e : KE, e.kinds = true → (∀ o ∈ e.ops, R o) → e.All (fun o => Un o ∧ R o) (fun o => Bin o ∧ R o)
  | .arg _, _, _ => trivial
  | .lit _, _, _ => trivial
  | .succ a, h, hR => all_of a h hR
  | .un o a, h, hR => by
    simp only [KE.kinds, Bool.and_eq_true] at h
    simp only [KE.ops, List.forall_mem_cons] at hR
    exact ⟨⟨hasKind_spec h.1, hR.1⟩, all_of a h.2 hR.2⟩
  | .bin o a b, h, hR => by
    simp only [KE.kinds, Bool.and_eq_true] at h
    simp only [KE.ops, List.forall_mem_cons, List.forall_mem_append] at hR
    exact ⟨⟨hasKind_spec h.1.1, hR.1⟩, all_of a h.1.2 hR.2.1, all_of b h.2 hR.2.2⟩

theorem TE.all_of : ∀ e : TE, e.kinds = true → (∀ o ∈ e.ops, R o) → e.All (fun o => Un o ∧ R o) (fun o => Bin o ∧ R o)
  | .num e, h, hR => e.all_of h hR
  | .bool _, _, _ => trivial
  | .self _, h, hR => fun a ha => a.all_of (List.all_eq_true.1 h a ha) fun o ho => hR o (List.mem_flatMap.2 ⟨a, ha, ho⟩)
  | .succ a, h, hR => all_of a h hR
  | .bin o a b, h, hR => by
    simp only [TE.kinds, Bool.and_eq_true] at h
    simp only [TE.ops, List.forall_mem_cons, List.forall_mem_append] at hR
    exact ⟨⟨hasKind_spec h.1.1, hR.1⟩, all_of a h.1.2 hR.2.1, all_of b h.2 hR.2.2⟩

theorem BE.all_of : ∀ c : BE, c.kinds = true → (∀ o ∈ c.ops, R o) →
    c.All (fun o => Un o ∧ R o) (fun o => Bin o ∧ R o) (fun o => Rel o ∧ R o)
  | .test o a b, h, hR => by
    simp only [BE.kinds, Bool.and_eq_true] at h
    simp only [BE.ops, List.forall_mem_cons, List.forall_mem_append] at hR
    exact ⟨⟨hasKind_spec h.1.1, hR.1⟩, a.all_of h.1.2 hR.2.1, b.all_of h.2 hR.2.2⟩
  | .fn _ p q, h, hR => by
    simp only [BE.kinds, Bool.and_eq_true] at h
    simp only [BE.ops, List.forall_mem_append] at hR
    exact ⟨all_of p h.1 hR.1, all_of q h.2 hR.2⟩

theorem Tree.all_of : ∀ t : Tree, t.kinds = true → (∀ o ∈ t.ops, R o) →
    t.All (fun o => Un o ∧ R o) (fun o => Bin o ∧ R o) (fun o => Rel o ∧ R o)
  | .leaf e, h, hR => e.all_of h hR
  | .cond c f t, h, hR => by
    simp only [Tree.kinds, Bool.and_eq_true] at h
    simp only [Tree.ops, List.forall_mem_append] at hR
    exact ⟨c.all_of h.1.1 hR.1.1, all_of f h.1.2 hR.1.2, all_of t h.2 hR.2⟩
  | .test o a b f t, h, hR => by
    simp only [Tree.kinds, Bool.and_eq_true] at h
    simp only [Tree.ops, List.forall_mem_cons, List.forall_mem_append] at hR
    obtain ⟨⟨⟨⟨ho, ha⟩, hb⟩, hf⟩, ht⟩ := h
    obtain ⟨ro, ⟨⟨ra, rb⟩, rf'⟩, rt⟩ := hR
    exact ⟨⟨hasKind_spec ho, ro⟩, a.all_of ha ra, b.all_of hb rb, all_of f hf rf', all_of t ht rt⟩

theorem Top.all_of : ∀ t : Top, t.kinds = true → (∀ o ∈ t.ops, R o) →
    t.All (fun o => Un o ∧ R o) (fun o => Bin o ∧ R o) (fun o => Rel o ∧ R o)
  | .tree t, h, hR => t.all_of h hR
  | .cases _ z s, h, hR => by
    simp only [Top.kinds, Bool.and_eq_true] at h
    simp only [Top.ops, List.forall_mem_append] at hR
    exact ⟨all_of z h.1 hR.1, all_of s h.2 hR.2⟩
  | .absurd, _, _ => trivial

end Kinds

/-! ## The specification of an operation -/

/-- All calls that are admitted. -/
def calls (N : Nat) (adm : List Nat → Bool) (g : List Nat → Val) (ys : List Nat) : Option Val :=
  if ys.length = N ∧ adm ys = true then some (g ys) else none

/-- **An operation by recursion**: its recursive function of `N` numbers computes `g` where `adm` holds, by the skeleton `top` with calls of a smaller
measure `μ`; the operation is the skeleton `body` over that function. -/
structure Spec where
  op : NatOp
  inner : Inner
  N : Nat
  top : Top
  body : Top := .tree (.leaf (.self (idK op.ar)))
  μ : List Nat → Nat
  adm : List Nat → Bool := fun _ => true
  g : List Nat → Val
  hg : ∀ xs, xs.length = N → adm xs = true → top.eval (below N μ adm g (μ xs)) xs = some (g xs)
  hop : ∀ xs, xs.length = op.ar → ∃ v, body.eval (calls N adm g) xs = some v ∧ op.f xs = v.res

def Spec.ops (S : Spec) : List NatOp := S.top.ops ++ S.body.ops

section Check
variable {E}

/-- The type of a function, checked. -/
def Fn.chk (k : Nat) (hE : EnvWF E) (Y : Ty B) (G : Fn ζ) (T : Expr ζ 0 0) :
    Except Metalean.Frontend.Failure (PLift (G.OK E Y T ∧ E[ctxK (Expr.nat Y.ηN) G.N] ⊢ ok)) := do
  let ⟨c⟩ ← okK k hE (Expr.nat Y.ηN) G.N
  let ⟨c'⟩ ← snocOk k hE c G.P
  let ⟨t⟩ ← tyCheck k hE c' G.F (GcdFix.lift0 T)
  pure ⟨⟨⟨c', t⟩, c⟩⟩

/-- The types `Nat` and `Bool`. -/
def ty? (B : Binds ζ) : Option (Ty B) :=
  match Lit.natHead? B, boolHead? B with
  | some ⟨ηN, hN⟩, some ⟨ηB, hB⟩ => some ⟨ηN, hN.1, ηB, hB⟩
  | _, _ => none

/-- The type of the results. -/
def resTy (Y : Ty B) : ResKind → Option (Expr ζ 0 0)
  | .nat => some (.nat Y.ηN)
  | .bool => some (.bool Y.ηB)
  | .dec => none

/-- **The check of an operation** in the environment, if `B` binds it. -/
def Spec.run (S : Spec) (k : Nat) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  (B S.op.name).isNone ||
  match ty? B with
  | none => false
  | some Y =>
    match resTy Y S.op.k, Inner.fn E Y S.op S.inner with
    | some T, some (G, gi) =>
      S.top.kinds && S.body.kinds && (S.ops.all fun o => (constHead? B o.name).isSome) && (constHead? B S.op.name).isSome && decide (G.N = S.N) &&
      match Fn.chk k hE Y (opFn Y S.op) T, Fn.chk k hE Y G T with
      | .ok ⟨hD⟩, .ok ⟨hG⟩ => runTop E Y k hE (reader E Y gi) G G T hG.2 S.top (idK G.N) &&
          runTop E Y k hE (reader E Y gi) G (opFn Y S.op) T hD.2 S.body (idK S.op.ar)
      | _, _ => false
    | _, _ => false

end Check

/-! ## The equation -/

section Eqn
variable {E} {Y}

/-- An equation at literals in every context from the closed one, for a `Bool` result. -/
theorem appList_ofClosedB {ηN : Head ζ (.inductive Metalean.Nat.sig)} {ηB : Head ζ (.inductive Metalean.Bool.sig)} {kind : ConstKind}
    {ηOp : Head ζ (.const kind 0)} {xs : List Nat} {b : Bool}
    (h : E[(.nil : Ctx ζ 0 0 0)] ⊢ (Expr.const ηOp ![]).appList (xs.map fun x => Expr.natLit ηN x) ≡ Expr.boolLit ηB b : Expr.bool ηB) {ℓ n : Nat}
    (Γ : Ctx ζ ℓ 0 n) : E[Γ] ⊢ (Expr.const ηOp ![]).appList (xs.map fun x => Expr.natLit ηN x) ≡ Expr.boolLit ηB b : Expr.bool ηB := by
  have h1 := (h.instLevel (fun p : Metalean.Param 0 => (p.elim0 : Metalean.Level ℓ))).wkClosed (Γ := Γ)
  have hm : ∀ (l : List Nat) (f : Expr ζ 0 0) (g : Expr ζ ℓ n),
      (Metalean.InstLevel.inst (fun p : Metalean.Param 0 => (p.elim0 : Metalean.Level ℓ)) f).wkClosed = g →
      (Metalean.InstLevel.inst (fun p : Metalean.Param 0 => (p.elim0 : Metalean.Level ℓ)) (f.appList (l.map fun x => Expr.natLit ηN x))).wkClosed =
        g.appList (l.map fun x => Expr.natLit ηN x) := by
    intro l
    induction l with
    | nil => intro f g h; exact h
    | cons a l ih =>
      intro f g h
      rw [List.map_cons, List.map_cons, Expr.appList_cons, Expr.appList_cons]
      exact ih _ _ (by simp [← h])
  rw [hm xs _ (Expr.const ηOp ![]) (by simp)] at h1
  cases b <;> simpa using h1

/-- The operation on literals. -/
theorem opFn_subst (op : NatOp) {xs : List Nat} (hl : xs.length = op.ar) (p : Expr ζ 0 0) :
    (opFn Y op).F.subst ((litK Y.ηN xs op.ar).extend p) = (hdE B op.name).appList (xs.map fun x => .natLit Y.ηN x) := by
  have e1 : (Subst.comp (fun i : Fin op.ar => (.var i.castSucc : Expr ζ 0 (op.ar + 1))) ((litK Y.ηN xs op.ar).extend p)) = litK Y.ηN xs op.ar := by
    funext i
    simp [Subst.comp, Expr.subst]
  unfold opFn
  simp only [Expr.subst_subst]
  rw [e1, subst_appList, varsK_subst Y.ηN xs hl, hdE_subst]

/-- **The equation of an operation** from its check and the equations of the operations of its skeletons. -/
theorem opEqAt_rec (S : Spec) {k : Nat} {hE : EnvWF E} (h : S.run k hE B = true) (hd : ∀ o ∈ S.ops, OpEqAt E B o.name o) :
    OpEqAt E B S.op.name S.op := by
  unfold Spec.run at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · intro bc hbc
    rw [Option.isNone_iff_eq_none.1 h] at hbc
    cases hbc
  split at h
  · cases h
  rename_i Y _
  split at h
  rotate_left
  · cases h
  rename_i T G gi hT _
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨kt, kb⟩, hbd⟩, hb⟩, hN⟩, h⟩ := h
  split at h
  rotate_left
  · cases h
  rename_i hD hG _ _
  simp only [Bool.and_eq_true] at h
  have hR : ∀ o ∈ S.ops, OpOK E B o := fun o ho => ⟨hd o ho, List.all_eq_true.1 hbd o ho⟩
  have hat := S.top.all_of kt fun o ho => hR o (List.mem_append_left _ ho)
  have hab := S.body.all_of kb fun o ho => hR o (List.mem_append_right _ ho)
  -- the recursive function
  have hf := fnEval hG.1 hat h.1 (μ := S.μ) (adm := S.adm) (g := S.g) (by rw [hN]; exact S.hg)
  have hc : Calls E Y G (calls S.N S.adm S.g) := fun ys v hy => by
    refine hf (S.μ ys + 1) ys v ?_
    unfold calls at hy
    unfold below
    split at hy
    · rename_i h'
      rw [ite_eq_left ⟨h'.1.trans hN.symm, Nat.lt_succ_self _, h'.2⟩]
      exact hy
    · cases hy
  obtain ⟨⟨⟨kd, η⟩, hbη⟩, hη⟩ := Option.isSome_iff_exists.1 hb
  have hhd : (hdE B S.op.name : Expr ζ 0 0) = .const η ![] := by
    unfold hdE
    rw [hη]
  refine opEqAt_of hbη Y.hN fun ℓ n Γ xs hl => ?_
  obtain ⟨v, hv, hr⟩ := S.hop xs hl
  have hp : E[.nil] ⊢ .natLit Y.ηN 0 : (opFn Y S.op).P.subst (litK Y.ηN xs (opFn Y S.op).N) := by
    have h0 : (opFn Y S.op).P.subst (litK Y.ηN xs (opFn Y S.op).N) = Expr.nat Y.ηN := DivGo.subst_nat _ _
    rw [h0]
    exact Metalean.Expr.natLit_typed Y.ηN 0
  have h1 := runTop_value (vs := xs) hG.1 hD.1 hc S.body hab hl idK_all (idK_wf _) h.2 hv (.natLit Y.ηN 0)
  rw [idK_eval (N := (opFn Y S.op).N) hl] at h1
  have h2 := h1 hp
  have h3 := Defeq.substitution_congr hD.1.ctx (Fn.numbers hp) hD.1.ty
  rw [GcdFix.lift0_subst] at h3
  have h4 := h2.at hE ctxWF_nil h3
  have hk := S.op.hk xs hl
  have hl0 : (GcdFix.lift0 T : Expr ζ 0 0) = T := by
    unfold GcdFix.lift0
    have : (fun i : Fin 0 => (i.elim0 : Expr ζ 0 0)) = Subst.id := funext fun i => i.elim0
    rw [this, Expr.subst_id]
  have e0 := opFn_subst (Y := Y) S.op hl (.natLit Y.ηN 0)
  rw [hhd] at e0
  change E[.nil] ⊢ (opFn Y S.op).F.subst ((litK Y.ηN xs S.op.ar).extend (.natLit Y.ηN 0)) ≡ v.e Y : GcdFix.lift0 T at h4
  rw [e0, hl0] at h4
  rw [hr] at hk ⊢
  cases v with
  | nat m =>
    rw [← hk] at hT
    cases hT
    exact appList_ofClosed h4 Γ
  | bool b =>
    rw [← hk] at hT
    cases hT
    intro ηB' hB'
    rw [Y.hB] at hB'
    cases hB'
    exact appList_ofClosedB h4 Γ

end Eqn

/-! ## The entries -/

/-- The entry of the table for an operation, with the operations `aux` that only its definition uses (their check is part of it). -/
def Spec.entry (S : Spec) (aux : List Spec) (deps : List NatOp) (haux : ∀ A ∈ aux, ∀ o ∈ A.ops, o ∈ deps)
    (h : ∀ o ∈ S.ops, o ∈ deps ∨ ∃ A ∈ aux, A.op = o) : OpChk where
  op := S.op
  deps := deps
  chk k _ _ hE B := (aux.all fun A => A.run k hE B) && S.run k hE B
  eqn hc hd := by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
    refine opEqAt_rec S h2 fun o ho => ?_
    rcases h o ho with h' | ⟨A, hA, rfl⟩
    · exact hd o h'
    · exact opEqAt_rec A (List.all_eq_true.1 h1 A hA) fun o ho => hd o (haux A hA o ho)

end Middle.Prim.Rec
