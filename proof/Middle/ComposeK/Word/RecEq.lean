import Middle.ComposeK.PrimP1.CompEq
import EraseProof.MachineEnv.SubstCv
import EraseProof.MachineEnv.Arith
import EraseProof.MachineEnv.LitAbs

/-!
# The equation of a recursive operation

`OpEqAt` for an operation whose Lean definition is a recursion: structural, on a fuel, or by `WellFounded.Nat.fix` (which is a recursion on a fuel with a
proof). One method for all: the shape of the recursion is a **skeleton**, a term of Lean data; the terms of the definition are read from the environment
and only checked, and one induction proves the equation.

* `KE`: a number over the arguments; `TE`: a result, with recursive calls; `Tree`: tests by operations with a `Bool` result, then a result; `Top`: first
  a case distinction on arguments (`0` or a successor).
* `Tree.eval`, `Top.eval`: what the skeleton computes, with the recursive call as a parameter. That this is the operation is proved in Lean, without
  Metalean.
* `Fn`: a term `F` over `N` numbers and a proof of `P`. For `WellFounded.Nat.fix` it is `go fuel x h`; without a proof, `P` is `Nat`.
* `runTree`, `runTop`: the check. A test is a `Bool.rec` on `c`, perhaps applied to evidence `r : R c`. The reader gives `S` with
  `M ≡ S[c, r]`; then the branches are checked for `S[false, r]` and `S[true, r]` with a variable `r`. Nothing is proved about the reader.
* `fnEval`: **the value of `F` on literals**, by induction on a measure of the arguments. The equation of an operation is in `RecOp.lean`.

The judgements are for variables. Instances at literals follow by `cv_subst`, which needs no typing of the open term, so each step of the skeleton has
one conversion, and one typing for each piece of evidence.

Counterpart: Metalean's schemes `Fuel` and `NatFix` (`Checker/Fast/Acceleration`), one proof for each operation.
-/

set_option autoImplicit false

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Metalean (Head ConstKind EnvWF Defeq Ctx Sigs Env Expr Subst)
open EraseProof.ProgModel EraseProof.ProgModel.SlowC
open EraseProof.ProgModel.SlowF (ctxWF_nil)
open EraseProof.MachineEnv
open EraseProof.MachineEnv.Arith (cv_un cv_bin constHead? boolHead?)
open EraseProof.MachineEnv.DivGo (snocOk tyCheck)
open Middle.Prim.Comp (ctxK litK litK_eq litK_var)

namespace Middle.Prim.Rec

/-! ## The skeleton -/

/-- A number over the numbers `vs`. -/
inductive KE where
  | arg (i : Nat)
  | lit (n : Nat)
  | succ (a : KE)
  | un (o : NatOp) (a : KE)
  | bin (o : NatOp) (a b : KE)

/-- A value: of `Nat` or of `Bool`. -/
inductive Val where
  | nat (n : Nat)
  | bool (b : Bool)

/-- The value as the result of an operation. -/
def Val.res : Val → NatRes
  | .nat n => .nat n
  | .bool b => .bool b

/-- The number of a result. -/
def natOf : NatRes → Nat
  | .nat n => n
  | .bool _ => 0
  | .dec _ => 0

def KE.eval (vs : List Nat) : KE → Nat
  | .arg i => vs.getD i 0
  | .lit n => n
  | .succ a => a.eval vs + 1
  | .un o a => natOf (o.f [a.eval vs])
  | .bin o a b => natOf (o.f [a.eval vs, b.eval vs])

/-- A result: a number, a truth value, a recursive call, or operations on these. -/
inductive TE where
  | num (e : KE)
  | bool (b : Bool)
  | self (as : List KE)
  | succ (a : TE)
  | bin (o : NatOp) (a b : TE)

/-- The value of a result, `self` for the recursive calls. -/
def TE.eval (self : List Nat → Option Val) (vs : List Nat) : TE → Option Val
  | .num e => some (.nat (e.eval vs))
  | .bool b => some (.bool b)
  | .self as => self (as.map (·.eval vs))
  | .succ a => match a.eval self vs with
    | some (.nat n) => some (.nat (n + 1))
    | _ => none
  | .bin o a b => match a.eval self vs, b.eval self vs with
    | some (.nat x), some (.nat y) => some (.nat (natOf (o.f [x, y])))
    | _, _ => none

/-- A condition: a test, or a function on `Bool` of two conditions (`if a ∧ b`, `if f (decide a) (decide b)`). -/
inductive BE where
  | test (o : NatOp) (a b : KE)
  | fn (g : Bool → Bool → Bool) (p q : BE)

/-- The truth value of a result. -/
def boolOf : NatRes → Bool
  | .nat _ => false
  | .bool b => b
  | .dec _ => false

def BE.eval (vs : List Nat) : BE → Bool
  | .test o a b => boolOf (o.f [a.eval vs, b.eval vs])
  | .fn g p q => g (p.eval vs) (q.eval vs)

/-- Tests, then a result. The second branch is the one for `true`. -/
inductive Tree where
  | leaf (e : TE)
  | test (o : NatOp) (a b : KE) (f t : Tree)
  | cond (c : BE) (f t : Tree)

def Tree.eval (self : List Nat → Option Val) (vs : List Nat) : Tree → Option Val
  | .leaf e => e.eval self vs
  | .test o a b f t => match o.f [a.eval vs, b.eval vs] with
    | .bool true => t.eval self vs
    | .bool false => f.eval self vs
    | _ => none
  | .cond c f t => if c.eval vs then t.eval self vs else f.eval self vs

/-- Case distinctions on arguments, then a tree. In the second case the argument stands for the predecessor. `absurd`: the case does not occur. -/
inductive Top where
  | tree (t : Tree)
  | cases (i : Nat) (z s : Top)
  | absurd

def Top.eval (self : List Nat → Option Val) : List Nat → Top → Option Val
  | vs, .tree t => t.eval self vs
  | vs, .cases i z s => match vs.getD i 0 with
    | 0 => z.eval self vs
    | w + 1 => s.eval self (vs.set i w)
  | _, .absurd => none

/-! ### The operations of a skeleton, and its arguments -/

/-- An operation with one argument, or with two, and a number result. -/
def Un (o : NatOp) : Prop := o.ar = 1 ∧ o.k = .nat
def Bin (o : NatOp) : Prop := o.ar = 2 ∧ o.k = .nat
/-- An operation with two arguments and a `Bool` result. -/
def Rel (o : NatOp) : Prop := o.ar = 2 ∧ o.k = .bool

theorem f_nat {o : NatOp} {xs : List Nat} (hl : xs.length = o.ar) (hk : o.k = .nat) : o.f xs = .nat (natOf (o.f xs)) := by
  have h := o.hk xs hl
  rw [hk] at h
  cases hf : o.f xs with
  | nat n => rfl
  | bool b => rw [hf] at h; cases h
  | dec b => rw [hf] at h; cases h

theorem f_bool {o : NatOp} {xs : List Nat} (hl : xs.length = o.ar) (hk : o.k = .bool) : ∃ c, o.f xs = .bool c := by
  have h := o.hk xs hl
  rw [hk] at h
  cases hf : o.f xs with
  | nat n => rw [hf] at h; cases h
  | bool b => exact ⟨b, rfl⟩
  | dec b => rw [hf] at h; cases h

theorem Un.eq {o : NatOp} (h : Un o) (a : Nat) : o.f [a] = .nat (natOf (o.f [a])) := f_nat h.1.symm h.2
theorem Bin.eq {o : NatOp} (h : Bin o) (a b : Nat) : o.f [a, b] = .nat (natOf (o.f [a, b])) := f_nat h.1.symm h.2
theorem Rel.eq {o : NatOp} (h : Rel o) (a b : Nat) : ∃ c, o.f [a, b] = .bool c := f_bool h.1.symm h.2

/-- Each operation satisfies `Q1`, `Q2` or `QR`, by its use. -/
def KE.All (Q1 Q2 : NatOp → Prop) : KE → Prop
  | .arg _ => True
  | .lit _ => True
  | .succ a => a.All Q1 Q2
  | .un o a => Q1 o ∧ a.All Q1 Q2
  | .bin o a b => Q2 o ∧ a.All Q1 Q2 ∧ b.All Q1 Q2

def TE.All (Q1 Q2 : NatOp → Prop) : TE → Prop
  | .num e => e.All Q1 Q2
  | .bool _ => True
  | .self as => ∀ a ∈ as, a.All Q1 Q2
  | .succ a => a.All Q1 Q2
  | .bin o a b => Q2 o ∧ a.All Q1 Q2 ∧ b.All Q1 Q2

def BE.All (Q1 Q2 QR : NatOp → Prop) : BE → Prop
  | .test o a b => QR o ∧ a.All Q1 Q2 ∧ b.All Q1 Q2
  | .fn _ p q => p.All Q1 Q2 QR ∧ q.All Q1 Q2 QR

def Tree.All (Q1 Q2 QR : NatOp → Prop) : Tree → Prop
  | .leaf e => e.All Q1 Q2
  | .cond c f t => c.All Q1 Q2 QR ∧ f.All Q1 Q2 QR ∧ t.All Q1 Q2 QR
  | .test o a b f t => QR o ∧ a.All Q1 Q2 ∧ b.All Q1 Q2 ∧ f.All Q1 Q2 QR ∧ t.All Q1 Q2 QR

def Top.All (Q1 Q2 QR : NatOp → Prop) : Top → Prop
  | .tree t => t.All Q1 Q2 QR
  | .cases _ z s => z.All Q1 Q2 QR ∧ s.All Q1 Q2 QR
  | .absurd => True

/-- The arguments are below `N`. -/
def KE.wf (N : Nat) : KE → Bool
  | .arg i => i < N
  | .lit _ => true
  | .succ a => a.wf N
  | .un _ a => a.wf N
  | .bin _ a b => a.wf N && b.wf N

/-- The arguments of the recursive calls. -/
def TE.calls : TE → List (List KE)
  | .num _ => []
  | .bool _ => []
  | .self as => [as]
  | .succ a => a.calls
  | .bin _ a b => a.calls ++ b.calls

def TE.wf (N : Nat) : TE → Bool
  | .num e => e.wf N
  | .bool _ => true
  | .self as => as.all (·.wf N)
  | .succ a => a.wf N
  | .bin _ a b => a.wf N && b.wf N

/-- The argument `i` replaced by `r`. -/
def KE.repl (e : KE) (i : Nat) (r : KE) : KE :=
  match e with
  | .arg j => if j = i then r else .arg j
  | .lit n => .lit n
  | .succ a => .succ (a.repl i r)
  | .un o a => .un o (a.repl i r)
  | .bin o a b => .bin o (a.repl i r) (b.repl i r)

theorem KE.repl_eval {i : Nat} {r : KE} {vs vs' : List Nat} (hi : r.eval vs' = vs.getD i 0) (hj : ∀ j, j ≠ i → vs'.getD j 0 = vs.getD j 0) :
    ∀ e : KE, (e.repl i r).eval vs' = e.eval vs
  | .arg j => by
    unfold KE.repl
    split
    · rename_i h; subst h; exact hi
    · rename_i h; exact hj j h
  | .lit _ => rfl
  | .succ a => congrArg (· + 1) (repl_eval hi hj a)
  | .un o a => by simp only [KE.repl, KE.eval, repl_eval hi hj a]
  | .bin o a b => by simp only [KE.repl, KE.eval, repl_eval hi hj a, repl_eval hi hj b]

theorem KE.repl_all {i : Nat} {r : KE} {Q1 Q2 : NatOp → Prop} (hr : r.All Q1 Q2) : ∀ e : KE, e.All Q1 Q2 → (e.repl i r).All Q1 Q2
  | .arg j, _ => by unfold KE.repl; split; exacts [hr, trivial]
  | .lit _, _ => trivial
  | .succ a, h => repl_all hr a h
  | .un _ a, h => ⟨h.1, repl_all hr a h.2⟩
  | .bin _ a b, h => ⟨h.1, repl_all hr a h.2.1, repl_all hr b h.2.2⟩

theorem KE.repl_wf {i N : Nat} {r : KE} (hr : r.wf N = true) : ∀ e : KE, e.wf N = true → (e.repl i r).wf N = true
  | .arg j, h => by unfold KE.repl; split; exacts [hr, h]
  | .lit _, _ => rfl
  | .succ a, h => repl_wf hr a h
  | .un _ a, h => repl_wf hr a h
  | .bin _ a b, h => by
    simp only [KE.wf, Bool.and_eq_true] at h
    simp only [KE.repl, KE.wf, repl_wf hr a h.1, repl_wf hr b h.2, Bool.and_self]

/-! ## The terms -/

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

/-- The types `Nat` and `Bool` that `B` binds. -/
structure Ty (B : Binds ζ) where
  ηN : Head ζ (.inductive natSig)
  hN : B ``Nat = some (.ind ηN 0)
  ηB : Head ζ (.inductive Metalean.Bool.sig)
  hB : B ``Bool = some (.ind ηB 0)

/-- The constant of a name; a sort if there is none without level parameters. -/
def hdE (B : Binds ζ) (c : Name) {n : Nat} : Expr ζ 0 n :=
  match constHead? B c with
  | some ⟨⟨_, η⟩, _⟩ => .const η ![]
  | none => .sort .zero

@[simp] theorem hdE_subst (c : Name) {m n : Nat} (σ : Subst ζ 0 m n) : (hdE B c).subst σ = hdE B c := by
  unfold hdE
  split <;> rfl

variable (Y : Ty B)

/-- A value as a term. -/
def Val.e {n : Nat} : Val → Expr ζ 0 n
  | .nat k => .natLit Y.ηN k
  | .bool b => .boolLit Y.ηB b

def KE.toE {n : Nat} : KE → Expr ζ 0 n
  | .arg i => if h : i < n then .var ⟨i, h⟩ else .natLit Y.ηN 0
  | .lit k => .natLit Y.ηN k
  | .succ a => .succ Y.ηN a.toE
  | .un o a => .app (hdE B o.name) a.toE
  | .bin o a b => .app (.app (hdE B o.name) a.toE) b.toE

/-- The numbers `as` for `N` variables. -/
def argS (N : Nat) {n : Nat} (as : List KE) : Subst ζ 0 N n := fun i => (as.getD i.val (.lit 0)).toE Y

/-- A function of `N` numbers and a proof: `F` over the numbers and the proof, whose type is `P`. -/
structure Fn (ζ : Sigs) where
  N : Nat
  F : Expr ζ 0 (N + 1)
  P : Expr ζ 0 N

/-- The call at `as` with the proof `p`. -/
def Fn.call (G : Fn ζ) {n : Nat} (as : List KE) (p : Expr ζ 0 n) : Expr ζ 0 n := G.F.subst ((argS Y G.N as).extend p)

/-- `π as` is the proof for the call at `as`. -/
def TE.toE (G : Fn ζ) {n : Nat} (π : List KE → Expr ζ 0 n) : TE → Expr ζ 0 n
  | .num e => e.toE Y
  | .bool b => .boolLit Y.ηB b
  | .self as => G.call Y as (π as)
  | .succ a => .succ Y.ηN (a.toE G π)
  | .bin o a b => .app (.app (hdE B o.name) (a.toE G π)) (b.toE G π)

/-! ## The values at literals -/

/-- The operation has its equation, and `B` binds it. -/
def OpOK (E : Env ζ) (B : Binds ζ) (o : NatOp) : Prop := OpEqAt E B o.name o ∧ (constHead? B o.name).isSome = true

section Values
variable {Y}

/-- A term equal to a numeral is so at the type `Nat`. -/
theorem atNat (hE : EnvWF E) {a : Expr ζ 0 0} {k : Nat} (h : Cv E .nil a (.natLit Y.ηN k)) :
    E[.nil] ⊢ a ≡ .natLit Y.ηN k : .nat Y.ηN :=
  Defeq.symm (h.symm.at hE ctxWF_nil (Metalean.Expr.natLit_typed Y.ηN k))

theorem cv_nat (k : Nat) : Cv E .nil (.natLit Y.ηN k : Expr ζ 0 0) (.natLit Y.ηN k) := ⟨_, Metalean.Expr.natLit_typed Y.ηN k⟩

theorem opV {o : NatOp} (h : OpOK E B o) {xs : List Nat} (hl : xs.length = o.ar) {v : Val} (hv : o.f xs = v.res) :
    Cv E .nil ((hdE B o.name : Expr ζ 0 0).appList (xs.map fun x => .natLit Y.ηN x)) (v.e Y) := by
  obtain ⟨h, hs⟩ := h
  unfold hdE
  split
  · rename_i η hb _
    have h1 := h.at hb Y.hN (.nil : Ctx ζ 0 0 0) xs hl
    rw [hv] at h1
    cases v with
    | nat k => exact ⟨_, h1⟩
    | bool b => exact ⟨_, h1 Y.ηB Y.hB⟩
  · rename_i hn
    rw [hn] at hs
    cases hs

/-- The first variables of `σ` are the numbers `vs`. -/
def Num (Y : Ty B) {n : Nat} (vs : List Nat) (σ : Subst ζ 0 n 0) : Prop :=
  ∀ i (h : i < n), i < vs.length → σ ⟨i, h⟩ = .natLit Y.ηN (vs.getD i 0)

theorem KE.value (hE : EnvWF E) {n : Nat} {vs : List Nat} {σ : Subst ζ 0 n 0} (hσ : Num Y vs σ) (hn : vs.length ≤ n) :
    ∀ e : KE, e.All (fun o => Un o ∧ OpOK E B o) (fun o => Bin o ∧ OpOK E B o) → e.wf vs.length = true →
      Cv E .nil ((e.toE Y).subst σ) (.natLit Y.ηN (e.eval vs))
  | .arg i, _, hw => by
    have hi : i < vs.length := of_decide_eq_true hw
    have hin : i < n := Nat.lt_of_lt_of_le hi hn
    simp only [KE.toE, dite_eq_left hin, Expr.subst, KE.eval, hσ i hin hi]
    exact cv_nat _
  | .lit k, _, _ => by
    simp only [KE.toE, KE.eval, DivGo.subst_natLit]
    exact cv_nat _
  | .succ a, h, hw => by
    simp only [KE.toE, KE.eval, DivGo.subst_succ]
    exact ⟨_, Metalean.Expr.succ_congr (atNat hE (value hE hσ hn a h hw))⟩
  | .un o a, h, hw => by
    simp only [KE.toE, KE.eval, Expr.subst, hdE_subst]
    exact cv_un hE ctxWF_nil (opV (xs := [a.eval vs]) (v := .nat _) h.1.2 h.1.1.1.symm (h.1.1.eq _)) (value hE hσ hn a h.2 hw)
  | .bin o a b, h, hw => by
    simp only [KE.wf, Bool.and_eq_true] at hw
    simp only [KE.toE, KE.eval, Expr.subst, hdE_subst]
    exact cv_bin hE ctxWF_nil (opV (xs := [a.eval vs, b.eval vs]) (v := .nat _) h.1.2 h.1.1.1.symm (h.1.1.eq _ _)) (value hE hσ hn a h.2.1 hw.1)
      (value hE hσ hn b h.2.2 hw.2)

theorem argS_value (hE : EnvWF E) {n N : Nat} {vs : List Nat} {σ : Subst ζ 0 n 0} (hσ : Num Y vs σ) (hn : vs.length ≤ n) {as : List KE}
    (ha : ∀ a ∈ as, a.All (fun o => Un o ∧ OpOK E B o) (fun o => Bin o ∧ OpOK E B o)) (hw : as.all (·.wf vs.length) = true) (i : Fin N) :
    Cv E .nil ((argS Y N as i).subst σ) (litK Y.ηN (as.map (·.eval vs)) N i) := by
  have e1 : litK Y.ηN (as.map (·.eval vs)) N i = .natLit Y.ηN ((as.map (·.eval vs)).getD i.val 0) := litK_var Y.ηN _ i.isLt
  rw [e1]
  unfold argS
  by_cases h : i.val < as.length
  · have e2 : as.getD i.val (.lit 0) = as[i.val] := by simp [List.getD, h]
    have e3 : (as.map (·.eval vs)).getD i.val 0 = as[i.val].eval vs := by simp [List.getD, h]
    rw [e2, e3]
    exact KE.value hE hσ hn _ (ha _ (List.getElem_mem h)) (List.all_eq_true.1 hw _ (List.getElem_mem h))
  · have e2 : as.getD i.val (.lit 0) = .lit 0 := by simp [List.getD, List.getElem?_eq_none (Nat.not_lt.1 h)]
    have e3 : (as.map (·.eval vs)).getD i.val 0 = 0 := by simp [List.getD, List.getElem?_eq_none (Nat.not_lt.1 h)]
    rw [e2, e3]
    simp only [KE.toE, DivGo.subst_natLit]
    exact cv_nat 0

end Values

/-! ## The check -/

/-- The context of the numbers and the proof. -/
def Fn.ctx (G : Fn ζ) (ηN : Head ζ (.inductive natSig)) : Ctx ζ 0 0 (G.N + 1) := (ctxK (Expr.nat ηN) G.N).snoc G.P

/-- What is checked of a function: its type. -/
structure Fn.OK (E : Env ζ) (Y : Ty B) (G : Fn ζ) (T : Expr ζ 0 0) : Prop where
  ctx : E[G.ctx Y.ηN] ⊢ ok
  ty : E[G.ctx Y.ηN] ⊢ G.F : GcdFix.lift0 T

/-- A test that is read from `M`: `M ≡ S[c, ev]` with `ev : R[c]`. -/
structure Split (ζ : Sigs) (n : Nat) where
  R : Expr ζ 0 (n + 1)
  S : Expr ζ 0 (n + 2)
  ev : Expr ζ 0 n

/-- `S[c, ev]` -/
def Split.at {n : Nat} (s : Split ζ n) (c : Expr ζ 0 n) : Expr ζ 0 n := s.S.subst ((Subst.id.extend c).extend s.ev)

/-- `S[b, r]` with a variable `r`. -/
def Split.br {n : Nat} (s : Split ζ n) (b : Bool) : Expr ζ 0 (n + 1) :=
  s.S.subst (Subst.extend (Subst.extend (fun i => .var i.castSucc) (.boolLit Y.ηB b)) (.var (Fin.last n)))

/-- The reader of a definition. Nothing is assumed about it. -/
structure Reader (ζ : Sigs) where
  /-- The test by the operation. -/
  split : NatOp → {n : Nat} → Expr ζ 0 n → Option (Split ζ n)
  /-- The first test, by any condition, and that condition. -/
  first : {n : Nat} → Expr ζ 0 n → Option (Split ζ n × Expr ζ 0 n)
  /-- A condition `c` with two parts `d`, `e` as `C[d, e]`. The parts are tests by the operations of the list. -/
  parts : List NatOp → {n : Nat} → Expr ζ 0 n → Option (Expr ζ 0 (n + 2) × Expr ζ 0 n × Expr ζ 0 n)
  /-- Proofs that stand in recursive calls. -/
  proofs : {n : Nat} → Expr ζ 0 n → List (Expr ζ 0 n)

/-- A conversion, decided by the checker at the parameter `k`. -/
def cvCheck (k : Nat) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) (T a b : Expr ζ 0 n) : Bool :=
  (defeqCheck k hE hΓ T a b).toBool

/-- The first proof of the list that has the type `T`, or a term that is none. -/
def findPrf (k : Nat) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) (T : Expr ζ 0 n) (ps : List (Expr ζ 0 n)) : Expr ζ 0 n :=
  (ps.find? fun p => (tyCheck k hE hΓ p T).toBool).getD (.sort .zero)

/-- For each type of the list a proof among `ps`, each proof once. A call often stands more than once in a result, and the search is slow. -/
def findPrfs (k : Nat) (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) (ps : List (Expr ζ 0 n)) (Ts : List (Expr ζ 0 n)) :
    List (Expr ζ 0 n) :=
  Ts.foldl (fun qs T => if qs.any fun p => (tyCheck k hE hΓ p T).toBool then qs else findPrf k hE hΓ T ps :: qs) .nil

/-- The operations of the tests in a condition. -/
def BE.tests : BE → List NatOp
  | .test o _ _ => [o]
  | .fn _ p q => p.tests ++ q.tests

/-- `C[d, e]` -/
def two {n : Nat} (C : Expr ζ 0 (n + 2)) (d e : Expr ζ 0 n) : Expr ζ 0 n := (⟨.sort .zero, C, e⟩ : Split ζ n).at d

variable (E)

/-- **The check of a condition** for the term `c` of type `Bool`. A test is a call of its operation, or a `Bool.rec` on one that gives the value back
(`decide (a = b)`). For a function of two conditions the reader gives `c ≡ C[d, e]`; the parts are checked by themselves, and `C` at the four pairs of
literals. So the evidence inside `c` stays typed. -/
def runB (k : Nat) (hE : EnvWF E) (rd : Reader ζ) (N : Nat) : BE → {n : Nat} → (Γ : Ctx ζ 0 0 n) → E[Γ] ⊢ ok → Expr ζ 0 n → Bool
  | .test o a b, _, Γ, hΓ, c =>
    let m : Expr ζ 0 _ := .app (.app (hdE B o.name) (a.toE Y)) (b.toE Y)
    a.wf N && b.wf N && (cvCheck k hE hΓ (.bool Y.ηB) c m ||
      match rd.split o c with
      | none => false
      | some s =>
        (tyCheck k hE hΓ s.ev (s.R.inst m)).toBool && cvCheck k hE hΓ (.bool Y.ηB) c (s.at m) &&
          [false, true].all fun b => match snocOk k hE hΓ (s.R.inst (.boolLit Y.ηB b)) with
            | .ok ⟨h⟩ => cvCheck k hE h (.bool Y.ηB) (s.br Y b) (.boolLit Y.ηB b)
            | .error _ => false)
  | .fn g p q, _, _, hΓ, c =>
    match rd.parts (p.tests ++ q.tests) c with
    | none => false
    | some (C, d, e) => runB k hE rd N p _ hΓ d && runB k hE rd N q _ hΓ e && cvCheck k hE hΓ (.bool Y.ηB) c (two C d e) &&
        [false, true].all fun b => [false, true].all fun b' =>
          cvCheck k hE hΓ (.bool Y.ηB) (two C (.boolLit Y.ηB b) (.boolLit Y.ηB b')) (.boolLit Y.ηB (g b b'))

/-- **The check of a tree** for the term `M` of type `T`, with calls of `G`. -/
def runTree (k : Nat) (hE : EnvWF E) (rd : Reader ζ) (G : Fn ζ) (N : Nat) (T : Expr ζ 0 0) :
    Tree → {n : Nat} → (Γ : Ctx ζ 0 0 n) → E[Γ] ⊢ ok → Expr ζ 0 n → Bool
  | .leaf e, _, _, hΓ, M =>
    let ps := findPrfs k hE hΓ (.natLit Y.ηN 0 :: rd.proofs M) (e.calls.map fun as => G.P.subst (argS Y G.N as))
    let π : List KE → Expr ζ 0 _ := fun as => findPrf k hE hΓ (G.P.subst (argS Y G.N as)) ps
    e.wf N && (e.calls.all fun as => (tyCheck k hE hΓ (π as) (G.P.subst (argS Y G.N as))).toBool) &&
      cvCheck k hE hΓ (GcdFix.lift0 T) M (e.toE Y G π)
  | .test o a b f t, _, Γ, hΓ, M =>
    match rd.split o M with
    | none => false
    | some s =>
      let c : Expr ζ 0 _ := .app (.app (hdE B o.name) (a.toE Y)) (b.toE Y)
      a.wf N && b.wf N && (tyCheck k hE hΓ s.ev (s.R.inst c)).toBool && cvCheck k hE hΓ (GcdFix.lift0 T) M (s.at c) &&
        (match snocOk k hE hΓ (s.R.inst (.boolLit Y.ηB false)) with
          | .ok ⟨h⟩ => runTree k hE rd G N T f (Γ.snoc (s.R.inst (.boolLit Y.ηB false))) h (s.br Y false)
          | .error _ => false) &&
        (match snocOk k hE hΓ (s.R.inst (.boolLit Y.ηB true)) with
          | .ok ⟨h⟩ => runTree k hE rd G N T t (Γ.snoc (s.R.inst (.boolLit Y.ηB true))) h (s.br Y true)
          | .error _ => false)
  | .cond be f t, _, Γ, hΓ, M =>
    match rd.first M with
    | none => false
    | some (s, c) =>
      runB E Y k hE rd N be Γ hΓ c && (tyCheck k hE hΓ s.ev (s.R.inst c)).toBool && cvCheck k hE hΓ (GcdFix.lift0 T) M (s.at c) &&
        (match snocOk k hE hΓ (s.R.inst (.boolLit Y.ηB false)) with
          | .ok ⟨h⟩ => runTree k hE rd G N T f (Γ.snoc (s.R.inst (.boolLit Y.ηB false))) h (s.br Y false)
          | .error _ => false) &&
        (match snocOk k hE hΓ (s.R.inst (.boolLit Y.ηB true)) with
          | .ok ⟨h⟩ => runTree k hE rd G N T t (Γ.snoc (s.R.inst (.boolLit Y.ηB true))) h (s.br Y true)
          | .error _ => false)

/-- **The check of a skeleton** for the function `D` with the calls of `G`: `ks` are the arguments of `D` in this case. -/
def runTop (k : Nat) (hE : EnvWF E) (rd : Reader ζ) (G D : Fn ζ) (T : Expr ζ 0 0) (hD : E[ctxK (Expr.nat Y.ηN) D.N] ⊢ ok) : Top → List KE → Bool
  | .tree t, ks =>
    match snocOk k hE hD (D.P.subst (argS Y D.N ks)) with
    | .ok ⟨h⟩ => runTree E Y k hE rd G D.N T t _ h
        (D.F.subst (Subst.extend (fun i => (argS Y D.N ks i).subst fun j => .var j.castSucc) (.var (Fin.last _))))
    | .error _ => false
  | .cases i z s, ks => decide (i < D.N) && runTop k hE rd G D T hD z (ks.map (·.repl i (.lit 0))) &&
      runTop k hE rd G D T hD s (ks.map (·.repl i (.succ (.arg i))))
  | .absurd, _ => true

/-! ## The value of a checked skeleton -/

section Sound
variable {E} {Y}
variable {k : Nat} {hE : EnvWF E} {rd : Reader ζ} {G D : Fn ζ} {T T' : Expr ζ 0 0}

/-- What is known of the calls: at the numbers `ys` the function has the value that `self` gives, with every proof. -/
def Calls (E : Env ζ) (Y : Ty B) (G : Fn ζ) (self : List Nat → Option Val) : Prop :=
  ∀ ys v, self ys = some v → ∀ p, E[.nil] ⊢ p : G.P.subst (litK Y.ηN ys G.N) →
    Cv E .nil (G.F.subst ((litK Y.ηN ys G.N).extend p)) (v.e Y)

theorem toBool_spec {ε : Type} {p : Prop} {x : Except ε (PLift p)} (h : x.toBool = true) : p :=
  match x, h with
  | .ok a, _ => a.down
  | .error _, h => nomatch h

/-- The numbers `ys`, and a proof, for the variables of a function. -/
theorem Fn.numbers {ys : List Nat} {p : Expr ζ 0 0} (hp : E[.nil] ⊢ p : G.P.subst (litK Y.ηN ys G.N)) :
    E[.nil] ⊢ (litK Y.ηN ys G.N).extend p ⊣ G.ctx Y.ηN :=
  Metalean.SubstEq.extend hp (litK_eq Y.ηN ys G.N)

theorem Fn.OK.typed (hG : G.OK E Y T) {ys : List Nat} {p : Expr ζ 0 0} (hp : E[.nil] ⊢ p : G.P.subst (litK Y.ηN ys G.N)) :
    ∃ t, E[.nil] ⊢ G.F.subst ((litK Y.ηN ys G.N).extend p) : t :=
  ⟨_, Defeq.substitution_congr hG.ctx (Fn.numbers hp) hG.ty⟩

/-- The numbers of a function may be replaced by equal terms, in the type of the proof and in the function. -/
theorem Fn.OK.call (hE : EnvWF E) (hG : G.OK E Y T) {ys : List Nat} {τ : Subst ζ 0 G.N 0} (hτ : ∀ i, Cv E .nil (τ i) (litK Y.ηN ys G.N i))
    {p : Expr ζ 0 0} (hp : E[.nil] ⊢ p : G.P.subst τ) :
    (E[.nil] ⊢ p : G.P.subst (litK Y.ηN ys G.N)) ∧ Cv E .nil (G.F.subst (τ.extend p)) (G.F.subst ((litK Y.ηN ys G.N).extend p)) := by
  obtain ⟨l, hl⟩ := hp.regular
  have hP := (cv_subst hE G.P ctxWF_nil hτ ⟨_, hl⟩).at hE ctxWF_nil hl
  have hp' := Defeq.defeqDF hP hp
  exact ⟨hp', (cv_subst hE G.F ctxWF_nil (cv_extend (fun i => (hτ i).symm) ⟨_, hp⟩) (hG.typed hp')).symm⟩

/-- The value of a result. A truth value stands only at the top, where the check of the leaf types it (`hb`). -/
theorem TE.value (hE : EnvWF E) (hG : G.OK E Y T) {self : List Nat → Option Val} (hself : Calls E Y G self) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {vs : List Nat} {σ : Subst ζ 0 n 0} (hσ : Num Y vs σ) (hσt : E[.nil] ⊢ σ ⊣ Γ) (hn : vs.length ≤ n)
    {π : List KE → Expr ζ 0 n} :
    ∀ (e : TE) {v : Val}, e.All (fun o => Un o ∧ OpOK E B o) (fun o => Bin o ∧ OpOK E B o) → e.wf vs.length = true →
      (∀ as ∈ e.calls, E[Γ] ⊢ π as : G.P.subst (argS Y G.N as)) →
      (∀ b, v = .bool b → ∃ t, E[.nil] ⊢ (e.toE Y G π).subst σ : t) → e.eval self vs = some v → Cv E .nil ((e.toE Y G π).subst σ) (v.e Y)
  | .num e, v, h, hw, _, _, hv => by
    cases hv
    exact KE.value hE hσ hn e h hw
  | .bool b, v, _, _, _, hb, hv => by
    cases hv
    have h := hb b rfl
    simp only [TE.toE, DivGo.subst_boolLit, Val.e] at h ⊢
    exact h
  | .self as, v, h, hw, hπ, _, hv => by
    have hp := Defeq.substitution_congr hΓ hσt (hπ as (List.mem_singleton.2 rfl))
    rw [Expr.subst_subst] at hp
    have hc := hG.call hE (fun i => argS_value hE hσ hn h hw i) hp
    simp only [TE.toE, Fn.call, Expr.subst_subst]
    have e1 : ((argS Y G.N as).extend (π as)).comp σ = ((argS Y G.N as).comp σ).extend ((π as).subst σ) := by
      funext i
      cases i using Fin.lastCases <;> simp [Subst.comp]
    rw [e1]
    exact hc.2.trans hE ctxWF_nil (hself _ v hv _ hc.1)
  | .succ a, v, h, hw, hπ, _, hv => by
    unfold TE.eval at hv
    split at hv
    · rename_i m hm
      cases hv
      simp only [TE.toE, DivGo.subst_succ]
      exact ⟨_, Metalean.Expr.succ_congr (atNat hE (value hE hG hself hΓ hσ hσt hn a h hw hπ (by intro _ h; cases h) hm))⟩
    · cases hv
  | .bin o a b, v, h, hw, hπ, _, hv => by
    simp only [TE.wf, Bool.and_eq_true] at hw
    unfold TE.eval at hv
    split at hv
    · rename_i x y hx hy
      cases hv
      simp only [TE.toE, Expr.subst, hdE_subst]
      exact cv_bin hE ctxWF_nil (opV (xs := [x, y]) (v := .nat _) h.1.2 h.1.1.1.symm (h.1.1.eq _ _))
        (value hE hG hself hΓ hσ hσt hn a h.2.1 hw.1 (fun as ha => hπ as (List.mem_append_left _ ha)) (by intro _ h; cases h) hx)
        (value hE hG hself hΓ hσ hσt hn b h.2.2 hw.2 (fun as ha => hπ as (List.mem_append_right _ ha)) (by intro _ h; cases h) hy)
    · cases hv

/-- `S[c, ev]` at `σ`. -/
theorem Split.at_subst {n : Nat} (s : Split ζ n) (c : Expr ζ 0 n) (σ : Subst ζ 0 n 0) :
    (s.at c).subst σ = s.S.subst ((σ.extend (c.subst σ)).extend (s.ev.subst σ)) := by
  unfold Split.at
  rw [Expr.subst_subst]
  congr 1
  funext i
  cases i using Fin.lastCases with
  | last => simp [Subst.comp]
  | cast i => cases i using Fin.lastCases <;> simp [Subst.comp, Subst.id, Expr.subst]

theorem Split.br_subst {n : Nat} (s : Split ζ n) (b : Bool) (σ : Subst ζ 0 n 0) (r : Expr ζ 0 0) :
    (s.br Y b).subst (σ.extend r) = s.S.subst ((σ.extend (.boolLit Y.ηB b)).extend r) := by
  unfold Split.br
  rw [Expr.subst_subst]
  congr 1
  funext i
  cases i using Fin.lastCases with
  | last => simp [Subst.comp, Expr.subst]
  | cast i => cases i using Fin.lastCases <;> simp [Subst.comp, Expr.subst, DivGo.subst_boolLit]

theorem inst_subst {n : Nat} (R : Expr ζ 0 (n + 1)) (c : Expr ζ 0 n) (σ : Subst ζ 0 n 0) : (R.inst c).subst σ = R.subst (σ.extend (c.subst σ)) := by
  unfold Expr.inst
  rw [Expr.subst_subst]
  congr 1
  funext i
  cases i using Fin.lastCases <;> simp [Subst.comp, Subst.id, Expr.subst]

/-- The step at a test with the value `b`: the branch, at the evidence. -/
theorem Split.step (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Split ζ n} {c M U : Expr ζ 0 n} (hev : E[Γ] ⊢ s.ev : s.R.inst c)
    (hM : E[Γ] ⊢ M ≡ s.at c : U) {σ : Subst ζ 0 n 0} (hσt : E[.nil] ⊢ σ ⊣ Γ) {b : Bool} (hc : Cv E .nil (c.subst σ) (.boolLit Y.ηB b)) :
    (E[.nil] ⊢ σ.extend (s.ev.subst σ) ⊣ Γ.snoc (s.R.inst (.boolLit Y.ηB b))) ∧
      Cv E .nil (M.subst σ) ((s.br Y b).subst (σ.extend (s.ev.subst σ))) := by
  have hr : ∀ i, Cv E .nil (σ i) (σ i) := fun i => ⟨_, hσt i⟩
  have h1 := Defeq.substitution_congr hΓ hσt hev
  rw [inst_subst] at h1
  obtain ⟨l, hl⟩ := h1.regular
  have h2 := Defeq.defeqDF ((cv_subst hE s.R ctxWF_nil (cv_extend hr hc) ⟨_, hl⟩).at hE ctxWF_nil hl) h1
  have h3 := Defeq.substitution_congr hΓ hσt hM
  rw [Split.at_subst] at h3
  refine ⟨Metalean.SubstEq.extend ?_ hσt, ?_⟩
  · rw [inst_subst, DivGo.subst_boolLit]
    exact h2
  · rw [Split.br_subst]
    exact Cv.trans hE ctxWF_nil ⟨_, h3⟩ (cv_subst hE s.S ctxWF_nil (cv_extend (cv_extend hr hc) ⟨_, h1⟩) ⟨_, h3.right⟩)

theorem two_subst {n : Nat} (C : Expr ζ 0 (n + 2)) (d e : Expr ζ 0 n) (σ : Subst ζ 0 n 0) :
    (two C d e).subst σ = C.subst ((σ.extend (d.subst σ)).extend (e.subst σ)) := Split.at_subst _ _ _

/-- The value of a test at literals. -/
theorem test_value (hE : EnvWF E) {n : Nat} {vs : List Nat} {σ : Subst ζ 0 n 0} (hσ : Num Y vs σ) (hn : vs.length ≤ n) {o : NatOp} {a b : KE}
    (ho : Rel o ∧ OpOK E B o) (ha : a.All (fun o => Un o ∧ OpOK E B o) (fun o => Bin o ∧ OpOK E B o))
    (hb : b.All (fun o => Un o ∧ OpOK E B o) (fun o => Bin o ∧ OpOK E B o)) (hwa : a.wf vs.length = true) (hwb : b.wf vs.length = true) :
    Cv E .nil ((Expr.app (.app (hdE B o.name) (a.toE Y)) (b.toE Y)).subst σ) (.boolLit Y.ηB (boolOf (o.f [a.eval vs, b.eval vs]))) := by
  obtain ⟨c, hc⟩ := ho.1.eq (a.eval vs) (b.eval vs)
  rw [hc]
  simp only [Expr.subst, hdE_subst]
  exact cv_bin hE ctxWF_nil (opV (xs := [a.eval vs, b.eval vs]) (v := .bool c) ho.2 ho.1.1.symm hc) (KE.value hE hσ hn a ha hwa)
    (KE.value hE hσ hn b hb hwb)

theorem all_bool {p : Bool → Bool} (h : [false, true].all p = true) (b : Bool) : p b = true :=
  List.all_eq_true.1 h b (by cases b <;> simp)

/-- **The value of a checked condition at literals.** -/
theorem runB_value : ∀ (be : BE) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {c : Expr ζ 0 n} {vs : List Nat} {σ : Subst ζ 0 n 0},
    be.All (fun o => Un o ∧ OpOK E B o) (fun o => Bin o ∧ OpOK E B o) (fun o => Rel o ∧ OpOK E B o) → vs.length ≤ n →
    runB E Y k hE rd vs.length be Γ hΓ c = true → Num Y vs σ → E[.nil] ⊢ σ ⊣ Γ → Cv E .nil (c.subst σ) (.boolLit Y.ηB (be.eval vs))
  | .test o a b, n, Γ, hΓ, c, vs, σ, ha, hn, h, hσ, hσt => by
    simp only [runB, Bool.and_eq_true] at h
    obtain ⟨⟨hwa, hwb⟩, h⟩ := h
    have hcv := test_value hE hσ hn ha.1 ha.2.1 ha.2.2 hwa hwb
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact Cv.trans hE ctxWF_nil ⟨_, Defeq.substitution_congr hΓ hσt (toBool_spec h)⟩ hcv
    · split at h
      · cases h
      · rename_i s _
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hev, hM⟩, hb⟩ := h
        obtain ⟨hσ', hs⟩ := Split.step hE hΓ (toBool_spec hev) (toBool_spec hM) hσt hcv
        have hb := all_bool hb (BE.eval vs (.test o a b))
        split at hb
        · rename_i h' _
          have h1 := Defeq.substitution_congr h' hσ' (toBool_spec hb)
          rw [DivGo.subst_boolLit] at h1
          exact hs.trans hE ctxWF_nil ⟨_, h1⟩
        · cases hb
  | .fn g p q, n, Γ, hΓ, c, vs, σ, ha, hn, h, hσ, hσt => by
    unfold runB at h
    split at h
    · cases h
    · rename_i C d e _
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hp, hq⟩, hc⟩, hb⟩ := h
      have hd := runB_value p hΓ ha.1 hn hp hσ hσt
      have he := runB_value q hΓ ha.2 hn hq hσ hσt
      have h1 := Defeq.substitution_congr hΓ hσt (toBool_spec hc)
      have h2 := Defeq.substitution_congr hΓ hσt (toBool_spec (all_bool (all_bool hb (p.eval vs)) (q.eval vs)))
      rw [two_subst] at h1 h2
      simp only [DivGo.subst_boolLit] at h2
      exact Cv.trans hE ctxWF_nil ⟨_, h1⟩ (Cv.trans hE ctxWF_nil
        (cv_subst hE C ctxWF_nil (cv_extend (cv_extend (fun i => ⟨_, hσt i⟩) hd) he) ⟨_, h1.right⟩) ⟨_, h2⟩)

/-- **The value of a checked tree at literals.** -/
theorem runTree_value (hG : G.OK E Y T') {self : List Nat → Option Val} (hself : Calls E Y G self) :
    ∀ (t : Tree) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {M : Expr ζ 0 n} {vs : List Nat} {σ : Subst ζ 0 n 0} {v : Val},
      t.All (fun o => Un o ∧ OpOK E B o) (fun o => Bin o ∧ OpOK E B o) (fun o => Rel o ∧ OpOK E B o) → vs.length ≤ n →
      runTree E Y k hE rd G vs.length T t Γ hΓ M = true → Num Y vs σ → E[.nil] ⊢ σ ⊣ Γ → t.eval self vs = some v → Cv E .nil (M.subst σ) (v.e Y)
  | .leaf e, n, Γ, hΓ, M, vs, σ, v, ha, hn, h, hσ, hσt, hv => by
    simp only [runTree, Bool.and_eq_true] at h
    obtain ⟨⟨hw, hπ⟩, hc⟩ := h
    have h1 := Defeq.substitution_congr hΓ hσt (toBool_spec hc)
    exact Cv.trans hE ctxWF_nil ⟨_, h1⟩ (e.value hE hG hself hΓ hσ hσt hn ha hw
      (fun as hs => toBool_spec (List.all_eq_true.1 hπ as hs)) (fun _ _ => ⟨_, h1.right⟩) hv)
  | .test o a b f t, n, Γ, hΓ, M, vs, σ, v, ha, hn, h, hσ, hσt, hv => by
    unfold runTree at h
    split at h
    · cases h
    · rename_i s _
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hwa, hwb⟩, hev⟩, hM⟩, hf⟩, ht⟩ := h
      obtain ⟨ho, haa, hab, haf, hat⟩ := ha
      obtain ⟨c, hc⟩ := ho.1.eq (a.eval vs) (b.eval vs)
      have hcv := test_value hE hσ hn ho haa hab hwa hwb
      rw [hc] at hcv
      change Cv E .nil _ (.boolLit Y.ηB c) at hcv
      obtain ⟨hσ', hs⟩ := Split.step hE hΓ (toBool_spec hev) (toBool_spec hM) hσt hcv
      have hnum : Num Y vs (σ.extend (s.ev.subst σ)) := fun i hi hl => by
        rw [DivGo.ext_mk_lt _ _ hi (Nat.lt_of_lt_of_le hl hn)]
        exact hσ i _ hl
      unfold Tree.eval at hv
      rw [hc] at hv
      cases c with
      | true =>
        split at ht
        · exact hs.trans hE ctxWF_nil (runTree_value hG hself t _ hat (Nat.le_succ_of_le hn) ht hnum hσ' hv)
        · cases ht
      | false =>
        split at hf
        · exact hs.trans hE ctxWF_nil (runTree_value hG hself f _ haf (Nat.le_succ_of_le hn) hf hnum hσ' hv)
        · cases hf
  | .cond be f t, n, Γ, hΓ, M, vs, σ, v, ha, hn, h, hσ, hσt, hv => by
    unfold runTree at h
    split at h
    · cases h
    · rename_i s c _
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hbe, hev⟩, hM⟩, hf⟩, ht⟩ := h
      obtain ⟨hab, haf, hat⟩ := ha
      obtain ⟨hσ', hs⟩ := Split.step hE hΓ (toBool_spec hev) (toBool_spec hM) hσt (runB_value be hΓ hab hn hbe hσ hσt)
      have hnum : Num Y vs (σ.extend (s.ev.subst σ)) := fun i hi hl => by
        rw [DivGo.ext_mk_lt _ _ hi (Nat.lt_of_lt_of_le hl hn)]
        exact hσ i _ hl
      unfold Tree.eval at hv
      generalize be.eval vs = b at hσ' hs hv
      cases b with
      | true =>
        split at ht
        · exact hs.trans hE ctxWF_nil (runTree_value hG hself t _ hat (Nat.le_succ_of_le hn) ht hnum hσ' hv)
        · cases ht
      | false =>
        split at hf
        · exact hs.trans hE ctxWF_nil (runTree_value hG hself f _ haf (Nat.le_succ_of_le hn) hf hnum hσ' hv)
        · cases hf

theorem getD_set_ne {vs : List Nat} {i j w : Nat} (h : j ≠ i) : (vs.set i w).getD j 0 = vs.getD j 0 := by
  simp [List.getD, List.getElem?_set_ne (Ne.symm h)]

/-- **The value of a checked function at literals**, in the case `ks` of its arguments. -/
theorem runTop_value (hG : G.OK E Y T') (hD : D.OK E Y T) {hDc : E[ctxK (Expr.nat Y.ηN) D.N] ⊢ ok} {self : List Nat → Option Val}
    (hself : Calls E Y G self) :
    ∀ (t : Top) {ks : List KE} {vs : List Nat} {v : Val},
      t.All (fun o => Un o ∧ OpOK E B o) (fun o => Bin o ∧ OpOK E B o) (fun o => Rel o ∧ OpOK E B o) → vs.length = D.N →
      (∀ a ∈ ks, a.All (fun o => Un o ∧ OpOK E B o) (fun o => Bin o ∧ OpOK E B o)) → ks.all (·.wf D.N) = true →
      runTop E Y k hE rd G D T hDc t ks = true → t.eval self vs = some v →
      ∀ p, E[.nil] ⊢ p : D.P.subst (litK Y.ηN (ks.map (·.eval vs)) D.N) →
        Cv E .nil (D.F.subst ((litK Y.ηN (ks.map (·.eval vs)) D.N).extend p)) (v.e Y)
  | .tree t, ks, vs, v, ha, hl, hka, hkw, h, hv, p, hp => by
    unfold runTop at h
    split at h
    · rename_i hΔ _
      have hn0 : Num Y vs (litK Y.ηN vs D.N) := fun i hi _ => litK_var Y.ηN vs hi
      have hks := fun i => argS_value (N := D.N) hE hn0 (Nat.le_of_eq hl) hka (hl ▸ hkw) i
      -- the proof at the type with the terms of the case
      obtain ⟨l, hP⟩ := hp.regular
      have hp' := Defeq.defeqDF ((cv_subst hE D.P ctxWF_nil (fun i => (hks i).symm) ⟨_, hP⟩).at hE ctxWF_nil hP) hp
      have hσ : E[.nil] ⊢ (litK Y.ηN vs D.N).extend p ⊣ (ctxK (Expr.nat Y.ηN) D.N).snoc (D.P.subst (argS Y D.N ks)) := by
        refine Metalean.SubstEq.extend ?_ (litK_eq Y.ηN vs D.N)
        rw [Expr.subst_subst]
        exact hp'
      have hnum : Num Y vs ((litK Y.ηN vs D.N).extend p) := fun i hi h => by
        rw [DivGo.ext_mk_lt _ _ hi (hl ▸ h)]
        exact hn0 i _ h
      have h1 := runTree_value (hE := hE) (T := T) (vs := vs) (M := D.F.subst (Subst.extend
        (fun i => (argS Y D.N ks i).subst fun j => Expr.var j.castSucc) (.var (Fin.last _)))) hG hself t hΔ ha
        (Nat.le_trans (Nat.le_of_eq hl) (Nat.le_succ _)) (by rw [hl]; exact h) hnum hσ hv
      have h2 := (hD.call hE hks hp').2
      have e1 : (Subst.extend (fun i => (argS Y D.N ks i).subst fun j => Expr.var j.castSucc) (.var (Fin.last _))).comp
          ((litK Y.ηN vs D.N).extend p) = Subst.extend (fun i => (argS Y D.N ks i).subst (litK Y.ηN vs D.N)) p := by
        funext i
        cases i using Fin.lastCases with
        | last => simp [Subst.comp, Expr.subst]
        | cast i =>
          simp only [Subst.comp, Subst.extend_castSucc, Expr.subst_subst]
          congr 1
          funext j
          simp [Expr.subst]
      rw [Expr.subst_subst, e1] at h1
      exact h2.symm.trans hE ctxWF_nil h1
    · cases h
  | .cases i z s, ks, vs, v, ha, hl, hka, hkw, h, hv, p, hp => by
    simp only [runTop, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi, hz⟩, hs⟩ := h
    unfold Top.eval at hv
    split at hv
    · rename_i h0
      have e : (ks.map (·.repl i (.lit 0))).map (·.eval vs) = ks.map (·.eval vs) := by
        rw [List.map_map]
        exact List.map_congr_left fun a _ => KE.repl_eval (r := .lit 0) (vs := vs) (vs' := vs) h0.symm (fun _ _ => rfl) a
      rw [← e] at hp ⊢
      exact runTop_value hG hD hself z ha.1 hl (fun a hm => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
          exact KE.repl_all (r := .lit 0) trivial b (hka b hb)) (List.all_eq_true.2 fun a hm => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
          exact KE.repl_wf (r := .lit 0) rfl b (List.all_eq_true.1 hkw b hb)) hz hv p hp
    · rename_i w hw
      have hset : (vs.set i w).getD i 0 = w := by simp [List.getD, hl ▸ hi]
      have e : (ks.map (·.repl i (.succ (.arg i)))).map (·.eval (vs.set i w)) = ks.map (·.eval vs) := by
        rw [List.map_map]
        exact List.map_congr_left fun a _ => KE.repl_eval (by rw [KE.eval, KE.eval, hset, hw]) (fun _ hj => getD_set_ne hj) a
      rw [← e] at hp ⊢
      exact runTop_value hG hD hself s ha.2 (by rw [List.length_set, hl]) (fun a hm => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
          exact KE.repl_all (r := .succ (.arg i)) trivial b (hka b hb)) (List.all_eq_true.2 fun a hm => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
          exact KE.repl_wf (r := .succ (.arg i)) (decide_eq_true hi) b (List.all_eq_true.1 hkw b hb)) hs hv p hp
  | .absurd, _, _, _, _, _, _, _, _, hv, _, _ => nomatch hv

/-! ### The induction -/

/-- The arguments of a function as they are. -/
def idK (N : Nat) : List KE := (List.range N).map .arg

theorem idK_eval {xs : List Nat} {N : Nat} (hl : xs.length = N) : (idK N).map (·.eval xs) = xs := by
  subst hl
  apply List.ext_getElem
  · simp [idK]
  · intro i h1 h2
    simp [idK, KE.eval, List.getD, h2]

theorem idK_all {N : Nat} {Q1 Q2 : NatOp → Prop} : ∀ a ∈ idK N, a.All Q1 Q2 := fun a h => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  trivial

theorem idK_wf (N : Nat) : (idK N).all (·.wf N) = true := List.all_eq_true.2 fun a h => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  exact decide_eq_true (List.mem_range.1 hi)

/-- The recursive calls with a measure below `x`: the function `g`, at `N` arguments that are admitted. -/
def below (N : Nat) (μ : List Nat → Nat) (adm : List Nat → Bool) (g : List Nat → Val) (x : Nat) (ys : List Nat) : Option Val :=
  if ys.length = N ∧ μ ys < x ∧ adm ys = true then some (g ys) else none

/-- **The value of a recursive function on literals**, by induction on the measure `μ` of its arguments. -/
theorem fnEval (hG : G.OK E Y T) {hDc : E[ctxK (Expr.nat Y.ηN) G.N] ⊢ ok} {t : Top}
    (ha : t.All (fun o => Un o ∧ OpOK E B o) (fun o => Bin o ∧ OpOK E B o) (fun o => Rel o ∧ OpOK E B o))
    (hr : runTop E Y k hE rd G G T hDc t (idK G.N) = true) {μ : List Nat → Nat} {adm : List Nat → Bool} {g : List Nat → Val}
    (hg : ∀ xs, xs.length = G.N → adm xs = true → t.eval (below G.N μ adm g (μ xs)) xs = some (g xs)) :
    ∀ x : Nat, Calls E Y G (below G.N μ adm g x) := by
  intro x
  induction x with
  | zero =>
    intro ys v h
    unfold below at h
    split at h
    · rename_i h'; exact absurd h'.2.1 (Nat.not_lt_zero _)
    · cases h
  | succ x ih =>
    intro ys v h p hp
    unfold below at h
    split at h
    · rename_i h'
      obtain ⟨hl, hlt, had⟩ := h'
      cases h
      -- the calls below the measure of `ys` are calls below `x`
      have hc : Calls E Y G (below G.N μ adm g (μ ys)) := fun zs v hz q hq => by
        refine ih zs v ?_ q hq
        unfold below at hz ⊢
        split at hz
        · rename_i h''
          rw [ite_eq_left ⟨h''.1, Nat.lt_of_lt_of_le h''.2.1 (Nat.le_of_lt_succ hlt), h''.2.2⟩]
          exact hz
        · cases hz
      have h1 := runTop_value (vs := ys) hG hG hc t ha hl idK_all (idK_wf _) hr (hg ys hl had) p
      rw [idK_eval hl] at h1
      exact h1 hp
    · cases h

end Sound

end Middle.Prim.Rec
