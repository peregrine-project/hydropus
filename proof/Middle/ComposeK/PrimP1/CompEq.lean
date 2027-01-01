import Middle.ComposeK.PrimP1.Log2Eq

/-!
# The equation of a kernel of any arity whose definition is a composition

A linked primitive of `natOpsK` takes any number of arguments, and its Lean definition is a term over them. Where that
term is built from binary operations of the table (`KExp`), its equation `OpEqAt` follows from the equations of these
operations and one judgement in the context of the arguments: the primitive on the variables is the term. There is no case
for an arity: the context, the substitution of the literals and the evaluation of the term are by recursion.

* `KExp`: the terms; `KExp.eval`: their value on a list of numbers; `KExp.toE`: as a Metalean term.
* `compEqB`: the check, with the operations of the term opaque.
* `opEqAt_comp`: **the equation from the check.**

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Metalean (Head ConstKind EnvWF Defeq Ctx Sigs Env Expr Subst)
open EraseProof.ProgModel.SlowF (holds_of_toBool ctxWF_nil)
open EraseProof.MachineEnv
open EraseProof.MachineEnv.DivGo (CH CH.e CH.subst_e s0 ext_mk_last ext_mk_lt snocOk fin0_levels
  subst_nat subst_zero subst_natLit)
open Middle.Prim.Eq (defeqS tyS stopOf ok_of_defeqS ok_of_tyS)

namespace Middle.Prim.Comp

/-- A term over the arguments of a kernel: an argument, or a binary operation of the table on two terms. -/
inductive KExp where
  | arg (i : Nat)
  | bin (op : NatOp) (a b : KExp)

/-- The value of an operation with a number result. -/
def natOf : NatRes → Nat
  | .nat n => n
  | .bool _ => 0
  | .dec _ => 0

/-- The value of the term on the arguments `xs`. -/
def KExp.eval (xs : List Nat) : KExp → Nat
  | .arg i => xs.getD i 0
  | .bin op a b => natOf (op.f [a.eval xs, b.eval xs])

/-- The operations of the term. -/
def KExp.ops : KExp → List NatOp
  | .arg _ => []
  | .bin op a b => op :: (a.ops ++ b.ops)

/-- An operation with two arguments and a number result. -/
def Bin (op : NatOp) : Prop := op.ar = 2 ∧ ∀ a b, op.f [a, b] = .nat (natOf (op.f [a, b]))

variable {ζ : Sigs} {E : Env ζ}

/-- The term over the variables of a context with `m` numbers. An index out of range is `zero`. -/
def KExp.toE (zero : ∀ {n : Nat}, Expr ζ 0 n) (c : Name → CH ζ) (m : Nat) : KExp → Expr ζ 0 m
  | .arg i => if h : i < m then .var ⟨i, h⟩ else zero
  | .bin op a b => .app (.app (c op.name).e (a.toE zero c m)) (b.toE zero c m)

/-- `m` numbers. -/
def ctxK (nat : ∀ {n : Nat}, Expr ζ 0 n) : (m : Nat) → Ctx ζ 0 0 m
  | 0 => .nil
  | m + 1 => (ctxK nat m).snoc nat

/-- The variables of `ctxK m`. -/
def varsK (m : Nat) : List (Expr ζ 0 m) := (List.finRange m).map .var

/-! ## The substitution of literals -/

section Sub
variable (ηN : Head ζ (.inductive Metalean.Nat.sig)) (c : Name → CH ζ) (xs : List Nat)

/-- The first `m` numbers of `xs` for the variables of `ctxK m`. -/
def litK : (m : Nat) → Subst ζ 0 m 0
  | 0 => s0
  | m + 1 => (litK m).extend (Expr.natLit ηN (xs.getD m 0))

theorem litK_var : ∀ {m i : Nat} (h : i < m), litK ηN xs m ⟨i, h⟩ = Expr.natLit ηN (xs.getD i 0)
  | m + 1, i, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · rw [litK, ext_mk_lt _ _ h h', litK_var h']
    · rw [litK, ext_mk_last]

theorem litK_eq : ∀ m : Nat, E[Ctx.nil] ⊢ litK ηN xs m ≡ litK ηN xs m ⊣ ctxK (Expr.nat ηN) m
  | 0 => Metalean.SubstEq.nil
  | m + 1 => by
    refine Metalean.SubstEq.extend ?_ (litK_eq m)
    rw [subst_nat]
    exact Metalean.Expr.natLit_typed ηN _

theorem subst_appList {m n : Nat} (σ : Subst ζ 0 m n) : ∀ (as : List (Expr ζ 0 m)) (f : Expr ζ 0 m),
    (f.appList as).subst σ = (f.subst σ).appList (as.map fun a => a.subst σ)
  | [], _ => rfl
  | a :: as, f => by
    rw [Expr.appList_cons, subst_appList σ as, List.map_cons, Expr.appList_cons]
    rfl

theorem varsK_subst {m : Nat} (hl : xs.length = m) :
    ((varsK m).map fun a : Expr ζ 0 m => a.subst (litK ηN xs m)) = xs.map fun x => Expr.natLit ηN x := by
  subst hl
  apply List.ext_getElem
  · simp [varsK]
  · intro i h1 h2
    have hi : i < xs.length := by simpa using h2
    simp only [varsK, List.getElem_map, List.getElem_finRange, Expr.subst]
    exact (litK_var ηN xs hi).trans (by simp [List.getD, hi])

end Sub

/-! ## The value of the term -/

section Eval
variable {ηN : Head ζ (.inductive Metalean.Nat.sig)} {c : Name → CH ζ}

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

/-- Congruence of a binary operation, from its typing on two variables. -/
theorem bin_congr {o : CH ζ} (hok : E[ctxK (Expr.nat ηN) 2] ⊢ ok)
    (hty : E[ctxK (Expr.nat ηN) 2] ⊢ .app (.app o.e (v 0)) (v 1) : Expr.nat ηN) {a a' b b' : Expr ζ 0 0}
    (ha : E[Ctx.nil] ⊢ a ≡ a' : Expr.nat ηN) (hb : E[Ctx.nil] ⊢ b ≡ b' : Expr.nat ηN) :
    E[Ctx.nil] ⊢ .app (.app o.e a) b ≡ .app (.app o.e a') b' : Expr.nat ηN := by
  have hσ : E[Ctx.nil] ⊢ (s0.extend a).extend b ≡ (s0.extend a').extend b' ⊣ ctxK (Expr.nat ηN) 2 := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
    · rw [subst_nat]; exact hb
    · rw [subst_nat]; exact ha
  have h := Defeq.substitution_congr hok hσ hty
  rw [subst_nat] at h
  simp (disch := decide) only [Expr.subst, CH.subst_e, ext_mk_last, ext_mk_lt] at h
  exact h

theorem getD_of_le {xs : List Nat} {i : Nat} (h : ¬ i < xs.length) : xs.getD i 0 = 0 := by
  simp [List.getD, List.getElem?_eq_none (Nat.not_lt.1 h)]

/-- **The term on literals has the value `eval`.** The context of two numbers is needed only where the term has an
operation. -/
theorem toE_eval (xs : List Nat) (m : Nat) (hl : xs.length = m) :
    ∀ e : KExp, (e.ops ≠ [] → E[ctxK (Expr.nat ηN) 2] ⊢ ok) →
      (∀ op ∈ e.ops, Bin op ∧
        (E[ctxK (Expr.nat ηN) 2] ⊢ .app (.app (c op.name).e (v 0)) (v 1) : Expr.nat ηN) ∧
        ∀ a b, E[Ctx.nil] ⊢ .app (.app (c op.name).e (Expr.natLit ηN a)) (Expr.natLit ηN b) ≡
          Expr.natLit ηN (natOf (op.f [a, b])) : Expr.nat ηN) →
      E[Ctx.nil] ⊢ (e.toE (Expr.zero ηN) c m).subst (litK ηN xs m) ≡ Expr.natLit ηN (e.eval xs) :
        Expr.nat ηN
  | .arg i, _, _ => by
    unfold KExp.toE KExp.eval
    split
    · rename_i h
      rw [Expr.subst, litK_var ηN xs h]
      exact Metalean.Expr.natLit_typed ηN _
    · rename_i h
      rw [subst_zero, getD_of_le (by omega)]
      exact Metalean.Expr.natLit_typed ηN 0
  | .bin op a b, hok, h => by
    have hok := hok (by simp [KExp.ops])
    have ha := toE_eval xs m hl a (fun _ => hok) fun o ho => h o (by simp [KExp.ops, ho])
    have hb := toE_eval xs m hl b (fun _ => hok) fun o ho => h o (by simp [KExp.ops, ho])
    obtain ⟨-, hty, hv⟩ := h op (by simp [KExp.ops])
    exact (bin_congr hok hty ha hb).trans (hv _ _)

end Eval

/-! ## The check -/

section Check

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

/-- The context of `m` numbers is well-formed. -/
def okK (k : Nat) (hE : EnvWF E) (nat : ∀ {n : Nat}, Expr ζ 0 n) :
    (m : Nat) → Except Metalean.Frontend.Failure (PLift (E[ctxK nat m] ⊢ ok))
  | 0 => .ok ⟨ctxWF_nil⟩
  | m + 1 => do
    let ⟨o⟩ ← okK k hE nat m
    snocOk k hE o nat

/-- The judgements: the kernel `o` on `m` variables is the term, and each operation of the term is typed. -/
def compJ (st : List Nat) (k : Nat) (hE : EnvWF E) (nat zero : ∀ {n : Nat}, Expr ζ 0 n) (c : Name → CH ζ)
    (o : CH ζ) (m : Nat) (e : KExp) : Bool :=
  defeqS st k hE (okK k hE nat m) nat (o.e.appList (varsK m)) (e.toE zero c m) &&
    e.ops.all fun op => tyS st k hE (okK k hE nat 2) (.app (.app (c op.name).e (v 0)) (v 1)) nat

/-- The constant that `B` gives a name, or `d`. -/
def headOr (B : Binds ζ) (d : CH ζ) (n : Name) : CH ζ :=
  match B n with
  | some (.const (kind := kd) (nl := nl) η) => ⟨kd, nl, η, fun _ => .zero⟩
  | _ => d

/-- `B` gives the name a constant without universe parameters. -/
def constB (B : Binds ζ) (n : Name) : Bool :=
  match B n with
  | some (.const (nl := nl) _) => nl == 0
  | _ => false

/-- **The check of a kernel's equation**, when `B` binds it: `op` on variables is the term `e`, whose operations are
opaque. -/
def compEqB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) (op : NatOp) (e : KExp) : Bool :=
  match B op.name, B ``Nat with
  | none, _ => true
  | some (.const (kind := kd) (nl := nl) η), some (.ind (ι := ι) ηN s) =>
    let o : CH ζ := ⟨kd, nl, η, fun _ => .zero⟩
    if nl = 0 then
      match natSig? ι with
      | some ⟨hN⟩ => s.val == 0 && (e.ops.all fun o => constB B o.name) &&
          compJ (stopOf B (e.ops.map (·.name))) k hE (natG ηN hN) (zeroG ηN hN) (headOr B o) o op.ar e
      | none => false
    else false
  | _, _ => false

end Check

/-! ## The equation -/

theorem constB_spec {B : Binds ζ} {n : Name} {d : CH ζ} (h : constB B n = true) :
    ∃ (kd : ConstKind) (η : Head ζ (.const kd 0)), B n = some (.const η) ∧
      headOr B d n = ⟨kd, 0, η, fun _ => .zero⟩ := by
  unfold constB at h
  split at h
  · rename_i kd nl η hb
    obtain rfl : nl = 0 := by simpa using h
    exact ⟨kd, η, hb, by simp only [headOr, hb]⟩
  · cases h

/-- The equation on a list of literals in every context from the closed one. -/
theorem appList_ofClosed {ηN : Head ζ (.inductive Metalean.Nat.sig)} {kind : ConstKind}
    {ηOp : Head ζ (.const kind 0)} {xs : List Nat} {r : Nat}
    (h : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ (Expr.const ηOp ![]).appList (xs.map fun x => Expr.natLit ηN x) ≡
      Expr.natLit ηN r : Expr.nat ηN) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) :
    E[Γ] ⊢ (Expr.const ηOp ![]).appList (xs.map fun x => Expr.natLit ηN x) ≡ Expr.natLit ηN r :
      Expr.nat ηN := by
  have h1 := (h.instLevel (fun p : Metalean.Param 0 => (p.elim0 : Metalean.Level ℓ))).wkClosed (Γ := Γ)
  have hm : ∀ (l : List Nat) (f : Expr ζ 0 0) (g : Expr ζ ℓ 0),
      Metalean.InstLevel.inst (fun p : Metalean.Param 0 => (p.elim0 : Metalean.Level ℓ)) f = g →
      Metalean.InstLevel.inst (fun p : Metalean.Param 0 => (p.elim0 : Metalean.Level ℓ))
        (f.appList (l.map fun x => Expr.natLit ηN x)) = g.appList (l.map fun x => Expr.natLit ηN x) := by
    intro l
    induction l with
    | nil => intro f g h; exact h
    | cons a l ih =>
      intro f g h
      rw [List.map_cons, List.map_cons, Expr.appList_cons, Expr.appList_cons]
      exact ih _ _ (by simp [← h])
  have hw : ∀ (l : List Nat) (f : Expr ζ ℓ 0) (g : Expr ζ ℓ n), f.wkClosed = g →
      (f.appList (l.map fun x => Expr.natLit ηN x)).wkClosed = g.appList (l.map fun x => Expr.natLit ηN x) := by
    intro l
    induction l with
    | nil => intro f g h; exact h
    | cons a l ih =>
      intro f g h
      rw [List.map_cons, List.map_cons, Expr.appList_cons, Expr.appList_cons]
      exact ih _ _ (by simp [← h])
  rw [hm xs _ (Expr.const ηOp ![]) (by simp), hw xs _ (Expr.const ηOp ![]) (by simp)] at h1
  simpa using h1

/-- **The equation of a kernel of any arity** from its check and the equations of the operations of its term. -/
theorem opEqAt_comp {k : Nat} {hE : EnvWF E} {B : Binds ζ} {op : NatOp} {e : KExp}
    (h : compEqB k E hE B op e = true) (hbin : ∀ o ∈ e.ops, Bin o)
    (hf : ∀ xs, xs.length = op.ar → op.f xs = .nat (e.eval xs))
    (hd : ∀ o ∈ e.ops, OpEqAt E B o.name o) : OpEqAt E B op.name op := by
  unfold compEqB at h
  split at h
  · rename_i hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i kd nl η ι ηN s hb hN
    split at h
    · rename_i hn
      subst hn
      split at h
      · rename_i hι _
        subst hι
        simp only [Bool.and_eq_true, beq_iff_eq, compJ] at h
        obtain ⟨⟨hs, hc⟩, hj, ht⟩ := h
        have es : s = 0 := Fin.ext hs
        subst es
        obtain ⟨okm, j⟩ := ok_of_defeqS hj
        simp only [natG_eq, zeroG_eq] at okm j ht
        refine opEqAt_of hb hN fun ℓ n Γ xs hl => ?_
        rw [hf xs hl]
        refine appList_ofClosed ?_ Γ
        have j0 := Defeq.substitution_congr okm (litK_eq ηN xs op.ar) j
        rw [subst_appList, varsK_subst ηN xs hl, CH.subst_e, subst_nat] at j0
        have hη : ((⟨kd, 0, η, fun _ => .zero⟩ : CH ζ).e : Expr ζ 0 0) = .const η ![] := by
          rw [CH.e, fin0_levels]
        rw [hη] at j0
        have hty : ∀ o ∈ e.ops, (E[ctxK (Expr.nat ηN) 2] ⊢ ok) ∧ E[ctxK (Expr.nat ηN) 2] ⊢
            .app (.app (headOr B ⟨kd, 0, η, fun _ => .zero⟩ o.name).e (.var ⟨0, by decide⟩)) (.var ⟨1, by decide⟩) :
              Expr.nat ηN := by
          intro o ho
          have h1 := ok_of_tyS (List.all_eq_true.1 ht o ho)
          simpa only [natG_eq] using h1
        refine j0.trans (toE_eval xs op.ar hl e (fun hne => ?_) fun o ho => ⟨hbin o ho, (hty o ho).2, fun a b => ?_⟩)
        · obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ hne
          exact (hty o ho).1
        · obtain ⟨kd', η', hB', hh⟩ := constB_spec (d := ⟨kd, 0, η, fun _ => .zero⟩)
            (List.all_eq_true.1 hc o ho)
          have hη' : ((⟨kd', 0, η', fun _ => .zero⟩ : CH ζ).e : Expr ζ 0 0) = .const η' ![] := by
            rw [CH.e, fin0_levels]
          rw [hh, hη']
          exact (natOpEq_of_opEqAt (hd o ho) hB' hN (hbin o ho).1
            (f := fun a b => natOf (o.f [a, b])) (hbin o ho).2) .nil a b
      · cases h
    · cases h
  · cases h

/-! ## The entries of the two kernels -/

/-- `(a - b) >>> s`. -/
def eSubShift : KExp := .bin opShiftRight (.bin opSub (.arg 0) (.arg 1)) (.arg 2)

/-- `((a - b) * c + d) >>> s`. -/
def eSubMulAddShift : KExp :=
  .bin opShiftRight (.bin opAdd (.bin opMul (.bin opSub (.arg 0) (.arg 1)) (.arg 2)) (.arg 3)) (.arg 4)

theorem eSubShift_ops {o : NatOp} (h : o ∈ eSubShift.ops) : o ∈ [opShiftRight, opSub] := by
  simpa [KExp.ops, eSubShift] using h

theorem eSubMulAddShift_ops {o : NatOp} (h : o ∈ eSubMulAddShift.ops) :
    o ∈ [opShiftRight, opAdd, opMul, opSub] := by
  simpa [KExp.ops, eSubMulAddShift] using h

theorem bin_ops : ∀ o ∈ [opShiftRight, opAdd, opMul, opSub], Bin o := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ => rfl⟩⟩

theorem subShift_f (xs : List Nat) (h : xs.length = 3) : opSubShift.f xs = .nat (eSubShift.eval xs) := by
  obtain ⟨a, b, s, rfl⟩ := List.length_eq_three.1 h
  rfl

theorem subMulAddShift_f (xs : List Nat) (h : xs.length = 5) :
    opSubMulAddShift.f xs = .nat (eSubMulAddShift.eval xs) := by
  match xs, h with
  | [a, b, c, d, s], _ => rfl

end Middle.Prim.Comp
