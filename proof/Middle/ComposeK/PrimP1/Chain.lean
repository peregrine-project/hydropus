import Middle.ComposeK.PrimP1.CompEq

/-!
# The equation of a primitive that is defined through a chain of definitions

`CompEq.lean` checks the equation of a primitive whose body is one term in binary operations of the table. A larger primitive, such as the block
step of SHA-256, is a chain of definitions: the body of each is a term (`KT`) in small literals, operations of the table and **earlier definitions
of the chain**. The check looks at one definition at a time, with all earlier ones opaque, so its cost is the size of the bodies and not of the
unfolded term.

* `KT`: the terms. An operation is an index in a table `T`: first `nb` operations whose equations are known, then the chain.
* `linkB`: the check of one definition: on variables it is its term by definition, and each operation in it has its type.
* `chainB`: the check of the chain; `opEqAt_chain`: **the equation of every definition of the chain.**

Nothing is specific to one primitive. Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open Metalean (Head ConstKind EnvWF Defeq Ctx Sigs Env Expr Subst)
open EraseProof.MachineEnv
open EraseProof.MachineEnv.DivGo (CH CH.e CH.subst_e s0 ext_mk_last fin0_levels subst_nat subst_zero subst_natLit)
open Middle.Prim.Eq (defeqS tyS stopOf ok_of_defeqS ok_of_tyS)
open Middle.Prim.Comp

namespace Middle.Prim.Chain

/-- A term over the arguments of a definition: an argument, a literal, or an operation of the table on one or two terms. -/
inductive KT where
  | arg (i : Nat)
  | lit (n : Nat)
  | un (o : Nat) (a : KT)
  | bin (o : Nat) (a b : KT)

/-- The operation `i` of a table. -/
def opAt (T : List NatOp) (i : Nat) : NatOp := T.getD i opAdd

/-- The value of the term on the arguments `xs`. -/
def KT.eval (T : List NatOp) (xs : List Nat) : KT → Nat
  | .arg i => xs.getD i 0
  | .lit n => n
  | .un o a => natOf ((opAt T o).f [a.eval T xs])
  | .bin o a b => natOf ((opAt T o).f [a.eval T xs, b.eval T xs])

/-- The operations of the term. -/
def KT.ops : KT → List Nat
  | .arg _ => []
  | .lit _ => []
  | .un o a => o :: a.ops
  | .bin o a b => o :: (a.ops ++ b.ops)

/-- The term uses the operations before `j` only, each with as many arguments as it takes, for a number. -/
def KT.okB (T : List NatOp) (j : Nat) : KT → Bool
  | .arg _ => true
  | .lit _ => true
  | .un o a => decide (o < j) && decide ((opAt T o).ar = 1) && decide ((opAt T o).k = .nat) && a.okB T j
  | .bin o a b => decide (o < j) && decide ((opAt T o).ar = 2) && decide ((opAt T o).k = .nat) && (a.okB T j && b.okB T j)

variable {ζ : Sigs} {E : Env ζ}

/-- The term over the variables of a context with `m` numbers. An index out of range is `lit 0`. -/
def KT.toE (lit : Nat → ∀ {n : Nat}, Expr ζ 0 n) (c : Nat → CH ζ) (m : Nat) : KT → Expr ζ 0 m
  | .arg i => if h : i < m then .var ⟨i, h⟩ else lit 0
  | .lit n => lit n
  | .un o a => .app (c o).e (a.toE lit c m)
  | .bin o a b => .app (.app (c o).e (a.toE lit c m)) (b.toE lit c m)

theorem natOf_eq {op : NatOp} (hk : op.k = .nat) {xs : List Nat} (hl : xs.length = op.ar) : op.f xs = .nat (natOf (op.f xs)) := by
  have h := op.hk xs hl
  rw [hk] at h
  cases hf : op.f xs with
  | nat n => rfl
  | bool b => rw [hf] at h; cases h
  | dec b => rw [hf] at h; cases h

/-! ## The value of the term -/

section Eval
variable {ηN : Head ζ (.inductive Metalean.Nat.sig)} {c : Nat → CH ζ}

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

/-- Congruence of an operation with one argument, from its typing on a variable. -/
theorem un_congr {o : CH ζ} (hok : E[ctxK (Expr.nat ηN) 1] ⊢ ok)
    (hty : E[ctxK (Expr.nat ηN) 1] ⊢ .app o.e (v 0) : Expr.nat ηN) {a a' : Expr ζ 0 0}
    (ha : E[Ctx.nil] ⊢ a ≡ a' : Expr.nat ηN) : E[Ctx.nil] ⊢ .app o.e a ≡ .app o.e a' : Expr.nat ηN := by
  have hσ : E[Ctx.nil] ⊢ s0.extend a ≡ s0.extend a' ⊣ ctxK (Expr.nat ηN) 1 := by
    refine Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil
    rw [subst_nat]; exact ha
  have h := Defeq.substitution_congr hok hσ hty
  rw [subst_nat] at h
  simp (disch := decide) only [Expr.subst, CH.subst_e, ext_mk_last] at h
  exact h

/-- What the evaluation of a term needs of the operation `i`: its type, and its values at literals. -/
def OpOK (E : Env ζ) (ηN : Head ζ (.inductive Metalean.Nat.sig)) (c : Nat → CH ζ) (T : List NatOp) (i : Nat) : Prop :=
  ((opAt T i).ar = 1 → (E[ctxK (Expr.nat ηN) 1] ⊢ ok) ∧ (E[ctxK (Expr.nat ηN) 1] ⊢ .app (c i).e (v 0) : Expr.nat ηN) ∧
    ∀ a, E[Ctx.nil] ⊢ .app (c i).e (Expr.natLit ηN a) ≡ Expr.natLit ηN (natOf ((opAt T i).f [a])) : Expr.nat ηN) ∧
  ((opAt T i).ar = 2 → (E[ctxK (Expr.nat ηN) 2] ⊢ ok) ∧
    (E[ctxK (Expr.nat ηN) 2] ⊢ .app (.app (c i).e (v 0)) (v 1) : Expr.nat ηN) ∧
    ∀ a b, E[Ctx.nil] ⊢ .app (.app (c i).e (Expr.natLit ηN a)) (Expr.natLit ηN b) ≡
      Expr.natLit ηN (natOf ((opAt T i).f [a, b])) : Expr.nat ηN)

/-- **The term on literals has the value `eval`.** -/
theorem toE_eval {T : List NatOp} (xs : List Nat) (m j : Nat) (hl : xs.length = m) :
    ∀ e : KT, e.okB T j = true → (∀ o ∈ e.ops, OpOK E ηN c T o) →
      E[Ctx.nil] ⊢ (e.toE (fun n => Expr.natLit ηN n) c m).subst (litK ηN xs m) ≡ Expr.natLit ηN (e.eval T xs) : Expr.nat ηN
  | .arg i, _, _ => by
    unfold KT.toE KT.eval
    split
    · rename_i h
      rw [Expr.subst, litK_var ηN xs h]
      exact Metalean.Expr.natLit_typed ηN _
    · rename_i h
      rw [subst_natLit, getD_of_le (by omega)]
      exact Metalean.Expr.natLit_typed ηN 0
  | .lit n, _, _ => by
    unfold KT.toE KT.eval
    rw [subst_natLit]
    exact Metalean.Expr.natLit_typed ηN n
  | .un o a, hb, h => by
    simp only [KT.okB, Bool.and_eq_true, decide_eq_true_eq] at hb
    have ha := toE_eval xs m j hl a hb.2 fun o ho => h o (by simp [KT.ops, ho])
    obtain ⟨hok, hty, hv⟩ := (h o (by simp [KT.ops])).1 hb.1.1.2
    exact (un_congr hok hty ha).trans (hv _)
  | .bin o a b, hb, h => by
    simp only [KT.okB, Bool.and_eq_true, decide_eq_true_eq] at hb
    have ha := toE_eval xs m j hl a hb.2.1 fun o ho => h o (by simp [KT.ops, ho])
    have hb' := toE_eval xs m j hl b hb.2.2 fun o ho => h o (by simp [KT.ops, ho])
    obtain ⟨hok, hty, hv⟩ := (h o (by simp [KT.ops])).2 hb.1.1.2
    exact (bin_congr hok hty ha hb').trans (hv _ _)

end Eval

/-! ## The check -/

section Check

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

/-- A literal at a head whose signature is that of `Nat`. -/
def litG {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (h : ι = Metalean.Nat.sig) : Nat → ∀ {n : Nat}, Expr ζ 0 n
  | 0 => zeroG η h
  | k + 1 => succG η h (litG η h k)

theorem litG_eq (η : Head ζ (.inductive Metalean.Nat.sig)) : ∀ (k : Nat) {n : Nat}, (litG η rfl k : Expr ζ 0 n) = Expr.natLit η k
  | 0, _ => zeroG_eq η
  | k + 1, _ => by rw [litG, succG_eq, litG_eq η k]; rfl

theorem toE_litG (η : Head ζ (.inductive Metalean.Nat.sig)) (c : Nat → CH ζ) (m : Nat) :
    ∀ e : KT, e.toE (litG η rfl) c m = e.toE (fun n => Expr.natLit η n) c m
  | .arg i => by simp only [KT.toE, litG_eq]
  | .lit n => by simp only [KT.toE, litG_eq]
  | .un o a => by simp only [KT.toE, toE_litG η c m a]
  | .bin o a b => by simp only [KT.toE, toE_litG η c m a, toE_litG η c m b]

/-- The operation `i` on variables is a number. -/
def tyB (st : List Nat) (k : Nat) (hE : EnvWF E) (nat : ∀ {n : Nat}, Expr ζ 0 n) (c : Nat → CH ζ) (T : List NatOp) (i : Nat) : Bool :=
  if (opAt T i).ar = 1 then tyS st k hE (okK k hE nat 1) (.app (c i).e (v 0)) nat
  else tyS st k hE (okK k hE nat 2) (.app (.app (c i).e (v 0)) (v 1)) nat

/-- **The check of one definition of the chain**, the operation `j` of the table with the term `e`, when `B` binds it. -/
def linkB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) (T : List NatOp) (j : Nat) (e : KT) : Bool :=
  match B (opAt T j).name, B ``Nat with
  | none, _ => true
  | some (.const (kind := kd) (nl := nl) η), some (.ind (ι := ι) ηN s) =>
    let o : CH ζ := ⟨kd, nl, η, fun _ => .zero⟩
    if nl = 0 then
      match natSig? ι with
      | some ⟨hN⟩ => s.val == 0 && (e.ops.all fun i => constB B (opAt T i).name) &&
          (let st := stopOf B (e.ops.map fun i => (opAt T i).name)
           let c := fun i => headOr B o (opAt T i).name
           defeqS st k hE (okK k hE (natG ηN hN) (opAt T j).ar) (natG ηN hN) (o.e.appList (varsK (opAt T j).ar))
              (e.toE (litG ηN hN) c (opAt T j).ar) &&
            e.ops.all (tyB st k hE (natG ηN hN) c T))
      | none => false
    else false
  | _, _ => false

/-- The checks of the chain `es`, whose definitions are the operations of the table from `nb` on. -/
def chainB (k : Nat) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) (T : List NatOp) (nb : Nat) (es : List KT) : Bool :=
  (List.range es.length).all fun i => linkB k E hE B T (nb + i) (es.getD i (.lit 0))

end Check

/-! ## The equations -/

theorem opOK_of {B : Binds ζ} {ηN : Head ζ (.inductive Metalean.Nat.sig)} {kd : ConstKind} {η : Head ζ (.const kd 0)} {T : List NatOp}
    {i : Nat} (hN : B ``Nat = some (.ind ηN 0)) (hO : OpEqAt E B (opAt T i).name (opAt T i)) (hk : (opAt T i).k = .nat)
    {st : List Nat} {k : Nat} {hE : EnvWF E} (hc : constB B (opAt T i).name = true)
    (ht : tyB st k hE (natG ηN rfl) (fun i => headOr B ⟨kd, 0, η, fun _ => .zero⟩ (opAt T i).name) T i = true) :
    OpOK E ηN (fun i => headOr B ⟨kd, 0, η, fun _ => .zero⟩ (opAt T i).name) T i := by
  obtain ⟨kd', η', hB', hh⟩ := constB_spec (d := ⟨kd, 0, η, fun _ => .zero⟩) hc
  have hη' : ((⟨kd', 0, η', fun _ => .zero⟩ : CH ζ).e : Expr ζ 0 0) = .const η' ![] := by
    rw [CH.e, fin0_levels]
  unfold tyB at ht
  constructor
  · intro har
    rw [ite_eq_left har] at ht
    have h1 := ok_of_tyS ht
    simp only [natG_eq] at h1
    refine ⟨h1.1, h1.2, fun a => ?_⟩
    have h := hO.at hB' hN (Γ := (Ctx.nil : Ctx ζ 0 0 0)) [a] har.symm
    rw [natOf_eq hk (xs := [a]) har.symm] at h
    simp only [hh]
    rw [hη']
    exact h
  · intro har
    rw [ite_eq_right (by omega)] at ht
    have h1 := ok_of_tyS ht
    simp only [natG_eq] at h1
    refine ⟨h1.1, h1.2, fun a b => ?_⟩
    have h := hO.at hB' hN (Γ := (Ctx.nil : Ctx ζ 0 0 0)) [a, b] har.symm
    rw [natOf_eq hk (xs := [a, b]) har.symm] at h
    simp only [hh]
    rw [hη']
    exact h

theorem okB_ops {T : List NatOp} {j : Nat} : ∀ {e : KT}, e.okB T j = true → ∀ o ∈ e.ops, o < j ∧ (opAt T o).k = .nat
  | .arg _, _, o, ho => by simp [KT.ops] at ho
  | .lit _, _, o, ho => by simp [KT.ops] at ho
  | .un o' a, h, o, ho => by
    simp only [KT.okB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 ho with rfl | ho
    · exact ⟨h.1.1.1, h.1.2⟩
    · exact okB_ops h.2 o ho
  | .bin o' a b, h, o, ho => by
    simp only [KT.okB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 ho with rfl | ho
    · exact ⟨h.1.1.1, h.1.2⟩
    · rcases List.mem_append.1 ho with ho | ho
      · exact okB_ops h.2.1 o ho
      · exact okB_ops h.2.2 o ho

/-- **The equation of one definition** from its check and the equations of the operations before it. -/
theorem opEqAt_link {k : Nat} {hE : EnvWF E} {B : Binds ζ} {T : List NatOp} {j : Nat} {e : KT}
    (h : linkB k E hE B T j e = true) (hb : e.okB T j = true)
    (hf : ∀ xs, xs.length = (opAt T j).ar → (opAt T j).f xs = .nat (e.eval T xs))
    (hd : ∀ i < j, OpEqAt E B (opAt T i).name (opAt T i)) : OpEqAt E B (opAt T j).name (opAt T j) := by
  unfold linkB at h
  split at h
  · rename_i hb
    intro bc hbc
    rw [hb] at hbc
    cases hbc
  · rename_i kd nl η ι ηN s hbj hN
    split at h
    · rename_i hn
      subst hn
      split at h
      · rename_i hι _
        subst hι
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hs, hc⟩, hj, ht⟩ := h
        have es : s = 0 := Fin.ext hs
        subst es
        obtain ⟨okm, j1⟩ := ok_of_defeqS hj
        rw [toE_litG] at j1
        simp only [natG_eq] at okm j1
        refine opEqAt_of hbj hN fun ℓ n Γ xs hl => ?_
        rw [hf xs hl]
        refine appList_ofClosed ?_ Γ
        have j0 := Defeq.substitution_congr okm (litK_eq ηN xs (opAt T j).ar) j1
        rw [subst_appList, varsK_subst ηN xs hl, CH.subst_e, subst_nat] at j0
        have hη : ((⟨kd, 0, η, fun _ => .zero⟩ : CH ζ).e : Expr ζ 0 0) = .const η ![] := by
          rw [CH.e, fin0_levels]
        rw [hη] at j0
        refine j0.trans (toE_eval xs _ j hl e hb fun o ho => ?_)
        exact opOK_of hN (hd o (okB_ops hb o ho).1) (okB_ops hb o ho).2 (List.all_eq_true.1 hc o ho) (List.all_eq_true.1 ht o ho)
      · cases h
    · cases h
  · cases h

/-- **The equation of every operation of the table**, from those of the first `nb` and the check of the chain. -/
theorem opEqAt_chain {k : Nat} {hE : EnvWF E} {B : Binds ζ} {T : List NatOp} {nb : Nat} {es : List KT}
    (h : chainB k E hE B T nb es = true) (hb : ∀ i < es.length, (es.getD i (.lit 0)).okB T (nb + i) = true)
    (hf : ∀ i < es.length, ∀ xs, xs.length = (opAt T (nb + i)).ar →
      (opAt T (nb + i)).f xs = .nat ((es.getD i (.lit 0)).eval T xs))
    (hd : ∀ i < nb, OpEqAt E B (opAt T i).name (opAt T i)) :
    ∀ i < nb + es.length, OpEqAt E B (opAt T i).name (opAt T i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hn : i < nb
    · exact hd i hn
    · obtain ⟨j, rfl⟩ : ∃ j, i = nb + j := ⟨i - nb, by omega⟩
      have hj : j < es.length := by omega
      exact opEqAt_link (List.all_eq_true.1 h j (List.mem_range.2 hj)) (hb j hj) (hf j hj) fun i' hi' => ih i' hi' (by omega)

end Middle.Prim.Chain
