import NaturalModel.Er.Gen.MachAll
import EraseProof.MachineEnv.LitLazy
import EraseProof.MachineEnv.SlowD

/-!
# The numeral of a closed term, computed with its proof

`numOf`: weak head evaluation of a closed term of the model, with the operations on `Nat` computed on numbers (`OpsSound`), as Lean's
kernel does. The functions return the equation with the result, so there is no soundness proof. A number that an operation returns
is kept as a number, so `2 ^ 100` is not written out in constructors.

`numAt?`: the number of the main term in the environment that the class builds.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof AsmNat
open Metalean (EnvWF Env Sigs Ctx Head ConstKind Defeq WHRedS Frame)
open Metalean.Checker.Slow
open EraseProof.ProgModel (hidx hidx_inj)
open EraseProof.ProgModel.Gen (GEnv)
open EraseProof.Test.NVL (nSig nBlock mN mS mZ)
open Pipeline.Spec (kernelOp? kernelOps)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen

universe u

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}

/-! ## Equations of closed terms -/

/-- The closed terms `e` and `e'` are equal at each type of `e`. -/
def Eqv (E : Env ζ) (e e' : Metalean.Expr ζ 0 0) : Prop := ∀ t, E[.nil] ⊢ e : t → E[.nil] ⊢ e ≡ e' : t

theorem Eqv.rfl {e : Metalean.Expr ζ 0 0} : Eqv E e e := fun _ h => h

theorem Eqv.trans {a b c : Metalean.Expr ζ 0 0} (h : Eqv E a b) (h' : Eqv E b c) : Eqv E a c :=
  fun t ht => (h t ht).trans (h' t (h t ht).right)

theorem Eqv.typed {a b : Metalean.Expr ζ 0 0} (h : Eqv E a b) (ha : ∃ t, E[.nil] ⊢ a : t) : ∃ t, E[.nil] ⊢ b : t :=
  ha.imp fun t ht => (h t ht).right

theorem Eqv.red (hE : EnvWF E) {a b : Metalean.Expr ζ 0 0} (h : E ⊢ a ⤳* b) : Eqv E a b :=
  fun _ ht => WHRedS.defeq hE .nil h ht

theorem Eqv.app (hE : EnvWF E) {f f' a a' : Metalean.Expr ζ 0 0} (hf : Eqv E f f') (ha : Eqv E a a') :
    Eqv E (.app f a) (.app f' a') := by
  intro t h
  obtain ⟨_, _, h1, h2, -⟩ := h.app_inv
  obtain ⟨_, hty⟩ := h1.regular
  obtain ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hty.forallE_inv
  exact Defeq.retype hE .nil (.appDF ht ht' (hf _ h1) (ha _ h2) (ht'.inst_congr (ha _ h2))) h

theorem fun_typed {f a : Metalean.Expr ζ 0 0} (h : ∃ t, E[.nil] ⊢ .app f a : t) : ∃ t, E[.nil] ⊢ f : t := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, h1, -, -⟩ := h.app_inv
  exact ⟨_, h1⟩

theorem arg_typed {f a : Metalean.Expr ζ 0 0} (h : ∃ t, E[.nil] ⊢ .app f a : t) : ∃ t, E[.nil] ⊢ a : t := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, -, h1, -⟩ := h.app_inv
  exact ⟨_, h1⟩

/-! ## The operations -/

/-- An operation of the kernel that the environment binds, with the position of its constant. -/
structure OpE (B : Binds ζ) where
  op : NatOp
  name : Name
  eq : kernelOp? name = some op
  idx : Nat

/-- The bound operations. -/
def opTab (B : Binds ζ) : List (OpE B) := kernelOps.filterMap fun o =>
  match h : kernelOp? o.name, B o.name with
  | some op, some (.const η) => some ⟨op, o.name, h, hidx η⟩
  | _, _ => none

/-- The operation of the constant `η`. -/
def opOf? (T : List (OpE B)) {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) :
    Option {o : NatOp // ∃ c, kernelOp? c = some o ∧ B c = some (.const η)} :=
  match T.find? (·.idx == hidx η) with
  | none => none
  | some o => match hB : B o.name with
    | some (.const η') => if h : hidx η' = hidx η then
        some ⟨o.op, o.name, o.eq, by
          obtain ⟨h1, h2⟩ := hidx_inj η' η h
          cases h1
          cases eq_of_heq h2
          exact hB⟩ else none
    | _ => none

/-- An operation on numbers with a number as its result. -/
theorem op_num (H : OpsSound E B) (hN : B ``Nat = some (.ind ηN 0)) {c : Name} {op : NatOp} (hc : kernelOp? c = some op)
    {kind : ConstKind} {nl : Nat} {η : Head ζ (.const kind nl)} (hB : B c = some (.const η)) (ls : Fin nl → Metalean.Level 0)
    (hE : EnvWF E) {xs : List Nat} (hl : xs.length = op.ar) {n : Nat} (hr : op.f xs = .nat n) :
    Eqv E ((Metalean.Expr.const η ls).appList (xs.map (natLitM ηN))) (natLitM ηN n) := by
  obtain ⟨U, t, h1, h2⟩ := H.ops c op hc η ls hB ηN hN xs hl
  rw [hr] at h2
  obtain ⟨η', h3, rfl⟩ := CasesWhred.trM_lit_inv h2
  rw [hN] at h3
  cases h3
  exact fun T hT => Defeq.retype hE .nil h1 hT

/-! ## The evaluation -/

/-- The result of an evaluation of `e`: a number, or a term. -/
inductive Res (E : Env ζ) (ηN : Head ζ (.inductive nSig)) (e : Metalean.Expr ζ 0 0)
  | num (n : Nat) (h : Eqv E e (natLitM ηN n))
  | tm (e' : Metalean.Expr ζ 0 0) (h : Eqv E e e')

/-- The result as a term. -/
def Res.term {e : Metalean.Expr ζ 0 0} : Res E ηN e → {e' : Metalean.Expr ζ 0 0 // Eqv E e e'}
  | .num n h => ⟨natLitM ηN n, h⟩
  | .tm e' h => ⟨e', h⟩

/-- The result for an equal term. -/
def Res.of {a b : Metalean.Expr ζ 0 0} (h : Eqv E a b) : Res E ηN b → Res E ηN a
  | .num n h' => .num n (h.trans h')
  | .tm e' h' => .tm e' (h.trans h')

/-- A constructor of `Nat`: zero, or the successor of a term. -/
def ctorN? (ηN : Head ζ (.inductive nSig)) : (e : Metalean.Expr ζ 0 0) →
    Option (PLift (e = natLitM ηN 0) ⊕ {a : Metalean.Expr ζ 0 0 // e = mS ηN a})
  | .ctor (ι := ι) η s c ls ps fds recFds =>
    if hη : hidx η = hidx ηN then
      if hc : c.val = 0 then some (.inl ⟨by
        obtain ⟨h1, h2⟩ := hidx_inj η ηN hη
        cases h1
        cases eq_of_heq h2
        obtain rfl : s = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : c = (0 : Fin 2) := Fin.ext hc
        unfold natLitM
        congr 1 <;> exact funext fun i => i.elim0⟩)
      else if hr : 0 < (ι.ctors s c).nrecFields then some (.inr ⟨recFds ⟨0, hr⟩, by
        obtain ⟨h1, h2⟩ := hidx_inj η ηN hη
        cases h1
        cases eq_of_heq h2
        obtain rfl : s = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : c = (1 : Fin 2) := Fin.ext (by have := c.isLt; change c.val < 2 at this; show c.val = 1; omega)
        unfold mS
        congr 1
        · exact funext fun i => i.elim0
        · exact funext fun i => i.elim0
        · exact funext fun i => i.elim0
        · funext i
          obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          rfl⟩)
      else none
    else none
  | _ => none

theorem succ_num (hE : EnvWF E) (hn : (E.get ηN).block = nBlock) {a : Metalean.Expr ζ 0 0} {n : Nat}
    (h : Eqv E a (natLitM ηN n)) : Eqv E (mS ηN a) (natLitM ηN (n + 1)) := by
  intro t ht
  rw [NaturalModel.Struct3.SK.NT.natLitM_succ]
  exact Defeq.retype hE .nil (NaturalModel.Struct3.SK.VN.mS_congr hn (h _ (succ_typed hn ht))) ht

/-- The budget of one step by proof irrelevance. -/
def kWork : Nat := 20000

mutual
/-- **Weak head evaluation**, `k` steps deep. An operation without all its arguments stays as it is. -/
def ev (hE : EnvWF E) (H : OpsSound E B) (hN : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock) (T : List (OpE B)) :
    Nat → (e : Metalean.Expr ζ 0 0) → (∃ t, E[.nil] ⊢ e : t) → Res E ηN e
  | 0, e, _ => .tm e .rfl
  | k + 1, .app f a, he =>
    match ev hE H hN hn T k f (fun_typed he) with
    | .num _ _ => .tm (.app f a) .rfl
    | .tm f' hf =>
      have h : Eqv E (.app f a) (.app f' a) := hf.app hE .rfl
      match f', h with
      | .lam _ b, h =>
        have h' : Eqv E (.app f a) (b.inst a) := h.trans (.red hE (.single .beta))
        (ev hE H hN hn T k (b.inst a) (h'.typed he)).of h'
      | .const η ls, h => match opOf? T η with
        | some ⟨op, hop⟩ => if h1 : op.ar = 1 then
            match numOf hE H hN hn T k a (arg_typed he) with
            | some ⟨x, hx⟩ => match hr : op.f (x :: .nil) with
              | .nat n => .num n (h.trans ((Eqv.app hE .rfl hx).trans
                  (hop.elim fun _ hc => op_num H hN hc.1 hc.2 ls hE (xs := x :: .nil) h1.symm hr)))
              | _ => .tm _ h
            | none => .tm _ h
          else .tm _ h
        | none => .tm _ h
      | .app (.const η ls) b, h => match opOf? T η with
        | some ⟨op, hop⟩ => if h2 : op.ar = 2 then
            match numOf hE H hN hn T k b (arg_typed (fun_typed (h.typed he))), numOf hE H hN hn T k a (arg_typed he) with
            | some ⟨x, hx⟩, some ⟨y, hy⟩ => match hr : op.f (x :: y :: .nil) with
              | .nat n => .num n (h.trans ((Eqv.app hE (Eqv.app hE .rfl hx) hy).trans
                  (hop.elim fun _ hc => op_num H hN hc.1 hc.2 ls hE (xs := x :: y :: .nil) h2.symm hr)))
              | _ => unf hE H hN hn T k (.app (.app (.const η ls) b) a) (h.typed he) |>.of h
            | _, _ => unf hE H hN hn T k (.app (.app (.const η ls) b) a) (h.typed he) |>.of h
          else .tm _ h
        | none => .tm _ h
      | f', h => .tm (.app f' a) h
  | k + 1, .const (kind := .def) η ls, he => match opOf? T η with
    | some _ => .tm _ .rfl
    | none =>
      have h : Eqv E (.const η ls) (E.get η).defValue{ls}.wkClosed := .red hE (.single .delta)
      (ev hE H hN hn T k _ (h.typed he)).of h
  | k + 1, .letE t v b, he =>
    have h : Eqv E (.letE t v b) (b.inst v) := .red hE (.single .zeta)
    (ev hE H hN hn T k _ (h.typed he)).of h
  | k + 1, .recr η s ls l ps ms mins is maj, he =>
    match EraseProof.ProgModel.SlowW.run kWork
        ((EraseProof.ProgModel.SlowW.recSL (E := E) 200).kLikeStep hE .nil (.recr η s ls l ps ms mins is maj) he) with
    | .ok ⟨e₂, h₂⟩ =>
      have h : Eqv E (.recr η s ls l ps ms mins is maj) e₂ := fun _ ht => h₂ ht
      (ev hE H hN hn T k e₂ (h.typed he)).of h
    | .error _ =>
      have hmaj : ∃ t, E[.nil] ⊢ maj : t := he.elim fun _ h => ⟨_, (Defeq.recr_typed hE h).2.2.2.2.2⟩
      let ⟨maj₂, hm⟩ := (ev hE H hN hn T k maj hmaj).term
      have h : Eqv E (.recr η s ls l ps ms mins is maj) (.recr η s ls l ps ms mins is maj₂) :=
        fun _ ht => (Frame.recr η s ls l ps ms mins is).plug_defeq (hm _) ht
      match iotaStep E η s ls l ps ms mins is maj₂ with
      | .ok ⟨e₂, hi⟩ =>
        have h' := h.trans (.red hE (.single hi))
        (ev hE H hN hn T k e₂ (h'.typed he)).of h'
      | .error _ => .tm _ h
  | k + 1, .quotLift η l₁ l₂ α r β f h₀ a, he =>
    have ha : ∃ t, E[.nil] ⊢ a : t := he.elim fun _ hq =>
      have ⟨_, _, _, _, _, _, _, _, _, _, _, ha, _⟩ := hq.quotLift_prem
      ⟨_, ha.right⟩
    let ⟨a₂, hm⟩ := (ev hE H hN hn T k a ha).term
    have h : Eqv E (.quotLift η l₁ l₂ α r β f h₀ a) (.quotLift η l₁ l₂ α r β f h₀ a₂) :=
      fun _ ht => (Frame.quotLift η l₁ l₂ α r β f h₀).plug_defeq (hm _) ht
    match quotIotaStep E η l₁ l₂ α r β f h₀ a₂ with
    | .ok ⟨e₂, hi⟩ =>
      have h' := h.trans (.red hE (.single hi))
      (ev hE H hN hn T k e₂ (h'.typed he)).of h'
    | .error _ => .tm _ h
  | _ + 1, e, _ => .tm e .rfl

/-- The operation at the head of an application to two arguments unfolded. -/
def unf (hE : EnvWF E) (H : OpsSound E B) (hN : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock) (T : List (OpE B)) :
    Nat → (e : Metalean.Expr ζ 0 0) → (∃ t, E[.nil] ⊢ e : t) → Res E ηN e
  | k + 1, .app (.app (.const (kind := .def) η ls) b) a, he =>
    have h : Eqv E (.app (.app (.const η ls) b) a) (.app (.app (E.get η).defValue{ls}.wkClosed b) a) :=
      Eqv.app hE (Eqv.app hE (.red hE (.single .delta)) .rfl) .rfl
    (ev hE H hN hn T k _ (h.typed he)).of h
  | _, e, _ => .tm e .rfl

/-- **The number of a closed term**, if the evaluation finds one. -/
def numOf (hE : EnvWF E) (H : OpsSound E B) (hN : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock) (T : List (OpE B)) :
    Nat → (e : Metalean.Expr ζ 0 0) → (∃ t, E[.nil] ⊢ e : t) → Option {n : Nat // Eqv E e (natLitM ηN n)}
  | 0, _, _ => none
  | k + 1, e, he => match ev hE H hN hn T k e he with
    | .num n h => some ⟨n, h⟩
    | .tm e' h => match ctorN? ηN e' with
      | some (.inl h0) => some ⟨0, h.trans (h0.down ▸ .rfl)⟩
      | some (.inr ⟨a, ha⟩) =>
        have hs : Eqv E e (mS ηN a) := ha ▸ h
        match numOf hE H hN hn T k a ((hs.typed he).elim fun _ h1 => ⟨_, succ_typed hn h1⟩) with
        | some ⟨n, hx⟩ => some ⟨n + 1, hs.trans (succ_num hE hn hx)⟩
        | none => none
      | none => none
end

/-! ## The number of the main term -/

/-- **The number of the closed term `e` in the checked environment `g`**, with the proof of `EqNum`. `k`: the fuel of the type
checker, `d`: the depth of the evaluation. -/
def numAt? {P : List ConstantInfo} (g : GEnv P) (H : OpsSound g.E g.B) (k d : Nat) (e : Lean.Expr) :
    Option {n : Nat // ∃ ηN, g.B ``Nat = some (.ind ηN 0) ∧ EqNum g.E g.B ηN e n} :=
  match natTermAt g k k e with
  | none => none
  | some ⟨(η, t), hN, hn, ht, hty⟩ =>
    match numOf g.hwf H hN hn (opTab g.B) d t ⟨_, hty⟩ with
    | none => none
    | some ⟨n, h⟩ => some ⟨n, η, hN, t, ht, hty, .inl (h _ hty)⟩

/-- The class accepts the program, and the environment that it builds gives the main term the number `n`. The operations are checked
in the class already; they are checked again here since the class returns no environment. -/
def numK? (chk : ∀ {P : List ConstantInfo}, GEnv P → Bool)
    (hchk : ∀ {P : List ConstantInfo} (g : GEnv P), chk g = true → OpsK g.E g.B)
    (k d : Nat) (P : List ConstantInfo) (e : Lean.Expr) : Option Nat :=
  match buildEnvL k P.length P with
  | .error _ => none
  | .ok g => match pre? g.E with
    | none => none
    | some _ => if eqB g.E g.B then
        if h : opsChk chk g = true then (numAt? g (opsChk_snd (hchk g) h) k d e).map (·.1) else none
      else none

/-- **The number exists**: a standard environment of `P` in which the term `e` is equal to the numeral `n`. -/
def HasNum (P : List ConstantInfo) (e : Lean.Expr) (n : Nat) : Prop :=
  ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)), StdEnv P E B ηN ∧ EqNum E B ηN e n

theorem numK_sound {chk : ∀ {P : List ConstantInfo}, GEnv P → Bool}
    {hchk : ∀ {P : List ConstantInfo} (g : GEnv P), chk g = true → OpsK g.E g.B}
    {k d : Nat} {P : List ConstantInfo} {e : Lean.Expr} {n : Nat} (h : numK? chk hchk k d P e = some n) : HasNum P e n := by
  unfold numK? at h
  split at h
  · cases h
  rename_i g _
  split at h
  · cases h
  rename_i p _
  split at h
  case isFalse => cases h
  rename_i hQ
  split at h
  case isFalse => cases h
  rename_i hck
  obtain ⟨⟨m, ηN, hN, hm⟩, -, rfl⟩ := Option.map_eq_some_iff.1 h
  have hb : (g.E.get ηN).block = nBlock := by
    unfold opsChk at hck
    split at hck
    · rename_i η hη _
      have e := hη.1.symm.trans hN
      cases e
      exact hη.2
    · cases hck
  exact ⟨g.ζ, g.E, g.B, ηN, ⟨g.henv, g.hwf, eqOK_of_B hQ, NaturalModel.Tower.Cmp.axOK_classical.of_forall p.1 p.2, hN, hb, opsChk_snd (hchk g) hck⟩, hm⟩

/-- With the number in one standard environment, the `n` of `KernelNatStd` is this number. -/
theorem KernelNatStd.eq_of_hasNum {P : List ConstantInfo} {e : Lean.Expr} {n m : ℕ} (h : KernelNatStd.{u} P e n)
    (hm : HasNum P e m) : m = n := by
  obtain ⟨_, _, _, _, S, hm⟩ := hm
  exact h.uniq S m hm

end NaturalModel.E4.Gen.Mach
