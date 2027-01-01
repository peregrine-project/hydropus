import Middle.Typed.LamOps

/-!
# Closed heads: translation, type and erasure

A *closed head* is a constant, the type `Nat`, a literal, or an application of closed heads whose head
constant is bound to a Metalean constant: `Nat.add`, `@HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat)`,
`@OfNat.ofNat Nat 3 (instOfNatNat 3)`.

* `trH`: the translation, a function; `trH_sound`: `TrM` gives no other term;
* `synT`: the type read from the declared types of the constants; `synT_sound`: a typed head has it;
* `npH`: no argument is a proof (its type is in a sort other than `Prop`); a test on the environment;
* `erS_head`: the erasure of a typed head that is no proof is the term `lbH`, for every correct oracle and
  every erasure of the heads that follows the table `ovS`;
* `evH`: what the λ□ term of a head evaluates to; `evH_sound`.

Counterpart: none.
-/

open Lean hiding Level
open EraseProof EraseProof.Machine AsmNat Pipeline.Spec
open EraseProof.Partial hiding substl_app substl_lambda
open EraseProof.Machine.Iface15 (natM natM_subst trM_nat_inv)
open Metalean (Defeq TypeEq EnvWF CtxWF Head Level)
open NaturalModel.SetModel.Real (RParams ErParams Ev)
open NaturalModel.Struct3 (ProofOracle OracleOK erS erS_app boxIf_of_not ν0)
open LM.Glue (lbNum)

namespace Middle.Typed

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {ηs : Heads ζ}

/-! ## Weakening of closed terms -/

theorem wkClosed_eq {ℓ : Nat} (e : Metalean.Expr ζ ℓ 0) :
    ∀ {n : Nat} (σ : Metalean.Subst ζ ℓ 0 n), (e.wkClosed : Metalean.Expr ζ ℓ n) = e.subst σ
  | 0, σ => by
    have : σ = Metalean.Subst.id := funext fun i => i.elim0
    rw [this, Metalean.Expr.subst_id]
    rfl
  | n + 1, σ => by
    show (e.wkClosed (n := n)).wk = _
    rw [wkClosed_eq e (n := n) (fun i => i.elim0), ← Metalean.Expr.subst_wk, Metalean.Expr.subst_subst]
    congr 1
    funext i
    exact i.elim0

theorem natLitM_wkClosed (ηN : Head ζ (.inductive natSig)) (k : Nat) {n : Nat} :
    ((natLitM ηN k : Metalean.Expr ζ 0 0).wkClosed : Metalean.Expr ζ 0 n) = natLitM ηN k := by
  rw [wkClosed_eq _ (fun i => i.elim0), natLitM_subst]

/-! ## Translation -/

/-- The head constant of the spine is bound to a Metalean constant. -/
def constHeadB (B : Binds ζ) (e : Lean.Expr) : Bool :=
  match e.getAppFn with
  | .const c _ => match B c with
    | some (.const _) => true
    | _ => false
  | _ => false

theorem not_special {e : Lean.Expr} (h : constHeadB B e = true) : ¬ SpecialHead B e := by
  rintro ⟨c, us, b, h1, h2, h3⟩
  unfold constHeadB at h
  rw [h1] at h
  simp only [h2] at h
  split at h
  · rename_i he
    cases he
    cases h3
  · cases h

/-- **The translation of a closed head.** -/
def trH (B : Binds ζ) (ηN : Head ζ (.inductive natSig)) : Lean.Expr → Option (Metalean.Expr ζ 0 0)
  | .const c us =>
    if c = ``Nat ∧ us = List.nil then some (natM ηN) else
      match B c with
      | some (.const (nl := nl) η) => (TrLevels (List.nil : List Name) us nl).map fun ls => .const η ls
      | _ => none
  | .lit (.natVal k) => some (natLitM ηN k)
  | .app f a =>
    if constHeadB B f then (trH B ηN f).bind fun f' => (trH B ηN a).map fun a' => .app f' a' else none
  | _ => none

/-- An application whose head constant is bound to a constant translates to an application. -/
theorem trM_app_const {lps : List Name} {f a : Lean.Expr} (hc : constHeadB B f = true) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ (.app f a) t) :
    ∃ f' a', t = .app f' a' ∧ TrM E B lps Γ Δ f f' ∧ TrM E B lps Γ Δ a a' := by
  generalize hx : Lean.Expr.app f a = e at h
  cases h with
  | app _ h1 h2 => cases hx; exact ⟨_, _, rfl, h1, h2⟩
  | @special c us _ _ _ as _ b _ hb hsp =>
    have h1 : f.getAppFn = .const c us := by
      have := congrArg Lean.Expr.getAppFn hx
      rw [SrcDefeq.getAppFn_mkAppN_const] at this
      exact this
    exact absurd ⟨c, us, b, h1, hb, hsp⟩ (not_special hc)
  | _ => cases hx

/-- **`TrM` gives no other term.** -/
theorem trH_sound (hB : NatB B ηs) : ∀ {e : Lean.Expr} {t' : Metalean.Expr ζ 0 0},
    trH B ηs.N e = some t' → ∀ {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n}
      {Δ : MLCtx ζ (List.nil : List Name).length n} {t : Metalean.Expr ζ 0 n},
      TrM E B (List.nil : List Name) Γ Δ e t → t = t'.wkClosed := by
  intro e
  induction e with
  | const c us =>
    intro t' h n Γ Δ t ht
    simp only [trH] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      cases h
      rw [trM_nat_inv hB.ind ht, wkClosed_eq _ (fun i => i.elim0), natM_subst]
    · split at h
      · rename_i kind nl η hb
        obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨ls', rfl, hls'⟩ := SrcDefeq.trM_const_inv' (lps := List.nil) hb ht
        have := hls.symm.trans hls'
        cases this
        exact (Metalean.Expr.wkClosed_const _ _).symm
      · cases h
  | lit l =>
    intro t' h n Γ Δ t ht
    cases l with
    | natVal k =>
      cases h
      obtain ⟨η', hB', rfl⟩ := CasesWhred.trM_lit_inv ht
      rw [hB.ind] at hB'
      cases hB'
      exact (natLitM_wkClosed _ _).symm
    | strVal s => simp [trH] at h
  | app f a ih1 ih2 =>
    intro t' h n Γ Δ t ht
    simp only [trH] at h
    split at h
    · rename_i hc
      obtain ⟨f', hf, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨f'', a'', rfl, h1, h2⟩ := trM_app_const (lps := List.nil) hc ht
      rw [ih1 hf h1, ih2 ha h2, Metalean.Expr.wkClosed_app]
    · cases h
  | _ => intro t' h; simp [trH] at h

/-! ## The type -/

/-- **The type of a closed term**, read from the declared types. -/
def synT (E : Metalean.Env ζ) : {n : Nat} → Metalean.Expr ζ 0 n → Option (Metalean.Expr ζ 0 n)
  | _, .const η ls => some ((E.get η).constType{ls}).wkClosed
  | _, .ind η _ ls _ _ => some (.sort ((E.get η).block.level{ls}))
  | _, .app f a => match synT E f with
    | some (.forallE _ b) => some (b.inst a)
    | _ => none
  | _, _ => none

/-- **A typed term has the type `synT`.** -/
theorem synT_sound (hE : EnvWF E) : ∀ {n : Nat} {t : Metalean.Expr ζ 0 n} {T : Metalean.Expr ζ 0 n},
    synT E t = some T → ∀ {Γ : Metalean.Ctx ζ 0 0 n} {X : Metalean.Expr ζ 0 n}, CtxWF E Γ →
      Defeq E Γ t t X → Defeq E Γ t t T := by
  intro n t
  induction t with
  | const η ls =>
    intro T h Γ X hΓ hX
    cases h
    obtain ⟨u, hty⟩ := (hE.entryWF η).constType (Γ := Γ) ls
    exact .constDF hty
  | ind η s ls ps is =>
    intro T h Γ X hΓ hX
    cases h
    cases hX.generation with
    | ind _ hp hi => exact (Defeq.indDF hp hi).right
  | app f a ih1 _ =>
    intro T h Γ X hΓ hX
    simp only [synT] at h
    split at h
    · rename_i A b hf
      cases h
      obtain ⟨A', b', hY, ha, -⟩ := hX.app_inv
      have h1 := ih1 hf hΓ hY
      have h2 := (Defeq.uniqTy hE hΓ hY h1).forallE_inj hE hΓ
      exact h1.app (h2.1.conv ha)
    · cases h
  | _ => intro T h; simp [synT] at h

/-- `synT` commutes with substitution. -/
theorem synT_subst : ∀ {m : Nat} (t : Metalean.Expr ζ 0 m) {T : Metalean.Expr ζ 0 m} {n : Nat}
    (σ : Metalean.Subst ζ 0 m n), synT E t = some T → synT E (t.subst σ) = some (T.subst σ) := by
  intro m t
  induction t with
  | @const m kind nl η ls =>
    intro T n σ h
    cases h
    simp only [Metalean.Expr.subst, synT, Option.some.injEq]
    rw [wkClosed_eq _ (fun i => i.elim0), wkClosed_eq _ (fun i => i.elim0), Metalean.Expr.subst_subst]
    congr 1
    funext i
    exact i.elim0
  | ind => intro T n σ h; cases h; rfl
  | app f a ih1 _ =>
    intro T n σ h
    simp only [synT] at h
    split at h
    · rename_i A b hf
      cases h
      simp only [Metalean.Expr.subst, synT, ih1 σ hf]
      rw [Metalean.Expr.inst_subst]
    · cases h
  | _ => intro T n σ h; simp [synT] at h

theorem synT_wkClosed {t T : Metalean.Expr ζ 0 0} {n : Nat} (h : synT E t = some T) :
    synT E (t.wkClosed : Metalean.Expr ζ 0 n) = some T.wkClosed := by
  have := synT_subst t (n := n) (fun i => i.elim0) h
  rwa [← wkClosed_eq, ← wkClosed_eq] at this

/-! ## Proofs -/

/-- The type of the closed term is in a sort other than `Prop`. The level is evaluated: the kernel does not
reduce the decision of the equality of levels in general. -/
def npT (E : Metalean.Env ζ) (t : Metalean.Expr ζ 0 0) : Bool :=
  match synT E t with
  | some T => match synT E T with
    | some (.sort l) => l.eval ν0 != 0
    | _ => false
  | none => false

theorem npT_sound {pf : ProofOracle ζ} (hE : EnvWF E) (hpf : OracleOK E pf) {t : Metalean.Expr ζ 0 0}
    (h : npT E t = true) {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n} {X : Metalean.Expr ζ 0 n} (hΓ : CtxWF E Γ)
    (hX : Defeq E Γ t.wkClosed t.wkClosed X) : pf Γ t.wkClosed = false := by
  unfold npT at h
  split at h
  · rename_i T hT
    split at h
    · rename_i l hl
      have h1 := synT_sound hE (synT_wkClosed (n := n) hT) hΓ hX
      obtain ⟨u, hu⟩ := h1.regular
      have h2 := synT_sound hE (synT_wkClosed (n := n) hl) hΓ hu
      rw [Metalean.Expr.wkClosed_sort] at h2
      cases hp : pf Γ t.wkClosed
      · rfl
      · have h0 := (hpf Γ _ _ _ hΓ h1 h2).1 hp
        simp [h0] at h
    · cases h
  · cases h

/-- **The head of an application that is no proof is no proof**: the sort of a Π is `Prop` when the sort of
its codomain is. -/
theorem pf_head {pf : ProofOracle ζ} (hpf : OracleOK E pf) {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n}
    {f a X : Metalean.Expr ζ 0 n} (hΓ : CtxWF E Γ) (hX : Defeq E Γ (.app f a) (.app f a) X)
    (h : pf Γ (.app f a) = false) : pf Γ f = false := by
  obtain ⟨A, b, hf, ha, -⟩ := hX.app_inv
  obtain ⟨u, hu⟩ := hf.regular
  obtain ⟨l1, l2, h1, h2, -⟩ := hu.forallE_ty_inv
  cases hp : pf Γ f
  · rfl
  · have h0 := (hpf Γ _ _ _ hΓ hf (.forallEDF h1 h2 h2)).1 hp
    have h3 : l2.eval ν0 = 0 := by
      rw [Metalean.Level.eval_imax] at h0
      by_contra hne
      have := by simpa [Nat.imax] using h0
      exact hne (this hne).2
    have := (hpf Γ _ _ _ hΓ (hf.app ha) (h2.inst_congr ha)).2 h3
    exact absurd (h.symm.trans this) (by decide)

/-- The arguments whose erasure does not depend on the oracle's answer: `Nat` and the literals. -/
def exemptB : Lean.Expr → Bool
  | .const c us => decide (c = ``Nat ∧ us = List.nil)
  | .lit (.natVal _) => true
  | _ => false

/-- **No argument of the head is a proof.** -/
def npH (E : Metalean.Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive natSig)) : Lean.Expr → Bool
  | .app f a => npH E B ηN f && (exemptB a ||
      ((match trH B ηN a with | some a' => npT E a' | none => false) && npH E B ηN a))
  | _ => true

/-! ## The table of the erasures -/

/-- What the λ□ term of a closed head evaluates to: an operation, a function that returns its last of `n + 1`
arguments, a number, `□`, the comparison `<` with a truth value, the function `ite`. -/
inductive HV where
  | op (c : Name)
  | last (n : Nat)
  | num (k : Nat)
  | box
  | lt
  | ite
deriving DecidableEq

/-- `x + 1 - y`: zero exactly when `x < y`. -/
def ltP : PR := .call .subP (.succ (.var 1)) (.var 0)

theorem den_lt (x y : Nat) : ltP.den (y :: x :: List.nil) = x + 1 - y := by
  show PR.subP.den (y :: (x + 1) :: List.nil) = _
  rw [PR.den_sub]

/-- The λ□ term of `ite`: `fun α c i t e => case i of false => e | true => t`. The truth value stands for the
instance, as for `instDecidableEqNat`. -/
def iteL : LBTerm :=
  .lambda .anon (.lambda .anon (.lambda .anon (.lambda .anon (.lambda .anon
    (caseB (.bvar 2) (.bvar 0) (.bvar 1))))))

/-- The function that returns the last of `n + 1` arguments. -/
def lastL : Nat → LBTerm
  | 0 => .lambda .anon (.bvar 0)
  | n + 1 => .lambda .anon (lastL n)

/-- The λ□ value. -/
def HV.lb : HV → LBTerm
  | .op c => match opPR c with
    | some (t, r) => opLam t r
    | none => .box
  | .last n => lastL n
  | .num k => lbNum k
  | .box => .box
  | .lt => opLam ltP .bool
  | .ite => iteL

/-- The classes with one operation, their instances, and `OfNat`. A class with one field is erased to the
field, so its projection returns the instance; an instance from an instance returns it; `instDecidableEqNat` is
erased to the comparison with a truth value. This holds for the constants listed here only: `EpOKO` says nothing
about the constructors of these classes and of `Decidable`.

The last eight rows: the relations `<` and `≤` are types, so their instances are erased to
`□`; `Nat.decLt` and `Nat.decLe` are erased to the comparisons with a truth value, and `Decidable.decide` returns
its instance. -/
def ovTab : List (Name × HV) :=
  [(``HAdd.hAdd, .last 3), (``HSub.hSub, .last 3), (``HMul.hMul, .last 3), (``HDiv.hDiv, .last 3),
    (``HMod.hMod, .last 3), (``instHAdd, .last 1), (``instHSub, .last 1), (``instHMul, .last 1),
    (``instHDiv, .last 1), (``instHMod, .last 1), (``Add.add, .last 1), (``Sub.sub, .last 1),
    (``Mul.mul, .last 1), (``Div.div, .last 1), (``Mod.mod, .last 1), (``instAddNat, .op ``Nat.add),
    (``instSubNat, .op ``Nat.sub), (``instMulNat, .op ``Nat.mul), (``Nat.instDiv, .op ``Nat.div),
    (``Nat.instMod, .op ``Nat.mod), (``BEq.beq, .last 1), (``instBEqOfDecidableEq, .last 1),
    (``instDecidableEqNat, .op ``Nat.beq), (``OfNat.ofNat, .last 2), (``instOfNatNat, .last 0),
    (``LT.lt, .last 1), (``LE.le, .last 1), (``instLTNat, .box), (``instLENat, .box), (``Nat.decLt, .lt),
    (``Nat.decLe, .op ``Nat.ble), (``Decidable.decide, .last 1), (``ite, .ite)]

/-- **The table of the erasures**: the operations with a definition in `PRec.lean`, and `ovTab`. -/
def ovS (c : Name) : Option HV :=
  if (opPR c).isSome then some (.op c) else (ovTab.find? (·.1 == c)).map (·.2)

theorem lastL_closed : ∀ (n : Nat) {k : Nat}, closedn k (lastL n) = true
  | 0, k => by simp [lastL, closedn]
  | n + 1, k => by simpa [lastL, closedn] using lastL_closed n (k := k + 1)

theorem HV.lb_closed (v : HV) : closedn 0 v.lb = true := by
  cases v with
  | op c =>
    simp only [lb]
    split
    · rename_i t r h
      exact opLam_closed (opPR_spec h).1 r
    · rfl
  | last n => exact lastL_closed n
  | num k => exact lbNum_closed k
  | box => rfl
  | lt => exact opLam_closed (by rfl) .bool
  | ite => rfl

/-- The erasure of a closed head by the table. -/
def lbH : Lean.Expr → Option LBTerm
  | .const c us => if c = ``Nat ∧ us = List.nil then some .box else (ovS c).map HV.lb
  | .lit (.natVal k) => some (lbNum k)
  | .app f a => (lbH f).bind fun f' => (lbH a).map fun a' => .app f' a'
  | _ => none

theorem lbH_closed : ∀ {e : Lean.Expr} {w : LBTerm}, lbH e = some w → closedn 0 w = true := by
  intro e
  induction e with
  | const c us =>
    intro w h
    simp only [lbH] at h
    split at h
    · cases h; rfl
    · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 h
      exact v.lb_closed
  | lit l =>
    intro w h
    cases l with
    | natVal k => cases h; exact lbNum_closed k
    | strVal s => simp [lbH] at h
  | app f a ih1 ih2 =>
    intro w h
    obtain ⟨f', hf, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [closedn, ih1 hf, ih2 ha, Bool.and_self]
  | _ => intro w h; simp [lbH] at h

/-- **An erasure of the heads for the fragment with operations**: `EpOK`, with the constants of the table `ovS`
erased by the table. The table is a choice of the erasure of the heads: `erS` has none of its own. -/
structure EpOKO (E : Metalean.Env ζ) (B : Binds ζ) (Ep : ErParams ζ) (pf : ProofOracle ζ) (ηs : Heads ζ) :
    Prop where
  closed : Ep.Closed
  ctor : ∀ s c args, Ep.ctor ηs.N s c args =
    mkApps (.construct NaturalModel.Struct3.NatI.iidN c List.nil) args
  recr : ∀ s ms m, Ep.recr ηs.N s ms m = mkApps NaturalModel.Struct3.NatI.recHN (ms ++ m :: List.nil)
  bctor : ∀ s c args, Ep.ctor ηs.B s c args = mkApps (.construct EraseProof.Test.NV1.iidB c List.nil) args
  brecr : ∀ s ms m, Ep.recr ηs.B s ms m =
    .case (EraseProof.Test.NV1.iidB, 0) m (ms.map fun x => (List.nil, x))
  table : ∀ {c : Name} {v : HV} {kind : Metalean.ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)),
    B c = some (.const η) → ovS c = some v → Ep.cst η = v.lb
  cst : ∀ {c : Name} {nl : Nat} (η : Head ζ (.const .def nl)) (ls : Fin nl → Level 0), nl = 0 →
    B c = some (.const η) → ovS c = none → Ep.cst η = erS Ep pf .nil (E.get η).defValue{ls}

/-- The erasure of a numeral is the λ□ numeral (`erS_num`). -/
theorem erS_numO {Ep : ErParams ζ} {pf : ProofOracle ζ} (hEp : EpOKO E B Ep pf ηs) (hpf : OracleOK E pf)
    (hlev : LevOK E ηs) {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n} (hΓ : CtxWF E Γ) :
    ∀ k, erS Ep pf Γ (natLitM ηs.N k) = lbNum k := by
  have hp : ∀ k, pf Γ (natLitM ηs.N k) = false := fun k =>
    pf_false (A := .nat) hpf hlev hΓ (OracleInfer.natLitM_typed (lps := List.nil) ηs.N k)
  intro k
  induction k with
  | zero =>
    have h := hp 0
    rw [natLitM] at h ⊢
    rw [erS, boxIf_of_not h, hEp.ctor]
    rfl
  | succ k ih =>
    have h := hp (k + 1)
    rw [natLitM] at h ⊢
    rw [erS, boxIf_of_not h, hEp.ctor]
    show LBTerm.app (.construct NaturalModel.Struct3.NatI.iidN 1 List.nil)
      (erS Ep pf Γ (natLitM ηs.N k)) = _
    rw [ih]
    rfl

/-- **The erasure of a typed closed head** is the term of the table. -/
theorem erS_head {Ep : ErParams ζ} {pf : ProofOracle ζ} (hE : EnvWF E) (hEp : EpOKO E B Ep pf ηs)
    (hpf : OracleOK E pf) (hlev : LevOK E ηs) :
    ∀ {e : Lean.Expr} {t : Metalean.Expr ζ 0 0} {w : LBTerm}, trH B ηs.N e = some t → lbH e = some w →
      npH E B ηs.N e = true → ∀ {n : Nat} {Γ : Metalean.Ctx ζ 0 0 n} {X : Metalean.Expr ζ 0 n},
        CtxWF E Γ → Defeq E Γ t.wkClosed t.wkClosed X → (exemptB e = true ∨ pf Γ t.wkClosed = false) →
        erS Ep pf Γ t.wkClosed = w := by
  intro e
  induction e with
  | const c us =>
    intro t w ht hw _ n Γ X hΓ hX hp
    simp only [trH] at ht
    simp only [lbH] at hw
    split at ht
    · rename_i hc
      rw [ite_eq_left hc] at hw
      cases ht
      cases hw
      rw [wkClosed_eq _ (fun i => i.elim0), natM_subst, natM, erS]
    · rename_i hc
      rw [ite_eq_right hc] at hw
      split at ht
      · rename_i kind nl η hb
        obtain ⟨ls, -, rfl⟩ := Option.map_eq_some_iff.1 ht
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hw
        have hp' : pf Γ (Metalean.Expr.const η ls : Metalean.Expr ζ 0 0).wkClosed = false := by
          rcases hp with hp | hp
          · exact absurd (of_decide_eq_true hp) hc
          · exact hp
        rw [Metalean.Expr.wkClosed_const] at hp' ⊢
        rw [erS, boxIf_of_not hp', hEp.table η hb hv]
      · cases ht
  | lit l =>
    intro t w ht hw _ n Γ X hΓ hX _
    cases l with
    | natVal k =>
      cases ht
      cases hw
      rw [natLitM_wkClosed, erS_numO hEp hpf hlev hΓ]
    | strVal s => simp [trH] at ht
  | app f a ih1 ih2 =>
    intro t w ht hw hnp n Γ X hΓ hX hp
    simp only [trH] at ht
    split at ht
    · obtain ⟨f', hf, ht⟩ := Option.bind_eq_some_iff.1 ht
      obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 ht
      obtain ⟨wf, hwf, hw⟩ := Option.bind_eq_some_iff.1 hw
      obtain ⟨wa, hwa, rfl⟩ := Option.map_eq_some_iff.1 hw
      simp only [npH, ha, Bool.and_eq_true, Bool.or_eq_true] at hnp
      have hp' := hp.resolve_left (by simp [exemptB])
      rw [Metalean.Expr.wkClosed_app] at hX hp' ⊢
      obtain ⟨_, _, hY, hY', -⟩ := hX.app_inv
      rw [erS_app, boxIf_of_not hp', ih1 hf hwf hnp.1 hΓ hY (.inr (pf_head hpf hΓ hX hp'))]
      congr 1
      rcases hnp.2 with h | ⟨h, h'⟩
      · refine ih2 ha hwa ?_ hΓ hY' (.inl h)
        cases a <;> first | rfl | cases h
      · exact ih2 ha hwa h' hΓ hY' (.inr (npT_sound hE hpf h hΓ hY'))
    · cases ht
  | _ => intro t w ht; simp [trH] at ht

/-! ## Evaluation of a head in λ□ -/

/-- **The value of the λ□ term of a closed head.** -/
def evH : Lean.Expr → Option HV
  | .const c us => if c = ``Nat ∧ us = List.nil then some .box else ovS c
  | .lit (.natVal k) => some (.num k)
  | .app f a => match evH f, evH a with
    | some (.last 0), some v => some v
    | some (.last (n + 1)), some _ => some (.last n)
    | some .box, some _ => some .box
    | _, _ => none
  | _ => none

section
variable {fb : Bool} {ρ : RParams}

theorem HV.lb_ev (hL : LamOK fb ρ) (v : HV) : Ev ρ v.lb v.lb := by
  cases v with
  | op c =>
    simp only [lb]
    split
    · exact .atom rfl
    · exact .atom rfl
  | last n => cases n <;> exact .atom rfl
  | num k => exact hL.num k
  | box => exact .atom rfl
  | lt => exact .atom rfl
  | ite => exact .atom rfl

theorem evH_sound (hL : LamOK fb ρ) : ∀ {e : Lean.Expr} {v : HV}, evH e = some v →
    ∃ w, lbH e = some w ∧ Ev ρ w v.lb := by
  intro e
  induction e with
  | const c us =>
    intro v h
    simp only [evH] at h
    simp only [lbH]
    split at h
    · rename_i hc
      cases h
      exact ⟨.box, by rw [ite_eq_left hc], .atom rfl⟩
    · rename_i hc
      exact ⟨_, by rw [ite_eq_right hc, h]; rfl, v.lb_ev hL⟩
  | lit l =>
    intro v h
    cases l with
    | natVal k => cases h; exact ⟨_, rfl, hL.num k⟩
    | strVal s => simp [evH] at h
  | app f a ih1 ih2 =>
    intro v h
    simp only [evH] at h
    split at h
    · rename_i u hf ha
      cases h
      obtain ⟨wf, h1, e1⟩ := ih1 hf
      obtain ⟨wa, h2, e2⟩ := ih2 ha
      refine ⟨_, by simp only [lbH, h1, h2]; rfl, NaturalModel.SetModel.Real.Ev.beta e1 e2 ?_⟩
      have : csubst v.lb 0 (.bvar 0) = v.lb := by simp [csubst]
      rw [this]
      exact v.lb_ev hL
    · rename_i n u hf ha
      cases h
      obtain ⟨wf, h1, e1⟩ := ih1 hf
      obtain ⟨wa, h2, e2⟩ := ih2 ha
      refine ⟨_, by simp only [lbH, h1, h2]; rfl, NaturalModel.SetModel.Real.Ev.beta e1 e2 ?_⟩
      rw [TargetSubst.csubst_closedn _ _ 0 0 (lastL_closed n) (Nat.le_refl _)]
      exact (HV.last n).lb_ev hL
    · rename_i u hf ha
      cases h
      obtain ⟨wf, h1, e1⟩ := ih1 hf
      obtain ⟨wa, h2, e2⟩ := ih2 ha
      exact ⟨_, by simp only [lbH, h1, h2]; rfl, NaturalModel.SetModel.Real.Ev.box e1 e2⟩
    · cases h
  | _ => intro v h; simp [evH] at h

end

end Middle.Typed
