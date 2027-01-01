import EraseProof.MachineEnv.NECheck
import EraseProof.MachineEnv.BleOp
import EraseProof.MachineEnv.Binds
import EraseProof.Machine.NatLit
import LcnfProof.ProgModel.EnvBuild

/-!
# `DecOpsOK` by a check

`DecOpsOK E B lps σ` (`Pipeline/Spec/MachineA.lean`) says that a comparison on literals is
definitionally equal to the value that the source semantics gives it. The check `decOpB` tests, in the
Metalean environment `E`, on closed terms with variables in place of the literals:

* the comparison `c` is a constant of type `Nat → Nat → _`;
* `c ≡ fun n m => G n (succ n) m` (`rDec`), where `G n n' m` is the constructor `Decidable.intro` at
  the proposition, the kernel operation (`Nat.beq n m`, `Nat.ble n' m`, `Nat.ble n m`; `bDec`) and the
  second field of `c n m`;
* the proposition and the statement of the second field are propositions (`pDec`, `hDec`).

The definition of the comparison unfolds to the constructor, so the checker decides the second item by
unfolding, with proof irrelevance (or η for structures) at the second field. `decOpsOK_of_B`
instantiates the equation at literals (`lams_inst`: β-reduction together with the translation of the
instantiated body) and uses `KernelOpsDefeq` for the kernel operation.

The constructor is applied through `fDec`, abstracted over the `Bool` and the proof, so that the step
from the operation to its result is the congruence of an application.

Counterpart: none; Metalean's `verifyOp` (`Checker/Fast/Acceleration/Verify.lean`) checks the other
operations.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx)
open EraseProof.ProgModel.SlowF (holds_of_toBool checkTypedP ctxWF_nil)
open EraseProof.ProgModel.Gen (trAny)

namespace EraseProof.MachineEnv

variable {ζ : Metalean.Sigs}

/-! ## The terms of the check -/

/-- `fun (_ : Nat) => b`. -/
def lamN (b : Lean.Expr) : Lean.Expr := .lam `n (.const ``Nat List.nil) b .default

/-- The kernel operation whose result the comparison `c` contains. -/
def boolOf (c : Name) (a a' b : Lean.Expr) : Lean.Expr :=
  if c == ``Nat.decEq then mkAppN (.const ``Nat.beq List.nil) (List.cons a (List.cons b List.nil)).toArray
  else mkAppN (.const ``Nat.ble List.nil)
    (List.cons (if c == ``Nat.decLt then a' else a) (List.cons b List.nil)).toArray

/-- The statement of the second field: `Bool.Reflects d p`. -/
def reflE (c : Name) (a a' b d : Lean.Expr) : Lean.Expr :=
  mkAppN (.const ``Bool.Reflects List.nil) (List.cons d (List.cons (decProp c a a' b) List.nil)).toArray

/-- The proposition over `n n' m`. -/
def pDec (c : Name) : Lean.Expr := lamN (lamN (lamN (decProp c (.bvar 2) (.bvar 1) (.bvar 0))))

/-- The statement of the second field over `n n' m`. -/
def hDec (c : Name) : Lean.Expr :=
  lamN (lamN (lamN (reflE c (.bvar 2) (.bvar 1) (.bvar 0) (boolOf c (.bvar 2) (.bvar 1) (.bvar 0)))))

/-- The constructor over `n n' m`, the `Bool` and the proof. -/
def fDec (c : Name) : Lean.Expr :=
  lamN (lamN (lamN (.lam `d (.const ``Bool List.nil)
    (.lam `h (reflE c (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))
      (mkAppN (.const ``Decidable.intro List.nil)
        (List.cons (decProp c (.bvar 4) (.bvar 3) (.bvar 2))
          (List.cons (.bvar 1) (List.cons (.bvar 0) List.nil))).toArray) .default) .default)))

/-- The kernel operation over `n n' m`. -/
def bDec (c : Name) : Lean.Expr := lamN (lamN (lamN (boolOf c (.bvar 2) (.bvar 1) (.bvar 0))))

/-- `succ a`. -/
def sucE (a : Lean.Expr) : Lean.Expr := .app (.const ``Nat.succ List.nil) a

/-- The kernel operation of the comparison at `a`, `succ a` and `b`, applied through `bDec`. -/
def bApp (c : Name) (a b : Lean.Expr) : Lean.Expr :=
  mkAppN (bDec c) (List.cons a (List.cons (sucE a) (List.cons b List.nil))).toArray

/-- The unfolding of the comparison. The second field has the type `Bool.Reflects _ (succ n ≤ m)` for
`Nat.decLt`, so `n'` is `succ n` here and no variable. -/
def rDec (c : Name) : Lean.Expr :=
  lamN (lamN (mkAppN (fDec c) (List.cons (.bvar 1) (List.cons (sucE (.bvar 1)) (List.cons (.bvar 0)
    (List.cons (bApp c (.bvar 1) (.bvar 0))
      (List.cons (decPf c (.bvar 1) (.bvar 0)) List.nil))))).toArray))

/-! ## The check -/

/-- The type `Nat → Nat → Nat → Prop`. -/
def tyP3 {ι : Metalean.IndSig} (ηN : Head ζ (.inductive ι)) (h : ι = Metalean.Nat.sig) :
    Metalean.Expr ζ 0 0 :=
  .forallE (natG ηN h) (.forallE (natG ηN h) (.forallE (natG ηN h) .prop))

/-- The type `Nat → Nat → _`. -/
def isNN {ι : Metalean.IndSig} (ηN : Head ζ (.inductive ι)) : Metalean.Expr ζ 0 0 → Bool
  | .forallE A (.forallE B' _) => isIndB ηN A && isIndB ηN B'
  | _ => false

/-- A closed term translates and its translation has the type `T`. -/
def typedB (k tk : Nat) (E : Metalean.Env ζ) (hE : EnvWF E) (B : Binds ζ) (e : Lean.Expr)
    (T : Metalean.Expr ζ 0 0) : Bool :=
  match trAny E B hE k tk List.nil e with
  | some ⟨t, _⟩ => (checkTypedP (ProgModel.SlowC.recSelC k) hE ctxWF_nil t T).toBool
  | none => false

/-- The equation of the comparison `c`. -/
def eqnB (k tk : Nat) (E : Metalean.Env ζ) (hE : EnvWF E) (B : Binds ζ) {ι : Metalean.IndSig}
    (ηN : Head ζ (.inductive ι)) (c : Name) : Bool :=
  match trAny E B hE k tk List.nil (.const c List.nil),
      trAny E B hE k tk List.nil (rDec c) with
  | some ⟨t, _⟩, some ⟨r, _⟩ =>
    match (ProgModel.SlowC.recSelC k).infer hE ctxWF_nil t with
    | .ok ⟨T, _⟩ => isNN ηN T && (defeqCheck k hE ctxWF_nil T t r).toBool
    | .error _ => false
  | _, _ => false

/-- The level of `Decidable`. -/
def decNPB (E : Metalean.Env ζ) (B : Binds ζ) : Bool :=
  match B ``Decidable with
  | some (.ind η _) => !decide ((E.get η).block.level = .zero)
  | _ => true

/-- **The check of the comparisons that the environment binds.** -/
def decOpB (k tk : Nat) (E : Metalean.Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  decOps.all fun o => (B o.op).isNone || (decNPB E B &&
    match B ``Nat with
    | some (.ind (ι := ι) ηN s) =>
      match natSig? ι with
      | some ⟨h⟩ => s.val == 0 && typedB k tk E hE B (pDec o.op) (tyP3 ηN h) &&
          typedB k tk E hE B (hDec o.op) (tyP3 ηN h) && eqnB k tk E hE B ηN o.op
      | none => false
    | _ => false)

/-! ## Instantiation at arguments -/

section Inst
variable {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

/-- The body of a λ-term at arguments. -/
def instLams : Lean.Expr → List Lean.Expr → Option Lean.Expr
  | e, [] => some e
  | .lam _ _ b _, a :: as => instLams (b.instantiate1' a) as
  | _, _ :: _ => none

/-- **A λ-term applied to arguments is definitionally equal to a translation of its body at the
arguments**, also when the head is only definitionally equal to a translation of the λ-term. -/
theorem lams_inst (hE : EnvWF E)
    (hord : ∀ c {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (o : List Nat), B c = some (.ctor η s k o) →
      MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields) :
    ∀ (as : List Lean.Expr) {as' : List (Metalean.Expr ζ lps.length 0)} {e r : Lean.Expr}
      {L f F T : Metalean.Expr ζ lps.length 0}, instLams e as = some r →
      TrM E B lps .nil List.nil e L → E[.nil] ⊢ f ≡ L : F →
      List.Forall₂ (TrM E B lps .nil List.nil) as as' → E[.nil] ⊢ f.appList as' : T →
      ∃ t, TrM E B lps .nil List.nil r t ∧ E[.nil] ⊢ f.appList as' ≡ t : T := by
  intro as
  induction as with
  | nil =>
    intro as' e r L f F T hr hL hf has hT
    cases has
    have hr' : some e = some r := by cases e <;> exact hr
    cases hr'
    exact ⟨L, hL, Defeq.retype hE SrcDefeq.nil_ok hf hT⟩
  | cons a as ih =>
    intro as' e r L f F T hr hL hf has hT
    cases has with
    | @cons _ a' _ as' ha has =>
      cases e with
      | lam nm A b bi =>
        obtain ⟨A', b', rfl, hb⟩ := CasesWhred.trM_lam_inv hL
        obtain ⟨⟨T₁, hT₁⟩, -⟩ := InstPre.appList_inv (f := .app f a') (as := as') hT
        have h1 := OracleWhnf.app_congr hE SrcDefeq.nil_ok hf hT₁
        obtain ⟨A₂, B₂, hl, ha₂, -⟩ := h1.right.app_inv
        obtain ⟨T', -, hb', hTy⟩ := hl.lam_inv
        have hAA := (TypeEq.forallE_inj hE SrcDefeq.nil_ok hTy).1
        obtain ⟨t, ht, htb⟩ := TrM.inst hE SrcDefeq.nil_ok hord hb ha (hAA.conv ha₂) hb'
        have h2 := Metalean.WHRed.beta_defeq hE SrcDefeq.nil_ok h1.right
        have h3 := h1.trans h2
        exact ih (f := .app f a') hr ht
          (h3.trans (Defeq.retype hE SrcDefeq.nil_ok htb.symm h3.right)) has hT
      | _ => cases hr

/-- The congruence of an application spine. -/
theorem spine_congr (hE : EnvWF E) {as' bs' : List (Metalean.Expr ζ lps.length 0)}
    (h : List.Forall₂ (fun a b => ∃ A, E[.nil] ⊢ a ≡ b : A) as' bs') :
    ∀ {f g F T : Metalean.Expr ζ lps.length 0}, E[.nil] ⊢ f ≡ g : F → E[.nil] ⊢ f.appList as' : T →
      E[.nil] ⊢ f.appList as' ≡ g.appList bs' : T := by
  induction h with
  | nil => intro f g F T hf hT; exact Defeq.retype hE SrcDefeq.nil_ok hf hT
  | @cons a b as' bs' ha _ ih =>
    intro f g F T hf hT
    obtain ⟨⟨T₁, hT₁⟩, -⟩ := InstPre.appList_inv (f := .app f a) (as := as') hT
    obtain ⟨A, hab⟩ := ha
    obtain ⟨A₂, B₂, hl, ha₂, -⟩ := hT₁.app_inv
    exact ih (Defeq.app (Defeq.retype hE SrcDefeq.nil_ok hf hl)
      (Defeq.retype hE SrcDefeq.nil_ok hab ha₂)) hT

/-- A λ-term is no special head. -/
theorem not_special_lamN (b : Lean.Expr) : ¬ SpecialHead B (lamN b) := by
  rintro ⟨c, us, bb, h, -, -⟩
  cases h

end Inst

/-! ## The comparisons at literals -/

/-- The literal. -/
abbrev litE (x : Nat) : Lean.Expr := .lit (.natVal x)

/-- A comparison of the table is one of three. -/
theorem decName_cases {c : Name} {o : DecOp} (h : decOp? c = some o) :
    o.op = c ∧ (c = ``Nat.decEq ∨ c = ``Nat.decLt ∨ c = ``Nat.decLe) := by
  obtain ⟨hm, hc⟩ := decOp?_spec h
  refine ⟨hc, ?_⟩
  simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact .inl hc.symm
  · exact .inr (.inl hc.symm)
  · exact .inr (.inr hc.symm)

section Lits
variable {c : Name} (hc : c = ``Nat.decEq ∨ c = ``Nat.decLt ∨ c = ``Nat.decLe) (x y : Nat)
include hc

theorem inst_pDec : instLams (pDec c) (List.cons (litE x) (List.cons (litE (x + 1))
    (List.cons (litE y) List.nil))) = some (decProp c (litE x) (litE (x + 1)) (litE y)) := by
  rcases hc with rfl | rfl | rfl <;> rfl

theorem inst_hDec : instLams (hDec c) (List.cons (litE x) (List.cons (litE (x + 1))
    (List.cons (litE y) List.nil))) = some (reflE c (litE x) (litE (x + 1)) (litE y)
      (boolOf c (litE x) (litE (x + 1)) (litE y))) := by
  rcases hc with rfl | rfl | rfl <;> rfl

theorem inst_rDec : instLams (rDec c) (List.cons (litE x) (List.cons (litE y) List.nil)) =
    some (mkAppN (fDec c) (List.cons (litE x) (List.cons (sucE (litE x)) (List.cons (litE y)
      (List.cons (bApp c (litE x) (litE y))
        (List.cons (decPf c (litE x) (litE y)) List.nil))))).toArray) := by
  rcases hc with rfl | rfl | rfl <;> rfl

theorem inst_bDec : instLams (bDec c) (List.cons (litE x) (List.cons (litE (x + 1))
    (List.cons (litE y) List.nil))) = some (boolOf c (litE x) (litE (x + 1)) (litE y)) := by
  rcases hc with rfl | rfl | rfl <;> rfl

theorem inst_fDec (b : Bool) : instLams (fDec c) (List.cons (litE x) (List.cons (litE (x + 1))
    (List.cons (litE y) (List.cons (boolE b) (List.cons (decPf c (litE x) (litE y)) List.nil))))) =
    some (decV c x y b) := by
  rcases hc with rfl | rfl | rfl <;> cases b <;> rfl

/-- `fDec` at the first four arguments: the λ over the proof. -/
theorem inst_fDec4 : ∃ body, instLams (fDec c) (List.cons (litE x) (List.cons (litE (x + 1))
    (List.cons (litE y) (List.cons (boolOf c (litE x) (litE (x + 1)) (litE y)) List.nil)))) =
    some (.lam `h (reflE c (litE x) (litE (x + 1)) (litE y)
      (boolOf c (litE x) (litE (x + 1)) (litE y))) body .default) := by
  rcases hc with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- The kernel operation of the comparison at the literals: it is in the table, and its result is the
`Bool` of the comparison's result. -/
theorem boolOf_table {op : NatOp} {b : Bool} (hk : kernelOp? c = some op)
    (hf : op.f (List.cons x (List.cons y List.nil)) = .dec b) :
    ∃ (c₂ : Name) (op₂ : NatOp) (xs : List Nat), kernelOp? c₂ = some op₂ ∧ xs.length = op₂.ar ∧
      resExpr (op₂.f xs) = some (boolE b) ∧
      boolOf c (litE x) (litE (x + 1)) (litE y) =
        mkAppN (.const c₂ List.nil) (xs.map fun x => Lean.Expr.lit (.natVal x)).toArray := by
  rcases hc with rfl | rfl | rfl
  · have h1 : kernelOp? ``Nat.decEq = some opDecEq := rfl
    rw [h1] at hk
    cases hk
    have hb : (x == y) = b := by injection hf
    subst hb
    exact ⟨``Nat.beq, opBeq, List.cons x (List.cons y List.nil), rfl, rfl, rfl, rfl⟩
  · have h1 : kernelOp? ``Nat.decLt = some opDecLt := rfl
    rw [h1] at hk
    cases hk
    have hb : decide (x < y) = b := by injection hf
    subst hb
    refine ⟨``Nat.ble, opBle, List.cons (x + 1) (List.cons y List.nil), rfl, rfl, ?_, rfl⟩
    have e : Nat.ble (x + 1) y = decide (x < y) := by
      rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
      exact Iff.rfl
    show resExpr (.bool (Nat.ble (x + 1) y)) = _
    rw [e]
    rfl
  · have h1 : kernelOp? ``Nat.decLe = some opDecLe := rfl
    rw [h1] at hk
    cases hk
    have hb : decide (x ≤ y) = b := by injection hf
    subst hb
    refine ⟨``Nat.ble, opBle, List.cons x (List.cons y List.nil), rfl, rfl, ?_, rfl⟩
    have e : Nat.ble x y = decide (x ≤ y) := by
      rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
    show resExpr (.bool (Nat.ble x y)) = _
    rw [e]
    rfl

end Lits

/-! ## Soundness of the check -/

section Sound
variable {E : Metalean.Env ζ} {B : Binds ζ}

/-- What the check gives for the comparison `c`. -/
structure DecFacts (E : Metalean.Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive Metalean.Nat.sig))
    (c : Name) : Prop where
  p : ∃ P, TrM E B List.nil .nil List.nil (pDec c) P ∧ E[.nil] ⊢ P : tyP3 ηN rfl
  h : ∃ H, TrM E B List.nil .nil List.nil (hDec c) H ∧ E[.nil] ⊢ H : tyP3 ηN rfl
  eqn : ∃ (C R : Metalean.Expr ζ 0 0) (D : Metalean.Expr ζ 0 2),
    TrM E B List.nil .nil List.nil (.const c List.nil) C ∧
    TrM E B List.nil .nil List.nil (rDec c) R ∧
    E[.nil] ⊢ C ≡ R : .forallE (Metalean.Expr.nat ηN) (.forallE (Metalean.Expr.nat ηN) D)

theorem typed_of_B {k tk : Nat} {hE : EnvWF E} {e : Lean.Expr} {T : Metalean.Expr ζ 0 0}
    (h : typedB k tk E hE B e T = true) :
    ∃ t, TrM E B List.nil .nil List.nil e t ∧ E[.nil] ⊢ t : T := by
  unfold typedB at h
  split at h
  · rename_i t ht _
    exact ⟨t, ht, holds_of_toBool h⟩
  · cases h

theorem isNN_inv {ηN : Head ζ (.inductive Metalean.Nat.sig)} {T : Metalean.Expr ζ 0 0}
    (h : isNN ηN T = true) :
    ∃ D, T = .forallE (Metalean.Expr.nat ηN) (.forallE (Metalean.Expr.nat ηN) D) := by
  unfold isNN at h
  split at h
  · simp only [Bool.and_eq_true] at h
    rw [nat_of_isIndB h.1, nat_of_isIndB h.2]
    exact ⟨_, rfl⟩
  · cases h

theorem eqn_of_B {k tk : Nat} {hE : EnvWF E} {ηN : Head ζ (.inductive Metalean.Nat.sig)} {c : Name}
    (h : eqnB k tk E hE B ηN c = true) :
    ∃ (C R : Metalean.Expr ζ 0 0) (D : Metalean.Expr ζ 0 2),
      TrM E B List.nil .nil List.nil (.const c List.nil) C ∧
      TrM E B List.nil .nil List.nil (rDec c) R ∧
      E[.nil] ⊢ C ≡ R : .forallE (Metalean.Expr.nat ηN) (.forallE (Metalean.Expr.nat ηN) D) := by
  unfold eqnB at h
  split at h
  · rename_i C hC R hR _ _
    split at h
    · rename_i T _ _
      simp only [Bool.and_eq_true] at h
      obtain ⟨D, rfl⟩ := isNN_inv h.1
      exact ⟨C, R, D, hC, hR, holds_of_toBool h.2⟩
    · cases h
  · cases h

theorem decFacts_of_B {k tk : Nat} {hE : EnvWF E} (h : decOpB k tk E hE B = true) {c : Name}
    {o : DecOp} (ho : decOp? c = some o) (hb : B c ≠ none) :
    ¬ PropInductive E B ``Decidable ∧ ∃ ηN : Head ζ (.inductive Metalean.Nat.sig),
      B ``Nat = some (.ind ηN 0) ∧ DecFacts E B ηN c := by
  obtain ⟨hm, rfl⟩ := decOp?_spec ho
  have h1 := List.all_eq_true.1 h o hm
  simp only [Bool.or_eq_true, Option.isNone_iff_eq_none, hb, false_or, Bool.and_eq_true] at h1
  obtain ⟨hnp, h1⟩ := h1
  refine ⟨?_, ?_⟩
  · rintro ⟨ι, η, s, hB, hl⟩
    unfold decNPB at hnp
    rw [hB] at hnp
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnp
    exact hnp hl
  · split at h1
    · rename_i ι ηN s hN
      split at h1
      · rename_i hι _
        subst hι
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        obtain ⟨⟨⟨hs, hp⟩, hh⟩, he⟩ := h1
        have e : s = 0 := Fin.ext hs
        subst e
        exact ⟨ηN, hN, ⟨typed_of_B hp, typed_of_B hh, eqn_of_B he⟩⟩
      · cases h1
    · cases h1

variable {ηN : Head ζ (.inductive Metalean.Nat.sig)}

theorem natE_subst {m n : Nat} (τ : Metalean.Subst ζ 0 m n) :
    (Metalean.Expr.nat ηN : Metalean.Expr ζ 0 m).subst τ = Metalean.Expr.nat ηN := by
  simp [Fin.fun_vecEmpty]

/-- A function of three naturals to `Prop`, at literals. -/
theorem tyP3_app {P : Metalean.Expr ζ 0 0} (h : E[.nil] ⊢ P : tyP3 ηN rfl) (x y z : Nat) :
    E[.nil] ⊢ P.appList (List.cons (natLitM ηN x) (List.cons (natLitM ηN y)
      (List.cons (natLitM ηN z) List.nil))) : .prop := by
  have l : ∀ k, E[(.nil : Ctx ζ 0 0 0)] ⊢ natLitM ηN k : Metalean.Expr.nat ηN := fun k =>
    OracleInfer.natLitM_typed (lps := List.nil) ηN k
  simp only [tyP3, natG_eq] at h
  have h1 := Defeq.app h (l x)
  have e1 : (Metalean.Expr.forallE (Metalean.Expr.nat ηN) (.forallE (Metalean.Expr.nat ηN) .prop) :
      Metalean.Expr ζ 0 1).inst (natLitM ηN x) =
      .forallE (Metalean.Expr.nat ηN) (.forallE (Metalean.Expr.nat ηN) .prop) := by
    show Metalean.Expr.forallE ((Metalean.Expr.nat ηN).subst _)
      (.forallE ((Metalean.Expr.nat ηN).subst _) .prop) = _
    rw [natE_subst, natE_subst]
  rw [e1] at h1
  have h2 := Defeq.app h1 (l y)
  have e2 : (Metalean.Expr.forallE (Metalean.Expr.nat ηN) .prop :
      Metalean.Expr ζ 0 1).inst (natLitM ηN y) = .forallE (Metalean.Expr.nat ηN) .prop := by
    show Metalean.Expr.forallE ((Metalean.Expr.nat ηN).subst _) .prop = _
    rw [natE_subst]
  rw [e2] at h2
  exact Defeq.app h2 (l z)

/-- The comparison at literals is typed. -/
theorem decApp_typed {C R : Metalean.Expr ζ 0 0} {D : Metalean.Expr ζ 0 2}
    (h : E[.nil] ⊢ C ≡ R : .forallE (Metalean.Expr.nat ηN) (.forallE (Metalean.Expr.nat ηN) D))
    (x y : Nat) : ∃ T, E[.nil] ⊢ C.appList (List.cons (natLitM ηN x)
      (List.cons (natLitM ηN y) List.nil)) : T := by
  have l : ∀ k, E[(.nil : Ctx ζ 0 0 0)] ⊢ natLitM ηN k : Metalean.Expr.nat ηN := fun k =>
    OracleInfer.natLitM_typed (lps := List.nil) ηN k
  have h1 := Defeq.app h.left (l x)
  simp at h1
  exact ⟨_, Defeq.app h1 (by rw [natE_subst]; exact l y)⟩

/-- A typed term whose type is `Prop` is erasable. -/
theorem erasable_of_prop {t : Metalean.Expr ζ 0 0} (h : E[.nil] ⊢ t : .prop) :
    IsErasable E .nil t :=
  ⟨.prop, h, .inl ⟨0, .nil, .zero, TypeEq.ofDefEq .sortDF⟩⟩

variable (hE : EnvWF E)
  (hord : ∀ c {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (k : Fin (ι.nctors s)) (o : List Nat), B c = some (.ctor η s k o) →
    MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields)
  (hNb : NatBinds B) (hN : B ``Nat = some (.ind ηN 0)) {c : Name} (F : DecFacts E B ηN c)
  (hc : c = ``Nat.decEq ∨ c = ``Nat.decLt ∨ c = ``Nat.decLe)
include hE hord hNb hN F hc

/-- **The comparison on literals is the constructor at the kernel operation**, applied through
`fDec`. -/
theorem dec_core (hns : ¬ SpecialHead B (.const c List.nil)) (x y : Nat)
    {t T : Metalean.Expr ζ 0 0}
    (htr : TrM E B List.nil .nil List.nil (decApp c (litE x) (litE y)) t) (hty : E[.nil] ⊢ t : T) :
    ∃ f d p, TrM E B List.nil .nil List.nil (fDec c) f ∧
      TrM E B List.nil .nil List.nil (boolOf c (litE x) (litE (x + 1)) (litE y)) d ∧
      TrM E B List.nil .nil List.nil (decPf c (litE x) (litE y)) p ∧
      E[.nil] ⊢ t ≡ f.appList (List.cons (natLitM ηN x) (List.cons (natLitM ηN (x + 1))
        (List.cons (natLitM ηN y) (List.cons d (List.cons p List.nil))))) : T := by
  obtain ⟨ηN', o₀, o₁, hN', hZ, hS⟩ := hNb
  have hηη : ηN' = ηN := by
    rw [hN] at hN'
    cases hN'
    rfl
  subst hηη
  have L : ∀ k, TrM E B List.nil .nil List.nil (litE k) (natLitM ηN' k) := fun k => .lit hN hZ hS
  have linv : ∀ {k} {a : Metalean.Expr ζ 0 0}, TrM E B List.nil .nil List.nil (litE k) a →
      a = natLitM ηN' k := by
    intro k a ha
    obtain ⟨η', hη', rfl⟩ := CasesWhred.trM_lit_inv ha
    rw [hN] at hη'
    cases hη'
    rfl
  obtain ⟨C, R, D, hC, hR, hCR⟩ := F.eqn
  -- the comparison and its unfolding
  obtain ⟨C', as', hC', has, rfl⟩ := CasesWhred.trM_spine_inv hns _ htr
  obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := has
  cases linv ha
  cases linv hb
  obtain ⟨⟨Tc, hTc⟩, -⟩ := InstPre.appList_inv hty
  have hCC := SimCases.trM_defeq hE hC' hC hTc hCR.left
  have hC'R := hCC.trans (Defeq.retype hE SrcDefeq.nil_ok hCR hCC.right)
  obtain ⟨r₁, hr₁, h₁⟩ := lams_inst hE hord _ (inst_rDec hc x y) hR hC'R (.cons (L x) (.cons (L y) .nil))
    hty
  -- the successor
  have suc : ∀ {s' S : Metalean.Expr ζ 0 0}, TrM E B List.nil .nil List.nil (sucE (litE x)) s' →
      E[.nil] ⊢ s' : S → E[.nil] ⊢ s' ≡ natLitM ηN' (x + 1) : S := by
    intro s' S hs hS'
    obtain ⟨n', hn', hsn⟩ := (natLitSound_of (E := E) (lps := List.nil)
      ⟨ηN', o₀, o₁, hN, hZ, hS⟩).2 List.nil x hs hS'
    cases linv hn'
    exact hsn
  have l : ∀ k, E[(.nil : Ctx ζ 0 0 0)] ⊢ natLitM ηN' k : Metalean.Expr.nat ηN' := fun k =>
    OracleInfer.natLitM_typed (lps := List.nil) ηN' k
  -- the constructor
  obtain ⟨f, cs', hf, hcs, rfl⟩ := CasesWhred.trM_spine_inv (not_special_lamN _) _ hr₁
  obtain _ | @⟨_, _, _, _, ha, _ | @⟨_, s', _, _, hs, _ | @⟨_, _, _, _, hb,
    _ | @⟨_, d₀, _, _, hd, _ | @⟨_, p, _, _, hp, _ | _⟩⟩⟩⟩⟩ := hcs
  cases linv ha
  cases linv hb
  obtain ⟨⟨Tf, hTf⟩, hall⟩ := InstPre.appList_inv h₁.right
  obtain ⟨S, hS'⟩ := hall s' (by simp)
  obtain ⟨Td, hTd⟩ := hall d₀ (by simp)
  obtain ⟨Tp, hTp⟩ := hall p (by simp)
  -- the kernel operation
  obtain ⟨g, bs', hg, hbs, rfl⟩ := CasesWhred.trM_spine_inv (not_special_lamN _) _ hd
  obtain _ | @⟨_, _, _, _, ha, _ | @⟨_, s₂, _, _, hs₂, _ | ⟨hb, _ | _⟩⟩⟩ := hbs
  cases linv ha
  cases linv hb
  obtain ⟨⟨Tg, hTg⟩, hall₂⟩ := InstPre.appList_inv hTd
  obtain ⟨S₂, hS₂⟩ := hall₂ s₂ (by simp)
  have h₂ := spine_congr (lps := List.nil) hE (.cons ⟨_, l x⟩ (.cons ⟨_, suc hs₂ hS₂⟩
    (.cons ⟨_, l y⟩ .nil))) hTg hTd
  obtain ⟨d, hd', h₃⟩ := lams_inst hE hord _ (inst_bDec hc x y) hg hTg
    (.cons (L x) (.cons (L (x + 1)) (.cons (L y) .nil))) h₂.right
  have h₄ := spine_congr (lps := List.nil) hE (.cons ⟨_, l x⟩ (.cons ⟨_, suc hs hS'⟩
    (.cons ⟨_, l y⟩ (.cons ⟨_, h₂.trans h₃⟩ (.cons ⟨_, hTp⟩ .nil))))) hTf h₁.right
  exact ⟨f, d, p, hf, hd', hp, h₁.trans h₄⟩

/-- **The comparison on literals is definitionally equal to its value.** -/
theorem dec_defeq (hns : ¬ SpecialHead B (.const c List.nil))
    (hK : KernelOpsDefeq E B List.nil) {op : NatOp} {x y : Nat} {b : Bool}
    (hk : kernelOp? c = some op) (hf : op.f (List.cons x (List.cons y List.nil)) = .dec b)
    {t T : Metalean.Expr ζ 0 0}
    (htr : TrM E B List.nil .nil List.nil (decApp c (litE x) (litE y)) t) (hty : E[.nil] ⊢ t : T) :
    ∃ t', TrM E B List.nil .nil List.nil (decV c x y b) t' ∧ E[.nil] ⊢ t ≡ t' : T := by
  obtain ⟨f, d, p, hf', hd, hp, h₁⟩ := dec_core hE hord hNb hN F hc hns x y htr hty
  obtain ⟨c₂, op₂, xs, hk₂, hlen, hres, hbo⟩ := boolOf_table hc x y hk hf
  obtain ⟨⟨Tf, hTf⟩, hall⟩ := InstPre.appList_inv h₁.right
  obtain ⟨Td, hTd⟩ := hall d (by simp)
  obtain ⟨Tp, hTp⟩ := hall p (by simp)
  rw [hbo] at hd
  obtain ⟨d', hd', hdd⟩ := hK hk₂ hlen hres hd hTd
  have l : ∀ k, E[(.nil : Ctx ζ 0 0 0)] ⊢ natLitM ηN k : Metalean.Expr.nat ηN := fun k =>
    OracleInfer.natLitM_typed (lps := List.nil) ηN k
  have h₂ := spine_congr (lps := List.nil) hE (.cons ⟨_, l x⟩ (.cons ⟨_, l (x + 1)⟩ (.cons ⟨_, l y⟩
    (.cons ⟨_, hdd⟩ (.cons ⟨_, hTp⟩ .nil))))) hTf h₁.right
  obtain ⟨ηN', o₀, o₁, hN', hZ, hS⟩ := hNb
  have hηη : ηN' = ηN := by
    rw [hN] at hN'
    cases hN'
    rfl
  subst hηη
  have L : ∀ k, TrM E B List.nil .nil List.nil (litE k) (natLitM ηN' k) := fun k => .lit hN hZ hS
  obtain ⟨t', ht', h₃⟩ := lams_inst hE hord _ (inst_fDec hc x y b) hf' hTf
    (.cons (L x) (.cons (L (x + 1)) (.cons (L y) (.cons hd' (.cons hp .nil))))) h₂.right
  exact ⟨t', ht', h₁.trans (h₂.trans h₃)⟩

/-- The proposition of the comparison is erasable. -/
theorem dec_prop (x y : Nat) :
    ErasableS E B List.nil .nil List.nil (decProp c (litE x) (litE (x + 1)) (litE y)) := by
  obtain ⟨ηN', o₀, o₁, hN', hZ, hS⟩ := hNb
  have hηη : ηN' = ηN := by
    rw [hN] at hN'
    cases hN'
    rfl
  subst hηη
  have L : ∀ k, TrM E B List.nil .nil List.nil (litE k) (natLitM ηN' k) := fun k => .lit hN hZ hS
  obtain ⟨P, hP, hPt⟩ := F.p
  obtain ⟨t, ht, h⟩ := lams_inst hE hord _ (inst_pDec hc x y) hP hPt
    (.cons (L x) (.cons (L (x + 1)) (.cons (L y) .nil))) (tyP3_app hPt x (x + 1) y)
  exact ⟨t, ht, erasable_of_prop h.right⟩

/-- The second field of the comparison is a proof. -/
theorem dec_pf (hns : ¬ SpecialHead B (.const c List.nil)) (x y : Nat) :
    ErasableS E B List.nil .nil List.nil (decPf c (litE x) (litE y)) := by
  have hNb' := hNb
  obtain ⟨ηN', o₀, o₁, hN', hZ, hS⟩ := hNb'
  have hηη : ηN' = ηN := by
    rw [hN] at hN'
    cases hN'
    rfl
  subst hηη
  have L : ∀ k, TrM E B List.nil .nil List.nil (litE k) (natLitM ηN' k) := fun k => .lit hN hZ hS
  obtain ⟨C, R, D, hC, hR, hCR⟩ := F.eqn
  obtain ⟨T, hT⟩ := decApp_typed hCR x y
  have htr : TrM E B List.nil .nil List.nil (decApp c (litE x) (litE y))
      (C.appList (List.cons (natLitM ηN' x) (List.cons (natLitM ηN' y) List.nil))) :=
    TrM.app (f := .app (.const c List.nil) (litE x)) (fun h => hns h)
      (TrM.app (fun h => hns h) hC (L x)) (L y)
  obtain ⟨f, d, p, hf', hd, hp, h₁⟩ := dec_core hE hord hNb hN F hc hns x y htr hT
  refine ⟨p, hp, ?_⟩
  -- the type of the last argument of `fDec`
  have h₂ : E[.nil] ⊢ .app (f.appList (List.cons (natLitM ηN' x) (List.cons (natLitM ηN' (x + 1))
      (List.cons (natLitM ηN' y) (List.cons d List.nil))))) p : T := h₁.right
  obtain ⟨A, A', h4, hpA, -⟩ := h₂.app_inv
  obtain ⟨⟨Tf, hTf⟩, -⟩ := InstPre.appList_inv h4
  obtain ⟨body, hbody⟩ := inst_fDec4 hc x y
  obtain ⟨l, hl, h₃⟩ := lams_inst hE hord _ hbody hf' hTf
    (.cons (L x) (.cons (L (x + 1)) (.cons (L y) (.cons hd .nil)))) h4
  generalize hx : Lean.Expr.lam _ _ _ _ = e at hl
  cases hl with
  | lam hH hb =>
    cases hx
    obtain ⟨T', ⟨u, hHt⟩, -, hTy⟩ := h₃.right.lam_inv
    have hAH := (TypeEq.forallE_inj hE SrcDefeq.nil_ok hTy).1
    -- the statement is a proposition
    obtain ⟨H, hHtr, hHty⟩ := F.h
    obtain ⟨h', hh', h₅⟩ := lams_inst hE hord _ (inst_hDec hc x y) hHtr hHty
      (.cons (L x) (.cons (L (x + 1)) (.cons (L y) .nil))) (tyP3_app hHty x (x + 1) y)
    have h₆ := SimCases.trM_defeq hE hh' hH h₅.right hHt
    exact ⟨_, hAH.conv hpA, .inr h₆.right⟩
  | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | _ => cases hx

end Sound

/-- **`DecOpsOK` from the check.** -/
theorem decOpsOK_of_B {k tk : Nat} {P : List ConstantInfo} {E : Metalean.Env ζ} {B : Binds ζ}
    {hE : EnvWF E} {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hσ : σ.decls = P)
    (h : decOpB k tk E hE B = true) (hNb : NatBinds B) (hK : KernelOpsDefeq E B List.nil)
    (hns : ∀ c o, decOp? c = some o → ¬ SpecialHead B (.const c List.nil)) :
    DecOpsOK E B List.nil σ := by
  have hbound : ∀ {c o}, decOp? c = some o → decDeclB σ o = true → B c ≠ none := by
    intro c o ho hd
    obtain ⟨⟨ci, hci, -⟩, -⟩ := decDeclB_spec hd
    rw [hσ, (decOp?_spec ho).2] at hci
    obtain ⟨b, hb, -⟩ := henv.lookup hE hci
    rw [hb]
    exact fun h => by cases h
  constructor
  · exact fun c o ho hd => (decFacts_of_B h ho (hbound ho hd)).1
  · intro c o op x y b t T ho hd hk hf htr hty
    obtain ⟨-, ηN, hN, F⟩ := decFacts_of_B h ho (hbound ho hd)
    exact dec_defeq hE henv.metaOrderOK hNb hN F (decName_cases ho).2 (hns c o ho) hK hk hf htr hty
  · intro c o x y ho hd
    obtain ⟨-, ηN, hN, F⟩ := decFacts_of_B h ho (hbound ho hd)
    exact dec_prop hE henv.metaOrderOK hNb hN F (decName_cases ho).2 x y
  · intro c o x y ho hd
    obtain ⟨-, ηN, hN, F⟩ := decFacts_of_B h ho (hbound ho hd)
    exact dec_pf hE henv.metaOrderOK hNb hN F (decName_cases ho).2 (hns c o ho) x y

end EraseProof.MachineEnv
