import Middle.Typed.HeadTr
import Middle.Typed.EpEnv

/-!
# An erasure of the heads with the table of the operations

`EpEnvO E ov pf` is `EpEnv E pf` (`EpEnv.lean`) with the constants for which `ov` gives a λ□ term erased to that
term. `epEnvO_ok`: with `ov` the table `ovS` read through the bindings, it satisfies `EpOKO`, for every
environment of a program, every oracle and all blocks of `Nat` and `Bool`.

Counterpart: none.
-/

open Lean hiding Level
open Erasure EraseProof
open Metalean (Env Entry Head Level Sigs Sig Ctx ConstKind)
open NaturalModel.SetModel.Real (ErParams)
open NaturalModel.Struct3 (ProofOracle erS ErExtendsP erS_closed)
open NaturalModel.Struct3.NatI (closedn_mkApps')

namespace Middle.Typed

/-- λ□ terms for some constants of an environment. -/
abbrev Over (ζ : Sigs) := ∀ {kind : ConstKind} {nl : Nat}, Head ζ (.const kind nl) → Option LBTerm

/-- **The erasure of the heads of an environment, with the given terms for some constants.** -/
noncomputable def EpEnvO : {ζ : Sigs} → Env ζ → Over ζ → ProofOracle ζ → ErParams ζ
  | _, .nil, _, _ => ⟨fun _ => .box, fun {ι} _ _ c args => mkApps (.construct (indId ι) c List.nil) args,
      fun {ι} _ _ ms m => recL ι ms m⟩
  | _, .snoc E entry, ov, pf =>
    { cst := fun η => match η.unstep with
        | some η' => (EpEnvO E (fun θ => ov θ.there) (pfMap (.step .refl) pf)).cst η'
        | none => (ov η).getD
            (cstOf (EpEnvO E (fun θ => ov θ.there) (pfMap (.step .refl) pf)) (pfMap (.step .refl) pf) entry)
      ctor := fun {ι} _ _ c args => mkApps (.construct (indId ι) c List.nil) args
      recr := fun {ι} _ _ ms m => recL ι ms m }

theorem epEnvO_ctor : ∀ {ζ : Sigs} (E : Env ζ) (ov : Over ζ) (pf : ProofOracle ζ) {ι : Metalean.IndSig}
    (η : Head ζ (.inductive ι)) s c args,
    (EpEnvO E ov pf).ctor η s c args = mkApps (.construct (indId ι) c List.nil) args
  | _, .nil, _, _, _, _, _, _, _ => rfl
  | _, .snoc _ _, _, _, _, _, _, _, _ => rfl

theorem epEnvO_recr : ∀ {ζ : Sigs} (E : Env ζ) (ov : Over ζ) (pf : ProofOracle ζ) {ι : Metalean.IndSig}
    (η : Head ζ (.inductive ι)) s ms m,
    (EpEnvO E ov pf).recr η s ms m = recL ι ms m
  | _, .nil, _, _, _, _, _, _, _ => rfl
  | _, .snoc _ _, _, _, _, _, _, _, _ => rfl

theorem epEnvO_step {ζ : Sigs} {sig : Sig} (E : Env ζ) (entry : Entry ζ sig) (ov : Over (ζ.snoc sig))
    (pf : ProofOracle (ζ.snoc sig)) :
    ErExtendsP (.step .refl) (EpEnvO E (fun θ => ov θ.there) (pfMap (.step .refl) pf))
      (EpEnvO (E.snoc entry) ov pf) :=
  ⟨fun _ => rfl, fun _ _ _ _ => (epEnvO_ctor E _ _ _ _ _ _).symm,
    fun _ _ _ _ => (epEnvO_recr E _ _ _ _ _ _).symm⟩

/-- The erasures are closed, when the given terms are. -/
theorem epEnvO_closed : ∀ {ζ : Sigs} (E : Env ζ) (ov : Over ζ) (pf : ProofOracle ζ),
    (∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) w, ov η = some w → closedn 0 w = true) →
      (EpEnvO E ov pf).Closed := by
  intro ζ E
  induction E with
  | nil =>
    intro ov pf _
    exact ⟨fun _ => rfl, fun _ _ _ _ _ h => closedn_mkApps' rfl h, fun _ _ k _ _ h1 h2 => recr_closed h1 h2⟩
  | snoc E entry ih =>
    intro ov pf hov
    have ih' := ih (fun θ => ov θ.there) (pfMap (.step .refl) pf) fun η w h => hov η.there w h
    refine ⟨fun η => ?_, fun _ _ _ _ _ h => closedn_mkApps' rfl h,
      fun _ _ k _ _ h1 h2 => recr_closed h1 h2⟩
    cases η with
    | here =>
      show closedn 0 ((ov .here).getD _) = true
      cases h : ov (Head.here) with
      | some w => exact hov _ w h
      | none =>
        cases entry with
        | «def» t e => exact erS_closed ih' _ _
        | «axiom» => rfl
        | «opaque» => rfl
    | there η => exact ih'.cst η

theorem epEnvO_over : ∀ {ζ : Sigs} (E : Env ζ) (ov : Over ζ) (pf : ProofOracle ζ) {kind : ConstKind}
    {nl : Nat} (η : Head ζ (.const kind nl)) {w : LBTerm}, ov η = some w → (EpEnvO E ov pf).cst η = w := by
  intro ζ E
  induction E with
  | nil => intro ov pf kind nl η; cases η
  | snoc E entry ih =>
    intro ov pf kind nl η w h
    cases η with
    | here =>
      show (ov .here).getD _ = w
      rw [h]
      rfl
    | there η => exact ih (fun θ => ov θ.there) _ η h

theorem epEnvO_cst : ∀ {ζ : Sigs} (E : Env ζ) (ov : Over ζ) (pf : ProofOracle ζ) {nl : Nat}
    (η : Head ζ (.const .def nl)) (ls : Fin nl → Level 0), nl = 0 → ov η = none →
    (EpEnvO E ov pf).cst η = erS (EpEnvO E ov pf) pf .nil (E.get η).defValue{ls} := by
  intro ζ E
  induction E with
  | nil => intro ov pf nl η; cases η
  | snoc E entry ih =>
    intro ov pf nl η ls h0 h
    cases η with
    | here =>
      cases entry with
      | «def» t e =>
        subst h0
        have hls : ls = zeros := funext fun i => i.elim0
        subst hls
        have := erS_map (epEnvO_step E (.def t e) ov pf) pf .nil (e{(zeros : Fin 0 → Level 0)})
        rw [Metalean.Expr.map_instL] at this
        refine Eq.trans ?_ this.symm
        show (ov .here).getD _ = _
        rw [h]
        rfl
    | there η =>
      have h' := erS_map (epEnvO_step E entry ov pf) pf .nil ((E.get η).defValue{ls})
      rw [Metalean.Expr.map_instL] at h'
      have hv : ((E.snoc entry).get η.there).defValue = (E.get η).defValue.map (.step .refl) := by
        show ((E.get η).map (.step .refl)).defValue = _
        cases E.get η
        rfl
      rw [hv]
      exact (ih (fun θ => ov θ.there) (pfMap (.step .refl) pf) η ls h0 h).trans h'.symm

open Classical in
/-- The table `ovS`, read through the bindings. -/
noncomputable def ovB {ζ : Sigs} (B : Binds ζ) : Over ζ := fun η =>
  if h : ∃ v, ∃ c, B c = some (.const η) ∧ ovS c = some v then some (Classical.choose h).lb else none

theorem ovB_some {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {P : List ConstantInfo} (henv : ProgEnv P ζ E B)
    {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) {c : Name} {v : HV}
    (hb : B c = some (.const η)) (hv : ovS c = some v) : ovB B η = some v.lb := by
  have h : ∃ v, ∃ c, B c = some (.const η) ∧ ovS c = some v := ⟨v, c, hb, hv⟩
  unfold ovB
  rw [dite_eq_left h]
  obtain ⟨c', hb', hv'⟩ := Classical.choose_spec h
  obtain rfl := henv.const_inj hb hb'
  rw [hv] at hv'
  exact congrArg (fun v => some (HV.lb v)) (Option.some.inj hv').symm

theorem ovB_none {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {P : List ConstantInfo} (henv : ProgEnv P ζ E B)
    {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) {c : Name}
    (hb : B c = some (.const η)) (hv : ovS c = none) : ovB B η = none := by
  unfold ovB
  refine dite_eq_right ?_
  rintro ⟨v, c', hb', hv'⟩
  obtain rfl := henv.const_inj hb hb'
  rw [hv] at hv'
  cases hv'

theorem ovB_closed {ζ : Sigs} {B : Binds ζ} {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl))
    (w : LBTerm) (h : ovB B η = some w) : closedn 0 w = true := by
  unfold ovB at h
  split at h
  · cases h
    exact HV.lb_closed _
  · cases h

/-- **An erasure of the heads with the table exists**, for every environment of a program. -/
theorem epEnvO_ok {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {P : List ConstantInfo} (henv : ProgEnv P ζ E B)
    (pf : ProofOracle ζ) (ηs : Heads ζ) : EpOKO E B (EpEnvO E (ovB B) pf) pf ηs :=
  ⟨epEnvO_closed E _ pf ovB_closed, epEnvO_ctor E _ pf ηs.N, epEnvO_recr E _ pf ηs.N,
    epEnvO_ctor E _ pf ηs.B, epEnvO_recr E _ pf ηs.B,
    fun η hb hv => epEnvO_over E _ pf η (ovB_some henv η hb hv),
    fun η ls h0 hb hv => epEnvO_cst E _ pf η ls h0 (ovB_none henv η hb hv)⟩

end Middle.Typed
