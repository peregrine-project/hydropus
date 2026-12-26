import Asm.Nat.Block
import Asm.Nat.Fuel

/-!
# The λ□ halves of `ACtor` and `ARecr` for the `Nat` block

The laws of a block (`ACtor`, `ARecr`, `NaturalModel/AsmCtor.lean`,
`NaturalModel/AsmRecr.lean`) have three parts each: `subst` (the encoding commutes with closed
substitution), `eval` (the encoding is strict: it evaluates its arguments first) and `value` (the
encoding of a constructor or recursor applied to realisers realises the denotation). `AsmCtorLB`
proves the first two for the `construct` encoding of inductive types. Here they are proved for the
encoding of the `Nat` block under `nat := .machine`, in `LBEvalD RNat`:

* constructors (`natCtorEnc`): `Nat.zero ↦ primN 0`, `Nat.succ w ↦ Nat.add w 1`
  (`natCtorEnc_subst`, `natCtorEnc_eval`); the value part is in `ZConst.lean`;
* the recursor (`natRecrEnc`): `Nat.rec z s m ↦ Nat.rec □ z s m`, the constant `Nat.rec` linked to
  `recT` (`natRecrEnc_subst`, `natRecrEnc_eval`); the value part is in `ZConst.lean`.

The `eval` parts rest on the inversion of applications (`LBEvalD.appSplit`), which needs every
result of the realizer to be a value (`RGood`; `rgood_RNat` for `RNat`).
-/

open Lean EraseProof LcnfProof.Sim
open ZFSet NaturalModel.SetModel NaturalModel.Asm
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.LBEvalFuel (mkApps_append_single)

namespace AsmNat

/-! ## Results are values -/

/-- Every result of the realizer is a value. -/
def RGood (R : Realizer) (fl : WcbvFlags) (lenv : GlobalDeclarations) : Prop :=
  ∀ c ar g vs r, R c = some (ar, g) → g vs = some r → LBEvalD R fl lenv r r

variable {R : Realizer} {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- An evaluation result evaluates to itself (`LBEval.idem` for `LBEvalD`). -/
theorem LBEvalD.idem (hR : RGood R fl lenv) {s t : LBTerm} (h : LBEvalD R fl lenv s t) :
    LBEvalD R fl lenv t t := by
  induction h with
  | box => exact .atom rfl
  | beta _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue h₁ _ _ h₄ h₅ ihf iha => exact .fixValue h₁ ihf iha h₄ h₅
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projProp => exact .atom rfl
  | construct h₁ h₂ _ h₄ _ ihf iha => exact .construct h₁ h₂ ihf h₄ iha
  | appCong _ h₂ _ ihf iha => exact .appCong ihf h₂ iha
  | prim => exact .prim
  | atom ha => exact .atom ha
  | axConst a b c => exact .axConst a b c
  | axPartial _ hl hR' hlt _ ihf iha =>
    have h := LBEvalD.axPartial ihf hl hR' hlt iha
    rw [mkApps_append_single] at h ⊢
    exact h
  | axFull _ _ hR' _ _ hg _ _ => exact hR _ _ _ _ _ hR' hg

/-- **Inversion of an application**: it evaluates its function and its argument, then the
application of the values. -/
theorem LBEvalD.appSplit (hR : RGood R fl lenv) {f a r : LBTerm} :
    LBEvalD R fl lenv (.app f a) r ↔
      ∃ wf wa, LBEvalD R fl lenv f wf ∧ LBEvalD R fl lenv a wa ∧
        LBEvalD R fl lenv (.app wf wa) r := by
  constructor
  · intro h
    cases h with
    | box h1 h2 => exact ⟨_, _, h1, h2, .box (.atom rfl) (h2.idem hR)⟩
    | beta h1 h2 h3 => exact ⟨_, _, h1, h2, .beta (.atom rfl) (h2.idem hR) h3⟩
    | fix g h1 h2 hc h3 => exact ⟨_, _, h1, h2, .fix g (h1.idem hR) (h2.idem hR) hc h3⟩
    | fixValue g h1 h2 hc hlt =>
      exact ⟨_, _, h1, h2, .fixValue g (h1.idem hR) (h2.idem hR) hc hlt⟩
    | fix' g h1 hc h2 h3 => exact ⟨_, _, h1, h2, .fix' g (h1.idem hR) hc (h2.idem hR) h3⟩
    | construct g hl h1 hlt h2 =>
      exact ⟨_, _, h1, h2, .construct g hl (h1.idem hR) hlt (h2.idem hR)⟩
    | appCong h1 hc h2 => exact ⟨_, _, h1, h2, .appCong (h1.idem hR) hc (h2.idem hR)⟩
    | axPartial h1 hl hR' hlt h2 =>
      exact ⟨_, _, h1, h2, .axPartial (h1.idem hR) hl hR' hlt (h2.idem hR)⟩
    | axFull h1 hl hR' heq h2 hg =>
      exact ⟨_, _, h1, h2, .axFull (h1.idem hR) hl hR' heq (h2.idem hR) hg⟩
    | atom h => simp [lbAtom] at h
  · rintro ⟨wf, wa, hf, ha, h⟩
    exact LBEvalD.app_vals hf ha (hf.idem hR) (ha.idem hR) h

/-- `RNat`'s results are values, when `Bool` and `Decidable` are declared as the eraser declares
them. -/
theorem rgood_RNat (hb : fl.with_constructor_as_block = false) (henv : BoolDecEnv lenv) :
    RGood RNat fl lenv := by
  intro c ar g vs r hc hg
  obtain ⟨op, _, _, rfl, rfl, _⟩ := RNat_correct hc
  unfold NatOp.g at hg
  split at hg
  · cases hm : vs.mapM dec with
    | none => rw [hm] at hg; cases hg
    | some xs =>
      rw [hm] at hg
      cases hg
      show LBEvalD RNat fl lenv (op.f xs).toLB (op.f xs).toLB
      cases op.f xs with
      | nat n => exact enc_evalD n
      | bool b => exact boolT_final hb henv b
      | dec b => exact decT_final hb henv b
  · cases hg

/-! ## Constructors -/

/-- The encoding of the constructors of `Nat` under `nat := .machine`. -/
def natCtorEnc : Nat → List LBTerm → LBTerm
  | 0, [] => primN 0
  | 1, [w] => app2 ``Nat.add w (primN 1)
  | _, _ => .box

theorem substl_const (σ : List LBTerm) (c : Kername) : substl σ (LBTerm.const c) = .const c := by
  unfold substl
  induction σ with
  | nil => rfl
  | cons _ _ ih => simpa [List.foldl, csubst] using ih

theorem substl_prim (σ : List LBTerm) (p : PrimVal) : substl σ (LBTerm.prim p) = .prim p := by
  unfold substl
  induction σ with
  | nil => rfl
  | cons _ _ ih => simpa [List.foldl, csubst] using ih

theorem substl_box' (σ : List LBTerm) : substl σ LBTerm.box = .box := by
  unfold substl
  induction σ with
  | nil => rfl
  | cons _ _ ih => simpa [List.foldl, csubst] using ih

theorem substl_app' (σ : List LBTerm) (f a : LBTerm) :
    substl σ (.app f a) = .app (substl σ f) (substl σ a) := by
  unfold substl
  induction σ generalizing f a with
  | nil => rfl
  | cons t ts ih => simp only [List.foldl, csubst]; exact ih _ _

theorem substl_app2 (σ : List LBTerm) (n : Name) (a b : LBTerm) :
    substl σ (app2 n a b) = app2 n (substl σ a) (substl σ b) := by
  simp [app2, substl_app', substl_const]

/-- `ACtor.subst` for `Nat`. -/
theorem natCtorEnc_subst (c : Nat) (args σ : List LBTerm) :
    substl σ (natCtorEnc c args) = natCtorEnc c (args.map (substl σ)) := by
  match c, args with
  | 0, [] => simp [natCtorEnc, primN, substl_prim]
  | 1, [w] => simp [natCtorEnc, substl_app2, primN, substl_prim]
  | 0, _ :: _ => simp [natCtorEnc, substl_box']
  | 1, [] => simp [natCtorEnc, substl_box']
  | 1, _ :: _ :: _ => simp [natCtorEnc, substl_box']
  | c + 2, args => simp [natCtorEnc, substl_box']

/-- Evaluation of a realised axiom constant is determined. -/
theorem ev_axConst_inv {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm}
    (hl : lookupConst lenv c = some ⟨none⟩) (hc : R c = some (ar, g)) (har : 0 < ar)
    {w : LBTerm} (h : LBEvalD R fl lenv (.const c) w) : w = .const c :=
  LBEvalD.deterministic h (.axConst hl hc har)

/-- `ACtor.eval` for `Nat`: the encoding evaluates its arguments first. -/
theorem natCtorEnc_eval (hR : RGood R fl lenv) {g : List LBTerm → Option LBTerm}
    (hl : IsAx lenv ``Nat.add) (hc : R (toKername ``Nat.add) = some (2, g)) (c : Nat)
    (args : List LBTerm) (hlen : args.length = c) (hc1 : c ≤ 1) (r : LBTerm) :
    LBEvalD R fl lenv (natCtorEnc c args) r ↔
      ∃ vs, List.Forall₂ (LBEvalD R fl lenv) args vs ∧ LBEvalD R fl lenv (natCtorEnc c vs) r := by
  match c, args, hlen with
  | 0, [], _ => exact ⟨fun h => ⟨[], .nil, h⟩, fun ⟨_, h1, h2⟩ => by cases h1; exact h2⟩
  | 1, [w], _ =>
    simp only [natCtorEnc, app2]
    constructor
    · intro h
      obtain ⟨wf, wa, hf, ha, hr⟩ := (LBEvalD.appSplit hR).mp h
      obtain ⟨wf', ww, hf', hw, hr'⟩ := (LBEvalD.appSplit hR).mp hf
      refine ⟨[ww], .cons hw .nil, ?_⟩
      have hcst := ev_axConst_inv hl hc (by omega) hf'
      subst hcst
      exact (LBEvalD.appSplit hR).mpr ⟨wf, wa,
        (LBEvalD.appSplit hR).mpr ⟨_, ww, .axConst hl hc (by omega), hw.idem hR, hr'⟩, ha, hr⟩
    · rintro ⟨vs, hvs, h⟩
      cases hvs with
      | cons hw hnil =>
        cases hnil
        obtain ⟨wf, wa, hf, ha, hr⟩ := (LBEvalD.appSplit hR).mp h
        obtain ⟨wf', ww, hf', hw', hr'⟩ := (LBEvalD.appSplit hR).mp hf
        refine (LBEvalD.appSplit hR).mpr ⟨wf, wa, ?_, ha, hr⟩
        exact (LBEvalD.appSplit hR).mpr ⟨wf', ww, hf', LBEvalD.app_arg_trans hw hw', hr'⟩
where
  /-- Composition of evaluations through a value. -/
  LBEvalD.app_arg_trans {a v w : LBTerm} (h1 : LBEvalD R fl lenv a v) (h2 : LBEvalD R fl lenv v w) :
      LBEvalD R fl lenv a w := by
    have := LBEvalD.deterministic h2 (h1.idem hR)
    subst this
    exact h1

/-! ## Application spines -/

theorem forall₂_append_single_inv {α β : Type} {P : α → β → Prop} :
    ∀ {as : List α} {a : α} {ys : List β}, List.Forall₂ P (as ++ [a]) ys →
      ∃ vs w, ys = vs ++ [w] ∧ List.Forall₂ P as vs ∧ P a w
  | [], _, _, h => by
    cases h with
    | cons h1 h2 => cases h2; exact ⟨[], _, rfl, .nil, h1⟩
  | _ :: _, _, _, h => by
    cases h with
    | cons h1 h2 =>
      obtain ⟨vs, w, rfl, h3, h4⟩ := forall₂_append_single_inv h2
      exact ⟨_ :: vs, w, rfl, .cons h1 h3, h4⟩

/-- Composition of evaluations through a value. -/
theorem LBEvalD.trans' (hR : RGood R fl lenv) {a v w : LBTerm} (h1 : LBEvalD R fl lenv a v)
    (h2 : LBEvalD R fl lenv v w) : LBEvalD R fl lenv a w := by
  have := LBEvalD.deterministic h2 (h1.idem hR)
  subst this
  exact h1

/-- **Strictness of an application spine**: `h a₁ … aₙ` evaluates its head and its arguments
first. -/
theorem LBEvalD.mkApps_split (hR : RGood R fl lenv) {h hv : LBTerm}
    (hh : LBEvalD R fl lenv h hv) (args : List LBTerm) (r : LBTerm) :
    LBEvalD R fl lenv (mkApps h args) r ↔
      ∃ vs, List.Forall₂ (LBEvalD R fl lenv) args vs ∧ LBEvalD R fl lenv (mkApps hv vs) r := by
  induction args using List.reverseRecOn generalizing r with
  | nil =>
    constructor
    · intro h'
      cases LBEvalD.deterministic h' hh
      exact ⟨[], .nil, hh.idem hR⟩
    · rintro ⟨vs, hvs, h'⟩
      cases hvs
      exact LBEvalD.trans' hR hh h'
  | append_singleton as a ih =>
    rw [mkApps_append_single]
    constructor
    · intro h'
      obtain ⟨wf, wa, hf, ha, hr⟩ := (LBEvalD.appSplit hR).mp h'
      obtain ⟨vs, hvs, hv'⟩ := (ih wf).mp hf
      refine ⟨vs ++ [wa], List.rel_append hvs (.cons ha .nil), ?_⟩
      rw [mkApps_append_single]
      exact (LBEvalD.appSplit hR).mpr ⟨wf, wa, hv', ha.idem hR, hr⟩
    · rintro ⟨vs', hvs', h'⟩
      obtain ⟨vs, w, rfl, hvs, hw⟩ := forall₂_append_single_inv hvs'
      rw [mkApps_append_single] at h'
      obtain ⟨wf, wa, hf, ha, hr⟩ := (LBEvalD.appSplit hR).mp h'
      have hf' := (ih wf).mpr ⟨vs, hvs, hf⟩
      exact (LBEvalD.appSplit hR).mpr ⟨wf, wa, hf', LBEvalD.trans' hR hw ha, hr⟩

theorem forall₂_idem (hR : RGood R fl lenv) :
    ∀ {xs ys : List LBTerm}, List.Forall₂ (LBEvalD R fl lenv) xs ys →
      List.Forall₂ (LBEvalD R fl lenv) ys ys
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (h.idem hR) (forall₂_idem hR t)

theorem forall₂_trans' (hR : RGood R fl lenv) :
    ∀ {xs ys zs : List LBTerm}, List.Forall₂ (LBEvalD R fl lenv) xs ys →
      List.Forall₂ (LBEvalD R fl lenv) ys zs → List.Forall₂ (LBEvalD R fl lenv) xs zs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h t, .cons h' t' => .cons (LBEvalD.trans' hR h h') (forall₂_trans' hR t t')

/-! ## The recursor -/

/-- The encoding of `Nat.rec` under `nat := .machine`: the constant `Nat.rec` applied to `□` (the
motive), the minors and the major. -/
def natRecrEnc (ms : List LBTerm) (m : LBTerm) : LBTerm :=
  mkApps (LBTerm.const (kNat ``Nat.rec)) (.box :: ms ++ [m])

theorem substl_mkApps (σ : List LBTerm) :
    ∀ (h : LBTerm) (args : List LBTerm), substl σ (mkApps h args) =
      mkApps (substl σ h) (args.map (substl σ))
  | _, [] => rfl
  | h, a :: as => by
    simp only [mkApps, List.map_cons]
    rw [substl_mkApps σ (.app h a) as, substl_app']

/-- `ARecr.subst` for `Nat`. -/
theorem natRecrEnc_subst (ms : List LBTerm) (m : LBTerm) (σ : List LBTerm) :
    substl σ (natRecrEnc ms m) = natRecrEnc (ms.map (substl σ)) (substl σ m) := by
  simp [natRecrEnc, substl_mkApps, substl_const, substl_box']

/-- `ARecr.eval` for `Nat`: the encoding evaluates its minors and its major first. Requires the
constant `Nat.rec` to evaluate (to the fixpoint it is linked to). -/
theorem natRecrEnc_eval (hR : RGood R fl lenv) {K : LBTerm}
    (hK : LBEvalD R fl lenv (LBTerm.const (kNat ``Nat.rec)) K) (ms : List LBTerm) (m r : LBTerm) :
    LBEvalD R fl lenv (natRecrEnc ms m) r ↔
      ∃ vms vm, List.Forall₂ (LBEvalD R fl lenv) ms vms ∧ LBEvalD R fl lenv m vm ∧
        LBEvalD R fl lenv (natRecrEnc vms vm) r := by
  unfold natRecrEnc
  rw [LBEvalD.mkApps_split hR hK]
  constructor
  · rintro ⟨vs, hvs, h⟩
    cases hvs with
    | cons hb hrest =>
      obtain ⟨vms, vm, rfl, hms, hm⟩ := forall₂_append_single_inv hrest
      cases LBEvalD.deterministic hb (.atom rfl)
      refine ⟨vms, vm, hms, hm, ?_⟩
      rw [LBEvalD.mkApps_split hR hK]
      exact ⟨_, .cons (.atom rfl) (List.rel_append (forall₂_idem hR hms)
        (.cons (hm.idem hR) .nil)), h⟩
  · rintro ⟨vms, vm, hms, hm, h⟩
    rw [LBEvalD.mkApps_split hR hK] at h
    obtain ⟨vs, hvs, h'⟩ := h
    cases hvs with
    | cons hb hrest =>
      obtain ⟨vms', vm', rfl, hms', hm'⟩ := forall₂_append_single_inv hrest
      exact ⟨_, .cons hb (List.rel_append (forall₂_trans' hR hms hms')
        (.cons (LBEvalD.trans' hR hm hm') .nil)), h'⟩

end AsmNat
