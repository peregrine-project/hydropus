import NaturalModel.AsmCtorLB
import NaturalModel.AsmRecr

open Metalean.OldSet

/-!
# The λ□ half of `ARecr` for the encoding of recursors as an applied closed head

The #erase pipeline erases an application of a recursor `T.rec` (`visitRec`) to
`let m₁ := mins₁ in … let m_N := mins_N in mkApps (recFix N npars direct members j) (is' ++ [t'])`:
the minor premises are let-bound in order and the fixpoint of the block is applied to the erased
indices and the major premise. Writing the `N` lets as `N` λs applied to the minors gives the
encoding

  `Ep.recr η s ms m = mkApps (H η s) (ms ++ [m])`,  `H η s = λ m₁ … m_N. mkApps fix (□ … □)`,

where `H η s` is closed (the fixpoint refers only to the minors). The λ□ evaluation rules for an
application (`box`, `beta`, `fix`, `fixValue`, `fix'`, `construct`, `appCong`) all evaluate the
head and the argument first and continue with their values only (`ev_app_iff`); hence an
application spine `mkApps H args` evaluates by evaluating the arguments (`ev_mkApps_iff`), and
`ARecr.subst`, `ARecr.eval` hold for every encoding of this form (`ARecr.ofEnc`), in particular
for the β-form of the #erase encoding (`recHead`), whatever the fixpoint.
-/

namespace NaturalModel.Asm

open EraseProof NaturalModel.SetModel.Real

variable (ρ : RParams)

/-- Evaluation of an application depends on the head and the argument only through their
values. -/
theorem ev_app_iff (f a r : LBTerm) :
    Ev ρ (.app f a) r ↔ ∃ vf va, Ev ρ f vf ∧ Ev ρ a va ∧ Ev ρ (.app vf va) r := by
  constructor
  · intro h
    generalize hx : LBTerm.app f a = y at h
    cases h with
    | box h1 h2 => cases hx; exact ⟨_, _, h1, h2, .box h1.idem h2.idem⟩
    | beta h1 h2 h3 => cases hx; exact ⟨_, _, h1, h2, .beta h1.idem h2.idem h3⟩
    | fix hfl h1 h2 h3 h4 => cases hx; exact ⟨_, _, h1, h2, .fix hfl h1.idem h2.idem h3 h4⟩
    | fixValue hfl h1 h2 h3 h4 =>
      cases hx; exact ⟨_, _, h1, h2, .fixValue hfl h1.idem h2.idem h3 h4⟩
    | fix' hfl h1 h2 h3 h4 => cases hx; exact ⟨_, _, h1, h3, .fix' hfl h1.idem h2 h3.idem h4⟩
    | construct hfl hl h1 h2 h3 =>
      cases hx; exact ⟨_, _, h1, h3, .construct hfl hl h1.idem h2 h3.idem⟩
    | appCong h1 h2 h3 => cases hx; exact ⟨_, _, h1, h3, .appCong h1.idem h2 h3.idem⟩
    | atom ha => subst hx; simp [lbAtom] at ha
    | zeta | iota | iotaBlock | iotaSing | delta | proj | projBlock | projProp | constructBlock
    | prim => cases hx
  · rintro ⟨vf, va, hf, ha, h⟩
    have ef : ∀ w, Ev ρ vf w → Ev ρ f w := fun w hw => by
      rw [Test.LBEval.deterministic hw hf.idem]; exact hf
    have ea : ∀ w, Ev ρ va w → Ev ρ a w := fun w hw => by
      rw [Test.LBEval.deterministic hw ha.idem]; exact ha
    generalize hx : LBTerm.app vf va = y at h
    cases h with
    | box h1 h2 => cases hx; exact .box (ef _ h1) (ea _ h2)
    | beta h1 h2 h3 => cases hx; exact .beta (ef _ h1) (ea _ h2) h3
    | fix hfl h1 h2 h3 h4 => cases hx; exact .fix hfl (ef _ h1) (ea _ h2) h3 h4
    | fixValue hfl h1 h2 h3 h4 => cases hx; exact .fixValue hfl (ef _ h1) (ea _ h2) h3 h4
    | fix' hfl h1 h2 h3 h4 => cases hx; exact .fix' hfl (ef _ h1) h2 (ea _ h3) h4
    | construct hfl hl h1 h2 h3 => cases hx; exact .construct hfl hl (ef _ h1) h2 (ea _ h3)
    | appCong h1 h2 h3 => cases hx; exact .appCong (ef _ h1) h2 (ea _ h3)
    | atom ha => subst hx; simp [lbAtom] at ha
    | zeta | iota | iotaBlock | iotaSing | delta | proj | projBlock | projProp | constructBlock
    | prim => cases hx

/-- **Strictness of an application spine**: `mkApps H args` evaluates by evaluating its
arguments, for every head `H`. -/
theorem ev_mkApps_iff (H : LBTerm) (args : List LBTerm) (r : LBTerm) :
    Ev ρ (mkApps H args) r ↔
      ∃ vs, List.Forall₂ (Ev ρ) args vs ∧ Ev ρ (mkApps H vs) r := by
  induction args using List.reverseRecOn generalizing r with
  | nil =>
    exact ⟨fun h => ⟨[], .nil, h⟩, fun ⟨vs, hvs, h⟩ => by cases hvs; exact h⟩
  | append_singleton l a ih =>
    rw [mkApps_snoc, ev_app_iff]
    constructor
    · rintro ⟨vf, va, hf, ha, h⟩
      obtain ⟨vs, hvs, hH⟩ := (ih vf).mp hf
      refine ⟨vs ++ [va], List.rel_append hvs (.cons ha .nil), ?_⟩
      rw [mkApps_snoc, ev_app_iff]
      exact ⟨vf, va, hH, ha.idem, h⟩
    · rintro ⟨vs', hvs', h⟩
      obtain ⟨vs, vas, rfl, hvs, hva⟩ := forall₂_append_split hvs'
      obtain ⟨va, rfl⟩ : ∃ va, vas = [va] := by
        cases hva with
        | cons _ h2 => cases h2; exact ⟨_, rfl⟩
      have ha : Ev ρ a va := by cases hva with | cons h1 _ => exact h1
      rw [mkApps_snoc, ev_app_iff] at h
      obtain ⟨vf, va', hH, hva', h⟩ := h
      rw [Test.LBEval.deterministic hva' ha.idem] at h
      exact ⟨vf, va, (ih vf).mpr ⟨vs, hvs, hH⟩, ha, h⟩

/-- The β-form of the #erase encoding of a recursor: `N` λs (the let-bound minor premises of
`visitRec`) around the fixpoint applied to `k` boxes (the erased indices). Applied to the `N`
minors and the major premise it β-reduces to the let-form of `visitRec`. -/
def recHead (N k : Nat) (fixT : LBTerm) : LBTerm :=
  (List.replicate N (BinderName.anon)).foldr (fun na b => .lambda na b)
    (mkApps fixT (List.replicate k .box))

section Enc

open Metalean NaturalModel.ZSem

universe u

variable {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ} {E : Env ζ}

/-- **`ARecr` for the encoding by a closed head**: if the erased recursor applied to the minor
premises `ms` and the major premise `m` is a closed term `H η s` applied to `ms ++ [m]`, then
`ARecr` holds as soon as its `value` law does. -/
theorem ARecr.ofEnc
    (H : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Nat → LBTerm)
    (hH : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Nat), closedn 0 (H η s) = true)
    (hEp : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Nat) (ms : List LBTerm) (m : LBTerm),
      Ep.recr η s ms m = mkApps (H η s) (ms ++ [m]))
    (hvalue : ∀ {n : Nat} (γ : Fin n → ZFSet.{u}) {ι : IndSig} {η : Head ζ (.inductive ι)}
      {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {l : Level 0}
      {ps : Fin ι.nparams → Expr ζ 0 n} {ms : Fin ι.nsorts → Expr ζ 0 n}
      {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
      {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
      (wm : (s : Fin ι.nsorts) → Fin (ι.nctors s) → LBTerm) (v : LBTerm),
      (E.get η).block.RecAllowed l →
      (∀ p, ZDefeq (asmZ ρ) ε ![] γ (ps p) (ps p) ((E.get η).block.paramType ls ps p)) →
      (∀ s, ZDefeq (asmZ ρ) ε ![] γ (ms s) (ms s) ((E.get η).block.motiveType η ls ps l s)) →
      (∀ s c, ZDefeq (asmZ ρ) ε ![] γ (mins s c) (mins s c)
        ((E.get η).block.caseFnType η ls ps ms s c)) →
      (∀ i, ZDefeq (asmZ ρ) ε ![] γ (is i) (is i) ((E.get η).block.indexType ls s ps is i)) →
      ZDefeq (asmZ ρ) ε ![] γ maj maj (.ind η s ls ps is) →
      (∀ s c, Final ρ (wm s c) ∧ closedn 0 (wm s c) = true ∧
        RelZ (aden ρ ε γ ((E.get η).block.caseFnType η ls ps ms s c)) (aden ρ ε γ (mins s c))
          (wm s c)) →
      (Final ρ v ∧ closedn 0 v = true ∧ RelZ (aden ρ ε γ (.ind η s ls ps is)) (aden ρ ε γ maj) v) →
      CompF ρ (aden ρ ε γ (Inductive.motiveResult (ms s) is maj))
        (aden ρ ε γ (.recr η s ls l ps ms mins is maj))
        (Ep.recr η s.val (List.ofFn fun s => List.ofFn fun c => wm s c).flatten v)) :
    ARecr ρ ε Ep E where
  subst η s ms m σ _ := by
    rw [hEp, hEp, substl_mkApps, substl_closed _ _ (hH η s), List.map_append, List.map_singleton]
  eval η s ms m r _ _ := by
    rw [hEp, ev_mkApps_iff]
    constructor
    · rintro ⟨vs', hvs', h⟩
      obtain ⟨vms, vas, rfl, hvms, hva⟩ := forall₂_append_split hvs'
      obtain ⟨vm, rfl⟩ : ∃ vm, vas = [vm] := by
        cases hva with
        | cons _ h2 => cases h2; exact ⟨_, rfl⟩
      have hm : Ev ρ m vm := by cases hva with | cons h1 _ => exact h1
      refine ⟨vms, vm, hvms, hm, ?_⟩
      rw [hEp, ev_mkApps_iff]
      exact ⟨vms ++ [vm], List.rel_append (forall₂_ev_self hvms) (.cons hm.idem .nil), h⟩
    · rintro ⟨vms, vm, hvms, hm, h⟩
      rw [hEp, ev_mkApps_iff] at h
      obtain ⟨ws', hws', h⟩ := h
      obtain ⟨ws, was, rfl, hws, hwa⟩ := forall₂_append_split hws'
      obtain ⟨w, rfl⟩ : ∃ w, was = [w] := by
        cases hwa with
        | cons _ h2 => cases h2; exact ⟨_, rfl⟩
      have hw : Ev ρ vm w := by cases hwa with | cons h1 _ => exact h1
      rw [forall₂_ev_results hvms hws, Test.LBEval.deterministic hw hm.idem] at h
      exact ⟨vms ++ [vm], List.rel_append hvms (.cons hm .nil), h⟩
  value := hvalue

end Enc

end NaturalModel.Asm
