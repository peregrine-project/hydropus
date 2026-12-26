import NaturalModel.EraseSim3.RecFixShape
import NaturalModel.EraseSim3.RecEnc

/-!
# An instance with recursion on `Nat` (λ□ level)

`Nat.rec` with `numMinors = 2`, no parameters and no indices: the member of `recFix` as
`visitRec` builds it (`natMember`: binders `[t]`, the minor of `zero` without fields, the minor of
`succ` with one kept field and one induction hypothesis on it), its fixpoint `natFix`, and

    double := fun n => Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ ih => Nat.succ (Nat.succ ih)) n

as `visitRec` emits it (`recLets` over `natFix`) against the encoding `recEnc` (`recApps` over the
same fixpoint), at every numeral: `double_sim`. All hypotheses of `fixRel_recFix` are discharged
(`natFixRel`), with `P` the numerals (`IsNat`); the left major values are numerals because numerals
evaluate only to themselves (`isNat_stable`).
-/

namespace NaturalModel.EraseSim3.InstNat

open Lean Erasure EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
open NaturalModel.EraseSim3

variable (iid : InductiveId)

/-- The block member of `Nat.rec` in `recFix`. -/
def natMember : RecMember where
  name := `Nat
  binders := [`t]
  indid := iid
  minors := [(0, ⟨`zero, [], []⟩, #[]), (1, ⟨`succ, [`n], [⟨0, 0, []⟩]⟩, #[.keep])]

/-- The fixpoint `visitRec` builds for `Nat.rec` (two minors, no parameters). -/
def natFix : LBTerm := recFix 2 0 false ([natMember iid]) 0

/-- Numerals. -/
inductive IsNat : LBTerm → Prop
  | zero : IsNat (.construct iid 0 List.nil)
  | succ {v : LBTerm} : IsNat v → IsNat (.app (.construct iid 1 List.nil) v)

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

theorem construct_stable (hfl : fl.with_constructor_as_block = false) {ind : InductiveId} {c : Nat}
    {w : LBTerm} (h : LBEval fl lenv (.construct ind c List.nil) w) : w = .construct ind c List.nil := by
  cases h with
  | atom => rfl
  | constructBlock hb => rw [hfl] at hb; cases hb

theorem isNat_stable (hfl : fl.with_constructor_as_block = false) :
    ∀ {v : LBTerm}, IsNat iid v → ∀ {w : LBTerm}, LBEval fl lenv v w → w = v := by
  intro v hv
  induction hv with
  | zero => exact construct_stable hfl
  | @succ v hv ih =>
    intro w h
    cases h with
    | box h₁ _ => cases construct_stable hfl h₁
    | beta h₁ _ _ => cases construct_stable hfl h₁
    | fix _ h₁ _ _ _ =>
      have := construct_stable hfl h₁
      have := congrArg headOf this
      simp [headOf_mkApps, headOf] at this
    | fixValue _ h₁ _ _ _ =>
      have := construct_stable hfl h₁
      have := congrArg headOf this
      simp [headOf_mkApps, headOf] at this
    | fix' _ h₁ _ _ _ => cases construct_stable hfl h₁
    | construct _ _ h₁ _ h₂ =>
      rw [construct_stable hfl h₁, ih h₂]
    | appCong h₁ hnot _ =>
      rw [construct_stable hfl h₁] at hnot
      simp [isConstructApp, headOf] at hnot
    | atom h => simp [lbAtom] at h

theorem natFix_closed : closedn 2 (natFix iid) = true := by
  rfl

theorem isNat_inv {c : Nat} {args : List LBTerm}
    (h : IsNat iid (mkApps (.construct iid c List.nil) args)) :
    (c = 0 ∧ args = List.nil) ∨ (c = 1 ∧ ∃ v, args = [v] ∧ IsNat iid v) := by
  generalize hx : mkApps (.construct iid c List.nil) args = x at h
  cases h with
  | zero =>
    obtain ⟨e₁, e₂⟩ := EraseProof.Test.LBEval.mkApps_inj (args' := List.nil) rfl rfl rfl rfl hx
    cases e₁; exact .inl ⟨rfl, e₂⟩
  | @succ v hv =>
    obtain ⟨e₁, e₂⟩ := EraseProof.Test.LBEval.mkApps_inj (args' := [v]) rfl rfl rfl rfl hx
    cases e₁; exact .inr ⟨rfl, v, e₂, hv⟩

theorem isNat_ne_box {v : LBTerm} (h : IsNat iid v) : v ≠ .box := by
  cases h <;> intro h <;> cases h

theorem isNat_errel {v : LBTerm} (h : IsNat iid v) : ErRel lenv v v := by
  induction h with
  | zero => exact .construct _ _
  | succ _ ih => exact .app (.construct _ _) ih

theorem isNat_closed {v : LBTerm} (h : IsNat iid v) : closedn 0 v = true := by
  induction h with
  | zero => rfl
  | succ _ ih => simp [closedn, closednL, ih]

/-- **`FixRel` for the fixpoint of `Nat.rec`**, all hypotheses of `fixRel_recFix` discharged. -/
theorem natFixRel (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) :
    FixRel fl lenv 2 (IsNat iid) (natFix iid) (natFix iid) := by
  refine fixRel_recFix hcl hfl 2 0 (natMember iid) `t rfl (by simp [natMember])
    (by simp [natMember, keptOf]; decide) (fun v hv => isNat_ne_box iid hv) ?_ (natFix_closed iid)
  intro c argsl hP gi mi mask hc h hh p hp y hy
  rcases isNat_inv iid hP with ⟨rfl, rfl⟩ | ⟨rfl, v, rfl, hv⟩
  · simp [natMember] at hc; obtain ⟨-, rfl, -⟩ := hc; simp at hh
  · simp [natMember] at hc
    obtain ⟨-, rfl, rfl⟩ := hc
    simp at hh; subst hh
    rw [show keptOf ⟨`succ, ([`n]), ([⟨0, 0, List.nil⟩])⟩ (#[ConstructorArgRelevance.keep]) = ([0]) from rfl]
      at hp
    simp at hp; subst hp
    simp at hy; subst hy; exact hv

/-- The minor premises of `double`. -/
def mZ : LBTerm := .construct iid 0 List.nil
def mS : LBTerm := .lambda .anon (.lambda .anon
  (.app (.construct iid 1 List.nil) (.app (.construct iid 1 List.nil) (.bvar 0))))

/-- `double maj` as `visitRec` emits it. -/
def doubleL (maj : LBTerm) : LBTerm :=
  recLets 0 ([(mZ iid, ⟨`zero, List.nil, List.nil⟩), (mS iid, ⟨`succ, [`n], [⟨0, 0, List.nil⟩]⟩)])
    (.app (natFix iid) (lbLift 2 0 maj))

/-- `double maj` under the encoding `recEnc` (the minors and the major erased as on the left). -/
def doubleR (maj : LBTerm) : LBTerm :=
  recApps 0 ([mZ iid, mS iid]) (.app (natFix iid) (lbLift 2 0 maj))

theorem or_refl_closed (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) {j : Nat}
    {a : LBTerm} (h : ErRel lenv a a) (hc : closedn 0 a = true) : OR fl lenv (SNil j) a a :=
  or_snil (by simpa [substl] using (errel_orel hcl hfl h 0 hc hc).2.2 j List.nil List.nil rfl .nil)

/-- **The instance on `Nat`**: at every numeral and every index, the emitted `double` is related
to its encoding. -/
theorem double_sim (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {maj : LBTerm} (hm : IsNat iid maj) : ∀ k, CR fl lenv k (doubleL iid maj) (doubleR iid maj) := by
  intro k
  refine cr_of_or_snil (or_recSpine hcl hfl (SNil.ok k) _ ([mZ iid, mS iid]) rfl ?_ (natFix_closed iid)
    (natFix_closed iid) (isNat_closed iid hm) (isNat_closed iid hm)
    (or_refl_closed hcl hfl (isNat_errel iid hm) (isNat_closed iid hm)) ?_ (natFixRel iid hcl hfl))
  · intro i a mi e h₁ h₂
    match i, h₁, h₂ with
    | 0, h₁, h₂ =>
      simp at h₁ h₂; obtain ⟨rfl, -⟩ := h₁; subst h₂
      exact ⟨rfl, rfl, or_ctor _ _⟩
    | 1, h₁, h₂ =>
      simp at h₁ h₂; obtain ⟨rfl, -⟩ := h₁; subst h₂
      exact ⟨rfl, rfl, or_refl_closed hcl hfl
        (.lambda _ _ (.lambda _ _ (.app (.construct _ _) (.app (.construct _ _) (.bvar 0))))) rfl⟩
    | i + 2, h₁, _ => simp at h₁
  · rintro k' σl σr ⟨-, rfl, rfl⟩ v hv
    have e := isNat_stable iid hfl hm (w := v) (by simpa [substl] using hv)
    rw [e]; exact hm

end NaturalModel.EraseSim3.InstNat

namespace NaturalModel.EraseSim3.InstNat

open Lean Erasure EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
open NaturalModel.EraseSim3

variable (iid : InductiveId) {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- The minor premises of `add m n := Nat.rec (fun n => n) (fun _ ih n => Nat.succ (ih n)) m n`
(a functional motive: the recursor's result is applied to the extra argument `n`). -/
def aZ : LBTerm := .lambda .anon (.bvar 0)
def aS : LBTerm := .lambda .anon (.lambda .anon (.lambda .anon
  (.app (.construct iid 1 List.nil) (.app (.bvar 1) (.bvar 0)))))

/-- `add maj y` as `visitRec` emits it: the let-spine applied to the extra argument. -/
def addL (maj y : LBTerm) : LBTerm :=
  mkApps (recLets 0 ([(aZ, ⟨`zero, List.nil, List.nil⟩), (aS iid, ⟨`succ, [`n], [⟨0, 0, List.nil⟩]⟩)])
    (.app (natFix iid) (lbLift 2 0 maj))) ([y])

/-- `add maj y` under the nested encoding. -/
def addR (maj y : LBTerm) : LBTerm :=
  mkApps (recApps 0 ([aZ, aS iid]) (.app (natFix iid) (lbLift 2 0 maj))) ([y])

/-- **A recursion with a functional motive** (extra argument), at numerals. -/
theorem add_sim (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {maj y : LBTerm} (hm : IsNat iid maj) (hy : IsNat iid y) :
    ∀ k, CR fl lenv k (addL iid maj y) (addR iid maj y) := by
  intro k
  have hhead : CR fl lenv k _ _ := cr_of_or_snil (or_recSpine hcl hfl (SNil.ok k)
    ([(aZ, ⟨`zero, List.nil, List.nil⟩), (aS iid, ⟨`succ, [`n], [⟨0, 0, List.nil⟩]⟩)]) ([aZ, aS iid]) rfl ?_
    (natFix_closed iid) (natFix_closed iid) (isNat_closed iid hm) (isNat_closed iid hm)
    (or_refl_closed hcl hfl (isNat_errel iid hm) (isNat_closed iid hm)) ?_ (natFixRel iid hcl hfl))
  · refine cr_mkApps hcl hfl (.cons ⟨isNat_closed iid hy, isNat_closed iid hy,
      cr_of_or_snil (or_refl_closed hcl hfl (isNat_errel iid hy) (isNat_closed iid hy))⟩ .nil) ?_ ?_ hhead
    · have := closedn_recLets 0 ([(aZ, (⟨`zero, List.nil, List.nil⟩ : RecMinor)),
        (aS iid, ⟨`succ, [`n], [⟨0, 0, List.nil⟩]⟩)]) 0 (.app (natFix iid) (lbLift 2 0 maj))
        (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> rfl)
        (by simp [closedn, natFix_closed, TargetLift.lbLift_closedn _ _ 0 (isNat_closed iid hm),
          TargetLift.closedn_mono _ 0 _ (isNat_closed iid hm)])
      simpa using this
    · have := closedn_recApps 0 ([aZ, aS iid]) 0 (.app (natFix iid) (lbLift 2 0 maj))
        (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> rfl)
        (by simp [closedn, natFix_closed, TargetLift.lbLift_closedn _ _ 0 (isNat_closed iid hm),
          TargetLift.closedn_mono _ 0 _ (isNat_closed iid hm)])
      simpa using this
  · intro i a mi e h₁ h₂
    match i, h₁, h₂ with
    | 0, h₁, h₂ =>
      simp at h₁ h₂; obtain ⟨rfl, -⟩ := h₁; subst h₂
      exact ⟨rfl, rfl, or_refl_closed hcl hfl (.lambda _ _ (.bvar 0)) rfl⟩
    | 1, h₁, h₂ =>
      simp at h₁ h₂; obtain ⟨rfl, -⟩ := h₁; subst h₂
      exact ⟨rfl, rfl, or_refl_closed hcl hfl
        (.lambda _ _ (.lambda _ _ (.lambda _ _ (.app (.construct _ _) (.app (.bvar 1) (.bvar 0)))))) rfl⟩
    | i + 2, h₁, _ => simp at h₁
  · rintro k' σl σr ⟨-, rfl, rfl⟩ v hv
    have e := isNat_stable iid hfl hm (w := v) (by simpa [substl] using hv)
    rw [e]; exact hm

end NaturalModel.EraseSim3.InstNat
