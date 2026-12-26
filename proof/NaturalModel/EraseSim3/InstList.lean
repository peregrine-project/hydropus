import NaturalModel.EraseSim3.InstNat
import NaturalModel.EraseSim3.RecHeadEnc

/-!
# An instance with recursion on `List` (λ□ level)

`List.rec` (one parameter, two minors, no indices) as `visitRec` builds its fixpoint
(`listMember`: the minor of `cons` with two kept fields and one induction hypothesis on the
second), and

    noncomputable def len {α : Type} (l : List α) : Nat :=
      List.rec (motive := fun _ => Nat) Nat.zero (fun _ _ ih => Nat.succ ih) l

as `visitRec` emits it (`lenL`) against the encoding (`lenR`), at every list value whose parameter
and elements are stable closed values related to themselves (`IsList`): `len_sim`. All hypotheses
of `fixRel_recFix` are discharged (`listFixRel`).
-/

namespace NaturalModel.EraseSim3.InstList

open Lean Erasure EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
open NaturalModel.EraseSim3 NaturalModel.EraseSim3.InstNat

variable (iid jid : InductiveId)

/-- The block member of `List.rec` in `recFix`. -/
def listMember : RecMember where
  name := `List
  binders := [`t]
  indid := iid
  minors := [(0, ⟨`nil, List.nil, List.nil⟩, #[]),
    (1, ⟨`cons, [`head, `tail], [⟨0, 1, List.nil⟩]⟩, #[.keep, .keep])]

/-- The fixpoint `visitRec` builds for `List.rec` (two minors, one parameter). -/
def listFix : LBTerm := recFix 2 1 false ([listMember iid]) 0

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

variable (fl lenv) in
/-- Closed values that evaluate only to themselves and are related to themselves. -/
def Good (x : LBTerm) : Prop :=
  closedn 0 x = true ∧ ErRel lenv x x ∧ ∀ y, LBEval fl lenv x y → y = x

/-- List values with good parameter and elements. -/
inductive IsList (fl : WcbvFlags) (lenv : GlobalDeclarations) (iid : InductiveId) : LBTerm → Prop
  | nil {p : LBTerm} : Good fl lenv p → IsList fl lenv iid (.app (.construct iid 0 List.nil) p)
  | cons {p h t : LBTerm} : Good fl lenv p → Good fl lenv h → IsList fl lenv iid t →
      IsList fl lenv iid (mkApps (.construct iid 1 List.nil) ([p, h, t]))

theorem mkApps_snoc' : ∀ (t : LBTerm) (l : List LBTerm) (z : LBTerm),
    mkApps t (l ++ [z]) = .app (mkApps t l) z
  | _, [], _ => rfl
  | t, a :: l, z => mkApps_snoc' (.app t a) l z

theorem ctorApp_stable (hfl : fl.with_constructor_as_block = false) (ind : InductiveId) (c : Nat) :
    ∀ (args : List LBTerm), (∀ x ∈ args, ∀ y, LBEval fl lenv x y → y = x) →
      ∀ w, LBEval fl lenv (mkApps (.construct ind c List.nil) args) w →
        w = mkApps (.construct ind c List.nil) args := by
  refine es_rev_ind ?_ ?_
  · intro _ w h; exact construct_stable hfl h
  · intro l z ih hall w h
    have ih' := ih (fun x hx => hall x (List.mem_append_left _ hx))
    have hz := hall z (List.mem_append_right _ List.mem_cons_self)
    rw [mkApps_snoc'] at h ⊢
    cases h with
    | box h₁ _ =>
      have := congrArg headOf (ih' _ h₁); simp [headOf_mkApps, headOf] at this
    | beta h₁ _ _ =>
      have := congrArg headOf (ih' _ h₁); simp [headOf_mkApps, headOf] at this
    | fix _ h₁ _ _ _ =>
      have := congrArg headOf (ih' _ h₁); simp [headOf_mkApps, headOf] at this
    | fixValue _ h₁ _ _ _ =>
      have := congrArg headOf (ih' _ h₁); simp [headOf_mkApps, headOf] at this
    | fix' _ h₁ _ _ _ =>
      have := congrArg headOf (ih' _ h₁); simp [headOf_mkApps, headOf] at this
    | construct _ _ h₁ _ h₂ => rw [ih' _ h₁, hz _ h₂]
    | appCong h₁ hnot _ =>
      rw [ih' _ h₁] at hnot
      simp [isConstructApp, headOf_mkApps, headOf] at hnot
    | atom h => simp [lbAtom] at h

theorem isList_stable (hfl : fl.with_constructor_as_block = false) {v : LBTerm}
    (hv : IsList fl lenv iid v) : ∀ w, LBEval fl lenv v w → w = v := by
  induction hv with
  | @nil p hp =>
    exact ctorApp_stable hfl iid 0 ([p]) (by simpa using hp.2.2)
  | @cons p h t hp hh _ ih =>
    exact ctorApp_stable hfl iid 1 ([p, h, t]) (by
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
      exacts [hp.2.2, hh.2.2, ih])

theorem isList_ne_box {v : LBTerm} (h : IsList fl lenv iid v) : v ≠ .box := by
  cases h <;> simp [mkApps]

theorem isList_errel {v : LBTerm} (h : IsList fl lenv iid v) : ErRel lenv v v := by
  induction h with
  | nil hp => exact .app (.construct _ _) hp.2.1
  | cons hp hh _ ih => exact .app (.app (.app (.construct _ _) hp.2.1) hh.2.1) ih

theorem isList_closed {v : LBTerm} (h : IsList fl lenv iid v) : closedn 0 v = true := by
  induction h with
  | nil hp => simp [closedn, closednL, hp.1]
  | cons hp hh _ ih => simp [mkApps, closedn, closednL, hp.1, hh.1, ih]

theorem isList_inv {c : Nat} {args : List LBTerm}
    (h : IsList fl lenv iid (mkApps (.construct iid c List.nil) args)) :
    (c = 0 ∧ ∃ p, args = [p]) ∨ (c = 1 ∧ ∃ p h t, args = [p, h, t] ∧ IsList fl lenv iid t) := by
  generalize hx : mkApps (.construct iid c List.nil) args = x at h
  cases h with
  | @nil p _ =>
    obtain ⟨e₁, e₂⟩ := EraseProof.Test.LBEval.mkApps_inj (args' := [p]) rfl rfl rfl rfl hx
    cases e₁; exact .inl ⟨rfl, p, e₂⟩
  | @cons p h t _ _ ht =>
    obtain ⟨e₁, e₂⟩ := EraseProof.Test.LBEval.mkApps_inj rfl rfl rfl rfl hx
    cases e₁; exact .inr ⟨rfl, p, h, t, e₂, ht⟩

theorem listFix_closed : closedn 2 (listFix iid) = true := by rfl

/-- **`FixRel` for the fixpoint of `List.rec`**, all hypotheses of `fixRel_recFix` discharged. -/
theorem listFixRel (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) :
    FixRel fl lenv 2 (IsList fl lenv iid) (listFix iid) (listFix iid) := by
  refine fixRel_recFix hcl hfl 2 1 (listMember iid) `t rfl (by simp [listMember])
    (by simp [listMember, keptOf]; decide) (fun v hv => isList_ne_box iid hv) ?_ (listFix_closed iid)
  intro c argsl hP gi mi mask hc h hh p hp y hy
  rcases isList_inv iid hP with ⟨rfl, -⟩ | ⟨rfl, q, x, t, rfl, ht⟩
  · simp [listMember] at hc; obtain ⟨-, rfl, -⟩ := hc; simp at hh
  · simp [listMember] at hc
    obtain ⟨-, rfl, rfl⟩ := hc
    simp at hh; subst hh
    rw [show keptOf ⟨`cons, ([`head, `tail]), ([⟨0, 1, List.nil⟩])⟩
      (#[ConstructorArgRelevance.keep, ConstructorArgRelevance.keep]) = ([0, 1]) from rfl,
      show List.idxOf? 1 ([0, 1]) = some 1 from rfl] at hp
    cases hp
    simp at hy; subst hy; exact ht

/-- The minor premises of `len` (erased to the λ□ `Nat` constructors of `jid`). -/
def lNil : LBTerm := .construct jid 0 List.nil
def lCons : LBTerm := .lambda .anon (.lambda .anon (.lambda .anon
  (.app (.construct jid 1 List.nil) (.bvar 0))))

/-- `len maj` as `visitRec` emits it. -/
def lenL (maj : LBTerm) : LBTerm :=
  recLets 0 ([(lNil jid, ⟨`nil, List.nil, List.nil⟩),
    (lCons jid, ⟨`cons, [`head, `tail], [⟨0, 1, List.nil⟩]⟩)])
    (.app (listFix iid) (lbLift 2 0 maj))

/-- `len maj` under the encoding `recEnc`. -/
def lenR (maj : LBTerm) : LBTerm :=
  recApps 0 ([lNil jid, lCons jid]) (.app (listFix iid) (lbLift 2 0 maj))

/-- **The instance on `List`**: at every good list value and every index, the emitted `len` is
related to its encoding. -/
theorem len_sim (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {maj : LBTerm} (hm : IsList fl lenv iid maj) :
    ∀ k, CR fl lenv k (lenL iid jid maj) (lenR iid jid maj) := by
  intro k
  refine cr_of_or_snil (or_recSpine hcl hfl (SNil.ok k) _ ([lNil jid, lCons jid]) rfl ?_
    (listFix_closed iid) (listFix_closed iid) (isList_closed iid hm) (isList_closed iid hm)
    (or_refl_closed hcl hfl (isList_errel iid hm) (isList_closed iid hm)) ?_
    (listFixRel iid hcl hfl))
  · intro i a mi e h₁ h₂
    match i, h₁, h₂ with
    | 0, h₁, h₂ =>
      simp at h₁ h₂; obtain ⟨rfl, -⟩ := h₁; subst h₂
      exact ⟨rfl, rfl, or_ctor _ _⟩
    | 1, h₁, h₂ =>
      simp at h₁ h₂; obtain ⟨rfl, -⟩ := h₁; subst h₂
      exact ⟨rfl, rfl, or_refl_closed hcl hfl
        (.lambda _ _ (.lambda _ _ (.lambda _ _ (.app (.construct _ _) (.bvar 0))))) rfl⟩
    | i + 2, h₁, _ => simp at h₁
  · rintro k' σl σr ⟨-, rfl, rfl⟩ v hv
    have e := isList_stable iid hfl hm v (by simpa [substl] using hv)
    rw [e]; exact hm

end NaturalModel.EraseSim3.InstList

namespace NaturalModel.EraseSim3.InstHead

open Lean Erasure EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
open NaturalModel.EraseSim3 NaturalModel.EraseSim3.InstNat NaturalModel.EraseSim3.InstList NaturalModel.Asm

variable (iid jid : InductiveId) {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- **`double` against the closed-head encoding** `recHead 2 0 natFix` applied to the minors and
the major (`recHeadEnc`). -/
theorem double_simH (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {maj : LBTerm} (hm : IsNat iid maj) :
    ∀ k, CR fl lenv k (doubleL iid maj) (mkApps (recHead 2 0 (natFix iid)) ([mZ iid, mS iid] ++ [maj])) := by
  intro k
  obtain ⟨defs, hd⟩ : ∃ defs, natFix iid = .fix defs 0 := ⟨_, rfl⟩
  have h := or_snil (j := k) (double_sim iid hcl hfl hm k)
  unfold doubleR at h
  rw [hd] at h
  have := or_recHead hcl hfl (SNil.ok k) (es := [mZ iid, mS iid]) (by rw [← hd]; exact natFix_closed iid)
    (by intro e he; simp at he; rcases he with rfl | rfl <;> rfl) (isNat_closed iid hm) h
  rw [recHead_lams, hd]
  exact cr_of_or_snil this

/-- **`len` against the closed-head encoding.** -/
theorem len_simH (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {maj : LBTerm} (hm : IsList fl lenv iid maj) :
    ∀ k, CR fl lenv k (lenL iid jid maj)
      (mkApps (recHead 2 0 (listFix iid)) ([lNil jid, lCons jid] ++ [maj])) := by
  intro k
  obtain ⟨defs, hd⟩ : ∃ defs, listFix iid = .fix defs 0 := ⟨_, rfl⟩
  have h := or_snil (j := k) (len_sim iid jid hcl hfl hm k)
  unfold lenR at h
  rw [hd] at h
  have := or_recHead hcl hfl (SNil.ok k) (es := [lNil jid, lCons jid])
    (by rw [← hd]; exact listFix_closed iid)
    (by intro e he; simp at he; rcases he with rfl | rfl <;> rfl) (isList_closed iid hm) h
  rw [recHead_lams, hd]
  exact cr_of_or_snil this

end NaturalModel.EraseSim3.InstHead
