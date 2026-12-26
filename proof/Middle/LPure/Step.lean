import Middle.MachineFrag.FOPrims
import Middle.Uncurry.Dead
import Middle.M4.Prims

/-!
# The steps of a λpure simulation that do not depend on the pass

The passes for known calls (`knownDs`), dead lets (`deadDs`) and uncurrying with fixpoint lifting
(`uncurryDsP`, `Middle/M4/UncurryP.lean`) are simulated at the same fuel, with the value relation
`LPure.V eqP J` for an invariant `J` of the join points. One step of an application
(`apply_step`), of a call (`call_step`) and of a `let` value that the pass leaves unchanged
(`let_step`) is proved here once, from the simulation at the smaller fuel.

* `CallSim J P P' n`, `ApplySim J P P' n`: the simulation of calls and applications at fuel `n`.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure
open Middle.MachineFrag (FOPrims BoxId)
open Middle.M4 (Prims progP ofOption_eq_ok)

namespace Middle.LPure

/-- Calls of related arguments at fuel `n` return related values. -/
def CallSim (J : JInv) (P P' : IProg) (n : Nat) : Prop :=
  ∀ f vs vs' w, VL eqP J vs vs' → callDecl P n f vs = .ok w →
    ∃ w', callDecl P' n f vs' = .ok w' ∧ V eqP J w w'

/-- Applications of related values at fuel `n` return related values. -/
def ApplySim (J : JInv) (P P' : IProg) (n : Nat) : Prop :=
  ∀ v v' vs vs' w, V eqP J v v' → VL eqP J vs vs' → applyVal P n v vs = .ok w →
    ∃ w', applyVal P' n v' vs' = .ok w' ∧ V eqP J w w'

variable {J : JInv} {P P' : IProg} {n : Nat}

theorem apply_step (har' : ∀ f a, P.arity? f = some a → P'.arity? f = some a)
    (ihc : CallSim J P P' n) (iha : ApplySim J P P' n) : ApplySim J P P' (n + 1) := by
  intro v v' vs vs' w hv hvs h
  cases hvs with
  | nil =>
    simp only [applyVal] at h ⊢
    cases h
    exact ⟨v', rfl, hv⟩
  | @cons a a' as as' ha has =>
    cases hv with
    | @pap f us us' us'' hus e =>
      cases e
      simp only [applyVal] at h ⊢
      cases har : P.arity? f with
      | none => rw [har] at h; cases h
      | some a0 =>
        rw [har] at h
        rw [har' f a0 har]
        simp only at h ⊢
        have hall := VL.append hus (.cons ha has)
        have hl := VL.length hall
        split at h
        · rename_i hlt
          cases h
          rw [ite_eq_left (hl ▸ hlt)]
          exact ⟨_, rfl, .pap hall rfl⟩
        · rename_i hlt
          rw [ite_eq_right (hl ▸ hlt)]
          obtain ⟨r, h1, h2⟩ := bind_eq_ok.mp h
          obtain ⟨r', e1, hr⟩ := ihc _ _ _ _ (hall.take a0) h1
          obtain ⟨w', e2, hw⟩ := iha _ _ _ _ _ hr (hall.drop a0) h2
          exact ⟨w', bind_eq_ok.mpr ⟨r', e1, e2⟩, hw⟩
    | _ => simp [applyVal] at h

/-- Every declaration of `ds` with a body has a declaration of `ds'` with the same parameters whose
body simulates it at fuel `n`. -/
def DeclSim (J : JInv) (pr : Prims) (ds ds' : Array (Decl .impure)) (n : Nat) : Prop :=
  ∀ f d b, (progP pr ds).decl? f = some d → d.value = .code b →
    ∃ d' b', (progP pr ds').decl? f = some d' ∧ d'.params = d.params ∧ d'.value = .code b' ∧
      ∀ ρ ρ' w, EnvV eqP J noG ρ ρ' → evalCode (progP pr ds) n ρ b = .ok w →
        ∃ w', evalCode (progP pr ds') n ρ' b' = .ok w' ∧ V eqP J w w'

/-- A call: of a builtin that reads and returns first-order values, or of a declaration, from the
simulation of the bodies. -/
theorem call_step {pr : Prims} {ds ds' : Array (Decl .impure)} (hpr : FOPrims (BoxId eqP) pr)
    (hnone : ∀ f ag, (progP pr ds).decl? f = none → pr f = some ag → (progP pr ds').decl? f = none)
    (hsome : DeclSim J pr ds ds' n) : CallSim J (progP pr ds) (progP pr ds') (n + 1) := by
  intro f vs vs' w hvs h
  simp only [callDecl] at h ⊢
  cases hd : (progP pr ds).decl? f with
  | none =>
    rw [hd] at h
    cases hp : pr f with
    | none => simp [progP, hp] at h
    | some ag =>
      rw [hnone f ag hd hp]
      obtain ⟨a, g⟩ := ag
      simp only [progP, hp] at h ⊢
      split at h
      · rename_i hl
        have hg := ofOption_eq_ok h
        obtain ⟨hfo, hwo⟩ := hpr f a g hp _ w hg
        obtain rfl := VL.fo_eq hfo hvs
        rw [ite_eq_left hl, hg]
        exact ⟨_, rfl, V.fo_refl hwo⟩
      · cases h
  | some d =>
    rw [hd] at h
    simp only at h
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code b =>
      rw [hv] at h
      obtain ⟨d', b', e, hp, hv', H⟩ := hsome f d b hd hv
      rw [e]
      simp only [declParams, hv', hp] at h ⊢
      rw [← VL.length hvs]
      split at h
      · rename_i hl
        rw [ite_eq_left hl]
        exact H _ _ _ (EnvV.bindParams EnvV.nil hvs) h
      · cases h

/-- The entry of the program, from the simulation of the bodies. -/
theorem entry_step {pr : Prims} {ds ds' : Array (Decl .impure)} (hsome : DeclSim J pr ds ds' n)
    {c : Name} {w : IVal} (h : evalDecl (progP pr ds) n c = .ok w) :
    ∃ w', evalDecl (progP pr ds') n c = .ok w' ∧ V eqP J w w' := by
  unfold evalDecl at h ⊢
  cases hd : (progP pr ds).decl? c with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only at h
    cases hv : d.value with
    | extern _ => rw [hv] at h; cases h
    | code b =>
      rw [hv] at h
      obtain ⟨d', b', e, hp, hv', H⟩ := hsome c d b hd hv
      rw [e]
      simp only [hv', hp] at h ⊢
      split at h
      · rename_i he
        rw [ite_eq_left he]
        exact H _ _ _ EnvV.nil h
      · rename_i he
        rw [ite_eq_right he]
        cases h
        exact ⟨_, rfl, .pap .nil rfl⟩

/-- A `let` value that the pass leaves unchanged and that mentions no ghost variable. -/
theorem let_step (har' : ∀ f a, P.arity? f = some a → P'.arity? f = some a)
    (ihc : CallSim J P P' n) (iha : ApplySim J P P' n) {G : FVarId → Prop} {ρ ρ' : IEnv}
    {e : LetValue .impure} {w : IVal} (hρ : EnvV eqP J G ρ ρ')
    (hm : ∀ x, G x → Dead.mentionsV x e = false) (h : evalLet P (n + 1) ρ e = .ok w) :
    ∃ w', evalLet P' (n + 1) ρ' e = .ok w' ∧ V eqP J w w' := by
  cases e with
  | lit l =>
    simp only [evalLet] at h ⊢; cases h
    exact ⟨_, rfl, V.litVal l⟩
  | erased =>
    simp only [evalLet] at h ⊢; cases h
    exact ⟨_, rfl, .erased⟩
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | ctor i args hp =>
    simp only [evalLet] at h ⊢
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ (fun x hx => by simpa [Dead.mentionsV] using hm x hx) h1
    refine ⟨.ctor i vs' [], bind_eq_ok.mpr ⟨vs', e1, ?_⟩, ?_⟩
    · rw [← VL.length hvs]
      revert h2; split
      · intro _; rfl
      · intro h2; cases h2
    · revert h2; split
      · intro h2; cases h2; exact .ctor hvs
      · intro h2; cases h2
  | oproj i x hp =>
    have hx : ¬ G x := fun hg => by have := hm x hg; simp [Dead.mentionsV] at this
    simp only [evalLet] at h ⊢
    cases ex : ρ.find? x with
    | none => rw [ex] at h; cases h
    | some v =>
      rw [ex] at h
      obtain ⟨v', ex', hv⟩ := hρ.find_some hx ex
      rw [ex']
      cases hv with
      | @ctor ci objs objs' sc hobjs =>
        simp only at h ⊢
        cases eg : objs[i]? with
        | none => rw [eg] at h; cases h
        | some u =>
          rw [eg] at h
          cases h
          obtain ⟨u', eg', hu⟩ := hobjs.get eg
          rw [eg']
          exact ⟨u', rfl, hu⟩
      | _ => cases h
  | uproj i x hp =>
    have hx : ¬ G x := fun hg => by have := hm x hg; simp [Dead.mentionsV] at this
    simp only [evalLet] at h ⊢
    exact scalarAt_rel hρ hx h
  | sproj m off x hp =>
    have hx : ¬ G x := fun hg => by have := hm x hg; simp [Dead.mentionsV] at this
    simp only [evalLet] at h ⊢
    exact scalarAt_rel hρ hx h
  | fap f args hp =>
    simp only [evalLet] at h ⊢
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ (fun x hx => by simpa [Dead.mentionsV] using hm x hx) h1
    obtain ⟨w', e2, hw⟩ := ihc _ _ _ _ hvs h2
    exact ⟨w', bind_eq_ok.mpr ⟨vs', e1, e2⟩, hw⟩
  | pap f args hp =>
    simp only [evalLet] at h ⊢
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ (fun x hx => by simpa [Dead.mentionsV] using hm x hx) h1
    cases har : P.arity? f with
    | none => rw [har] at h2; cases h2
    | some a0 =>
      rw [har] at h2
      rw [har' f a0 har]
      simp only at h2
      split at h2
      · rename_i hlt
        cases h2
        exact ⟨.pap f vs', bind_eq_ok.mpr ⟨vs', e1, ite_eq_left (VL.length hvs ▸ hlt)⟩, .pap hvs rfl⟩
      · cases h2
  | fvar y args =>
    have hy : ¬ G y := fun hg => by have := hm y hg; simp [Dead.mentionsV] at this
    simp only [evalLet] at h ⊢
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := argVals_rel hρ (fun x hx => by
      have := hm x hx; simp only [Dead.mentionsV, Bool.or_eq_false_iff] at this; exact this.2) h1
    cases ey : ρ.find? y with
    | none => rw [ey] at h2; cases h2
    | some v0 =>
      rw [ey] at h2
      obtain ⟨v0', ey', hv0⟩ := hρ.find_some hy ey
      obtain ⟨w', e2, hw⟩ := iha _ _ _ _ _ hv0 hvs h2
      exact ⟨w', bind_eq_ok.mpr ⟨vs', e1, by simp only [ey']; exact e2⟩, hw⟩
  | reset _ _ _ => simp [evalLet] at h
  | reuse _ _ _ _ _ => simp [evalLet] at h
  | box _ _ _ => simp [evalLet] at h
  | unbox _ _ => simp [evalLet] at h
  | isShared _ _ => simp [evalLet] at h

end Middle.LPure
