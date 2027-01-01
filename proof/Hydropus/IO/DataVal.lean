import Hydropus.IO.Values
import Hydropus.IO.ReturnsTyModel

/-!
# The value of `main` at data, from the front's λpure program to the program of the gate

* `ValAt P u v`: `main` applied to the value `u` gives `v`. `SimObs.at`: a relation of values that calls keep carries it over.
* **`valAt_src`**: the data of an observation of `ds` (`PureDat`) is the data of `progC (srcOf ds)`, up to the tags and first fields (`looseV`).
* **`funCost_of_val`**: the value has a cost.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink
open Middle.RouteRR.Rc0 (eV)
open Middle.RouteRR.RcR (srcDs)
open E2E.NatW (wrapDs wcheck GoodV tv tvs)
open LcnfProof.PassB (ctorInfo mainName)

namespace Hydropus.IO

/-- `main` applied to `u` gives `v`. -/
def ValAt (P : IProg) (u v : IVal) : Prop :=
  ∃ k vc k', callDecl P k mainName .nil = .ok vc ∧ applyVal P k' vc (.cons u .nil) = .ok v

theorem SimObs.at {T : IVal → IVal → Prop} {P P' : IProg} (S : SimObs T P P') {u u' v : IVal} (hu : T u u') (h : ValAt P u v) :
    ∃ v', ValAt P' u' v' ∧ T v v' := by
  obtain ⟨k, vc, k', h1, h2⟩ := h
  obtain ⟨m, vc', h3, hc⟩ := S.main _ _ h1
  obtain ⟨m', v', h4, hv⟩ := S.app _ _ _ _ _ _ hc hu h2
  exact ⟨v', ⟨m, vc', m', h3, h4⟩, hv⟩

/-- `looseA` for any type of values. -/
def looseG {V : Type} (nm : ℕ → V) (mk : CtorInfo → List V → List (ℕ × ℕ) → V) : Alg (V → Prop) where
  num n v := v = nm n
  con _ c Xs v := ∃ i os sc, v = mk i os sc ∧ i.cidx = c ∧ Fits (fun X o => X o) Xs os

/-- `looseA` for the values of pure-veir. -/
abbrev looseV : Alg (IVal → Prop) := looseG .num .ctor

/-- A relation of values that keeps numbers and constructors keeps the data. -/
theorem loose_rel {V : Type} {nm : ℕ → V} {mk : CtorInfo → List V → List (ℕ × ℕ) → V} {T : V → IVal → Prop} (hn : ∀ n v, T (nm n) v → v = .num n)
    (hc : ∀ i os sc v, T (mk i os sc) v → ∃ os', v = .ctor i os' sc ∧ List.Forall₂ T os os') (a : Ty) (x : a.El) {v : V} {v' : IVal}
    (h : a.rep (looseG nm mk) x v) (ht : T v v') : a.rep looseV x v' := by
  refine Ty.rep_rel (G := looseG nm mk) (R := fun (X : V → Prop) (Y : IVal → Prop) => ∀ v v', X v → T v v' → Y v')
    (fun n v v' e h => ?_) (fun S c Xs Ys _ hX v v' hv h => ?_) a x v v' h ht
  · cases (show v = nm n from e); exact hn _ _ h
  · obtain ⟨i, os, sc, rfl, hi, hf⟩ := hv
    obtain ⟨os', rfl, ho⟩ := hc _ _ _ _ h
    exact ⟨i, os', sc, rfl, hi, Fits.trans (R' := fun Y X => ∀ v v', X v → T v v' → Y v') hX hf (.of_forall ho) fun _ _ _ _ h1 h2 h3 => h1 _ _ h2 h3⟩

theorem listRel_iff {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} : ListRel R l l' ↔ List.Forall₂ R l l' :=
  ⟨fun h => by induction h with | nil => exact .nil | cons h _ ih => exact .cons h ih,
    fun h => by induction h with | nil => exact .nil | cons h _ ih => exact .cons h ih⟩

/-- An element is related to itself by a relation that numbers and constructors keep. -/
theorem val_self {T : IVal → IVal → Prop} {ids : Name → InductiveId} (hn : ∀ n, T (.num n) (.num n))
    (hc : ∀ i os os', ListRel T os os' → T (.ctor i os .nil) (.ctor i os' .nil)) (a : Ty) (x : a.El) : T (a.rep (valA ids) x) (a.rep (valA ids) x) :=
  Ty.rep_rel hn (fun S c xs ys _ h => by
    show T (.ctor (ctorInfo (ids S) c xs.length) xs .nil) (.ctor (ctorInfo (ids S) c ys.length) ys .nil)
    rw [h.length_eq]; exact hc _ _ _ (listRel_iff.2 h)) a x

theorem val_in {S : Name → Prop} {ids : Name → InductiveId} (a : Ty) (x : a.El) : VIn S (a.rep (valA ids) x) :=
  Ty.rep_rel (G' := valA ids) (R := fun v _ => VIn S v) (fun n => .num n) (fun _ _ xs ys _ h => .ctor _ _ _ fun u hu => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    exact (List.forall₂_iff_get.1 h).2 k hk (h.length_eq ▸ hk)) a x

/-- The data of the front is good, and is translated to that of pure-veir. -/
theorem tv_val (a : Ty) (x : a.El) : GoodV (a.rep valF x) ∧ tv (a.rep valF x) = a.rep (valA dataId) x :=
  Ty.rep_rel (R := fun u v => GoodV u ∧ tv u = v) (fun n => ⟨.num n, E2E.NatW.tv_num n⟩) (fun T c xs ys hT h => by
    clear hT
    have e : (∀ v ∈ xs, GoodV v) ∧ tvs xs = ys := by
      induction h with
      | nil => exact ⟨by simp, by rw [tvs]⟩
      | cons h _ ih => exact ⟨by simpa using ⟨h.1, ih.1⟩, by rw [tvs, h.2, ih.2]⟩
    exact ⟨.ctor e.1, by unfold valF valA; dsimp only; rw [tv, e.2, h.length_eq]⟩) a x

theorem loose_tv (a : Ty) (x : a.El) {v : LcnfProof.Impure.IVal} (h : a.rep looseA x v) : a.rep looseV x (tv v) := by
  refine loose_rel (mk := .ctor) (nm := .num) (T := fun v w => w = tv v) (fun n v h => by rw [h, E2E.NatW.tv_num])
    (fun i os sc v h => ⟨tvs os, by rw [h, tv], ?_⟩) a x
    (show a.rep (looseG .num .ctor) x v from h) rfl
  clear h
  induction os with
  | nil => rw [tvs]; exact .nil
  | cons o os ih => rw [tvs]; exact .cons rfl ih

/-- **`main` at data in the front's program is `main` at this data in the program of the gate.** -/
theorem valAt_src {K : Kd} {ds : Array (Decl .impure)} (hw : wcheck ds = true) (hk : Middle.Inline.Tag.rcCheckB K ds = true) {x y : Dat}
    (h : PureDat ds (.app .main (.dat x)) y) : ∃ v, ValAt (progC (srcOf ds)) (x.rep (valA dataId)) v ∧ y.rep looseV v := by
  obtain ⟨v, h, hy⟩ := h
  have hs := (gate_parts hk).1
  have hm := (srcB_sound hs).1
  have h0 : ValAt (IProg.ofDeclsP (wrapDs ds)) (x.rep (valA dataId)) (tv v) := by
    cases h with
    | app hf hx h =>
      cases hx
      cases hf with
      | main hf =>
        obtain ⟨g1, h1⟩ := obs_wrap hw hk (.main hf)
        cases h1 with
        | main h1 =>
          obtain ⟨-, m, h3⟩ := (E2E.NatW.wrap_sim hw _).2.2.2 _ _ _ g1 (by simpa using (tv_val _ _).1) h
          exact ⟨_, _, m, h1, by simpa [(tv_val _ _).2] using h3⟩
  obtain ⟨v1, h1, hv⟩ := (simObs_nm (wrapDs ds)).at (val_self .num (fun _ _ _ => .ctor _ _ _ _) _ _) h0
  have hv2 : y.rep looseV v1 := by
    refine loose_rel (mk := .ctor) (nm := .num) (T := Gate.VU) (fun n v h => by cases h; rfl) (fun i os sc v h => ?_) _ _ (loose_tv _ _ hy) hv
    cases h with
    | ctor _ _ os' _ h => exact ⟨os', rfl, listRel_iff.1 h⟩
  obtain ⟨_, h2, rfl, -⟩ := (simObs_agree (agree_front hs) hm).at ⟨rfl, val_in _ _⟩ h1
  obtain ⟨_, h3, rfl, -⟩ := (simObs_agree (agree_keep hs) hm).at ⟨rfl, val_in _ _⟩ h2
  obtain ⟨v4, h4, hv⟩ := (simObs_sub (srcB_sound hs).2.1).at (val_self .num (fun _ _ _ => .ctor _ _ _ _) _ _) h3
  refine ⟨v4, h4, loose_rel (mk := .ctor) (nm := .num) (T := VR eV) (fun n v h => by cases h; rfl) (fun i os sc v h => ?_) _ _ hv2 hv⟩
  cases h with
  | ctor _ _ os' _ h => exact ⟨os', rfl, listRel_iff.1 h⟩

/-- **The value has a cost.** The data `x` is also a value of the program with counts. -/
theorem funCost_of_val {K : Kd} {ds : Array (Decl .impure)} (hk : Middle.Inline.Tag.rcCheckB K ds = true) {ids : Name → InductiveId} {a : Ty} {x : a.El}
    {w : IVal} (h : ValAt (progC (srcOf ds)) (a.rep (valA ids) x) w) : ∃ R A, FunCost (progC (srcOf ds)) (a.rep (valA ids) x) w R A := by
  obtain ⟨k, vc, k', h1, h2⟩ := h
  obtain ⟨g1, -, g3⟩ := gate_parts hk
  have S := fwdB_sound g3
  have hm := (srcB_sound g1).2.2.2.1
  obtain ⟨b, hb⟩ := (tot S k).call _ _ _ _ ⟨.inl hm⟩ .nil h1
  obtain ⟨vc', hr, -⟩ := (fwd S k).call _ _ _ _ _ ⟨.inl hm⟩ .nil hb
  have hx := Ty.rep_rel (G := valA ids) (G' := valA ids) (R := RcRlink.VS (srcOf ds) (Middle.RouteRR.RcR.cntR K ds).dr (Middle.RouteRR.RcR.cntR K ds).ss) .num
    (fun T c xs ys _ h => .ctor _ _ _ _ rfl h.length_eq.symm h.length_eq fun i o o' h1 h2 => by
      obtain ⟨k1, rfl⟩ := List.getElem?_eq_some_iff.1 h1
      obtain ⟨k2, rfl⟩ := List.getElem?_eq_some_iff.1 h2
      exact (List.forall₂_iff_get.1 h).2 i k1 k2) a x
  obtain ⟨b', hb'⟩ := (tot S k').app _ _ _ _ _ hr (.cons hx .nil) h2
  exact ⟨_, _, _, _, _, _, _, hb, hb', rfl, rfl⟩

end Hydropus.IO
