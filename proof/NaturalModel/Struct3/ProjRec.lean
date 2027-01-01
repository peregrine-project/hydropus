import NaturalModel.Struct3.HybRec

set_option autoImplicit false

/-!
# A recursor erasure for structures that is the shipped eraser's projection at a field selector

The eraser erases a projection function of a structure (`S.b := fun self => self.2`, a Lean
`Expr.proj`) to the λ□ constant `λ self. proj (S, np, i) self`. In Metalean a projection is
`S.rec (fun fields => field_i) self`. `prjR` erases the recursor of a block with one constructor
and no recursive fields to `proj ⟨iid, 0, i⟩ m` when its minor premise is the λ-telescope over the
`k` fields returning field `i` (`prjSel`), and to `CaseStrip.caseS` otherwise.

* `ev_proj_of_case`: a run of `case m [(ns, #d)]` is a run of `proj ⟨iid, 0, k - 1 - d⟩ m`;
* `prjR_ev`: every value of `recGPI`'s application is a value of `prjR`;
* `prjR_sub`: the substitution condition on runs under `Asm.genRE`'s precondition (a field
  selector is closed, so the decision does not change under substitution unless a variable minor
  premise becomes a selector; that case goes through the run of `recGPI`);
* `Asm.snocPR`: a block with `prjR` as its recursor erasure.
-/

namespace NaturalModel.Struct3.ProjRec

open EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev Plain)
open NaturalModel.EraseSim3 (lams lams_succ closedn_lams substlK)
open NaturalModel.Struct3.CaseStrip (stripL stripL_some stripN caseS closedn_caseS ev_caseS caseS_subE)

/-- The field that the minor premise `x` of a constructor with `k` fields selects, as the de Bruijn
index `d` of the field below the `k` binders. -/
def prjSel (k : Nat) (x : LBTerm) : Option Nat :=
  match stripL k x with
  | some (.bvar d) => if d < k then some d else none
  | _ => none

theorem prjSel_some {k d : Nat} {x : LBTerm} (h : prjSel k x = some d) :
    d < k ∧ x = lams k (.bvar d) := by
  unfold prjSel at h
  split at h
  · rename_i d' hs
    split at h
    · rename_i hd
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨hd, stripL_some k x _ hs⟩
    · simp at h
  · simp at h

theorem stripN_of_prjSel {k d : Nat} {x : LBTerm} (h : prjSel k x = some d) :
    stripN k x = .bvar d := by
  obtain ⟨_, hx⟩ := prjSel_some h
  subst hx
  simp [stripN, CaseStrip.stripL_lams]

theorem closedn_of_prjSel {k d : Nat} {x : LBTerm} (h : prjSel k x = some d) (K : Nat) :
    closedn K x = true := by
  obtain ⟨hd, hx⟩ := prjSel_some h
  subst hx
  rw [closedn_lams]
  simp [closedn]
  omega

variable {N : Nat}

/-- **The recursor erasure**: the projection at a field selector, `caseS` otherwise. `kc` is the
number of fields of the constructor. -/
def prjR (iid : InductiveId) (k : Fin N → Nat) (kc : Nat) (xs : List LBTerm) (m : LBTerm) : LBTerm :=
  match xs with
  | [x] => if N = 1 then
      match prjSel kc x with
      | some d => .proj ⟨iid, 0, kc - 1 - d⟩ m
      | none => caseS iid k (x :: List.nil) m
    else caseS iid k (x :: List.nil) m
  | _ => caseS iid k xs m

theorem prjR_eq_caseS (iid : InductiveId) (k : Fin N → Nat) (kc : Nat) {xs : List LBTerm}
    (hl : ¬ xs.length = N) (m : LBTerm) : prjR iid k kc xs m = caseS iid k xs m := by
  unfold prjR
  split
  · rename_i x
    have hN : ¬ N = 1 := fun h => hl (by simp [h])
    rw [if_neg hN]
  · rfl

theorem prjR_closed (iid : InductiveId) (k : Fin N → Nat) (kc K : Nat) (xs : List LBTerm)
    (m : LBTerm) (hxs : ∀ x ∈ xs, closedn K x = true) (hm : closedn K m = true) :
    closedn K (prjR iid k kc xs m) = true := by
  unfold prjR
  split
  · split
    · split
      · simpa [closedn] using hm
      · exact closedn_caseS iid k K _ m hxs hm
    · exact closedn_caseS iid k K _ m hxs hm
  · exact closedn_caseS iid k K _ m hxs hm

/-! ## Runs -/

section runs

variable {ρ : RParams}

/-- **A `case` whose only branch returns a field is the projection of that field.** -/
theorem ev_proj_of_case (hcl : LenvClosed ρ.lenv) (hfl : ρ.fl = defaultFlags) {iid : InductiveId}
    {k d : Nat} (hd : d < k) {ns : List BinderName} (hns : ns.length = k)
    (hnp : ∀ p, indIsPropAndPars ρ.lenv iid ≠ some (true, p)) {m r : LBTerm}
    (hm : closedn 0 m = true)
    (h : Ev ρ (.case (iid, 0) m ((ns, .bvar d) :: List.nil)) r) (hpl : Plain ρ := by plain) :
    Ev ρ (.proj ⟨iid, 0, k - 1 - d⟩ m) r := by
  rw [hpl.ev, hfl] at h ⊢
  cases h with
  | @iota _ _ c args _ cdecl _ br _ hfl' hdisc hcp hbr hlen1 hlen2 hr =>
    have hc : c = 0 := by
      cases c with
      | zero => rfl
      | succ c => simp at hbr
    subst hc
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hbr
    subst hbr
    have hvc := NaturalModel.EraseSim2.LBEval.closed hcl rfl hdisc hm
    have hargs : ∀ a ∈ args, closedn 0 a = true :=
      fun a ha => (CaseStrip.closedn_mkApps_inv args _ hvc).2 a ha
    rw [iotaRed, List.drop_zero] at hr
    simp only [List.drop_zero] at hlen2
    have hal : args.length = k := by rw [hlen2, hns]
    have hdl : d < args.reverse.length := by rw [List.length_reverse]; omega
    rw [NaturalModel.SetModel.Real.substl_bvar args.reverse d
      (fun t ht => hargs t (List.mem_reverse.mp ht)) hdl, List.getElem_reverse] at hr
    refine LBEval.proj hfl' hdisc hcp (by simpa using hlen1) ?_ hr
    simp only [Nat.zero_add]
    rw [List.getElem?_eq_getElem (by omega)]
    congr 2
    omega
  | iotaBlock hfl' => cases hfl'
  | iotaSing _ _ hip => exact absurd hip (hnp _)
  | atom ha => simp [lbAtom] at ha

open NaturalModel.Struct3.SK.GP (recGPI GEnvC)
open NaturalModel.Struct3.RecEncGen (TV)
open NaturalModel.Struct3 (Val)

variable {iid : InductiveId} {k j : Fin N → Nat} [hρ : GEnvC ρ iid N (fun c => k c + j c)]

/-- **Every value of `recGPI`'s application is a value of `prjR`**, for a block without recursive
fields whose constructors have `kc` fields. -/
theorem prjR_ev (hcl : LenvClosed ρ.lenv) (hj : ∀ c, j c = 0) (kc : Nat) (hkc : ∀ c, k c = kc)
    (hnp : ∀ p, indIsPropAndPars ρ.lenv iid ≠ some (true, p))
    {ar : (c : Fin N) → Fin (j c) → Nat} (xs vs : Fin N → LBTerm) (m w : LBTerm)
    (hxsc : ∀ i, closedn 0 (xs i) = true) (hm : closedn 0 m = true) (hxs : ∀ i, Ev ρ (xs i) (vs i))
    (hvs : ∀ i, Val ρ (vs i)) (hw : Ev ρ m w) (htv : TV ρ iid k j w) (r : LBTerm)
    (h : Ev ρ (mkApps (.app (recGPI iid N k j ar) m) (List.ofFn xs)) r)
    (hpl : Plain ρ := by plain) :
    Ev ρ (prjR iid k kc (List.ofFn xs) m) r := by
  have hc := ev_caseS hcl hj hxsc hxs hvs hw htv h
  unfold prjR
  split
  · rename_i x hx
    split
    · rename_i hN
      subst hN
      split
      · rename_i d hd
        obtain ⟨hdk, -⟩ := prjSel_some hd
        have hx0 : xs 0 = x := by simpa using hx
        unfold caseS at hc
        rw [dif_pos (by simp)] at hc
        simp only [List.ofFn_succ, List.ofFn_zero] at hc
        have hs : stripN (k 0) ((List.ofFn xs).get ⟨(0 : Fin 1).val, by simp⟩) = .bvar d := by
          have hget : (List.ofFn xs).get ⟨(0 : Fin 1).val, by simp⟩ = x := by simp [hx0]
          rw [hget, hkc 0]; exact stripN_of_prjSel hd
        rw [hs] at hc
        exact ev_proj_of_case hcl hρ.h.fl hdk (by simp [hkc]) hnp hm hc
      · rw [← hx]; exact hc
    · rw [← hx]; exact hc
  · exact hc

/-- **The substitution condition on runs for `prjR`**, under `Asm.genRE`'s precondition. -/
theorem prjR_sub (hcl : LenvClosed ρ.lenv) (hj : ∀ c, j c = 0) (kc : Nat) (hkc : ∀ c, k c = kc)
    (hnp : ∀ p, indIsPropAndPars ρ.lenv iid ≠ some (true, p))
    {ar : (c : Fin N) → Fin (j c) → Nat} (xs : List LBTerm) (m : LBTerm) (σ : List LBTerm)
    (hσ : ∀ u ∈ σ, closedn 0 u = true) (hx : ∀ x ∈ xs, closedn σ.length x = true)
    (hm : closedn σ.length m = true)
    (hp1 : ∀ x ∈ xs, ∃ v, Ev ρ (substl σ x) v ∧ Val ρ v)
    (hp2 : ∃ w, Ev ρ (substl σ m) w ∧ TV ρ iid k j w)
    (hp3 : ∃ r₀, Ev ρ (mkApps (.app (recGPI iid N k j ar) (substl σ m)) (xs.map (substl σ))) r₀)
    (r : LBTerm) (hr : Ev ρ (prjR iid k kc (xs.map (substl σ)) (substl σ m)) r)
    (hpl : Plain ρ := by plain) :
    Ev ρ (substl σ (prjR iid k kc xs m)) r := by
  have hfl : ρ.fl = defaultFlags := hρ.h.fl
  -- the run route: through the run of `recGPI`
  have hrun : xs.length = N → Ev ρ (substl σ (caseS iid k xs m)) r := by
    intro hl
    let xf : Fin N → LBTerm := fun c => substl σ (xs.get ⟨c.val, by omega⟩)
    have hxs' : xs.map (substl σ) = List.ofFn xf := by
      apply List.ext_get (by simp [hl])
      intro n h1 h2
      simp [xf]
    have hxfc : ∀ c, closedn 0 (xf c) = true := fun c =>
      TargetLift.closedn_substl σ _ 0 hσ (by simpa using hx _ (List.get_mem xs ⟨c.val, by omega⟩))
    have hmc : closedn 0 (substl σ m) = true :=
      TargetLift.closedn_substl σ m 0 hσ (by simpa using hm)
    have hv : ∀ c, ∃ v, Ev ρ (xf c) v ∧ Val ρ v := fun c => hp1 _ (List.get_mem _ _)
    choose vs hvs using hv
    obtain ⟨w, hw, htv⟩ := hp2
    obtain ⟨r₀, h0⟩ := hp3
    rw [hxs'] at h0
    have hr' := hr
    rw [hxs'] at hr'
    have e1 := prjR_ev hcl hj kc hkc hnp xf vs (substl σ m) w hxfc hmc (fun c => (hvs c).1)
      (fun c => (hvs c).2) hw htv r₀ h0
    obtain rfl : r = r₀ := NaturalModel.SetModel.Real.Ev.det hr' e1
    have e2 := ev_caseS hcl hj hxfc (fun c => (hvs c).1) (fun c => (hvs c).2) hw htv h0
    rw [← hxs'] at e2
    have e2' : LBEval defaultFlags ρ.lenv (caseS iid k (xs.map (substl σ)) (substl σ m)) r := by
      rw [← hfl, ← hpl.ev]; exact e2
    have := caseS_subE hcl iid k xs m hσ hx hm hnp e2'
    rw [hpl.ev, hfl]; exact this
  by_cases hl : xs.length = N
  · unfold prjR
    split
    · rename_i x
      split
      · rename_i hN
        split
        · rename_i d hd
          -- a selector is closed: unchanged by the substitution
          have hxc : substl σ x = x := NaturalModel.SetModel.Real.substl_closed _ _
            (closedn_of_prjSel hd 0)
          unfold prjR at hr
          simp only [List.map_cons, List.map_nil, hxc, hd, if_pos hN] at hr
          rw [NaturalModel.EraseSim2.substl_proj]
          exact hr
        · exact hrun hl
      · exact hrun hl
    · exact hrun hl
  · have hl' : ¬ (xs.map (substl σ)).length = N := by simpa using hl
    rw [prjR_eq_caseS iid k kc hl' (substl σ m)] at hr
    rw [prjR_eq_caseS iid k kc hl m]
    unfold caseS at hr ⊢
    rw [dif_neg hl'] at hr
    rw [dif_neg hl, NaturalModel.SetModel.Real.substl_closed σ LBTerm.box rfl]
    exact hr

end runs

/-! ## The assembly -/

section asm

open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.EmitRec (rgtX_tv)
open NaturalModel.Struct3.RecEncGen (TV)
open Metalean Metalean.StructSemantics
open NaturalModel.Struct3.BlockKB (MR SR)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ρ : RParams} {L : List (GBlk ρ)}

/-- The erasure of `E.snoc` of a block with the projection-aware recursor erasure. -/
def EpSnocPR {ζ : Sigs} {sig : Sig} (Ep : ErParams ζ) (iid : InductiveId) {N : Nat}
    (k : Fin N → Nat) (kc : Nat) (flN : Nat → Nat → Nat) : ErParams (ζ.snoc sig) :=
  EpSnocC Ep (fun s c args => mkApps (.construct iid (flN s c) List.nil) args)
    (fun _ xs m => prjR iid k kc xs m)

/-- **A structure (a block without recursive fields whose constructors have `kc` fields), its
recursor erased to the shipped eraser's projection at field selectors and to its `case` otherwise.** -/
theorem Asm.snocPR (b : GBlk ρ) (hb : b ∈ L) (har : ∀ c i, b.ar c i = 0) (hj : ∀ c, b.j c = 0)
    (kc : Nat) (hkc : ∀ c, b.k c = kc)
    (hcl : LenvClosed ρ.lenv) (hnp : ∀ p, indIsPropAndPars ρ.lenv b.iid ≠ some (true, p))
    {E : Env b.ζ} {H : HeadSem b.ζ (MR hm hi ρ)} {Ep : ErParams b.ζ} (h : Asm hm hi L E H Ep)
    (hc : Ep.Closed) {ι : IndSig} (e : ι = b.sig) (I : Inductive b.ζ ι) (hIb : castI e I = b.I)
    (hI : InductiveWF E I) (lev : (Fin b.nl → ℕ) → ℕ) (hlev : ∀ us, b.I.level.eval us = lev us + 1)
    (law : FlatLaw b.ns b.Ns b.N b.fl) (flN : Nat → Nat → Nat)
    (hflN : ∀ s c, flN s.val c.val = (b.fl s c).val) (hpl : Plain ρ := by plain) :
    Asm hm hi L (E.snoc (.inductive I)) (H.snoc ((IndL hm hi L).sem E H I))
      (EpSnocPR Ep b.iid b.k kc flN) := by
  have := b.genv
  refine .genRE b hb h e I hIb hI lev hlev law flN hflN (erExtendsP_EpSnocC _ _ _)
    (EpSnocC_closed hc (fun _ _ _ _ h => NaturalModel.Struct3.NatI.closedn_mkApps' rfl h)
      (fun _ K xs m hxs hm => prjR_closed b.iid b.k kc K xs m hxs hm))
    (fun _ _ _ => rfl) (TV ρ b.iid b.k b.j)
    (fun us pv x t v hv => rgtX_tv hm hi har t v hv)
    (fun _ xs m σ hσ hx hm hp1 hp2 hp3 r hr =>
      prjR_sub hcl hj kc hkc hnp xs m σ hσ hx hm hp1 hp2 hp3 r hr)
    (fun _ xs vs m w hxs hmc hxv hvs hmw htv r hr =>
      prjR_ev hcl hj kc hkc hnp xs vs m w hxs hmc hxv hvs hmw htv r hr)

end asm

end NaturalModel.Struct3.ProjRec
