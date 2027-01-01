import EraseProof.Machine.Rec.EvalSN
import EraseProof.Machine.Rec.NatRecConst
import LcnfProof.PassB.Check
import Middle.ComposeK.Word.Unb.Sim
import Middle.FrontProg.Sim
import NaturalModel.Er.Gen.MachDec

/-!
# A program that keeps the recursor of numbers as a constant

The eraser at `nat := .machine` keeps `Nat.rec` as a constant with the body `natRecF`, for which the walk has no rule. `unRec` writes each application
`Nat.rec □ z s n` as the walk knows a recursor: the minor premises in two `let`s, and a fixpoint that takes the case on the number (`fixM`). The checks
run on this program.

* `NU u q`: `u` is `q` with the applications written so. **`simR`**: a value of `u` gives a related value of `q`. In both forms the recursive value is
  computed before the minor premise gets it, and the test and the predecessor are those of the run time, for numbers of all sizes.
* `unRec`: the program without the constant. `unRec_ok` gives what `simR` needs.
-/

set_option autoImplicit false

open Lean Erasure EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.Sim LcnfProof.PassB.N
open LcnfProof.LBEnv.G0.N (AxResOK RNatS_inv gS_inv)
open NaturalModel.EraseSim2 (cl_mkApps cl_getB cl_cunfoldFix cl_replicate_box csubst_lift1)
open NaturalModel.LBEvalFuel (BodiesClosed bodiesClosedB bodiesClosed_of_B)
open EraseProof.Machine.Rec

namespace NaturalModel.E4.Gen.Mach

theorem Forall₂.at {α : Type} {R : α → α → Prop} {r l : List α} (h : List.Forall₂ R r l) : ∀ (i : Nat) (b a : α), r[i]? = some b → l[i]? = some a → R b a := by
  induction h with
  | nil => nofun
  | cons h _ ih => rintro (_ | i) b a h1 h2 <;> [(cases h1; cases h2; exact h); exact ih i b a h1 h2]

/-! ## The two forms -/

/-- The name of the recursor. -/
abbrev recK : Kername := toKername ``Nat.rec

/-- **The recursor with the minor premises `z` and `s`**, whose variables count from below the binders of the fixpoint. -/
abbrev fixDs (z s : LBTerm) : List (@FixDef LBTerm) :=
  .cons ⟨.anon, .lambda .anon (casesE .anon (.bvar 0) z (.lambda .anon (.app (.app s (.bvar 0)) (.app (.bvar 3) (.bvar 0))))), 0⟩ .nil
def fixM (z s : LBTerm) : LBTerm := .fix (fixDs z s) 0

/-- The recursor under the `let`s of its minor premises. -/
abbrev letR (z s n : LBTerm) : LBTerm := .letIn .anon z (.letIn .anon (lbLift 1 0 s) (.app (fixM (.bvar 4) (.bvar 4)) (lbLift 2 0 n)))

/-- `h □ z s`. -/
abbrev app3 (h z s : LBTerm) : LBTerm := .app (.app (.app h .box) z) s

theorem app3_closed {z s : LBTerm} (hz : closedn 0 z = true) (hs : closedn 0 s = true) : closedn 0 (app3 natRecF z s) = true := by
  simp only [closedn, Bool.and_eq_true]; exact ⟨⟨⟨rfl, trivial⟩, hz⟩, hs⟩

theorem fixM_closed {z s : LBTerm} (hz : closedn 0 z = true) (hs : closedn 0 s = true) : closedn 0 (fixM z s) = true := by
  simp [fixM, casesE, app2, primN, closedn, closednD, closednB, TargetLift.closedn_mono _ 0 _ hz (Nat.zero_le _),
    TargetLift.closedn_mono _ 0 _ hs (Nat.zero_le _)]

theorem csubst_cl (u : LBTerm) {t : LBTerm} (k : Nat) (h : closedn 0 t = true) : EraseProof.csubst u k t = t := csubst_closedn u t 0 k h (Nat.zero_le _)

/-- **`u` is the program `q` without the constant.** `recr`: an application of the constant. `clo`: during the run, the recursor with values for the minor
premises. A number is a machine number `enc n` (`prim`, `limb`). -/
inductive NU (L : GlobalDeclarations) : LBTerm → LBTerm → Prop
  | box : NU L .box .box
  | bvar (i : Nat) : NU L (.bvar i) (.bvar i)
  | prim {p : PrimVal} : primNat p ≤ smallMax → NU L (.prim p) (.prim p)
  | limb {na : BinderName} {b : LBTerm} (n : Nat) : enc n = .lambda na b → NU L (.lambda na b) (.lambda na b)
  | lam {na : BinderName} {b b' : LBTerm} : notLimbs na = true → NU L b b' → NU L (.lambda na b) (.lambda na b')
  | letIn {na : BinderName} {a a' b b' : LBTerm} : NU L a a' → NU L b b' → NU L (.letIn na a b) (.letIn na a' b')
  | app {f f' a a' : LBTerm} : NU L f f' → NU L a a' → NU L (.app f a) (.app f' a')
  | const {c : Kername} : c ≠ recK → NU L (.const c) (.const c)
  | construct (i : InductiveId) (c : Nat) : NU L (.construct i c .nil) (.construct i c .nil)
  | case {i : InductiveId × Nat} {d d' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} : NU L d d' → bs.length = bs'.length →
      (∀ (j : Nat) (b b' : List BinderName × LBTerm), bs[j]? = some b → bs'[j]? = some b' → b.1 = b'.1) →
      (∀ (j : Nat) (b b' : List BinderName × LBTerm), bs[j]? = some b → bs'[j]? = some b' → NU L b.2 b'.2) → NU L (.case i d bs) (.case i d' bs')
  | proj {p : ProjectionInfo} {d d' : LBTerm} : NU L d d' → NU L (.proj p d) (.proj p d')
  | fix {ds ds' : List (@FixDef LBTerm)} {i : Nat} : ds.length = ds'.length →
      (∀ (j : Nat) (x x' : @FixDef LBTerm), ds[j]? = some x → ds'[j]? = some x' → x.principalArgIdx = x'.principalArgIdx) →
      (∀ (j : Nat) (x x' : @FixDef LBTerm), ds[j]? = some x → ds'[j]? = some x' → NU L x.body x'.body) → NU L (.fix ds i) (.fix ds' i)
  | recr {z z' s s' n n' : LBTerm} : NU L z z' → NU L s s' → NU L n n' → NU L (letR z s n) (.app (app3 (.const recK) z' s') n')
  | clo {z z' s s' : LBTerm} : closedn 0 z = true → closedn 0 s = true → closedn 0 z' = true → closedn 0 s' = true → EvM L z' z' → EvM L s' s' →
      NU L z z' → NU L s s' → NU L (fixM z s) (app3 natRecF z' s')

section
variable {L : GlobalDeclarations}

theorem NU.enc (n : Nat) : NU L (enc n) (enc n) := by
  by_cases h : n ≤ smallMax
  · rw [enc_small h]; exact .prim (by simpa [primNat] using Nat.le_trans (Nat.mod_le _ _) h)
  · rcases enc_shape n with h' | ⟨b, h'⟩
    · unfold AsmNat.enc at h'; rw [ite_eq_right h] at h'; cases h'
    · rw [h']; exact .limb n h'

/-- A machine number is related only to itself. -/
theorem NU.inv_num {n : Nat} {v w : LBTerm} (h : NU L v w) (hd : decS v = some n) : v = AsmNat.enc n ∧ w = AsmNat.enc n := by
  cases h with
  | @prim p hp =>
    have e : LBTerm.prim p = AsmNat.enc (primNat p) := by rw [enc_small hp]; exact prim_of_primNat rfl
    rw [e, decS_enc] at hd; cases hd; exact ⟨e, e⟩
  | limb m e => rw [← e, decS_enc] at hd; cases hd; exact ⟨e.symm, e.symm⟩
  | lam hn => rw [show decS _ = encLit? _ from rfl, notLimbs_encLit hn] at hd; cases hd
  | _ => cases hd

/-- **`NU` is closed under the substitution of related closed terms.** -/
theorem NU.csubst {a b : LBTerm} (ha : closedn 0 a = true) (hab : NU L a b) {p m : LBTerm} (h : NU L p m) :
    ∀ k, NU L (EraseProof.csubst a k p) (EraseProof.csubst b k m) := by
  induction h with
  | box => exact fun _ => .box
  | bvar i => intro k; simp only [EraseProof.csubst]; split <;> [exact hab; (split <;> exact .bvar _)]
  | prim hp => exact fun _ => .prim hp
  | limb n e => intro k; rw [csubst_cl _ _ (e ▸ enc_closed0 n), csubst_cl _ _ (e ▸ enc_closed0 n)]; exact .limb n e
  | lam hn _ ih => exact fun k => .lam hn (ih (k + 1))
  | letIn _ _ ih1 ih2 => exact fun k => .letIn (ih1 k) (ih2 (k + 1))
  | app _ _ ih1 ih2 => exact fun k => .app (ih1 k) (ih2 k)
  | const hc => exact fun _ => .const hc
  | construct i c => exact fun _ => .construct i c
  | case _ hl hn _ ihd ihb =>
    intro k
    refine .case (ihd k) (by rw [length_csubstB, length_csubstB, hl]) (fun j x x' hx hx' => ?_) fun j x x' hx hx' => ?_ <;>
      rw [csubstB_getElem?] at hx hx' <;> obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx <;> obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hx'
    · exact hn j y y' hy hy'
    · have := ihb j y y' hy hy' (k + y.1.length)
      rwa [show k + y'.1.length = k + y.1.length by rw [hn j y y' hy hy']]
  | proj _ ih => exact fun k => .proj (ih k)
  | fix hl hr _ ih =>
    intro k
    simp only [EraseProof.csubst]
    rw [← hl]
    refine .fix (by rw [length_csubstD, length_csubstD, hl]) (fun j x x' hx hx' => ?_) fun j x x' hx hx' => ?_ <;>
      rw [csubstD_getElem?] at hx hx' <;> obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx <;> obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hx'
    · exact hr j y y' hy hy'
    · exact ih j y y' hy hy' _
  | recr _ _ _ ihz ihs ihn =>
    intro k
    simp only [EraseProof.csubst]
    rw [csubst_closedn _ (fixM (.bvar 4) (.bvar 4)) 2 (k + 1 + 1) rfl (by omega), csubst_lbLift ha 1 _ k 0 (Nat.zero_le _),
      csubst_lbLift ha 2 _ k 0 (Nat.zero_le _)]
    exact .recr (ihz k) (ihs k) (ihn k)
  | clo h1 h2 h3 h4 h5 h6 h7 h8 => intro k; rw [csubst_cl _ _ (fixM_closed h1 h2), csubst_cl _ _ (app3_closed h3 h4)]; exact .clo h1 h2 h3 h4 h5 h6 h7 h8

theorem NU.substl : ∀ {as bs : List LBTerm}, List.Forall₂ (NU L) as bs → (∀ a ∈ as, closedn 0 a = true) →
    ∀ {p m : LBTerm}, NU L p m → NU L (EraseProof.substl as p) (EraseProof.substl bs m)
  | .nil, .nil, .nil, _, _, _, h => h
  | a :: _, _ :: _, .cons hab hr, ha, _, _, h => NU.substl hr (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (NU.csubst (ha a List.mem_cons_self) hab h 0)

theorem NU.mkApps {f f' : LBTerm} (hf : NU L f f') {as as' : List LBTerm} (h : List.Forall₂ (NU L) as as') :
    NU L (EraseProof.mkApps f as) (EraseProof.mkApps f' as') := by
  induction h generalizing f f' with
  | nil => exact hf
  | cons ha _ ih => exact ih (.app hf ha)

/-- A related spine has the same form. -/
theorem NU.spine {h : LBTerm} {as : List LBTerm} : ∀ {w : LBTerm}, NU L (EraseProof.mkApps h as) w →
    ∃ h' as', w = EraseProof.mkApps h' as' ∧ NU L h h' ∧ List.Forall₂ (NU L) as as' := by
  induction as using List.reverseRecOn with
  | nil => exact fun {w} hw => ⟨w, .nil, rfl, hw, .nil⟩
  | append_singleton init a ih =>
    intro w hw
    rw [mkApps_snoc] at hw
    cases hw with
    | app hf ha =>
      obtain ⟨h', as', rfl, h1, h2⟩ := ih hf
      exact ⟨h', as' ++ .cons _ .nil, by rw [mkApps_snoc], h1, List.rel_append h2 (.cons ha .nil)⟩

theorem NU.ctorSpine {i : InductiveId} {c : Nat} {as : List LBTerm} {w : LBTerm} (h : NU L (EraseProof.mkApps (.construct i c .nil) as) w) :
    ∃ as', w = EraseProof.mkApps (.construct i c .nil) as' ∧ List.Forall₂ (NU L) as as' := by
  obtain ⟨_, as', rfl, h1, h2⟩ := h.spine; cases h1; exact ⟨as', rfl, h2⟩

theorem NU.constSpine {c : Kername} {as : List LBTerm} {w : LBTerm} (h : NU L (EraseProof.mkApps (.const c) as) w) :
    ∃ as', w = EraseProof.mkApps (.const c) as' ∧ List.Forall₂ (NU L) as as' := by
  obtain ⟨_, as', rfl, h1, h2⟩ := h.spine; cases h1; exact ⟨as', rfl, h2⟩

/-- Related fixpoints have related bodies. The first three premises are those of `NU.fix`. -/
theorem NU.unfold {ds ds' : List (@FixDef LBTerm)} {i r : Nat} {fn : LBTerm} (hl : ds.length = ds'.length)
    (hra : ∀ (j : Nat) (x x' : @FixDef LBTerm), ds[j]? = some x → ds'[j]? = some x' → x.principalArgIdx = x'.principalArgIdx)
    (hb : ∀ (j : Nat) (x x' : @FixDef LBTerm), ds[j]? = some x → ds'[j]? = some x' → NU L x.body x'.body)
    (hc : closedn 0 (.fix ds i) = true) (hu : cunfoldFix ds i = some (r, fn)) : ∃ fn', cunfoldFix ds' i = some (r, fn') ∧ NU L fn fn' := by
  unfold cunfoldFix at hu
  obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.mp hu
  cases e
  obtain ⟨d', hd'⟩ := getElem?_of_length hl hd
  refine ⟨_, by unfold cunfoldFix; rw [hd']; simp [hra i d d' hd hd']; rfl, NU.substl ?_ (fixSubst_closed hc) (hb i d d' hd hd')⟩
  simp only [fixSubst, hl]
  induction (List.range ds'.length).reverse with
  | nil => exact .nil
  | cons i is ih => exact .cons (.fix hl hra hb) ih

/-- Arguments that decode to numbers are related only to themselves. -/
theorem NU.nums : ∀ {vs ws : List LBTerm} {xs : List Nat}, List.Forall₂ (NU L) vs ws → vs.mapM decS = some xs → ws = vs
  | _, _, _, .nil, _ => rfl
  | v :: vs, w :: ws, xs, .cons h hs, e => by
    rw [List.mapM_cons] at e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨n, h1, ns, h2, -⟩ := e
    rw [(h.inv_num h1).1, (h.inv_num h1).2, NU.nums hs h2]

theorem NU.res (r : NatRes) : NU L r.toLB r.toLB := by
  cases r with
  | nat n => exact .enc n
  | bool b => exact .construct _ _
  | dec b => exact .app (.app (.app (.construct _ _) .box) (.construct _ _)) .box

/-! ## One step of the recursor -/

/-- The sized evaluation of the machine program. -/
abbrev EvN (L : GlobalDeclarations) := LBEvalSN RNatS defaultFlags L

theorem lam_val {na : BinderName} {b w : LBTerm} {n : Nat} (h : EvN L (.lambda na b) w n) : w = .lambda na b := by cases h; rfl
theorem fix_val {ds : List (@FixDef LBTerm)} {i : Nat} {w : LBTerm} {n : Nat} (h : EvN L (.fix ds i) w n) : w = .fix ds i := by cases h; rfl

theorem lamApp_inv {na : BinderName} {b a v : LBTerm} {N : Nat} (h : EvN L (.app (.lambda na b) a) v N) :
    ∃ a' n₁ n₂, EvN L a a' n₁ ∧ EvN L (EraseProof.csubst a' 0 b) v n₂ ∧ n₁ + n₂ < N := by
  cases h with
  | beta h1 _ h2 h3 => cases lam_val h1; exact ⟨_, _, _, h2, h3, by omega⟩
  | box h1 => cases lam_val h1
  | fix' h | atom h => cases h
  | appCong h1 h => rw [lam_val h1] at h; cases h
  | fix _ h1 | fixValue _ h1 | construct _ _ h1 | axPartial h1 | axFull h1 =>
    have := congrArg headOf (lam_val h1); rw [headOf_mkApps] at this; cases this

theorem let_inv {na : BinderName} {a b v : LBTerm} {N : Nat} (h : EvN L (.letIn na a b) v N) :
    ∃ a' n₁ n₂, EvN L a a' n₁ ∧ EvN L (EraseProof.csubst a' 0 b) v n₂ ∧ n₁ + n₂ < N := by
  cases h with
  | zeta h1 h2 => exact ⟨_, _, _, h1, h2, by omega⟩
  | atom h => cases h

theorem case_inv {i : InductiveId} {d v : LBTerm} {bs : List (List BinderName × LBTerm)} {N : Nat} (h : EvN L (.case (i, 0) d bs) v N) (hl : bs.length = 2) :
    ∃ c as br m, EvM L d (mkApps (.construct i c .nil) as) ∧ bs[c]? = some br ∧ m < N ∧ EvN L (iotaRed 0 as br) v m := by
  cases h with
  | iota _ h1 _ h2 _ _ h3 => exact ⟨_, _, _, _, h1.toS, h2, by omega, h3⟩
  | iotaSing _ _ _ h => subst h; cases hl
  | atom h => cases h

/-- **The run of the fixpoint at a value `y`, taken apart**: `y` is a machine number, and the step has a smaller derivation. -/
theorem fixM_inv (hr : AxResOK L) (ht : NatTest L) {z s fn y v : LBTerm} {N : Nat} (hz : closedn 0 z = true) (hs : closedn 0 s = true)
    (hu : cunfoldFix (fixDs z s) 0 = some (0, fn)) (h1 : EvM L y y) (h2 : EvN L (.app fn y) v N) : ∃ k, decS y = some k ∧ ∃ m < N,
      EvN L (match k with | 0 => z | k + 1 => .app (.app s (enc k)) (.app (fixM z s) (enc k))) v m := by
  let S := EvSys.strict RNatS defaultFlags L rfl (NaturalModel.Tower.strictGood_RNatS hr)
  have cz := fun u k => csubst_cl u k hz
  have cs := fun u k => csubst_cl u k hs
  have cf := fun u k => csubst_cl u k (fixM_closed hz hs)
  -- an operation on `y` and a small number
  have op : ∀ {c : Kername} {o : NatOp} {j : Nat} {r : LBTerm}, lookupConst L c = some ⟨none⟩ → RNatS c = some (2, gS o) → o.ar = 2 → j ≤ smallMax →
      EvM L (.app (.app (.const c) y) (primN j)) r → ∃ k, decS y = some k ∧ r = (o.f (.cons k (.cons j .nil))).toLB := fun hb hR ha hj h => by
    obtain ⟨_, _, k1, k2, k3⟩ := Middle.FrontProg.evS_app2Ax (fun d hd => by rw [hb] at hd; cases hd; rfl) hR h
    cases S.det k1 h1
    cases S.det k2 (.prim : EvM L _ _)
    obtain ⟨k, _, hk, hj', e⟩ := Middle.FrontProg.gS_two ha k3
    cases hj'.symm.trans (Middle.FrontProg.decS_primN hj)
    exact ⟨k, hk, e⟩
  cases (show cunfoldFix _ 0 = some (0, .lambda .anon (casesE .anon (.bvar 0) z (.lambda .anon (.app (.app s (.bvar 0)) (.app (fixM z s) (.bvar 0)))))) by
      show some (0, EraseProof.csubst (fixM z s) 0 _) = _
      simp [casesE, app2, primN, EraseProof.csubst, csubstB, cz, cs]).symm.trans hu
  obtain ⟨_, _, _, h3, h4, _⟩ := lamApp_inv h2
  cases S.det h3.toS h1
  simp only [casesE, app2, primN, EraseProof.csubst, csubstB, ite_true, cz, cs, cf] at h4
  obtain ⟨_, _, _, h5, h6, _⟩ := let_inv h4
  cases S.det h5.toS h1
  simp [EraseProof.csubst, csubstB, cz, cs, cf] at h6
  obtain ⟨c, _, _, _, h7, h9, _, h10⟩ := case_inv h6 rfl
  obtain ⟨k, hk, e⟩ := op ht.1 (RNatS_of (op := opBeq) rfl) rfl (Nat.zero_le _) h7
  refine ⟨k, hk, ?_⟩
  cases k with
  | zero =>
    obtain ⟨-, rfl, rfl⟩ := EraseProof.Test.LBEval.mkApps_construct_inj (args' := .nil) (e.trans (rfl : _ = LBTerm.construct boolInd 1 .nil))
    cases h9; exact ⟨_, by omega, h10⟩
  | succ k =>
    obtain ⟨-, rfl, rfl⟩ := EraseProof.Test.LBEval.mkApps_construct_inj (args' := .nil) (e.trans (rfl : _ = LBTerm.construct boolInd 0 .nil))
    cases h9
    obtain ⟨p, _, _, h14, h15, _⟩ := lamApp_inv h10
    obtain ⟨_, hk', rfl⟩ := op ht.2.1 (RNatS_of (op := opSub) rfl) rfl (j := 1) (by decide) h14.toS
    cases hk'.symm.trans hk
    simp only [EraseProof.csubst, ite_true, cs, cf] at h15
    exact ⟨_, by omega, h15⟩
end

/-! ## The simulation -/

/-- **What the simulation needs of the declarations** `L'` without the applications of the constant and `L` with them. -/
structure EnvNU (L' L : GlobalDeclarations) : Prop where
  recr : lookupConst L recK = some ⟨some natRecF⟩
  res' : AxResOK L'
  res : AxResOK L
  test' : NatTest L'
  test : NatTest L
  closed' : BodiesClosed L'
  closed : BodiesClosed L
  ind : ∀ i, lookupInd L i = lookupInd L' i
  body : ∀ c b, lookupConst L' c = some ⟨some b⟩ → ∃ b', lookupConst L c = some ⟨some b'⟩ ∧ NU L b b'
  ax : ∀ c, lookupConst L c = some ⟨none⟩ ↔ lookupConst L' c = some ⟨none⟩

section
variable {L' L : GlobalDeclarations}

theorem EnvNU.same (E : EnvNU L' L) : (∀ i c, lookupCtor L i c = lookupCtor L' i c) ∧
    (∀ i c, ctorIsPropParsDecl L i c = ctorIsPropParsDecl L' i c) ∧ ∀ i, indIsPropAndPars L i = indIsPropAndPars L' i := by
  simp only [ctorIsPropParsDecl, indIsPropAndPars, lookupCtor, E.ind, implies_true, and_self]

/-- **The simulation**: a value of the program without the constant gives a related value of the program with it. -/
theorem simR (E : EnvNU L' L) (N : Nat) : ∀ {u v : LBTerm}, EvN L' u v N → ∀ q, NU L u q → closedn 0 u = true → closedn 0 q = true →
    ∃ w, EvM L q w ∧ NU L v w := by
  induction N using Nat.strongRecOn with
  | ind N IH =>
  intro u v h q hq hc hcq
  obtain ⟨E1, E2, E3⟩ := E.same
  let S := EvSys.strict RNatS defaultFlags L rfl (NaturalModel.Tower.strictGood_RNatS E.res)
  have idem : ∀ {t w}, EvM L t w → EvM L w w := S.idem
  have cl' : ∀ {u v n}, EvN L' u v n → closedn 0 u = true → closedn 0 v = true := fun h =>
    Middle.LBoxNat.evalS_closed E.closed' Middle.LBoxNat.rNatS_closed h.toS
  have cl : ∀ {u v}, EvM L u v → closedn 0 u = true → closedn 0 v = true := Middle.LBoxNat.evalS_closed E.closed Middle.LBoxNat.rNatS_closed
  have sub : ∀ {a b : LBTerm}, closedn 0 a = true → closedn 1 b = true → closedn 0 (EraseProof.csubst a 0 b) = true :=
    fun h1 h2 => closedn_csubst h1 _ 0 0 h2 (Nat.le_refl _)
  cases hq with
  | box => cases h; exact ⟨_, .atom rfl, .box⟩
  | bvar => cases hc
  | prim hp => cases h with
    | prim => exact ⟨_, .prim, .prim hp⟩
    | atom h => cases h
  | limb n e => cases lam_val h; exact ⟨_, .atom rfl, .limb n e⟩
  | lam h1 h2 => cases lam_val h; exact ⟨_, .atom rfl, .lam h1 h2⟩
  | fix h1 h2 h3 => cases fix_val h; exact ⟨_, .atom rfl, .fix h1 h2 h3⟩
  | construct i c => cases h with
    | atom h => exact ⟨_, .atom (by simpa only [lbAtom, E1] using h), .construct i c⟩
  | clo c1 c2 c3 c4 e1 e2 hz hs =>
    cases fix_val h
    exact ⟨_, .fixValue (argsv := .cons .box (.cons _ .nil)) rfl (.fixValue (argsv := .cons .box .nil) rfl (.fixValue (argsv := .nil) rfl (.atom rfl)
      (.atom rfl) rfl (Nat.succ_pos 2)) e1 rfl (Nat.lt_add_left 1 (Nat.lt_succ_self 1))) e2 rfl (Nat.lt_succ_self 2), .clo c1 c2 c3 c4 e1 e2 hz hs⟩
  | const hk => cases h with
    | delta h1 h2 h3 =>
      have h1' := h1.trans (congrArg some (congrArg ConstantBody.mk h2))
      obtain ⟨b, hb, hr⟩ := E.body _ _ h1'
      obtain ⟨w, e, r⟩ := IH _ (by omega) h3 _ hr (E.closed' _ _ _ h1' rfl) (E.closed _ _ _ hb rfl)
      exact ⟨w, .delta hb rfl e, r⟩
    | axConst h1 h2 h3 => exact ⟨_, .axConst ((E.ax _).2 h1) h2 h3, .const hk⟩
    | atom h => cases h
  | letIn ha hb =>
    obtain ⟨a', _, _, h1, h2, _⟩ := let_inv h
    simp only [closedn, Bool.and_eq_true] at hc hcq
    obtain ⟨w1, e1, r1⟩ := IH _ (by omega) h1 _ ha hc.1 hcq.1
    have c1 := cl' h1 hc.1
    obtain ⟨w2, e2, r2⟩ := IH _ (by omega) h2 _ (NU.csubst c1 r1 hb 0) (sub c1 hc.2) (sub (cl e1 hcq.1) hcq.2)
    exact ⟨w2, .zeta e1 e2, r2⟩
  | proj hd =>
    simp only [closedn] at hc hcq
    cases h with
    | proj _ h1 h2 h3 h4 h5 =>
      obtain ⟨w1, e1, r1⟩ := IH _ (by omega) h1 _ hd hc hcq
      obtain ⟨as', rfl, has⟩ := r1.ctorSpine
      obtain ⟨a', ha'⟩ := getElem?_of_length has.length_eq h4
      obtain ⟨w2, e2, r2⟩ := IH _ (by omega) h5 _ (Forall₂.at has _ _ _ h4 ha') ((cl_mkApps.mp (cl' h1 hc)).2 _ (List.mem_of_getElem? h4))
        ((cl_mkApps.mp (cl e1 hcq)).2 _ (List.mem_of_getElem? ha'))
      exact ⟨w2, .proj rfl e1 (by rw [E2]; exact h2) (by rw [← has.length_eq]; exact h3) ha' e2, r2⟩
    | projProp _ h1 h2 =>
      obtain ⟨w1, e1, r1⟩ := IH _ (by omega) h1 _ hd hc hcq
      cases r1
      exact ⟨_, .projProp rfl e1 (by rw [E3]; exact h2), .box⟩
    | atom h => cases h
  | case hd hl hn hb =>
    simp only [closedn, Bool.and_eq_true] at hc hcq
    cases h with
    | iota _ h1 h2 h3 h4 h5 h6 =>
      obtain ⟨w1, e1, r1⟩ := IH _ (by omega) h1 _ hd hc.1 hcq.1
      obtain ⟨as', rfl, has⟩ := r1.ctorSpine
      have c1 := (cl_mkApps.mp (cl' h1 hc.1)).2
      obtain ⟨br', hbr'⟩ := getElem?_of_length hl h3
      have h5' := h5
      rw [List.length_drop, has.length_eq, ← List.length_drop, hn _ _ _ h3 hbr'] at h5'
      obtain ⟨w2, e2, r2⟩ := IH _ (by omega) h6 _ (NU.substl (List.rel_reverse (List.forall₂_drop _ has))
        (fun a h => c1 a (List.mem_of_mem_drop (List.mem_reverse.mp h))) (hb _ _ _ h3 hbr')) (Middle.FrontProg.closedn_iotaRed c1 (cl_getB hc.2 h3) h5)
        (Middle.FrontProg.closedn_iotaRed (cl_mkApps.mp (cl e1 hcq.1)).2 (cl_getB hcq.2 hbr') h5')
      exact ⟨w2, .iota rfl e1 (by rw [E2]; exact h2) hbr' (by rw [← has.length_eq]; exact h4) h5' e2, r2⟩
    | iotaSing _ h1 h2 h3 h4 =>
      subst h3
      obtain ⟨w1, e1, r1⟩ := IH _ (by omega) h1 _ hd hc.1 hcq.1
      cases r1
      obtain ⟨⟨n', f'⟩, rfl⟩ := List.length_eq_one_iff.1 hl.symm
      cases hn 0 _ _ rfl rfl
      obtain ⟨w2, e2, r2⟩ := IH _ (by omega) h4 _ (NU.substl (List.forall₂_same.2 fun x hx => List.eq_of_mem_replicate hx ▸ .box) (cl_replicate_box _)
          (hb 0 _ _ rfl rfl))
        (closedn_substl _ _ _ (cl_replicate_box _) (by simpa using cl_getB (c := 0) hc.2 rfl))
        (closedn_substl _ _ _ (cl_replicate_box _) (by simpa using cl_getB (c := 0) hcq.2 rfl))
      exact ⟨w2, .iotaSing rfl e1 (by rw [E3]; exact h2) rfl e2, r2⟩
    | atom h => cases h
  | @app f f' a a' hf ha =>
    simp only [closedn, Bool.and_eq_true] at hc hcq
    have two : ∀ {vf va n₁ n₂}, EvN L' f vf n₁ → EvN L' a va n₂ → n₁ + n₂ < N → ∃ wf wa, EvM L f' wf ∧ EvM L a' wa ∧ NU L vf wf ∧ NU L va wa ∧
        (closedn 0 vf = true ∧ closedn 0 va = true) ∧ closedn 0 wf = true ∧ closedn 0 wa = true := fun h1 h2 _ => by
      obtain ⟨w1, e1, r1⟩ := IH _ (by omega) h1 _ hf hc.1 hcq.1
      obtain ⟨w2, e2, r2⟩ := IH _ (by omega) h2 _ ha hc.2 hcq.2
      exact ⟨w1, w2, e1, e2, r1, r2, ⟨cl' h1 hc.1, cl' h2 hc.2⟩, cl e1 hcq.1, cl e2 hcq.2⟩
    cases h with
    | box h1 h2 =>
      obtain ⟨_, _, e1, e2, r1, -⟩ := two h1 h2 (by omega)
      cases r1; exact ⟨_, .box e1 e2, .box⟩
    | beta h1 h2 h3 h4 =>
      obtain ⟨_, _, e1, e2, r1, r2, c1, c2⟩ := two h1 h3 (by omega)
      cases r1 with
      | limb n e => have := decS_enc n; rw [e, show decS _ = encLit? _ from rfl, h2] at this; cases this
      | lam hn hb =>
        obtain ⟨w3, e3, r3⟩ := IH _ (by omega) h4 _ (NU.csubst c1.2 r2 hb 0) (sub c1.2 c1.1) (sub c2.2 c2.1)
        exact ⟨w3, .beta e1 (notLimbs_encLit hn) e2 e3, r3⟩
    | fix _ h1 h2 h3 h4 =>
      obtain ⟨_, _, e1, e2, r1, r2, c1, c2⟩ := two h1 h2 (by omega)
      have k1 := cl_mkApps.mp c1.1
      obtain ⟨_, as', rfl, hh, has⟩ := r1.spine
      cases hh with
      | fix hl hra hb =>
        obtain ⟨fn', hu, hfn⟩ := NU.unfold hl hra hb k1.1 h3
        have k2 := cl_mkApps.mp c2.1
        obtain ⟨w3, e3, r3⟩ := IH _ (by omega) h4 _ (.app (hfn.mkApps has) r2)
          (Bool.and_eq_true_iff.2 ⟨cl_mkApps.mpr ⟨cl_cunfoldFix k1.1 h3, k1.2⟩, c1.2⟩)
          (Bool.and_eq_true_iff.2 ⟨cl_mkApps.mpr ⟨cl_cunfoldFix k2.1 hu, k2.2⟩, c2.2⟩)
        exact ⟨w3, .fix rfl e1 e2 (by rw [← has.length_eq]; exact hu) e3, r3⟩
      | clo d1 d2 d3 d4 e3 e4 hz hs =>
        cases has with
        | cons => simp [cunfoldFix] at h3
        | nil =>
        have hv := (EvSys.strict RNatS defaultFlags L' rfl (NaturalModel.Tower.strictGood_RNatS E.res')).idem h2.toS
        obtain ⟨k, hk, _, hm, h5⟩ := fixM_inv E.res' E.test' d1 d2 h3 hv h4
        obtain ⟨rfl, rfl⟩ := r2.inv_num hk
        have H : Pipeline.Spec.CasesEnvS defaultFlags L := ⟨rfl, E.test.1, E.test.2.1, E.test.2.2⟩
        have fin : ∀ {w}, EvM L (.app (app3 natRecF _ _) a') w → EvM L (.app f' a') w :=
          EraseProof.Machine.evalS_mkApps_head (fun x hx => S.det hx (idem e1) ▸ e1) (.cons a' .nil) _
        cases k with
        | zero =>
          obtain ⟨w, e5, r5⟩ := IH _ (by omega) h5 _ hz d1 d3
          exact ⟨w, fin (evalS_natRecF_zero H (.atom rfl) e3 e4 rfl d3 d4 e2 e5), r5⟩
        | succ k =>
          have ck := enc_closed0 k
          obtain ⟨w, e5, r5⟩ := IH _ (by omega) h5 _ (.app (.app hs (.enc k)) (.app r1 (.enc k)))
            (by simp only [closedn, Bool.and_eq_true]; exact ⟨⟨d2, ck⟩, fixM_closed d1 d2, ck⟩)
            (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨d4, ck⟩, Bool.and_eq_true_iff.2 ⟨app3_closed d3 d4, ck⟩⟩)
          exact ⟨w, fin (evalS_natRecF_succ H (.atom rfl) e3 e4 rfl d3 d4 e2 e5), r5⟩
    | fixValue _ h1 h2 h3 h4 =>
      obtain ⟨_, _, e1, e2, r1, r2, c1, -⟩ := two h1 h2 (by omega)
      obtain ⟨_, as', rfl, hh, has⟩ := id r1 |>.spine
      cases hh with
      | fix hl hra hb =>
        obtain ⟨_, hu, -⟩ := NU.unfold hl hra hb (cl_mkApps.mp c1.1).1 h3
        exact ⟨_, .fixValue rfl e1 e2 hu (by rw [← has.length_eq]; exact h4), .app r1 r2⟩
      | clo => simp [cunfoldFix] at h3; omega
    | fix' h | atom h => cases h
    | construct _ h1 h2 h3 h4 =>
      obtain ⟨_, _, e1, e2, r1, r2, -⟩ := two h2 h4 (by omega)
      obtain ⟨as', rfl, has⟩ := id r1 |>.ctorSpine
      exact ⟨_, .construct rfl (by rw [E1]; exact h1) e1 (by rw [← has.length_eq]; exact h3) e2, .app r1 r2⟩
    | appCong h1 h2 => exact absurd ((Middle.Word.evalS_shape h1.toS).symm.trans h2) (by decide)
    | axPartial h1 h2 h3 h4 h5 =>
      obtain ⟨_, _, e1, e2, r1, r2, -⟩ := two h1 h5 (by omega)
      obtain ⟨as', rfl, has⟩ := r1.constSpine
      exact ⟨_, .axPartial e1 ((E.ax _).2 h2) h3 (by rw [← has.length_eq]; exact h4) e2, NU.mkApps (.const (by rintro rfl; cases h3)) (List.rel_append has (.cons r2 .nil))⟩
    | axFull h1 h2 h3 h4 h5 h6 =>
      obtain ⟨_, _, e1, e2, r1, r2, -⟩ := two h1 h5 (by omega)
      obtain ⟨as', rfl, has⟩ := r1.constSpine
      obtain ⟨op, -, -, rfl⟩ := RNatS_inv h3
      obtain ⟨xs, hx, -, rfl⟩ := gS_inv h6
      exact ⟨_, .axFull e1 ((E.ax _).2 h2) h3 (by rw [← has.length_eq]; exact h4) e2
        ((congrArg (gS op) (NU.nums (List.rel_append has (.cons r2 .nil)) hx)).trans h6), .res _⟩
  | @recr z z' s s' n n' hz hs hn =>
    obtain ⟨z₁, _, _, h1, h2, _⟩ := let_inv h
    simp only [closedn, Bool.and_eq_true] at hcq hc
    obtain ⟨⟨⟨⟨-, qz⟩, qs⟩, qn⟩, cz, cs, -, cn⟩ := And.intro hcq hc
    have cs := TargetLift.closedn_of_lbLift 1 _ 0 0 cs (Nat.le_refl _)
    have cn := TargetLift.closedn_of_lbLift 2 _ 0 0 cn (Nat.le_refl _)
    simp only [EraseProof.csubst, csubst_lift1] at h2
    obtain ⟨s₁, _, _, h3, h4, _⟩ := let_inv h2
    have cz₁ := cl' h1 cz
    have cs₁ := cl' h3 cs
    obtain ⟨w1, e1, r1⟩ := IH _ (by omega) h1 _ hz cz qz
    obtain ⟨w2, e2, r2⟩ := IH _ (by omega) h3 _ hs cs qs
    rw [TargetLift.lbLift_closedn 2 _ 0 cn, show EraseProof.csubst s₁ 0 (.app (EraseProof.csubst z₁ (0 + 1) (fixM (.bvar 4) (.bvar 4)))
      (EraseProof.csubst z₁ (0 + 1) n)) = .app (fixM z₁ s₁) n by
        simp [fixM, casesE, app2, primN, EraseProof.csubst, csubstB, csubstD, csubst_cl _ _ cz₁, csubst_cl _ _ cn]] at h4
    obtain ⟨w, e, r⟩ := IH _ (by omega) h4 _ (.app (.clo cz₁ cs₁ (cl e1 qz) (cl e2 qs) (idem e1) (idem e2) r1 r2) hn)
      (Bool.and_eq_true_iff.2 ⟨fixM_closed cz₁ cs₁, cn⟩) (Bool.and_eq_true_iff.2 ⟨app3_closed (cl e1 qz) (cl e2 qs), qn⟩)
    exact ⟨w, evalS_natRecConst_of E.recr (.atom rfl) e1 e2 (.atom rfl) (idem e1) (idem e2) e, r⟩
end

/-! ## The program without the constant -/

/-- A function with proofs on the elements of a list. -/
def mapR {α : Type} {R : α → α → Prop} (f : (a : α) → Option {b : α // R b a}) : (l : List α) → Option {r : List α // List.Forall₂ R r l}
  | .nil => some ⟨.nil, .nil⟩
  | a :: l => do let b ← f a; let r ← mapR f l; return ⟨b.1 :: r.1, .cons b.2 r.2⟩

/-- The parts of an application of the constant. -/
def recArgs? (q : LBTerm) : Option {p : LBTerm × LBTerm × LBTerm // q = .app (app3 (.const recK) p.1 p.2.1) p.2.2} :=
  match q with
  | .app (.app (.app (.app (.const c) .box) z) s) n => if h : c = recK then some ⟨(z, s, n), by rw [h]⟩ else none
  | _ => none

/-- **The term with the applications of the constant written as a recursor**, with its proof. The number bounds the depth. -/
def unR? (L : GlobalDeclarations) : Nat → (q : LBTerm) → Option {u : LBTerm // NU L u q}
  | 0, _ => none
  | f + 1, q => match recArgs? q with
    | some ⟨(z, s, n), e⟩ => do let a ← unR? L f z; let b ← unR? L f s; let c ← unR? L f n; return ⟨letR a.1 b.1 c.1, by rw [e]; exact .recr a.2 b.2 c.2⟩
    | none => match q with
      | .box => some ⟨_, .box⟩
      | .bvar i => some ⟨_, .bvar i⟩
      | .fvar _ => none
      | .lambda na b => if h : notLimbs na = true then (unR? L f b).map fun u => ⟨_, .lam h u.2⟩ else none
      | .letIn na a b => do let u ← unR? L f a; let v ← unR? L f b; return ⟨_, .letIn (na := na) u.2 v.2⟩
      | .app a b => do let u ← unR? L f a; let v ← unR? L f b; return ⟨_, .app u.2 v.2⟩
      | .const c => if h : c ≠ recK then some ⟨_, .const h⟩ else none
      | .construct i c .nil => some ⟨_, .construct i c⟩
      | .construct _ _ (_ :: _) => none
      | .case i d bs => do
        let u ← unR? L f d
        let r ← mapR (R := fun b a => b.1 = a.1 ∧ NU L b.2 a.2) (fun b => (unR? L f b.2).map fun u => ⟨(b.1, u.1), rfl, u.2⟩) bs
        return ⟨_, .case (i := i) u.2 r.2.length_eq (fun j b a h h' => (Forall₂.at r.2 j b a h h').1) fun j b a h h' => (Forall₂.at r.2 j b a h h').2⟩
      | .proj p d => (unR? L f d).map fun u => ⟨_, .proj (p := p) u.2⟩
      | .fix ds i => do
        let r ← mapR (R := fun b a => b.principalArgIdx = a.principalArgIdx ∧ NU L b.body a.body)
          (fun d => (unR? L f d.body).map fun u => ⟨⟨d.name, u.1, d.principalArgIdx⟩, rfl, u.2⟩) ds
        return ⟨_, .fix (i := i) r.2.length_eq (fun j b a h h' => (Forall₂.at r.2 j b a h h').1) fun j b a h h' => (Forall₂.at r.2 j b a h h').2⟩
      | .prim p => if h : primNat p ≤ smallMax then some ⟨_, .prim h⟩ else none

/-- `unR?`, or a term that is not closed. -/
def unT (L : GlobalDeclarations) (q : LBTerm) : LBTerm := (unR? L decFuel q).elim (.bvar 0) (·.1)

theorem unT_ok {L : GlobalDeclarations} {q : LBTerm} (h : closedn 0 (unT L q) = true) : NU L (unT L q) q := by
  unfold unT at h ⊢
  cases e : unR? L decFuel q with
  | none => rw [e] at h; cases h
  | some u => exact u.2

def unD (L : GlobalDeclarations) (e : Kername × GlobalDecl) : Kername × GlobalDecl :=
  (e.1, match e.2 with | .constantDecl ⟨some b⟩ => .constantDecl ⟨some (unT L b)⟩ | d => d)

theorem find_unD (L₀ L : GlobalDeclarations) (c : Kername) : (L.map (unD L₀)).find? (·.1 == c) = (L.find? (·.1 == c)).map (unD L₀) := List.find?_map ..

/-- **The program on which the checks of the class run**: `q` without the applications of the constant, or `q` itself if it does not declare the constant
with the body of the eraser, or a check for `simR` fails. -/
def unRec (q : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  let r := (q.1.map (unD q.1), unT q.1 q.2)
  if ((lookupConst q.1 recK).any fun c => c.cst_body.any (LcnfProof.PassB.tEq · natRecF)) && axResOKB r.1 && axResOKB q.1 && (natTest? r.1).isSome &&
    (natTest? q.1).isSome && bodiesClosedB r.1 && bodiesClosedB q.1 && closedn 0 r.2 && closedn 0 q.2 then r else q

theorem unRec_ok (q : GlobalDeclarations × LBTerm) : unRec q = q ∨
    EnvNU (unRec q).1 q.1 ∧ NU q.1 (unRec q).2 q.2 ∧ closedn 0 (unRec q).2 = true ∧ closedn 0 q.2 = true := by
  simp only [unRec]
  split
  case isFalse => exact .inl rfl
  rename_i h
  simp only [Bool.and_eq_true, Option.any_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_⟩, h0, b, rfl, hb⟩, h1⟩, h2⟩, t', -⟩, t, -⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine .inr ⟨⟨by rw [h0, LcnfProof.PassB.tEq_sound _ _ hb], axResOK_of_B h1, axResOK_of_B h2, t'.down, t.down, bodiesClosed_of_B h3, bodiesClosed_of_B h4,
    fun i => ?_, fun c b hl => ?_, fun c => ?_⟩, unT_ok h5, h5, h6⟩
  · unfold lookupInd; rw [find_unD]; rcases q.1.find? _ with _ | ⟨_, ⟨⟨_ | _⟩⟩ | _⟩ <;> rfl
  · have hc := bodiesClosed_of_B h3 c _ b hl rfl
    unfold lookupConst at hl ⊢
    rw [find_unD] at hl
    rcases e : q.1.find? _ with _ | ⟨_, ⟨⟨_ | _⟩⟩ | _⟩ <;> rw [e] at hl <;> cases hl
    exact ⟨_, rfl, unT_ok hc⟩
  · unfold lookupConst; rw [find_unD]; rcases q.1.find? _ with _ | ⟨_, ⟨⟨_ | _⟩⟩ | _⟩ <;> simp [unD]

end NaturalModel.E4.Gen.Mach
