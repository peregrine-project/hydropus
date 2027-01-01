import NaturalModel.Struct3.EmitNegRec
import NaturalModel.EraseSim3.CasesOnEval
import NaturalModel.EraseSim4.TypedCases
import NaturalModel.AsmCtorLB

set_option autoImplicit false

/-!
# A recursor erasure as the shipped erasure of `casesOn`: `case` with the minor premises' λs stripped

For a block without recursive fields, `caseS iid k xs m` erases the recursor to a λ□ `case` on the
major premise `m` whose branch for the constructor `c` is the erased minor premise `xs[c]` with its
`k c` field λs (anonymous, as `erS` makes them) stripped, or the minor premise applied
to the fields when it is not `k c` λs (`stripN`). This is the shipped erasure's branch at a recognized
`casesOn` (`visitAlt`, `lambdaOrIntroToArity`), so with `T.casesOn` unfolded by its definition the
two erasures agree up to binder names.
-/

namespace NaturalModel.Struct3.CaseStrip

open EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev Plain)
open NaturalModel.EraseSim3 (lams lams_succ closedn_lams substlK)

/-- Strip `k` anonymous λs. -/
def stripL : Nat → LBTerm → Option LBTerm
  | 0, b => some b
  | n + 1, .lambda .anon b => stripL n b
  | _ + 1, _ => none

/-- `#(k-1), …, #0`. -/
abbrev bvarsK (k : Nat) : List LBTerm := NaturalModel.EraseSim4.fieldVars k

/-- The branch for a minor premise `x` of a constructor with `k` fields. -/
def stripN (k : Nat) (x : LBTerm) : LBTerm :=
  match stripL k x with
  | some b => b
  | none => mkApps (lbLift k 0 x) (bvarsK k)

/-- **The recursor erasure**: a `case` on the major premise with the stripped minor premises. -/
def caseS (iid : InductiveId) {N : Nat} (k : Fin N → Nat) (xs : List LBTerm) (m : LBTerm) : LBTerm :=
  if h : xs.length = N then
    .case (iid, 0) m (List.ofFn fun c : Fin N =>
      (List.replicate (k c) BinderName.anon, stripN (k c) (xs.get ⟨c.val, h ▸ c.isLt⟩)))
  else .box

theorem stripL_some : ∀ (k : Nat) (x b : LBTerm), stripL k x = some b → x = lams k b
  | 0, x, b, h => by simp only [stripL, Option.some.injEq] at h; subst h; rfl
  | k + 1, x, b, h => by
    cases x with
    | lambda na y =>
      cases na with
      | anon => rw [lams_succ, stripL_some k y b h]
      | named _ => simp [stripL] at h
    | _ => simp [stripL] at h

theorem closedn_bvarsK (k K : Nat) : ∀ a ∈ bvarsK k, closedn (K + k) a = true := by
  intro a ha
  simp only [NaturalModel.EraseSim4.fieldVars, List.mem_map, List.mem_range] at ha
  obtain ⟨q, hq, rfl⟩ := ha
  simp [closedn]
  omega

theorem closedn_stripN (k K : Nat) (x : LBTerm) (hx : closedn K x = true) :
    closedn (K + k) (stripN k x) = true := by
  unfold stripN
  split
  · rename_i b hb
    have := stripL_some k x b hb
    subst this
    rw [closedn_lams] at hx
    exact hx
  · refine NaturalModel.Struct3.NatI.closedn_mkApps' ?_ (closedn_bvarsK k K)
    exact TargetLift.closedn_lbLift k x K 0 hx (Nat.zero_le K)

theorem closednB_of_forall (k : Nat) : ∀ brs : List (List BinderName × LBTerm),
    (∀ br ∈ brs, closedn (k + br.1.length) br.2 = true) → closednB k brs = true
  | [], _ => rfl
  | (ns, b) :: brs, h => by
    simp only [closednB, Bool.and_eq_true]
    exact ⟨h _ List.mem_cons_self, closednB_of_forall k brs fun br hb => h br (List.mem_cons_of_mem _ hb)⟩

theorem closedn_caseS (iid : InductiveId) {N : Nat} (k : Fin N → Nat) (K : Nat) (xs : List LBTerm)
    (m : LBTerm) (hxs : ∀ x ∈ xs, closedn K x = true) (hm : closedn K m = true) :
    closedn K (caseS iid k xs m) = true := by
  unfold caseS
  split
  · rename_i h
    simp only [closedn, hm, Bool.true_and]
    refine closednB_of_forall K _ fun br hb => ?_
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hb
    simp only [List.length_replicate]
    exact closedn_stripN _ _ _ (hxs _ (List.get_mem _ _))
  · rfl

/-! ## The runs: every value of `recGPI`'s application is a value of `caseS` -/

section hev

variable {ρ : RParams} {iid : InductiveId} {N : Nat} {k j : Fin N → Nat}

open NaturalModel.Struct3.SK.GP (recGPI GEnvC ctorIsProp_GX)
open NaturalModel.Struct3.RecEncGen (TV ev_mkApps_congr)
open NaturalModel.Struct3 (Val)

theorem substl_strip_fallback {x : LBTerm} (hx : closedn 0 x = true) (ws : List LBTerm)
    (hws : ∀ w ∈ ws, closedn 0 w = true) :
    substl ws.reverse (mkApps (lbLift ws.length 0 x) (bvarsK ws.length)) = mkApps x ws := by
  rw [NaturalModel.Asm.substl_mkApps]
  rw [TargetLift.lbLift_closedn _ x 0 hx, NaturalModel.SetModel.Real.substl_closed _ _ hx]
  congr 1
  have := NaturalModel.EraseSim4.substl_fieldVars (ys := ws) (σ₀ := List.nil) rfl
    (by simpa using fun t ht => hws t ht)
  simpa using this

theorem forall2_eval_eq {fl : WcbvFlags} {lenv : GlobalDeclarations} :
    ∀ {as vs : List LBTerm}, List.Forall₂ (fun a v => LBEval fl lenv a v) as vs →
    (∀ a ∈ as, ∀ v, LBEval fl lenv a v → v = a) → vs = as
  | [], [], .nil, _ => rfl
  | a :: _, v :: _, .cons h hr, hf => by
    rw [hf a List.mem_cons_self v h,
      forall2_eval_eq hr (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha'))]

theorem final_of_val {v : LBTerm} (h : Val ρ v) : ∀ w, Ev ρ v w → w = v := h.1.2

/-- **Every value of `recGPI`'s application is a value of `caseS`**, for a block without recursive
fields, at closed minor premises with values and a major premise whose value is a tree. -/
theorem ev_caseS [hρ : GEnvC ρ iid N (fun c => k c + j c)] (hcl : LenvClosed ρ.lenv)
    (hj : ∀ c, j c = 0) {ar : (c : Fin N) → Fin (j c) → Nat} {xs vs : Fin N → LBTerm} {m w : LBTerm}
    (hxsc : ∀ i, closedn 0 (xs i) = true) (hxs : ∀ i, Ev ρ (xs i) (vs i)) (hvs : ∀ i, Val ρ (vs i))
    (hw : Ev ρ m w) (htv : TV ρ iid k j w) {r : LBTerm}
    (h : Ev ρ (mkApps (.app (recGPI iid N k j ar) m) (List.ofFn xs)) r)
    (hpl : Plain ρ := by plain) :
    Ev ρ (caseS iid k (List.ofFn xs) m) r := by
  obtain @⟨fl, lenv, pV, nV, sys⟩ := ρ
  obtain rfl : sys = EvSys.lb _ _ := hpl
  let ρ : RParams := ⟨fl, lenv, pV, nV⟩
  have hfl : ρ.fl.with_constructor_as_block = false := by rw [hρ.h.fl]; rfl
  obtain ⟨hwc, hwf⟩ := htv.closed_final
  cases htv with
  | mk c ws rs hws hrs =>
    have hrsc : ∀ i, closedn 0 (rs i) = true := fun i => (hrs i).closed_final.1
    have h1 := RecEncCert.recGP_inv c (fun i => (hws i).1) hrsc hw hwf.1 xs vs hxs
      (fun i => (hvs i).2) (fun i => (hvs i).1.1) h
    have hrs0 : List.ofFn rs = [] := List.eq_nil_of_length_eq_zero (by simp [hj c])
    have hih0 : List.ofFn (SK.GP.ihValPI iid N k j ar c rs vs) = [] :=
      List.eq_nil_of_length_eq_zero (by simp [hj c])
    rw [hrs0, hih0, List.append_nil, List.append_nil] at h1
    rw [hrs0, List.append_nil] at hw hwf
    obtain ⟨_, hcp⟩ := ctorIsProp_GX (ρ := ρ) (iid := iid) (k := fun c => k c + j c) c
    unfold caseS
    rw [dite_eq_left_of_eq_true (by simp)]
    refine LBEval.iota hfl hw hcp (br := (List.replicate (k c) BinderName.anon,
      stripN (k c) ((List.ofFn xs).get ⟨c.val, by simp⟩))) (by simp) (by simp [hj c])
      (by simp) ?_
    rw [iotaRed, List.drop_zero]
    show Ev ρ (substl (List.ofFn ws).reverse (stripN (k c) ((List.ofFn xs).get ⟨c.val, by simp⟩))) r
    have hxc : (List.ofFn xs).get ⟨c.val, by simp⟩ = xs c := by simp
    rw [hxc]
    have hwsc : ∀ a ∈ List.ofFn ws, closedn 0 a = true := by
      intro a ha; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact (hws i).1
    have hwsf : ∀ a ∈ List.ofFn ws, ∀ v, Ev ρ a v → v = a := by
      intro a ha; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact (hws i).2.2
    have hlen : (List.ofFn ws).length = k c := by simp
    cases hs : stripL (k c) (xs c) with
    | none =>
      simp only [stripN, hs]
      have := substl_strip_fallback (hxsc c) (List.ofFn ws) hwsc
      rw [hlen] at this
      rw [this]
      refine ev_mkApps_congr (List.forall₂_same.mpr fun a _ w hw => hw) (fun w' hw' => ?_) h1
      obtain rfl := final_of_val (hvs c) w' hw'
      exact hxs c
    | some b =>
      simp only [stripN, hs]
      have hx := stripL_some (k c) (xs c) b hs
      rcases Nat.eq_zero_or_pos (k c) with h0 | hpos
      · have hws0 : List.ofFn ws = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, h0])
        rw [hws0] at h1 ⊢
        have hb : xs c = b := by rw [hx, h0]; rfl
        simp only [List.reverse_nil, substl, List.foldl_nil, ← hb]
        obtain rfl := final_of_val (hvs c) r h1
        exact hxs c
      · obtain ⟨k', hk'⟩ : ∃ k', k c = k' + 1 := ⟨k c - 1, by omega⟩
        have hlam : Ev ρ (xs c) (xs c) := by rw [hx, hk', lams_succ]; exact .atom rfl
        have hvx : vs c = xs c := Test.LBEval.deterministic (hxs c) hlam
        rw [hvx, hx] at h1
        have h1' : Ev ρ (mkApps (lams (List.ofFn ws).length b) (List.ofFn ws)) r := by
          rw [hlen]; exact h1
        obtain ⟨n, hn⟩ := NaturalModel.EraseSim2.lbevalN_of_lbeval hfl h1'
        have hbc : closedn (List.ofFn ws).length b = true := by
          have := hxsc c
          rw [hx, closedn_lams] at this
          simpa [hlen] using this
        have hne : List.ofFn ws ≠ [] := by
          intro h0; have := congrArg List.length h0; rw [hlen, hk'] at this; simp at this
        obtain ⟨vs', i', _, hf2, hsub⟩ := NaturalModel.EraseSim3.lbevalN_mkApps_lams_args hcl hfl
          (List.ofFn ws) b r n hwsc hbc hne hn
        have hvs' : vs' = List.ofFn ws := forall2_eval_eq hf2 hwsf
        rw [hvs'] at hsub
        exact hsub.toEval

end hev

/-! ## Closing substitutions: the branch-wise transport -/

section subst

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

theorem stripL_lams : ∀ (k : Nat) (b : LBTerm), stripL k (lams k b) = some b
  | 0, _ => rfl
  | k + 1, b => by rw [lams_succ]; exact stripL_lams k b

theorem substlK_bvar_lt (k : Nat) : ∀ (σ : List LBTerm) (i : Nat), i < k → substlK k σ (.bvar i) = .bvar i
  | [], _, _ => rfl
  | t :: σ, i, hi => by
    show substlK k σ (csubst t k (.bvar i)) = _
    simp only [csubst]
    rw [if_neg (by omega), if_neg (by omega)]
    exact substlK_bvar_lt k σ i hi

theorem substlK_bvarsK (k : Nat) (σ : List LBTerm) : (bvarsK k).map (substlK k σ) = bvarsK k := by
  simp only [NaturalModel.EraseSim4.fieldVars, List.map_map]
  apply List.map_congr_left
  intro q hq
  simp only [Function.comp_apply]
  exact substlK_bvar_lt k σ _ (by simp at hq; omega)

/-- **A branch under a closing substitution**: every value of the stripped branch of the
substituted minor premise is a value of the substituted branch. The two are equal unless the
minor premise becomes `k` λs only by the substitution; then they differ by β at the fields. -/
theorem branch_transport {σ : List LBTerm} (hσ : ∀ u ∈ σ, closedn 0 u = true) {k : Nat} {x : LBTerm}
    (hx : closedn σ.length x = true) (args : List LBTerm)
    (hargs : ∀ a ∈ args, closedn 0 a = true ∧ LBEval fl lenv a a) (hlen : args.length = k) {r : LBTerm}
    (h : LBEval fl lenv (substl args.reverse (stripN k (substl σ x))) r) :
    LBEval fl lenv (substl args.reverse (substlK k σ (stripN k x))) r := by
  cases hs : stripL k x with
  | some b =>
    have hx' := stripL_some k x b hs
    have e1 : stripN k x = b := by simp [stripN, hs]
    have e2 : stripN k (substl σ x) = substlK k σ b := by
      rw [hx', NaturalModel.EraseSim4.substl_lams']; simp [stripN, stripL_lams]
    rw [e1]; rw [e2] at h; exact h
  | none =>
    have eR : substlK k σ (stripN k x) = mkApps (lbLift k 0 (substl σ x)) (bvarsK k) := by
      simp only [stripN, hs]
      rw [NaturalModel.EraseSim4.substlK_mkApps', NaturalModel.EraseSim3.substlK_lift k σ x hσ,
        substlK_bvarsK]
    rw [eR]
    cases hs' : stripL k (substl σ x) with
    | none =>
      have e : stripN k (substl σ x) = mkApps (lbLift k 0 (substl σ x)) (bvarsK k) := by
        simp [stripN, hs']
      rw [e] at h; exact h
    | some b' =>
      have hx'' := stripL_some k _ b' hs'
      have e : stripN k (substl σ x) = b' := by simp [stripN, hs']
      rw [e] at h
      have hxc : closedn 0 (substl σ x) = true :=
        TargetLift.closedn_substl σ x 0 hσ (by simpa using hx)
      subst hlen
      rw [substl_strip_fallback hxc args (fun a ha => (hargs a ha).1), hx'']
      exact SubEnc.lbeval_lamsNApp (List.replicate args.length BinderName.anon) args b' r
        (by simp) hargs h

theorem closedn_mkApps_inv {K : Nat} : ∀ (as : List LBTerm) (f : LBTerm),
    closedn K (mkApps f as) = true → closedn K f = true ∧ ∀ a ∈ as, closedn K a = true
  | [], f, h => ⟨h, fun _ h => nomatch h⟩
  | a :: as, f, h => by
    obtain ⟨h1, h2⟩ := closedn_mkApps_inv as (.app f a) h
    simp only [closedn, Bool.and_eq_true] at h1
    refine ⟨h1.1, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h1.2
    · exact h2 b hb

theorem substlB_eq : ∀ (σ : List LBTerm) (brs : List (List BinderName × LBTerm)),
    NaturalModel.EraseSim2.substlB σ brs = brs.map fun br => (br.1, substlK br.1.length σ br.2)
  | [], brs => by simp [NaturalModel.EraseSim2.substlB, substlK]
  | t :: σ, brs => by
    have hc : ∀ (bs : List (List BinderName × LBTerm)),
        csubstB t 0 bs = bs.map fun br => (br.1, csubst t br.1.length br.2) := by
      intro bs
      induction bs with
      | nil => rfl
      | cons br bs ih => obtain ⟨ns, b⟩ := br; simp [csubstB, ih]
    show NaturalModel.EraseSim2.substlB σ (csubstB t 0 brs) = _
    rw [hc, substlB_eq σ, List.map_map]
    rfl

/-- **The substitution condition on runs for `caseS`.** -/
theorem caseS_subE (hcl : LenvClosed lenv) (iid : InductiveId) {N : Nat} (k : Fin N → Nat)
    (xs : List LBTerm) (m : LBTerm) {σ : List LBTerm} (hσ : ∀ u ∈ σ, closedn 0 u = true)
    (hxs : ∀ x ∈ xs, closedn σ.length x = true) (hm : closedn σ.length m = true)
    (hnp : ∀ p, indIsPropAndPars lenv iid ≠ some (true, p)) {r : LBTerm}
    (h : LBEval defaultFlags lenv (caseS iid k (xs.map (substl σ)) (substl σ m)) r) :
    LBEval defaultFlags lenv (substl σ (caseS iid k xs m)) r := by
  unfold caseS at h ⊢
  by_cases hl : xs.length = N
  · rw [dite_eq_left_of_eq_true (by simpa using hl)] at h
    rw [dite_eq_left_of_eq_true (by simpa using hl), NaturalModel.EraseSim2.substl_case, substlB_eq,
      List.map_ofFn]
    have hmc : closedn 0 (substl σ m) = true := TargetLift.closedn_substl σ m 0 hσ (by simpa using hm)
    cases h with
    | @iota _ _ c args _ cdecl _ br _ hfl' hd hcp hbr hlen1 hlen2 hr =>
      have hvc := NaturalModel.EraseSim2.LBEval.closed hcl rfl hd hmc
      have hargs : ∀ a ∈ args, closedn 0 a = true ∧ LBEval defaultFlags lenv a a :=
        fun a ha => ⟨(closedn_mkApps_inv args _ hvc).2 a ha,
          EraseProof.RecEval.construct_args_self hd rfl a ha⟩
      simp only [List.getElem?_ofFn] at hbr
      obtain ⟨hcN, hbr⟩ : ∃ hcN : c < N, _ := by
        by_cases hcN : c < N
        · exact ⟨hcN, by simpa [hcN] using hbr⟩
        · simp [hcN] at hbr
      subst hbr
      refine LBEval.iota hfl' hd hcp (br := (List.replicate (k ⟨c, hcN⟩) BinderName.anon,
        substlK (k ⟨c, hcN⟩) σ (stripN (k ⟨c, hcN⟩) (xs.get ⟨c, hl ▸ hcN⟩))))
        (by simp [List.getElem?_ofFn, hcN]) hlen1 (by simpa using hlen2) ?_
      rw [iotaRed] at hr ⊢
      rw [List.drop_zero] at hr ⊢
      have hxget : (List.map (substl σ) xs).get ⟨c, by simpa [hl] using hcN⟩ = substl σ (xs.get ⟨c, hl ▸ hcN⟩) := by
        simp
      simp only [hxget] at hr
      exact branch_transport hσ (hxs _ (List.get_mem _ _)) args hargs
        (by simpa using hlen2) hr
    | iotaBlock hfl' => cases hfl'
    | iotaSing _ _ hip => exact absurd hip (hnp _)
    | atom ha => simp [lbAtom] at ha
  · rw [dif_neg (by simpa using hl)] at h
    rw [dif_neg hl, NaturalModel.SetModel.Real.substl_closed _ _ rfl]
    exact h

end subst

/-! ## The assembly: a block without recursive fields with the stripping `case` encoding -/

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

/-- The erasure of `E.snoc` of a block with the stripping `case` encoding of its recursor. -/
def EpSnocCS {ζ : Sigs} {sig : Sig} (Ep : ErParams ζ) (iid : InductiveId) {N : Nat}
    (k : Fin N → Nat) (flN : Nat → Nat → Nat) : ErParams (ζ.snoc sig) :=
  EpSnocC Ep (fun s c args => mkApps (.construct iid (flN s c) List.nil) args)
    (fun _ xs m => caseS iid k xs m)

/-- **A block without recursive fields, its recursor erased as the shipped eraser's `casesOn`.** -/
theorem Asm.snocCS (b : GBlk ρ) (hb : b ∈ L) (har : ∀ c i, b.ar c i = 0) (hj : ∀ c, b.j c = 0)
    (hcl : LenvClosed ρ.lenv) (hnp : ∀ p, indIsPropAndPars ρ.lenv b.iid ≠ some (true, p))
    {E : Env b.ζ} {H : HeadSem b.ζ (MR hm hi ρ)} {Ep : ErParams b.ζ} (h : Asm hm hi L E H Ep)
    (hc : Ep.Closed) {ι : IndSig} (e : ι = b.sig) (I : Inductive b.ζ ι) (hIb : castI e I = b.I)
    (hI : InductiveWF E I) (lev : (Fin b.nl → ℕ) → ℕ) (hlev : ∀ us, b.I.level.eval us = lev us + 1)
    (law : FlatLaw b.ns b.Ns b.N b.fl) (flN : Nat → Nat → Nat)
    (hflN : ∀ s c, flN s.val c.val = (b.fl s c).val) (hpl : Plain ρ := by plain) :
    Asm hm hi L (E.snoc (.inductive I)) (H.snoc ((IndL hm hi L).sem E H I))
      (EpSnocCS Ep b.iid b.k flN) := by
  have := b.genv
  have hfl : ρ.fl = defaultFlags := this.h.fl
  refine .genRE b hb h e I hIb hI lev hlev law flN hflN (erExtendsP_EpSnocC _ _ _)
    (EpSnocC_closed hc (fun _ _ _ _ h => NaturalModel.Struct3.NatI.closedn_mkApps' rfl h)
      (fun _ K xs m hxs hm => closedn_caseS b.iid b.k K xs m hxs hm))
    (fun _ _ _ => rfl) (TV ρ b.iid b.k b.j)
    (fun us pv x t v hv => rgtX_tv hm hi har t v hv)
    (fun _ xs m σ hσ hx hm _ _ _ r hr => ?_)
    (fun _ xs vs m w hxs hmc hxv hvs hmw htv r hr => ev_caseS hcl hj hxs hxv hvs hmw htv hr)
  have h' : LBEval defaultFlags ρ.lenv (caseS b.iid b.k (xs.map (substl σ)) (substl σ m)) r := by
    rw [← hfl, ← hpl.ev]; exact hr
  have := caseS_subE hcl b.iid b.k xs m hσ hx hm hnp h'
  rw [hpl.ev, hfl]; exact this

end asm

end NaturalModel.Struct3.CaseStrip
