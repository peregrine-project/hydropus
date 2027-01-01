import NaturalModel.Struct3.CaseStrip
import NaturalModel.Struct3.EmitRec

set_option autoImplicit false

/-!
# A recursor erasure that is the shipped eraser's `case` at an unfolded `casesOn` and its `recFix` otherwise

`T.casesOn motive m f₁ … f_N` unfolds by its definition to `T.rec` whose minor premise for a
constructor with recursive fields is `fun fields ihs => fᵢ fields`: the induction hypotheses are
bound and not used. The eraser emits a λ□ `case` on `m` whose branch binds the fields only, where
`T.rec` used directly gives its `recFix` encoding (`recEncE`).

`hyb` decides on the erased minor premises: if the minor premise of every constructor with fields
is a λ-telescope over its fields and induction hypotheses whose body does not use the induction
hypotheses (`stripH`), the recursor is erased to `caseH`, the `case` with the λs stripped and the
induction hypotheses dropped; otherwise to `recEncE`. On blocks without recursive fields `caseH`
is `CaseStrip.caseS` at λ-telescopes.

* `ev_caseH`: every value of `recGPI`'s application is a value of `caseH` when the decision holds
  (the induction hypotheses are evaluated by `recGPI` and discarded by the minor premise);
* `substl_caseB`: closing substitutions commute with the case term `caseB`; when the decision
  holds, `caseH` is such a term (`caseH_eq`);
* `Asm.snocH`: a block with `hyb` as its recursor erasure. The decision can change under a
  substitution (a variable minor premise replaced by a λ), so the substitution condition is proved
  on runs from `Asm.genRE`'s precondition (a run of `recGPI` at the substituted premises).
-/

namespace NaturalModel.Struct3.HybRec

open EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev Plain)
open NaturalModel.EraseSim3 (lams lams_succ closedn_lams substlK)
open NaturalModel.Struct3.CaseStrip (stripL stripL_some stripL_lams bvarsK)
open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)

/-! ## Lifting by one, `n` times -/

/-- `lbLift 1 0`, `n` times. -/
def liftN1 : Nat → LBTerm → LBTerm
  | 0, t => t
  | n + 1, t => lbLift 1 0 (liftN1 n t)

theorem substl_liftN1 : ∀ (σ : List LBTerm) (t : LBTerm), substl σ (liftN1 σ.length t) = t
  | [], _ => rfl
  | a :: σ, t => by
    show substl σ (csubst a 0 (lbLift 1 0 (liftN1 σ.length t))) = t
    rw [NaturalModel.EraseSim2.csubst_lift1]
    exact substl_liftN1 σ t

/-! ## The branches -/

/-- The branch of a constructor with `n` fields and `h` induction hypotheses: the minor premise's
`n + h` λs stripped, the induction hypotheses dropped, if they are not used. -/
def stripH (n h : Nat) (x : LBTerm) : Option LBTerm :=
  match h with
  | 0 => stripL n x
  | h + 1 =>
    match stripL (n + (h + 1)) x with
    | some b =>
      let b' := substl (List.replicate (h + 1) .box) b
      if lbEqB (liftN1 (h + 1) b') b then some b' else none
    | none => none

theorem stripH_some {n h : Nat} {x b' : LBTerm} (hs : stripH n h x = some b') :
    x = lams (n + h) (liftN1 h b') := by
  cases h with
  | zero => exact stripL_some n x b' hs
  | succ h =>
    simp only [stripH] at hs
    split at hs
    · rename_i b hb
      split at hs
      · rename_i heq
        simp only [Option.some.injEq] at hs
        subst hs
        rw [stripL_some _ x b hb, lbEqB_sound heq]
      · simp at hs
    · simp at hs

variable {N : Nat}

/-- The decision: every constructor's minor premise has a branch. -/
def hybOK (k j : Fin N → Nat) (xs : List LBTerm) : Bool :=
  if h : xs.length = N then
    (List.finRange N).all fun c => (stripH (k c + j c) (j c) (xs.get ⟨c.val, h ▸ c.isLt⟩)).isSome
  else false

/-- **The `case` erasure**: a `case` on the major premise; the branch of constructor `c` binds its
`k c + j c` fields. -/
def caseH (iid : InductiveId) (k j : Fin N → Nat) (xs : List LBTerm) (m : LBTerm) : LBTerm :=
  if h : xs.length = N then
    .case (iid, 0) m (List.ofFn fun c : Fin N =>
      (List.replicate (k c + j c) BinderName.anon,
        (stripH (k c + j c) (j c) (xs.get ⟨c.val, h ▸ c.isLt⟩)).getD .box))
  else .box

theorem hybOK_get {k j : Fin N → Nat} {xs : List LBTerm} (h : hybOK k j xs = true) :
    ∃ hl : xs.length = N, ∀ c : Fin N, ∃ b',
      stripH (k c + j c) (j c) (xs.get ⟨c.val, hl ▸ c.isLt⟩) = some b' := by
  unfold hybOK at h
  split at h
  · rename_i hl
    refine ⟨hl, fun c => ?_⟩
    have := List.all_eq_true.mp h c (List.mem_finRange c)
    exact Option.isSome_iff_exists.mp this
  · simp at h

/-! ## The runs: every value of `recGPI`'s application is a value of `caseH` -/

theorem forall2_split {α β : Type} {R : α → β → Prop} :
    ∀ (l₁ l₂ : List α) {vs : List β}, List.Forall₂ R (l₁ ++ l₂) vs →
      ∃ v₁ v₂, vs = v₁ ++ v₂ ∧ List.Forall₂ R l₁ v₁ ∧ List.Forall₂ R l₂ v₂
  | [], _, _, h => ⟨[], _, rfl, .nil, h⟩
  | a :: l₁, l₂, _, .cons hab h => by
    obtain ⟨v₁, v₂, rfl, h1, h2⟩ := forall2_split l₁ l₂ h
    exact ⟨_ :: v₁, v₂, rfl, .cons hab h1, h2⟩

section hev

variable {ρ : RParams} {iid : InductiveId} {k j : Fin N → Nat}

open NaturalModel.Struct3.SK.GP (recGPI GEnvC ctorIsProp_GX ihValPI closedn_recGP)
open NaturalModel.Struct3.RecEncGen (TV)
open NaturalModel.Struct3 (Val)

theorem closedn_ihValPI {ar : (c : Fin N) → Fin (j c) → Nat} (c : Fin N) (rs : Fin (j c) → LBTerm)
    (vs : Fin N → LBTerm) (hrs : ∀ i, closedn 0 (rs i) = true) (hvs : ∀ i, closedn 0 (vs i) = true)
    (i : Fin (j c)) : closedn 0 (ihValPI iid N k j ar c rs vs i) = true := by
  unfold ihValPI
  refine SK.GP.closedn_lamsJ _ 0 ?_
  rw [Nat.zero_add]
  refine NaturalModel.Struct3.NatI.closedn_mkApps' ?_ ?_
  · exact TargetLift.closedn_mono _ _ _ closedn_recGP (by omega)
  · intro a ha
    simp only [List.mem_cons, List.mem_ofFn] at ha
    rcases ha with rfl | ⟨y, rfl⟩
    · refine NaturalModel.Struct3.NatI.closedn_mkApps' ?_ ?_
      · simpa using TargetLift.closedn_mono _ _ _ (hrs i) (by omega)
      · intro b hb
        simp only [List.mem_ofFn] at hb
        obtain ⟨y, rfl⟩ := hb
        simp [closedn]
        omega
    · simpa using TargetLift.closedn_mono _ _ _ (hvs y) (by omega)

/-- The `case` with given branches `bs c` under `k c + j c` field binders. -/
def caseB (iid : InductiveId) (k j : Fin N → Nat) (bs : Fin N → LBTerm) (m : LBTerm) : LBTerm :=
  .case (iid, 0) m (List.ofFn fun c : Fin N => (List.replicate (k c + j c) BinderName.anon, bs c))

/-- **Every value of `recGPI`'s application is a value of `caseB`**, when each minor premise is
the λ-telescope over the fields and induction hypotheses of its branch lifted over the induction
hypotheses, at closed minor premises with values and a major premise whose value is a tree. -/
theorem ev_caseB [hρ : GEnvC ρ iid N (fun c => k c + j c)] (hcl : LenvClosed ρ.lenv)
    {ar : (c : Fin N) → Fin (j c) → Nat} {xs vs : Fin N → LBTerm} {m w : LBTerm}
    (bs : Fin N → LBTerm) (hxb : ∀ c, xs c = lams (k c + j c + j c) (liftN1 (j c) (bs c)))
    (hxsc : ∀ i, closedn 0 (xs i) = true) (hxs : ∀ i, Ev ρ (xs i) (vs i)) (hvs : ∀ i, Val ρ (vs i))
    (hw : Ev ρ m w) (htv : TV ρ iid k j w) {r : LBTerm}
    (h : Ev ρ (mkApps (.app (recGPI iid N k j ar) m) (List.ofFn xs)) r)
    (hpl : Plain ρ := by plain) :
    Ev ρ (caseB iid k j bs m) r := by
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
    obtain ⟨_, hcp⟩ := ctorIsProp_GX (ρ := ρ) (iid := iid) (k := fun c => k c + j c) c
    have hx := hxb c
    set b' := bs c with hb'
    refine LBEval.iota hfl hw hcp (br := (List.replicate (k c + j c) BinderName.anon, b'))
      (by simp [b']) (by simp) (by simp) ?_
    rw [iotaRed, List.drop_zero]
    -- the arguments of the minor premise
    have hA : ∀ a ∈ List.ofFn ws ++ List.ofFn rs, closedn 0 a = true := by
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact (hws i).1
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact hrsc i
    have hAf : ∀ a ∈ List.ofFn ws ++ List.ofFn rs, ∀ v, Ev ρ a v → v = a := by
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact (hws i).2.2
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact (hrs i).closed_final.2.2
    have hAl : (List.ofFn ws ++ List.ofFn rs).length = k c + j c := by simp
    set Ih := List.ofFn (ihValPI iid N k j ar c rs vs) with hIh
    have hIc : ∀ a ∈ Ih, closedn 0 a = true := by
      intro a ha; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact closedn_ihValPI c rs vs hrsc (fun i => (hvs i).2) i
    have hIl : Ih.length = j c := by simp [hIh]
    rcases Nat.eq_zero_or_pos (k c + j c + j c) with h0 | hpos
    · have hA0 : List.ofFn ws ++ List.ofFn rs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hI0 : Ih = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hA0, hI0] at h1
      have hj0 : j c = 0 := by omega
      rw [hA0]
      simp only [List.reverse_nil, substl, List.foldl_nil]
      have hxb : xs c = b' := by rw [hx, h0, hj0]; rfl
      obtain rfl := CaseStrip.final_of_val (hvs c) r h1
      rw [← hxb]; exact hxs c
    · obtain ⟨n', hn'⟩ : ∃ n', k c + j c + j c = n' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      have hlam : Ev ρ (xs c) (xs c) := by rw [hx, hn', lams_succ]; exact .atom rfl
      have hvx : vs c = xs c := Test.LBEval.deterministic (hxs c) hlam
      rw [hvx, hx] at h1
      have hargs : (List.ofFn ws ++ List.ofFn rs ++ Ih).length = k c + j c + j c := by
        rw [List.length_append, hAl, hIl]
      have h1' : Ev ρ (mkApps (lams (List.ofFn ws ++ List.ofFn rs ++ Ih).length (liftN1 (j c) b'))
          (List.ofFn ws ++ List.ofFn rs ++ Ih)) r := by
        rw [hargs]; exact h1
      obtain ⟨n, hn⟩ := NaturalModel.EraseSim2.lbevalN_of_lbeval hfl h1'
      have hbc : closedn (List.ofFn ws ++ List.ofFn rs ++ Ih).length (liftN1 (j c) b') = true := by
        have := hxsc c
        rw [hx, closedn_lams] at this
        rw [hargs]; simpa using this
      have hne : List.ofFn ws ++ List.ofFn rs ++ Ih ≠ [] := by
        intro h0; have := congrArg List.length h0; rw [hargs, hn'] at this; simp at this
      have hallc : ∀ a ∈ List.ofFn ws ++ List.ofFn rs ++ Ih, closedn 0 a = true := by
        intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact hA a h
        · exact hIc a h
      obtain ⟨vs', i', _, hf2, hsub⟩ := NaturalModel.EraseSim3.lbevalN_mkApps_lams_args hcl hfl
        _ _ r n hallc hbc hne hn
      obtain ⟨v₁, v₂, rfl, hf1, hfI⟩ := forall2_split _ _ hf2
      have hv1 : v₁ = List.ofFn ws ++ List.ofFn rs := CaseStrip.forall2_eval_eq hf1 hAf
      have hv2l : v₂.reverse.length = j c := by rw [List.length_reverse, ← hfI.length_eq, hIl]
      rw [List.reverse_append, NaturalModel.EraseSim3.substl_append, ← hv2l, substl_liftN1, hv1]
        at hsub
      exact hsub.toEval

theorem caseH_eq {k j : Fin N → Nat} {xs : List LBTerm} (h : hybOK k j xs = true) (m : LBTerm) :
    ∃ bs : Fin N → LBTerm, (∀ c, ∃ hl : c.val < xs.length,
      xs.get ⟨c.val, hl⟩ = lams (k c + j c + j c) (liftN1 (j c) (bs c))) ∧
      caseH iid k j xs m = caseB iid k j bs m := by
  obtain ⟨hl, hb⟩ := hybOK_get h
  choose bs hbs using hb
  refine ⟨bs, fun c => ⟨hl ▸ c.isLt, stripH_some (hbs c)⟩, ?_⟩
  unfold caseH caseB
  rw [dif_pos hl]
  congr 1
  apply List.ofFn_inj.mpr
  funext c
  rw [hbs c, Option.getD_some]

/-- **Every value of `recGPI`'s application is a value of `caseH`**, when the decision holds. -/
theorem ev_caseH [hρ : GEnvC ρ iid N (fun c => k c + j c)] (hcl : LenvClosed ρ.lenv)
    {ar : (c : Fin N) → Fin (j c) → Nat} {xs vs : Fin N → LBTerm} {m w : LBTerm}
    (hok : hybOK k j (List.ofFn xs) = true)
    (hxsc : ∀ i, closedn 0 (xs i) = true) (hxs : ∀ i, Ev ρ (xs i) (vs i)) (hvs : ∀ i, Val ρ (vs i))
    (hw : Ev ρ m w) (htv : TV ρ iid k j w) {r : LBTerm}
    (h : Ev ρ (mkApps (.app (recGPI iid N k j ar) m) (List.ofFn xs)) r)
    (hpl : Plain ρ := by plain) :
    Ev ρ (caseH iid k j (List.ofFn xs) m) r := by
  obtain ⟨bs, hbs, he⟩ := caseH_eq (iid := iid) hok m
  rw [he]
  refine ev_caseB hcl bs (fun c => ?_) hxsc hxs hvs hw htv h
  obtain ⟨_, hc⟩ := hbs c
  simpa using hc

end hev

/-! ## Closing substitutions -/

section subst

theorem substlK_lift1 {σ : List LBTerm} (hσ : ∀ u ∈ σ, closedn 0 u = true) :
    ∀ (n : Nat) (t : LBTerm), substlK (n + 1) σ (lbLift 1 0 t) = lbLift 1 0 (substlK n σ t) := by
  induction σ with
  | nil => intro n t; rfl
  | cons u σ ih =>
    intro n t
    show substlK (n + 1) σ (csubst u (n + 1) (lbLift 1 0 t)) =
      lbLift 1 0 (substlK n σ (csubst u n t))
    rw [TargetLift.csubst_lbLift (hσ u List.mem_cons_self) 1 t n 0 (Nat.zero_le _)]
    exact ih (fun v hv => hσ v (List.mem_cons_of_mem _ hv)) n _

theorem substlK_liftN1 {σ : List LBTerm} (hσ : ∀ u ∈ σ, closedn 0 u = true) (n : Nat) :
    ∀ (h : Nat) (t : LBTerm), substlK (n + h) σ (liftN1 h t) = liftN1 h (substlK n σ t)
  | 0, _ => rfl
  | h + 1, t => by
    show substlK (n + h + 1) σ (lbLift 1 0 (liftN1 h t)) = lbLift 1 0 (liftN1 h (substlK n σ t))
    rw [substlK_lift1 hσ, substlK_liftN1 hσ n h t]

theorem substl_caseB (iid : InductiveId) (k j : Fin N → Nat) (bs : Fin N → LBTerm) (m : LBTerm)
    (σ : List LBTerm) :
    substl σ (caseB iid k j bs m) =
      caseB iid k j (fun c => substlK (k c + j c) σ (bs c)) (substl σ m) := by
  unfold caseB
  rw [NaturalModel.EraseSim2.substl_case, CaseStrip.substlB_eq, List.map_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext c
  simp

theorem stripH_closed {K n h : Nat} {x b' : LBTerm} (hx : closedn K x = true)
    (hs : stripH n h x = some b') : closedn (K + n) b' = true := by
  cases h with
  | zero =>
    have := stripL_some n x b' hs
    subst this
    rw [closedn_lams] at hx
    exact hx
  | succ h =>
    simp only [stripH] at hs
    split at hs
    · rename_i b hb
      split at hs
      · simp only [Option.some.injEq] at hs
        subst hs
        have := stripL_some _ x b hb
        subst this
        rw [closedn_lams] at hx
        refine TargetLift.closedn_substl _ b (K + n) (fun t ht => ?_) (by simpa [Nat.add_assoc] using hx)
        simp only [List.mem_replicate] at ht
        rw [ht.2]; rfl
      · simp at hs
    · simp at hs

theorem closedn_caseH (iid : InductiveId) (k j : Fin N → Nat) (K : Nat) (xs : List LBTerm)
    (m : LBTerm) (hxs : ∀ x ∈ xs, closedn K x = true) (hm : closedn K m = true) :
    closedn K (caseH iid k j xs m) = true := by
  unfold caseH
  split
  · simp only [closedn, hm, Bool.true_and]
    refine CaseStrip.closednB_of_forall K _ fun br hb => ?_
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hb
    simp only [List.length_replicate]
    cases hs : stripH (k c + j c) (j c) (xs.get ⟨c.val, by omega⟩) with
    | none => rfl
    | some b' => exact stripH_closed (hxs _ (List.get_mem _ _)) hs
  · rfl

end subst

/-! ## The hybrid erasure -/

section hyb

open Erasure (RecMinor)
open NaturalModel.Struct3.SK.GP (recGPI GEnvC)
open NaturalModel.Struct3.RecEncGen (TV)
open NaturalModel.Struct3.EmitRec (recEncE recEncE_closed substl_recEncE recEncE_runs)
open NaturalModel.Struct3 (Val)

variable (iid : InductiveId) (k j : Fin N → Nat) (nm t : Lean.Name) (cn : Fin N → Lean.Name)
  (fnames : Fin N → List Lean.Name) (mis : Fin N → RecMinor)

/-- **The hybrid recursor erasure**: `caseH` when every minor premise has a branch (an unfolded
`casesOn`), the shipped eraser's `recFix` encoding otherwise. -/
def hyb (xs : List LBTerm) (m : LBTerm) : LBTerm :=
  if hybOK k j xs then caseH iid k j xs m else recEncE iid k j nm t cn fnames mis xs m

variable (hfn : ∀ c, (fnames c).length = k c + j c)
include hfn

theorem hyb_closed (K : Nat) (xs : List LBTerm) (m : LBTerm) (hxs : ∀ a ∈ xs, closedn K a = true)
    (hm : closedn K m = true) : closedn K (hyb iid k j nm t cn fnames mis xs m) = true := by
  unfold hyb
  split
  · exact closedn_caseH iid k j K xs m hxs hm
  · exact recEncE_closed nm t cn fnames hfn mis K xs m hxs hm

variable {ρ : RParams} [hρ : GEnvC ρ iid N (fun c => k c + j c)]

/-- **The runs of the hybrid erasure**: every value of `recGPI`'s application is one of `hyb`'s. -/
theorem hyb_ev (hcl : LenvClosed ρ.lenv) (xs vs : Fin N → LBTerm) (m w : LBTerm)
    (hxs : ∀ i, closedn 0 (xs i) = true) (hm : closedn 0 m = true) (hxv : ∀ i, Ev ρ (xs i) (vs i))
    (hvs : ∀ i, Val ρ (vs i)) (hmw : Ev ρ m w) (htv : TV ρ iid k j w) (r : LBTerm)
    (h : Ev ρ (mkApps (.app (recGPI iid N k j (fun _ _ => 0)) m) (List.ofFn xs)) r)
    (hpl : Plain ρ := by plain) :
    Ev ρ (hyb iid k j nm t cn fnames mis (List.ofFn xs) m) r := by
  unfold hyb
  split
  · rename_i hok
    exact ev_caseH hcl hok hxs hxv hvs hmw htv h
  · exact recEncE_runs nm t cn fnames hfn mis xs vs m w hxs hm hxv hvs hmw htv r h

/-- **The substitution condition on runs for the hybrid erasure**, under `Asm.genRE`'s
precondition. -/
theorem hyb_sub (hcl : LenvClosed ρ.lenv) (xs : List LBTerm) (m : LBTerm) (σ : List LBTerm)
    (hσ : ∀ u ∈ σ, closedn 0 u = true) (hx : ∀ x ∈ xs, closedn σ.length x = true)
    (hm : closedn σ.length m = true)
    (hp1 : ∀ x ∈ xs, ∃ v, Ev ρ (substl σ x) v ∧ Val ρ v)
    (hp2 : ∃ w, Ev ρ (substl σ m) w ∧ TV ρ iid k j w)
    (hp3 : ∃ r₀, Ev ρ (mkApps (.app (recGPI iid N k j (fun _ _ => 0)) (substl σ m))
      (xs.map (substl σ))) r₀) (r : LBTerm)
    (hr : Ev ρ (hyb iid k j nm t cn fnames mis (xs.map (substl σ)) (substl σ m)) r)
    (hpl : Plain ρ := by plain) :
    Ev ρ (substl σ (hyb iid k j nm t cn fnames mis xs m)) r := by
  by_cases hl : xs.length = N
  · let xf : Fin N → LBTerm := fun c => substl σ (xs.get ⟨c.val, by omega⟩)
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
    rw [hxs'] at h0 hr
    have hev0 := hyb_ev iid k j nm t cn fnames mis hfn hcl xf vs (substl σ m) w hxfc hmc
      (fun c => (hvs c).1) (fun c => (hvs c).2) hw htv r₀ h0
    obtain rfl : r = r₀ := NaturalModel.SetModel.Real.Ev.det hr hev0
    unfold hyb
    split
    · rename_i hok
      obtain ⟨bs, hbs, he⟩ := caseH_eq (iid := iid) hok m
      rw [he, substl_caseB]
      refine ev_caseB hcl _ (fun c => ?_) hxfc (fun c => (hvs c).1) (fun c => (hvs c).2) hw htv h0
      obtain ⟨_, hc⟩ := hbs c
      show substl σ (xs.get ⟨c.val, _⟩) = _
      rw [hc, NaturalModel.EraseSim4.substl_lams', substlK_liftN1 hσ (k c + j c) (j c) (bs c)]
    · rw [substl_recEncE nm t cn fnames hfn mis xs m σ hσ, hxs']
      exact recEncE_runs nm t cn fnames hfn mis xf vs (substl σ m) w hxfc hmc
        (fun c => (hvs c).1) (fun c => (hvs c).2) hw htv r h0
  · have h1 : hybOK k j xs = false := by unfold hybOK; rw [dif_neg hl]
    have h2 : hybOK k j (xs.map (substl σ)) = false := by
      unfold hybOK; rw [dif_neg (by simpa using hl)]
    unfold hyb at hr ⊢
    rw [if_neg (by simp [h1])]
    rw [if_neg (by simp [h2])] at hr
    unfold recEncE at hr ⊢
    rw [if_neg hl, NaturalModel.SetModel.Real.substl_closed _ _ rfl]
    rw [if_neg (by simpa using hl)] at hr
    exact hr

end hyb

/-! ## The assembly -/

section asm

open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.EmitRec (rgtX_tv)
open NaturalModel.Struct3.RecEncGen (TV)
open Metalean Metalean.StructSemantics
open NaturalModel.Struct3.BlockKB (MR SR)
open Erasure (RecMinor)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ρ : RParams} {L : List (GBlk ρ)}

/-- The erasure of `E.snoc` of a block with the hybrid recursor erasure. -/
def EpSnocH {ζ : Sigs} {sig : Sig} (Ep : ErParams ζ) (iid : InductiveId) {N : Nat}
    (k j : Fin N → Nat) (flN : Nat → Nat → Nat) (nm t : Lean.Name) (cn : Fin N → Lean.Name)
    (fnames : Fin N → List Lean.Name) (mis : Fin N → RecMinor) : ErParams (ζ.snoc sig) :=
  EpSnocC Ep (fun s c args => mkApps (.construct iid (flN s c) List.nil) args)
    (fun _ xs m => hyb iid k j nm t cn fnames mis xs m)

/-- **A block with recursive fields of arity `0`, its recursor erased by `hyb`**: the eraser's
`case` at an unfolded `casesOn`, its `recFix` encoding at other recursor applications. -/
theorem Asm.snocH (b : GBlk ρ) (hb : b ∈ L) (har : ∀ c i, b.ar c i = 0)
    (hcl : LenvClosed ρ.lenv) {E : Env b.ζ} {H : HeadSem b.ζ (MR hm hi ρ)} {Ep : ErParams b.ζ}
    (h : Asm hm hi L E H Ep) (hc : Ep.Closed) {ι : IndSig} (e : ι = b.sig) (I : Inductive b.ζ ι)
    (hIb : castI e I = b.I) (hI : InductiveWF E I) (lev : (Fin b.nl → ℕ) → ℕ)
    (hlev : ∀ us, b.I.level.eval us = lev us + 1)
    (law : FlatLaw b.ns b.Ns b.N b.fl) (flN : Nat → Nat → Nat)
    (hflN : ∀ s c, flN s.val c.val = (b.fl s c).val)
    (nm t : Lean.Name) (cn : Fin b.N → Lean.Name) (fnames : Fin b.N → List Lean.Name)
    (hfn : ∀ c, (fnames c).length = b.k c + b.j c) (mis : Fin b.N → RecMinor)
    (hpl : Plain ρ := by plain) :
    Asm hm hi L (E.snoc (.inductive I)) (H.snoc ((IndL hm hi L).sem E H I))
      (EpSnocH Ep b.iid b.k b.j flN nm t cn fnames mis) := by
  have := b.genv
  have har' : b.ar = fun _ _ => 0 := funext fun c => funext fun i => har c i
  refine .genRE b hb h e I hIb hI lev hlev law flN hflN (erExtendsP_EpSnocC _ _ _)
    (EpSnocC_closed hc (fun _ _ _ _ h => NaturalModel.Struct3.NatI.closedn_mkApps' rfl h)
      (fun _ K xs m hxs hm => hyb_closed b.iid b.k b.j nm t cn fnames mis hfn K xs m hxs hm))
    (fun _ _ _ => rfl) (TV ρ b.iid b.k b.j)
    (fun us pv x t v hv => rgtX_tv hm hi har t v hv)
    (fun _ xs m σ hσ hx hm hp1 hp2 hp3 r hr => ?_)
    (fun _ xs vs m w hxs hmc hxv hvs hmw htv r hr => ?_)
  · rw [har'] at hp3
    exact hyb_sub b.iid b.k b.j nm t cn fnames mis hfn hcl xs m σ hσ hx hm hp1 hp2 hp3 r hr
  · rw [har'] at hr
    exact hyb_ev b.iid b.k b.j nm t cn fnames mis hfn hcl xs vs m w hxs hmc hxv hvs hmw htv r hr

end asm

end NaturalModel.Struct3.HybRec
