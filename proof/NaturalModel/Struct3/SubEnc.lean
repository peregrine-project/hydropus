import NaturalModel.Struct3.ListPropRunE

set_option autoImplicit false

/-!
# The shipped eraser's recursor encoding for a subsingleton eliminator

For a block with one constructor without recursive fields whose major premise may be a proof
(`Eq`, `And`, `True`), `recFix` builds the fixpoint with `direct := true`: no `case`, the minor
premise applied to boxes for the fields, under λs for the indices and the major premise
(`recFix_memS`). `ev_encS`: at a closed minor premise with value `v` and a closed major premise with
a value, a value of `v` applied to boxes for the fields is a value of the eraser's term (the minor
let-bound around the fixpoint applied to boxes for the indices and to the major premise). This is
`RSv`'s value at such a block (`Asm.sub`).
-/

namespace NaturalModel.Struct3.SubEnc

open EraseProof
open NaturalModel.SetModel.Real (RParams Final Ev Plain substl_closed)
open NaturalModel.EraseSim4 (lamsN csubst_lamsN closedn_lamsN fieldVars substl_fieldVars)
open NaturalModel.EraseSim3 (substl_substlK)
open Erasure (RecMember RecMinor recFix binderNameOf fixDefName)

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- **A named λ-telescope applied to as many closed values**, forwards
(`lbeval_lamsNApp_inv` read backwards). -/
theorem lbeval_lamsNApp :
    ∀ (ns : List BinderName) (as : List LBTerm) (X u : LBTerm), ns.length = as.length →
      (∀ x ∈ as, closedn 0 x = true ∧ LBEval fl lenv x x) →
      LBEval fl lenv (substl as.reverse X) u → LBEval fl lenv (mkApps (lamsN ns X) as) u
  | [], [], X, u, _, _, h => by simpa [lamsN, mkApps, substl] using h
  | [], _ :: _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | na :: ns, a :: as, X, u, hl, has, h => by
    have ha := has a List.mem_cons_self
    have has' : ∀ x ∈ as, closedn 0 x = true ∧ LBEval fl lenv x x :=
      fun x hx => has x (List.mem_cons_of_mem _ hx)
    have hl' : ns.length = as.length := by simpa using hl
    rw [List.reverse_cons, ← substl_substlK as.reverse (a :: List.nil) X as.length (by simp)
      (fun t ht => (has' t (List.mem_reverse.mp ht)).1) (by simpa using ha.1)] at h
    have ih := lbeval_lamsNApp ns as (csubst a ns.length X) u hl' has' (by rw [hl']; exact h)
    refine NaturalModel.EraseSim4.lbeval_mkApps_fun_congr (f := lamsN ns (csubst a ns.length X))
      (fun Y hY => ?_) as u ih
    refine LBEval.beta (.atom rfl) ha.2 ?_
    have e := csubst_lamsN a ns 0 X
    rw [Nat.zero_add] at e
    unfold lamsN at e hY
    rw [e]
    exact hY

/-- A fixpoint applied to fewer boxes than its principal argument index is a value. -/
theorem ev_fix_partial (hg : fl.with_guarded_fix = true) {mfix : List (@FixDef LBTerm)} {idx narg : Nat}
    {fn : LBTerm} (hu : cunfoldFix mfix idx = some (narg, fn)) :
    ∀ i, i ≤ narg → LBEval fl lenv (mkApps (.fix mfix idx) (List.replicate i .box))
      (mkApps (.fix mfix idx) (List.replicate i .box))
  | 0, _ => .atom rfl
  | i + 1, hi => by
    rw [List.replicate_succ', NaturalModel.EraseSim3.mkApps_snoc_]
    exact LBEval.fixValue hg (ev_fix_partial hg hu i (by omega)) (.atom rfl) hu (by simp; omega)

/-- The member of `recFix` for a block with one constructor: binders `bs` (indices, then the major
premise), the minor `mi`, every field kept. -/
def memS (nm : Lean.Name) (bs : List Lean.Name) (iid : InductiveId) (mi : RecMinor) : RecMember :=
  ⟨nm, bs, iid, (0, mi, Array.replicate mi.fields.length .keep) :: List.nil⟩

/-- The fixpoint `recFix` builds with `direct := true` for `memS`, open in the let-bound minor. -/
def fixS (nm : Lean.Name) (bs : List Lean.Name) (mi : RecMinor) : LBTerm :=
  .fix (⟨fixDefName (Lean.mkRecName nm), lamsN (bs.map binderNameOf)
    (mkApps (lamsN (mi.fields.map binderNameOf)
      (mkApps (.bvar (mi.fields.length + bs.length + 1)) (fieldVars mi.fields.length)))
      (List.replicate mi.fields.length .box)), bs.length - 1⟩ :: List.nil) 0

theorem recFix_memS (nm : Lean.Name) (bs : List Lean.Name) (iid : InductiveId) (mi : RecMinor)
    (np : Nat) (hihs : mi.ihs = List.nil) (hbs : bs ≠ List.nil) :
    recFix 1 np true (memS nm bs iid mi :: List.nil) 0 = fixS nm bs mi := by
  obtain ⟨mn, fs, ihs⟩ := mi
  simp only at hihs
  subst hihs
  simp only [recFix, memS, fixS, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    RecEncGen.filter_keep, List.length_range, List.append_nil, RecEncGen.foldl_app_eq_mkApps]
  have hbl : fs.length + 1 + (bs.length - 1) + (0 + 1) + (1 - 1 - 0) = fs.length + bs.length + 1 := by
    cases bs with
    | nil => exact absurd rfl hbs
    | cons _ _ => simp; omega
  have hf : ∀ f ∈ List.range fs.length, (match (List.range fs.length).idxOf? f with
      | some p => LBTerm.bvar (0 + fs.length - 1 - p)
      | none => LBTerm.box) = LBTerm.bvar (fs.length - 1 - f) := by
    intro f hf
    rw [RecEncGen.idxOf_range (List.mem_range.mp hf)]
    simp
  have hn : List.map (fun f => binderNameOf (fs.getD f Lean.Name.anonymous)) (List.range fs.length) =
      List.map binderNameOf fs := by
    apply List.ext_getElem (by simp)
    intro q h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h2)]
    rfl
  have hfv : List.map (fun f => match (List.range fs.length).idxOf? f with
      | some p => LBTerm.bvar (0 + fs.length - 1 - p)
      | none => LBTerm.box) (List.range fs.length) = fieldVars fs.length := by
    unfold fieldVars; exact List.map_congr_left hf
  rw [hbl, hn]
  simp only [lamsN, List.foldr_map, List.length_map]
  exact congrArg (fun z => LBTerm.fix (⟨fixDefName (Lean.mkRecName nm),
    List.foldr (fun x b => LBTerm.lambda (binderNameOf x) b)
      (mkApps (List.foldr (fun x b => LBTerm.lambda (binderNameOf x) b)
        (mkApps (LBTerm.bvar (fs.length + bs.length + 1)) z) fs) (List.replicate fs.length LBTerm.box))
      bs, bs.length - 1⟩ :: List.nil) 0) hfv

/-- The fixpoint with the minor premise's value `v` substituted. -/
def fixSv (nm : Lean.Name) (bs : List Lean.Name) (mi : RecMinor) (v : LBTerm) : LBTerm :=
  .fix (⟨fixDefName (Lean.mkRecName nm), lamsN (bs.map binderNameOf)
    (mkApps (lamsN (mi.fields.map binderNameOf) (mkApps v (fieldVars mi.fields.length)))
      (List.replicate mi.fields.length .box)), bs.length - 1⟩ :: List.nil) 0

theorem csubstL_box (t : LBTerm) (k : Nat) : ∀ n, csubstL t k (List.replicate n .box) = List.replicate n .box
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, csubstL, csubstL_box t k n, csubst]

theorem csubst_fixS (nm : Lean.Name) (bs : List Lean.Name) (mi : RecMinor) (v : LBTerm) : csubst v 0 (fixS nm bs mi) = fixSv nm bs mi v := by
  simp only [fixS, fixSv, csubst, csubstD, List.length_cons, List.length_nil, Nat.zero_add]
  rw [csubst_lamsN, ParBox.csubst_mkApps, csubstL_box, csubst_lamsN, ParBox.csubst_mkApps,
    RecEncGen.csubstL_eq_map, RecEncGen.fieldVars_csubst _ (by simp)]
  simp only [csubst, List.length_map,
    show 1 + bs.length + mi.fields.length = mi.fields.length + bs.length + 1 by omega, ↓reduceIte]

theorem closedn_innerS (mi : RecMinor) {v : LBTerm} (hv : closedn 0 v = true) :
    closedn 0 (mkApps (lamsN (mi.fields.map binderNameOf) (mkApps v (fieldVars mi.fields.length)))
        (List.replicate mi.fields.length .box)) = true := by
  refine NaturalModel.Struct3.NatI.closedn_mkApps' ?_ ?_
  · rw [closedn_lamsN]
    refine NaturalModel.Struct3.NatI.closedn_mkApps' (TargetLift.closedn_mono _ 0 _ hv (Nat.zero_le _)) ?_
    intro a ha
    exact TargetLift.closedn_mono _ _ _ (RecEncGen.closedn_fieldVars _ a ha) (by simp)
  · intro a ha
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp ha
    rfl

theorem closedn_fixSv_body (bs : List Lean.Name) (mi : RecMinor) {v : LBTerm}
    (hv : closedn 0 v = true) :
    closedn 0 (lamsN (bs.map binderNameOf)
      (mkApps (lamsN (mi.fields.map binderNameOf) (mkApps v (fieldVars mi.fields.length)))
        (List.replicate mi.fields.length .box))) = true := by
  rw [closedn_lamsN]
  refine NaturalModel.Struct3.NatI.closedn_mkApps' ?_ ?_
  · rw [closedn_lamsN]
    refine NaturalModel.Struct3.NatI.closedn_mkApps' (TargetLift.closedn_mono _ 0 _ hv (Nat.zero_le _)) ?_
    intro a ha
    exact TargetLift.closedn_mono _ _ _ (RecEncGen.closedn_fieldVars _ a ha) (by simp)
  · intro a ha
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp ha
    rfl

/-- **The eraser's recursor encoding for a block with one constructor and no recursive fields**
(`direct := true`): the minor premise let-bound around the fixpoint applied to boxes for the
indices and to the major premise. -/
def encS (nm : Lean.Name) (bs : List Lean.Name) (iid : InductiveId) (mi : RecMinor)
    (xs : List LBTerm) (m : LBTerm) : LBTerm :=
  if xs.length = 1 then
    recLets 0 (xs.zip (mi :: List.nil))
      (.app (mkApps (recFix 1 0 true (memS nm bs iid mi :: List.nil) 0)
        (List.replicate (bs.length - 1) .box)) (lbLift 1 0 m))
  else .box

variable {ρ : RParams}

/-- **The run of `encS`**: at a closed minor premise with a closed final value `v` and a closed
major premise with a closed final value, a value of `v` applied to boxes for the fields is a value
of `encS`. -/
theorem ev_encS (nm : Lean.Name) (bs : List Lean.Name) (iid : InductiveId) (mi : RecMinor)
    (hihs : mi.ihs = List.nil) (hbs : bs ≠ List.nil) (hg : ρ.fl.with_guarded_fix = true)
    {x v m w r : LBTerm} (hxc : closedn 0 x = true) (hx : Ev ρ x v) (hvc : closedn 0 v = true)
    (hmc : closedn 0 m = true) (hm : Ev ρ m w) (hwc : closedn 0 w = true) (hwf : Ev ρ w w)
    (h : Ev ρ (mkApps v (List.replicate mi.fields.length .box)) r) (hpl : Plain ρ := by plain) :
    Ev ρ (encS nm bs iid mi (x :: List.nil) m) r := by
  obtain @⟨fl, lenv, pV, nV, sys⟩ := ρ
  obtain rfl : sys = EvSys.lb _ _ := hpl
  let ρ : RParams := ⟨fl, lenv, pV, nV⟩
  unfold encS
  simp only [List.length_cons, List.length_nil, Nat.zero_add, ↓reduceIte, List.zip_cons_cons,
    List.zip_nil_right, recLets]
  rw [TargetLift.lbLift_closedn 0 x 0 hxc, TargetLift.lbLift_closedn 1 m 0 hmc,
    recFix_memS nm bs iid mi 0 hihs hbs]
  refine LBEval.zeta hx ?_
  show Ev ρ (csubst v 0 (.app (mkApps (fixS nm bs mi) (List.replicate (bs.length - 1) .box)) m)) r
  simp only [csubst]
  rw [ParBox.csubst_mkApps, csubstL_box, csubst_fixS,
    TargetSubst.csubst_closedn v m 0 0 hmc (Nat.le_refl _)]
  have hbody := closedn_fixSv_body bs mi hvc
  have hu : cunfoldFix (⟨fixDefName (Lean.mkRecName nm), lamsN (bs.map binderNameOf)
      (mkApps (lamsN (mi.fields.map binderNameOf) (mkApps v (fieldVars mi.fields.length)))
        (List.replicate mi.fields.length .box)), bs.length - 1⟩ :: List.nil) 0 =
      some (bs.length - 1, lamsN (bs.map binderNameOf)
        (mkApps (lamsN (mi.fields.map binderNameOf) (mkApps v (fieldVars mi.fields.length)))
          (List.replicate mi.fields.length .box))) := by
    simp only [cunfoldFix, List.getElem?_cons_zero, Option.map_some]
    rw [substl_closed _ _ hbody]
  refine LBEval.fix (argsv := List.replicate (bs.length - 1) .box) hg
    (ev_fix_partial hg hu _ (Nat.le_refl _)) hm (by rw [hu, List.length_replicate]) ?_
  rw [← NaturalModel.EraseSim3.mkApps_snoc_]
  have hbx : ∀ y ∈ List.replicate (bs.length - 1) LBTerm.box ++ w :: List.nil,
      closedn 0 y = true ∧ LBEval ρ.fl ρ.lenv y y := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨-, rfl⟩ := List.mem_replicate.mp hy; exact ⟨rfl, .atom rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy; exact ⟨hwc, hwf⟩
  refine lbeval_lamsNApp _ _ _ r (by
    cases bs with
    | nil => exact absurd rfl hbs
    | cons _ _ => simp) hbx ?_
  rw [substl_closed _ _ (closedn_innerS mi hvc)]
  have hbx' : ∀ y ∈ List.replicate mi.fields.length LBTerm.box, closedn 0 y = true ∧
      LBEval ρ.fl ρ.lenv y y := by
    intro y hy; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hy; exact ⟨rfl, .atom rfl⟩
  refine lbeval_lamsNApp _ _ _ r (by simp) hbx' ?_
  rw [NaturalModel.EraseSim2.substl_mkApps, substl_closed _ _ hvc]
  have hfv := substl_fieldVars (ys := List.replicate mi.fields.length LBTerm.box) (σ₀ := List.nil)
    (B := mi.fields.length) (by simp) (by
      intro t ht
      simp only [List.append_nil, List.mem_reverse] at ht
      obtain ⟨-, rfl⟩ := List.mem_replicate.mp ht; rfl)
  simp only [List.append_nil] at hfv
  rw [hfv]
  exact h

theorem closedn_fixS (nm : Lean.Name) (bs : List Lean.Name) (mi : RecMinor) :
    closedn 1 (fixS nm bs mi) = true := by
  simp only [fixS, closedn, closednD, List.length_cons, List.length_nil, Bool.and_eq_true, and_true]
  rw [closedn_lamsN]
  refine NaturalModel.Struct3.NatI.closedn_mkApps' ?_ ?_
  · rw [closedn_lamsN]
    refine NaturalModel.Struct3.NatI.closedn_mkApps' ?_ ?_
    · simp only [closedn, List.length_map, decide_eq_true_eq]; omega
    · intro a ha
      exact TargetLift.closedn_mono _ _ _ (RecEncGen.closedn_fieldVars _ a ha) (by simp)
  · intro a ha
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp ha
    rfl

theorem closedn_fixS_apps (nm : Lean.Name) (bs : List Lean.Name) (mi : RecMinor) (n : Nat) :
    closedn 1 (mkApps (fixS nm bs mi) (List.replicate n .box)) = true := by
  refine NaturalModel.Struct3.NatI.closedn_mkApps' (closedn_fixS nm bs mi) ?_
  intro a ha
  obtain ⟨-, rfl⟩ := List.mem_replicate.mp ha
  rfl

variable (nm : Lean.Name) (bs : List Lean.Name) (iid : InductiveId) (mi : RecMinor)
  (hihs : mi.ihs = List.nil) (hbs : bs ≠ List.nil)

include hihs hbs in
theorem encS_closed (K : Nat) (xs : List LBTerm) (m : LBTerm) (hxs : ∀ a ∈ xs, closedn K a = true)
    (hm : closedn K m = true) : closedn K (encS nm bs iid mi xs m) = true := by
  unfold encS
  split
  · rename_i hlen
    rw [recFix_memS nm bs iid mi 0 hihs hbs]
    have h := NaturalModel.EraseSim3.closedn_recLets K (xs.zip (mi :: List.nil)) 0
      (.app (mkApps (fixS nm bs mi) (List.replicate (bs.length - 1) .box)) (lbLift 1 0 m))
      (fun p hp => hxs _ (List.of_mem_zip hp).1) ?_
    · simpa using h
    have hl : (xs.zip (mi :: List.nil)).length = 1 := by simp [hlen]
    rw [hl]
    simp only [closedn, Bool.and_eq_true, Nat.add_zero]
    refine ⟨TargetLift.closedn_mono _ _ _ (closedn_fixS_apps nm bs mi _) (by omega), ?_⟩
    exact TargetLift.closedn_lbLift 1 m K 0 hm (Nat.zero_le _)
  · rfl

include hihs hbs in
theorem substl_encS (xs : List LBTerm) (m : LBTerm) (σ : List LBTerm)
    (hσ : ∀ u ∈ σ, closedn 0 u = true) :
    substl σ (encS nm bs iid mi xs m) = encS nm bs iid mi (xs.map (substl σ)) (substl σ m) := by
  unfold encS
  rw [List.length_map]
  split
  · rename_i hlen
    rw [recFix_memS nm bs iid mi 0 hihs hbs, NaturalModel.Struct3.EmitRec.substl_eq_substlK,
      NaturalModel.EraseSim4.substlK_recLets_open 0 σ _ _ hσ]
    have hl : (xs.zip (mi :: List.nil)).length = 1 := by simp [hlen]
    rw [hl, Nat.zero_add, NaturalModel.EraseSim3.substlK_app,
      NaturalModel.EraseSim3.substlK_closed _ _ _ (closedn_fixS_apps nm bs mi _),
      NaturalModel.EraseSim3.substlK_lift 1 σ m hσ, List.zip_map_left]
    congr 1
  · rw [NaturalModel.Struct3.EmitRec.substl_eq_substlK]
    exact NaturalModel.EraseSim3.substlK_closed _ _ _ rfl

end NaturalModel.Struct3.SubEnc
