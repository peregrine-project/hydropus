import NaturalModel.Struct3.EmitRec
import NaturalModel.Struct3.SubEnc
import NaturalModel.EraseSim2.Wk

set_option autoImplicit false

/-!
# Parameters as boxes on the shipped erasure's recursor encoding

`ap np` (parameters as boxes, `ParBox.lean`) maps the erasure without parameters to the form
the shipped erasure emits with parameters. On the recursor encoding `recEncE` (`EmitRec.lean`) it
gives the eraser's `recFix` with `npars` set to the block's parameter count (`ap_recFix_memG`,
`ap_recEncE`): the fixpoint's `case` over `npars` parameters, the minors and the major premise
mapped by `ap`. `ap_lbLift`, `ap_recLets`: `ap` commutes with lifting and with the let-spine.
-/

namespace NaturalModel.Struct3.ApRec

open EraseProof
open NaturalModel.Struct3.ParBox (ap apL apB apD ap_mkApps apL_eq apB_eq)
open NaturalModel.Struct3.RecEncGen (memG)
open NaturalModel.EraseSim4 (fieldVars)
open Erasure (RecMinor recFix binderNameOf fixDefName)

variable (np : Kername → Nat)

theorem lbLift_replicate_box (n k : Nat) : ∀ m, (List.replicate m LBTerm.box).map (lbLift n k) =
    List.replicate m LBTerm.box
  | 0 => rfl
  | m + 1 => by simp [List.replicate_succ, lbLift, lbLift_replicate_box n k m]

mutual
/-- **`ap` commutes with lifting.** -/
theorem ap_lbLift (n : Nat) : ∀ (u : LBTerm) (k : Nat), ap np (lbLift n k u) = lbLift n k (ap np u)
  | .box, _ => rfl
  | .bvar i, k => by by_cases h : k ≤ i <;> simp [lbLift, ap, h]
  | .fvar _, _ => rfl
  | .lambda na b, k => by simp only [lbLift, ap, ap_lbLift n b (k + 1)]
  | .letIn na b b', k => by simp only [lbLift, ap, ap_lbLift n b k, ap_lbLift n b' (k + 1)]
  | .app u v, k => by simp only [lbLift, ap, ap_lbLift n u k, ap_lbLift n v k]
  | .const _, _ => rfl
  | .construct i c args, k => by
    simp only [lbLift, ap, NaturalModel.EraseSim2.lbLift_mkApps, lbLift_replicate_box,
      apL_lbLift n args k]
  | .case (i, p) c brs, k => by simp only [lbLift, ap, ap_lbLift n c k, apB_lbLift n brs k]
  | .proj p c, k => by simp only [lbLift, ap, ap_lbLift n c k]
  | .fix defs i, k => by
    simp only [lbLift, ap, ParBox.length_apD, apD_lbLift n defs (k + defs.length)]
  | .prim _, _ => rfl
theorem apL_lbLift (n : Nat) : ∀ (as : List LBTerm) (k : Nat),
    apL np (lbLiftL n k as) = lbLiftL n k (apL np as)
  | [], _ => rfl
  | a :: as, k => by simp only [lbLiftL, apL, ap_lbLift n a k, apL_lbLift n as k]
theorem apB_lbLift (n : Nat) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    apB np (lbLiftB n k bs) = lbLiftB n k (apB np bs)
  | [], _ => rfl
  | (ns, b) :: bs, k => by
    simp only [lbLiftB, apB, ap_lbLift n b (k + ns.length), apB_lbLift n bs k]
theorem apD_lbLift (n : Nat) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    apD np (lbLiftD n k ds) = lbLiftD n k (apD np ds)
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by simp only [lbLiftD, apD, ap_lbLift n b k, apD_lbLift n ds k]
end

/-- `ap` on the let-spine of the minor premises. -/
theorem ap_recLets : ∀ (L : List (LBTerm × RecMinor)) (d : Nat) (b : LBTerm),
    ap np (recLets d L b) = recLets d (L.map fun p => (ap np p.1, p.2)) (ap np b)
  | [], _, _ => rfl
  | (x, mi) :: L, d, b => by
    simp only [recLets, ap, ap_lbLift, ap_recLets L (d + 1) b, List.map_cons]

open NaturalModel.Struct3.RecEncGen (filter_keep idxOf_range foldl_app_eq_mkApps fixGG recFix_memG)

/-- The fixpoint `recFix` builds for `memG` with `P` parameters (`case` over `P` parameters). -/
def fixGGP (iid : InductiveId) {N : Nat} (k j : Fin N → Nat) (P : Nat) (nm tn : BinderName)
    (names : Fin N → List BinderName) : LBTerm :=
  .fix (⟨nm, .lambda tn (.case (iid, P) (.bvar 0) (List.ofFn fun c =>
    (names c, mkApps (.bvar (k c + j c + 2 + (N - 1 - c.val))) (fieldVars (k c + j c) ++
      List.ofFn (fun i : Fin (j c) => .app (.bvar (k c + j c + 1)) (.bvar (j c - 1 - i))))))), 0⟩ ::
    List.nil) 0

theorem recFix_memGP (P : Nat) (nm t : Lean.Name) (iid : InductiveId) {N : Nat} (k j : Fin N → Nat)
    (cn : Fin N → Lean.Name) (fnames : Fin N → List Lean.Name)
    (hfn : ∀ c, (fnames c).length = k c + j c) :
    recFix N P false (memG nm t iid k j cn fnames :: List.nil) 0 =
      fixGGP iid k j P (fixDefName (Lean.mkRecName nm)) (binderNameOf t)
        (fun c => (fnames c).map binderNameOf) := by
  simp only [recFix, memG, fixGGP, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    List.foldr_cons, List.foldr_nil]
  congr 5
  rw [List.map_ofFn]
  congr 1
  funext c
  simp only [Function.comp_def, hfn, filter_keep, List.length_range]
  have hf : ∀ f ∈ List.range (k c + j c), (match (List.range (k c + j c)).idxOf? f with
      | some p => LBTerm.bvar (0 + (k c + j c) - 1 - p)
      | none => LBTerm.box) = LBTerm.bvar (k c + j c - 1 - f) := by
    intro f hf
    rw [idxOf_range (List.mem_range.mp hf)]
    simp
  refine Prod.ext ?_ ?_
  · show List.map (fun f => binderNameOf ((fnames c).getD f Lean.Name.anonymous))
      (List.range (k c + j c)) = List.map binderNameOf (fnames c)
    rw [← hfn c]
    apply List.ext_getElem (by simp)
    intro q h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h2)]
    rfl
  · show List.foldl LBTerm.app _ _ = _
    rw [foldl_app_eq_mkApps]
    congr 1
    · congr 1
      · unfold fieldVars
        exact List.map_congr_left hf
      · rw [List.map_ofFn]
        congr 1
        funext i
        simp only [Function.comp_def, List.length_nil, List.foldr_nil, List.range_zero,
          List.foldl_nil, Nat.zero_add]
        rw [idxOf_range (by omega)]
        simp only [List.getElem?_cons_zero, Option.map_some, List.length_cons, List.length_nil,
          Option.getD_some, Nat.sub_self, List.replicate_zero, List.foldl_nil]
        congr 2
        have := i.isLt
        omega


theorem ap_fieldVars (F : Nat) : (fieldVars F).map (ap np) = fieldVars F := by
  simp [fieldVars, ap]

/-- **`ap` turns `recFix` without parameters into the shipped eraser's (with `npars`).** -/
theorem ap_fixGG (iid : InductiveId) {N : Nat} (k j : Fin N → Nat) (nm tn : BinderName)
    (names : Fin N → List BinderName) :
    ap np (fixGG iid k j nm tn names) = fixGGP iid k j (np iid.mutualBlockName) nm tn names := by
  simp only [fixGG, fixGGP, ap, apD, apB_eq, List.map_ofFn, Nat.zero_add]
  congr 5
  congr 1
  funext c
  simp only [Function.comp_def, ap_mkApps, List.map_append, ap_fieldVars, List.map_ofFn]
  rfl

theorem ap_recFix_memG (nm t : Lean.Name) (iid : InductiveId) {N : Nat} (k j : Fin N → Nat)
    (cn : Fin N → Lean.Name) (fnames : Fin N → List Lean.Name)
    (hfn : ∀ c, (fnames c).length = k c + j c) :
    ap np (recFix N 0 false (memG nm t iid k j cn fnames :: List.nil) 0) =
      recFix N (np iid.mutualBlockName) false (memG nm t iid k j cn fnames :: List.nil) 0 := by
  rw [recFix_memG nm t iid k j cn fnames hfn, ap_fixGG, recFix_memGP _ nm t iid k j cn fnames hfn]

/-- The eraser's recursor term with `P` parameters. -/
def recEncEP (iid : InductiveId) {N : Nat} (k j : Fin N → Nat) (P : Nat) (nm t : Lean.Name)
    (cn : Fin N → Lean.Name) (fnames : Fin N → List Lean.Name) (mis : Fin N → RecMinor)
    (xs : List LBTerm) (m : LBTerm) : LBTerm :=
  if xs.length = N then
    recLets 0 (xs.zip (List.ofFn mis))
      (.app (recFix N P false (memG nm t iid k j cn fnames :: List.nil) 0) (lbLift N 0 m))
  else .box

/-- **The recursor erasure `recEncE` with the parameters as boxes is the eraser's recursor term with
`npars`**, at the minors and the major premise mapped by `ap`. -/
theorem ap_recEncE (iid : InductiveId) {N : Nat} (k j : Fin N → Nat) (nm t : Lean.Name)
    (cn : Fin N → Lean.Name) (fnames : Fin N → List Lean.Name)
    (hfn : ∀ c, (fnames c).length = k c + j c) (mis : Fin N → RecMinor)
    (xs : List LBTerm) (m : LBTerm) :
    ap np (EmitRec.recEncE iid k j nm t cn fnames mis xs m) =
      recEncEP iid k j (np iid.mutualBlockName) nm t cn fnames mis (xs.map (ap np)) (ap np m) := by
  unfold EmitRec.recEncE recEncEP
  rw [List.length_map]
  split
  · rw [ap_recLets, List.zip_map_left]
    simp only [ap, ap_lbLift, ap_recFix_memG np nm t iid k j cn fnames hfn]
    rfl
  · rfl

theorem ap_lamsN : ∀ (ns : List BinderName) (b : LBTerm),
    ap np (NaturalModel.EraseSim4.lamsN ns b) = NaturalModel.EraseSim4.lamsN ns (ap np b)
  | [], _ => rfl
  | na :: ns, b => by
    show LBTerm.lambda na (ap np (NaturalModel.EraseSim4.lamsN ns b)) = _
    rw [ap_lamsN ns b]
    rfl

theorem ap_replicate_box (n : Nat) : (List.replicate n LBTerm.box).map (ap np) =
    List.replicate n LBTerm.box := by
  simp [ap]

/-- The eraser's `direct` fixpoint has no `case`: `ap` leaves it unchanged. -/
theorem ap_fixS (nm : Lean.Name) (bs : List Lean.Name) (mi : RecMinor) :
    ap np (SubEnc.fixS nm bs mi) = SubEnc.fixS nm bs mi := by
  simp only [SubEnc.fixS, ap, apD, ap_lamsN, ap_mkApps, ap_replicate_box, ap_fieldVars]

/-- **`ap` on the eraser's subsingleton encoding**: the minors and the major premise mapped. -/
theorem ap_encS (nm : Lean.Name) (bs : List Lean.Name) (iid : InductiveId) (mi : RecMinor)
    (hihs : mi.ihs = List.nil) (hbs : bs ≠ List.nil) (xs : List LBTerm) (m : LBTerm) :
    ap np (SubEnc.encS nm bs iid mi xs m) = SubEnc.encS nm bs iid mi (xs.map (ap np)) (ap np m) := by
  unfold SubEnc.encS
  rw [List.length_map]
  split
  · rw [SubEnc.recFix_memS nm bs iid mi 0 hihs hbs, ap_recLets, List.zip_map_left]
    simp only [ap, ap_mkApps, ap_replicate_box, ap_fixS, ap_lbLift]
    rfl
  · rfl

end NaturalModel.Struct3.ApRec
