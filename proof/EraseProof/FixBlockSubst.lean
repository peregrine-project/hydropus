import EraseProof.FixBlock
import EraseProof.TargetLift
import EraseProof.ToBvar

/-!
# The unfolding of the fixpoint of a block

The unfolding of a fixpoint substitutes the fixpoints of all members for the bound variables of a body. For a body that abstracts
the fix variables of the block (`absFix`), this replaces the fix variables one after the other (`substl_absFix`), so the
substitution lemma for one fix variable applies to each step.

Counterpart: MetaRocq's `subst0 (fix_subst mfix) (dbody d)` (`MR E/EGlobalEnv.v:238 cunfold_fix`).
-/

open Lean Erasure

namespace EraseProof

open TargetSubst TargetLift

section
variable {F : LBTerm} {x : FVarId}

mutual
/-- Abstracting a free variable commutes with a substitution below the abstraction level. -/
theorem csubst_toBvar (hF : hasFVar x F = false) : ∀ (t : LBTerm) (d j : Nat), j ≤ d →
    csubst F j (_root_.toBvar x (d + 1) t) = _root_.toBvar x d (csubst F j t)
  | .box, _, _, _ => rfl
  | .bvar m, d, j, _ => by
    simp only [_root_.toBvar, csubst]
    split
    · exact (toBvar_noFVar x F d hF).symm
    · split <;> rfl
  | .fvar y, d, j, hj => by
    simp only [_root_.toBvar, csubst]
    split
    · simp only [csubst]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
    · rfl
  | .lambda na b, d, j, hj => by
    simp only [_root_.toBvar, csubst, csubst_toBvar hF b (d + 1) (j + 1) (by omega)]
  | .letIn na b b', d, j, hj => by
    simp only [_root_.toBvar, csubst, csubst_toBvar hF b d j hj, csubst_toBvar hF b' (d + 1) (j + 1) (by omega)]
  | .app u v, d, j, hj => by
    simp only [_root_.toBvar, csubst, csubst_toBvar hF u d j hj, csubst_toBvar hF v d j hj]
  | .const _, _, _, _ => rfl
  | .construct i c args, d, j, hj => by
    simp only [_root_.toBvar, csubst, csubstL_toBvarList hF args d j hj]
  | .case (_, _) c brs, d, j, hj => by
    simp only [_root_.toBvar, csubst, csubst_toBvar hF c d j hj, csubstB_toBvarAlts hF brs d j hj]
  | .proj p c, d, j, hj => by simp only [_root_.toBvar, csubst, csubst_toBvar hF c d j hj]
  | .fix defs i, d, j, hj => by
    have := csubstD_toBvarDefs hF defs (d + defs.length) (j + defs.length) (by omega)
    simp only [_root_.toBvar, csubst, length_csubstD, TargetLift.length_toBvarDefs]
    rw [show d + 1 + defs.length = d + defs.length + 1 by omega, this]
  | .prim _, _, _, _ => rfl
theorem csubstL_toBvarList (hF : hasFVar x F = false) : ∀ (as : List LBTerm) (d j : Nat), j ≤ d →
    csubstL F j (_root_.toBvarList x (d + 1) as) = _root_.toBvarList x d (csubstL F j as)
  | [], _, _, _ => rfl
  | a :: as, d, j, hj => by
    simp only [_root_.toBvarList, csubstL, csubst_toBvar hF a d j hj, csubstL_toBvarList hF as d j hj]
theorem csubstB_toBvarAlts (hF : hasFVar x F = false) : ∀ (bs : List (List BinderName × LBTerm)) (d j : Nat), j ≤ d →
    csubstB F j (_root_.toBvarAlts x (d + 1) bs) = _root_.toBvarAlts x d (csubstB F j bs)
  | [], _, _, _ => rfl
  | (ns, b) :: bs, d, j, hj => by
    have := csubst_toBvar hF b (d + ns.length) (j + ns.length) (by omega)
    simp only [_root_.toBvarAlts, csubstB]
    rw [show d + 1 + ns.length = d + ns.length + 1 by omega, this, csubstB_toBvarAlts hF bs d j hj]
theorem csubstD_toBvarDefs (hF : hasFVar x F = false) : ∀ (ds : List (@FixDef LBTerm)) (d j : Nat), j ≤ d →
    csubstD F j (_root_.toBvarDefs x (d + 1) ds) = _root_.toBvarDefs x d (csubstD F j ds)
  | [], _, _, _ => rfl
  | ⟨_, b, _⟩ :: ds, d, j, hj => by
    simp only [_root_.toBvarDefs, csubstD, csubst_toBvar hF b d j hj, csubstD_toBvarDefs hF ds d j hj]
end

end

/-- A substitution for the innermost variable passes the abstraction of the fix variables further out. -/
theorem csubst_absFixAt {F : LBTerm} : ∀ (ys : List FVarId) (k : Nat) (b : LBTerm), (∀ y ∈ ys, hasFVar y F = false) →
    csubst F 0 (absFixAt ys (k + 1) b) = absFixAt ys k (csubst F 0 b)
  | [], _, _, _ => rfl
  | y :: ys, k, b, h => by
    simp only [absFixAt]
    rw [csubst_absFixAt ys (k + 1) _ fun z hz => h z (.tail _ hz), csubst_toBvar (h y (.head _)) b k 0 (Nat.zero_le _)]

/-- The fix variables `ys` replaced by the terms `Fs`, one after the other. -/
def substFix : List LBTerm → List FVarId → LBTerm → LBTerm
  | F :: Fs, y :: ys, b => substFix Fs ys (csubst F 0 (_root_.toBvar y 0 b))
  | _, _, b => b

theorem substl_absFixAt : ∀ (Fs : List LBTerm) (ys : List FVarId) (b : LBTerm), Fs.length = ys.length →
    (∀ F ∈ Fs, ∀ y, hasFVar y F = false) → substl Fs (absFixAt ys 0 b) = substFix Fs ys b
  | [], [], _, _, _ => rfl
  | F :: Fs, y :: ys, b, hl, h => by
    show substl Fs (csubst F 0 (absFixAt ys 1 (_root_.toBvar y 0 b))) = _
    rw [csubst_absFixAt ys 0 _ fun z _ => h F (.head _) z]
    exact substl_absFixAt Fs ys _ (Nat.succ.inj hl) fun G hG => h G (.tail _ hG)

/-- The unfolding of the body of a block replaces the fix variables one after the other. -/
theorem substl_absFix (Fs : List LBTerm) (xs : List FVarId) (b : LBTerm) (hl : Fs.length = xs.length)
    (h : ∀ F ∈ Fs, ∀ y, hasFVar y F = false) : substl Fs (absFix xs b) = substFix Fs xs.reverse b :=
  substl_absFixAt Fs _ b (by simpa using hl) h

theorem closedn_absFixAt : ∀ (ys : List FVarId) (k : Nat) (b : LBTerm), closedn k b = true →
    closedn (k + ys.length) (absFixAt ys k b) = true
  | [], _, _, h => h
  | y :: ys, k, b, h => by
    have := closedn_absFixAt ys (k + 1) _ (Steps.closedn_toBvar y b k h)
    rwa [show k + 1 + ys.length = k + (y :: ys).length by simp only [List.length_cons]; omega] at this

theorem closedn_absFix {xs : List FVarId} {b : LBTerm} (h : closedn 0 b = true) : closedn xs.length (absFix xs b) = true := by
  simpa [absFix] using closedn_absFixAt xs.reverse 0 b h

theorem hasFVar_absFixAt {z : FVarId} : ∀ (ys : List FVarId) (k : Nat) (b : LBTerm), hasFVar z (absFixAt ys k b) = true →
    hasFVar z b = true ∧ z ∉ ys
  | [], _, _, h => ⟨h, List.not_mem_nil⟩
  | y :: ys, k, b, h => by
    obtain ⟨h1, h2⟩ := hasFVar_absFixAt ys (k + 1) _ h
    obtain ⟨h3, h4⟩ := Steps.hasFVar_toBvar y z b k h1
    exact ⟨h3, by simp [h4, h2]⟩

/-- The free variables of an abstracted body are free variables of the body other than the fix variables. -/
theorem hasFVar_absFix {z : FVarId} {xs : List FVarId} {b : LBTerm} (h : hasFVar z (absFix xs b) = true) :
    hasFVar z b = true ∧ z ∉ xs := by
  simpa using hasFVar_absFixAt xs.reverse 0 b h

theorem closednD_of {k : Nat} : ∀ {ds : List (@FixDef LBTerm)}, (∀ d ∈ ds, closedn k d.body = true) → closednD k ds = true
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [closednD, Bool.and_eq_true]
    exact ⟨h _ (.head _), closednD_of fun d hd => h d (.tail _ hd)⟩

theorem closednD_mem {k : Nat} : ∀ {ds : List (@FixDef LBTerm)}, closednD k ds = true → ∀ d ∈ ds, closedn k d.body = true
  | ⟨_, b, _⟩ :: ds, h, d, hd => by
    simp only [closednD, Bool.and_eq_true] at h
    cases hd with
    | head => exact h.1
    | tail _ hd => exact closednD_mem h.2 d hd

theorem hasFVarD_of {z : FVarId} : ∀ {ds : List (@FixDef LBTerm)}, (∀ d ∈ ds, hasFVar z d.body = false) → hasFVarD z ds = false
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [hasFVarD, Bool.or_eq_false_iff]
    exact ⟨h _ (.head _), hasFVarD_of fun d hd => h d (.tail _ hd)⟩

theorem hasFVarD_mem {z : FVarId} : ∀ {ds : List (@FixDef LBTerm)}, hasFVarD z ds = false → ∀ d ∈ ds, hasFVar z d.body = false
  | ⟨_, b, _⟩ :: ds, h, d, hd => by
    simp only [hasFVarD, Bool.or_eq_false_iff] at h
    cases hd with
    | head => exact h.1
    | tail _ hd => exact hasFVarD_mem h.2 d hd

section
variable {ζ : Metalean.Sigs} {ℓ : Nat}

/-- The fixpoint of a block has no loose bound variable and no free variable, when the erased bodies have no loose bound variable
and no free variables but the fix variables. -/
theorem fixDefs_closed {ms : List (FixMember ζ ℓ)} (hcl : ∀ m ∈ ms, closedn 0 m.b = true)
    (hfv : ∀ m ∈ ms, ∀ y, hasFVar y m.b = true → y ∈ ms.map (·.x)) (i : Nat) :
    closedn 0 (.fix (fixDefs ms) i) = true ∧ ∀ y, hasFVar y (.fix (fixDefs ms) i) = false := by
  refine ⟨?_, fun y => ?_⟩
  · simp only [closedn, length_fixDefs, Nat.zero_add]
    refine closednD_of fun d hd => ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hd
    simpa using closedn_absFix (xs := ms.map (·.x)) (hcl m hm)
  · simp only [hasFVar]
    refine hasFVarD_of fun d hd => ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hd
    refine Bool.eq_false_iff.2 fun h => ?_
    obtain ⟨h1, h2⟩ := hasFVar_absFix h
    exact h2 (hfv m hm y h1)

/-- The closedness of the fixpoint does not depend on the member. -/
theorem fix_closed_index {ds : List (@FixDef LBTerm)} {i : Nat} (j : Nat)
    (h : closedn 0 (.fix ds i) = true ∧ ∀ y, hasFVar y (.fix ds i) = false) :
    closedn 0 (.fix ds j) = true ∧ ∀ y, hasFVar y (.fix ds j) = false := h

theorem getElem?_fixDefs {ms : List (FixMember ζ ℓ)} {i : Nat} {m : FixMember ζ ℓ} (h : ms[i]? = some m) :
    (fixDefs ms)[i]? = some ⟨fixDefName m.name, absFix (ms.map (·.x)) m.b, 0⟩ := by
  simp [fixDefs, h]

/-- The one step of `cunfoldFix` at a member of a block. -/
theorem cunfoldFix_fixDefs {ms : List (FixMember ζ ℓ)} {i : Nat} {m : FixMember ζ ℓ} (h : ms[i]? = some m)
    (hfv : ∀ y, hasFVar y (.fix (fixDefs ms) i) = false) :
    cunfoldFix (fixDefs ms) i = some (0, substFix (fixSubst (fixDefs ms)) (ms.map (·.x)).reverse m.b) := by
  simp only [cunfoldFix, getElem?_fixDefs h, Option.map_some]
  rw [substl_absFix _ _ _ (by simp [fixSubst, length_fixDefs])]
  intro F hF y
  simp only [fixSubst, List.mem_map] at hF
  obtain ⟨j, -, rfl⟩ := hF
  exact hfv y

/-- In the locals of a block, the fix variable of a member stands for the member's translation. -/
theorem findFix_fixCtx : ∀ {ms : List (FixMember ζ ℓ)}, (ms.map (·.x)).Nodup → ∀ m ∈ ms, (fixCtx ms).findFix m.x = some m.t
  | m₀ :: ms, hn, m, hm => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [fixCtx, List.map_cons, MLCtx.findFix]
    cases hm with
    | head => rw [ite_eq_left ((fvarId_beq_iff _ _).mpr rfl)]; rfl
    | tail _ hm =>
      have hne : ¬ (m₀.x == m.x) = true := fun h =>
        hn.1 ((fvarId_beq_iff _ _).mp h ▸ List.mem_map_of_mem (f := fun m : FixMember ζ ℓ => m.x) hm)
      rw [ite_eq_right hne]
      exact findFix_fixCtx hn.2 m hm

end

end EraseProof
