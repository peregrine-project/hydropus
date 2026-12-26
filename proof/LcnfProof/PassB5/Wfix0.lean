import LcnfProof.PassB5.Guarded0
import EraseProof.Spec

/-!
# The relaxed condition `wfix` (`G0`) under the term operations of the erasure relation

`G0.wfix t`: every fixpoint definition in `t` has `principalArgIdx = 0` or begins with at least
`principalArgIdx + 1` λs (`PassB5/GuardedRepr0.lean`). It is preserved by closed substitution
(`csubst`, `substl`), lifting (`lbLift`) and abstraction of a free variable (`toBvar`), and it
holds for application and λ spines of terms that satisfy it, and for the fixpoint `recFix` that
the eraser builds for a recursor (its bodies are `λ`s over the binders of the motive, with
`principalArgIdx` the number of binders minus one, around a `case` or a spine without fixpoints).
-/

open Lean EraseProof Erasure

namespace LcnfProof.LBEnv.G0

/-! ## Spines -/

theorem wfix_foldl_app : ∀ (args : List LBTerm) (h : LBTerm),
    wfix (args.foldl .app h) = (wfix h && args.all wfix)
  | [], h => by simp
  | a :: as, h => by
    rw [List.foldl_cons, wfix_foldl_app as, List.all_cons]
    simp only [wfix, Bool.and_assoc]

theorem wfix_mkApps (f : LBTerm) (args : List LBTerm) :
    wfix (mkApps f args) = (wfix f && args.all wfix) := by
  rw [← wfix_foldl_app]
  induction args generalizing f with
  | nil => rfl
  | cons a as ih => simp only [mkApps, List.foldl_cons]; exact ih _

theorem wfix_foldr_lam {α : Type} (g : α → BinderName) (inner : LBTerm) :
    ∀ (l : List α), wfix (l.foldr (fun x b => .lambda (g x) b) inner) = wfix inner
  | [] => rfl
  | _ :: l => by simp only [List.foldr_cons, wfix]; exact wfix_foldr_lam g inner l

theorem wfix_foldr_lam' (inner : LBTerm) :
    ∀ (l : List BinderName), wfix (l.foldr LBTerm.lambda inner) = wfix inner
  | [] => rfl
  | _ :: l => by simp only [List.foldr_cons, wfix]; exact wfix_foldr_lam' inner l

theorem lamsAtLeast_foldr {α : Type} (g : α → BinderName) (inner : LBTerm) :
    ∀ (l : List α), l ≠ [] →
      lamsAtLeast (l.length - 1) (l.foldr (fun x b => .lambda (g x) b) inner) = true
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: y :: l, _ => by
    have := lamsAtLeast_foldr g inner (y :: l) (by simp)
    simpa [lamsAtLeast] using this

theorem wfixL_iff : ∀ (l : List LBTerm), wfixL l = l.all wfix
  | [] => rfl
  | a :: as => by simp only [wfixL, List.all_cons, wfixL_iff as]

theorem wfixB_iff : ∀ (l : List (List BinderName × LBTerm)), wfixB l = l.all (fun b => wfix b.2)
  | [] => rfl
  | _ :: as => by simp only [wfixB, List.all_cons, wfixB_iff as]

/-! ## Operations that keep the shape of λs -/

theorem lamsAtLeast_csubst (t : LBTerm) : ∀ (r k : Nat) (b : LBTerm),
    lamsAtLeast r b = true → lamsAtLeast r (csubst t k b) = true
  | 0, _, .lambda _ _, _ => rfl
  | r + 1, k, .lambda _ b, h => by
    simp only [lamsAtLeast, csubst] at h ⊢; exact lamsAtLeast_csubst t r (k + 1) b h
  | 0, _, .box, h | 0, _, .bvar _, h | 0, _, .fvar _, h | 0, _, .letIn .., h
  | 0, _, .app .., h | 0, _, .const _, h | 0, _, .construct .., h | 0, _, .case .., h
  | 0, _, .proj .., h | 0, _, .fix .., h | 0, _, .prim _, h => by simp [lamsAtLeast] at h
  | _ + 1, _, .box, h | _ + 1, _, .bvar _, h | _ + 1, _, .fvar _, h
  | _ + 1, _, .letIn .., h | _ + 1, _, .app .., h | _ + 1, _, .const _, h
  | _ + 1, _, .construct .., h | _ + 1, _, .case .., h | _ + 1, _, .proj .., h
  | _ + 1, _, .fix .., h | _ + 1, _, .prim _, h => by simp [lamsAtLeast] at h

theorem lamsAtLeast_lbLift (n : Nat) : ∀ (r k : Nat) (b : LBTerm),
    lamsAtLeast r b = true → lamsAtLeast r (lbLift n k b) = true
  | 0, _, .lambda _ _, _ => rfl
  | r + 1, k, .lambda _ b, h => by
    simp only [lamsAtLeast, lbLift] at h ⊢; exact lamsAtLeast_lbLift n r (k + 1) b h
  | 0, _, .box, h | 0, _, .bvar _, h | 0, _, .fvar _, h | 0, _, .letIn .., h
  | 0, _, .app .., h | 0, _, .const _, h | 0, _, .construct .., h | 0, _, .case .., h
  | 0, _, .proj .., h | 0, _, .fix .., h | 0, _, .prim _, h => by simp [lamsAtLeast] at h
  | _ + 1, _, .box, h | _ + 1, _, .bvar _, h | _ + 1, _, .fvar _, h
  | _ + 1, _, .letIn .., h | _ + 1, _, .app .., h | _ + 1, _, .const _, h
  | _ + 1, _, .construct .., h | _ + 1, _, .case .., h | _ + 1, _, .proj .., h
  | _ + 1, _, .fix .., h | _ + 1, _, .prim _, h => by simp [lamsAtLeast] at h

theorem lamsAtLeast_toBvar (x : FVarId) : ∀ (r k : Nat) (b : LBTerm),
    lamsAtLeast r b = true → lamsAtLeast r (toBvar x k b) = true
  | 0, _, .lambda _ _, _ => by simp [toBvar, lamsAtLeast]
  | r + 1, k, .lambda _ b, h => by
    simp only [lamsAtLeast, toBvar] at h ⊢; exact lamsAtLeast_toBvar x r (k + 1) b h
  | 0, _, .box, h | 0, _, .bvar _, h | 0, _, .fvar _, h | 0, _, .letIn .., h
  | 0, _, .app .., h | 0, _, .const _, h | 0, _, .construct .., h | 0, _, .case .., h
  | 0, _, .proj .., h | 0, _, .fix .., h | 0, _, .prim _, h => by simp [lamsAtLeast] at h
  | _ + 1, _, .box, h | _ + 1, _, .bvar _, h | _ + 1, _, .fvar _, h
  | _ + 1, _, .letIn .., h | _ + 1, _, .app .., h | _ + 1, _, .const _, h
  | _ + 1, _, .construct .., h | _ + 1, _, .case .., h | _ + 1, _, .proj .., h
  | _ + 1, _, .fix .., h | _ + 1, _, .prim _, h => by simp [lamsAtLeast] at h

/-! ## `csubst` -/

section
variable (t : LBTerm) (ht : wfix t = true)
include ht

mutual
theorem wfix_csubst : ∀ (k : Nat) (b : LBTerm), wfix b = true → wfix (csubst t k b) = true
  | _, .box, _ => rfl
  | k, .bvar n, _ => by
    simp only [csubst]
    split
    · exact ht
    · split <;> rfl
  | _, .fvar _, _ => rfl
  | k, .lambda _ b, h => by
    simp only [csubst, wfix] at h ⊢; exact wfix_csubst (k + 1) b h
  | k, .letIn _ b b', h => by
    simp only [csubst, wfix, Bool.and_eq_true] at h ⊢
    exact ⟨wfix_csubst k b h.1, wfix_csubst (k + 1) b' h.2⟩
  | k, .app u v, h => by
    simp only [csubst, wfix, Bool.and_eq_true] at h ⊢
    exact ⟨wfix_csubst k u h.1, wfix_csubst k v h.2⟩
  | _, .const _, _ => rfl
  | k, .construct _ _ args, h => by
    simp only [csubst, wfix] at h ⊢; exact wfix_csubstL k args h
  | k, .case _ c brs, h => by
    simp only [csubst, wfix, Bool.and_eq_true] at h ⊢
    exact ⟨wfix_csubst k c h.1, wfix_csubstB k brs h.2⟩
  | k, .proj _ c, h => by
    simp only [csubst, wfix] at h ⊢; exact wfix_csubst k c h
  | k, .fix defs _, h => by
    simp only [csubst, wfix] at h ⊢; exact wfix_csubstD _ defs h
  | _, .prim _, _ => rfl
theorem wfix_csubstL : ∀ (k : Nat) (l : List LBTerm), wfixL l = true →
    wfixL (csubstL t k l) = true
  | _, [], _ => rfl
  | k, a :: as, h => by
    simp only [csubstL, wfixL, Bool.and_eq_true] at h ⊢
    exact ⟨wfix_csubst k a h.1, wfix_csubstL k as h.2⟩
theorem wfix_csubstB : ∀ (k : Nat) (l : List (List BinderName × LBTerm)), wfixB l = true →
    wfixB (csubstB t k l) = true
  | _, [], _ => rfl
  | k, (ns, b) :: bs, h => by
    simp only [csubstB, wfixB, Bool.and_eq_true] at h ⊢
    exact ⟨wfix_csubst (k + ns.length) b h.1, wfix_csubstB k bs h.2⟩
theorem wfix_csubstD : ∀ (k : Nat) (l : List (@FixDef LBTerm)), wfixD l = true →
    wfixD (csubstD t k l) = true
  | _, [], _ => rfl
  | k, ⟨_, b, r⟩ :: ds, h => by
    simp only [csubstD, wfixD, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
    exact ⟨⟨h.1.1.imp id (lamsAtLeast_csubst t r k b), wfix_csubst k b h.1.2⟩,
      wfix_csubstD k ds h.2⟩
end
end

theorem wfix_substl : ∀ (ts : List LBTerm), (∀ t ∈ ts, wfix t = true) → ∀ (b : LBTerm),
    wfix b = true → wfix (substl ts b) = true
  | [], _, b, h => h
  | t :: ts, hts, b, h => by
    unfold substl
    rw [List.foldl_cons]
    exact wfix_substl ts (fun u hu => hts u (List.mem_cons_of_mem _ hu)) _
      (wfix_csubst t (hts t List.mem_cons_self) 0 b h)

/-! ## `lbLift` -/

section
variable (n : Nat)

mutual
theorem wfix_lbLift : ∀ (k : Nat) (b : LBTerm), wfix b = true → wfix (lbLift n k b) = true
  | _, .box, _ => rfl
  | k, .bvar i, _ => by simp only [lbLift]; split <;> rfl
  | _, .fvar _, _ => rfl
  | k, .lambda _ b, h => by
    simp only [lbLift, wfix] at h ⊢; exact wfix_lbLift (k + 1) b h
  | k, .letIn _ b b', h => by
    simp only [lbLift, wfix, Bool.and_eq_true] at h ⊢
    exact ⟨wfix_lbLift k b h.1, wfix_lbLift (k + 1) b' h.2⟩
  | k, .app u v, h => by
    simp only [lbLift, wfix, Bool.and_eq_true] at h ⊢
    exact ⟨wfix_lbLift k u h.1, wfix_lbLift k v h.2⟩
  | _, .const _, _ => rfl
  | k, .construct _ _ args, h => by
    simp only [lbLift, wfix] at h ⊢; exact wfix_lbLiftL k args h
  | k, .case _ c brs, h => by
    simp only [lbLift, wfix, Bool.and_eq_true] at h ⊢
    exact ⟨wfix_lbLift k c h.1, wfix_lbLiftB k brs h.2⟩
  | k, .proj _ c, h => by
    simp only [lbLift, wfix] at h ⊢; exact wfix_lbLift k c h
  | k, .fix defs _, h => by
    simp only [lbLift, wfix] at h ⊢; exact wfix_lbLiftD _ defs h
  | _, .prim _, _ => rfl
theorem wfix_lbLiftL : ∀ (k : Nat) (l : List LBTerm), wfixL l = true →
    wfixL (lbLiftL n k l) = true
  | _, [], _ => rfl
  | k, a :: as, h => by
    simp only [lbLiftL, wfixL, Bool.and_eq_true] at h ⊢
    exact ⟨wfix_lbLift k a h.1, wfix_lbLiftL k as h.2⟩
theorem wfix_lbLiftB : ∀ (k : Nat) (l : List (List BinderName × LBTerm)), wfixB l = true →
    wfixB (lbLiftB n k l) = true
  | _, [], _ => rfl
  | k, (ns, b) :: bs, h => by
    simp only [lbLiftB, wfixB, Bool.and_eq_true] at h ⊢
    exact ⟨wfix_lbLift (k + ns.length) b h.1, wfix_lbLiftB k bs h.2⟩
theorem wfix_lbLiftD : ∀ (k : Nat) (l : List (@FixDef LBTerm)), wfixD l = true →
    wfixD (lbLiftD n k l) = true
  | _, [], _ => rfl
  | k, ⟨_, b, r⟩ :: ds, h => by
    simp only [lbLiftD, wfixD, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
    exact ⟨⟨h.1.1.imp id (lamsAtLeast_lbLift n r k b), wfix_lbLift k b h.1.2⟩,
      wfix_lbLiftD k ds h.2⟩
end
end

/-! ## `toBvar` -/

section
variable (x : FVarId)

mutual
theorem wfix_toBvar : ∀ (k : Nat) (b : LBTerm), wfix b = true → wfix (toBvar x k b) = true
  | _, .box, _ => by simp [toBvar, wfix]
  | _, .bvar _, _ => by simp [toBvar, wfix]
  | _, .fvar y, _ => by simp only [toBvar]; split <;> rfl
  | k, .lambda _ b, h => by
    simp only [toBvar, wfix] at h ⊢; exact wfix_toBvar (k + 1) b h
  | k, .letIn _ b b', h => by
    simp only [toBvar, wfix, Bool.and_eq_true] at h ⊢
    exact ⟨wfix_toBvar k b h.1, wfix_toBvar (k + 1) b' h.2⟩
  | k, .app u v, h => by
    simp only [toBvar, wfix, Bool.and_eq_true] at h ⊢
    exact ⟨wfix_toBvar k u h.1, wfix_toBvar k v h.2⟩
  | _, .const _, _ => by simp [toBvar, wfix]
  | k, .construct _ _ args, h => by
    simp only [toBvar, wfix] at h ⊢; exact wfix_toBvarList k args h
  | k, .case (_, _) c brs, h => by
    simp only [toBvar, wfix, Bool.and_eq_true] at h ⊢
    exact ⟨wfix_toBvar k c h.1, wfix_toBvarAlts k brs h.2⟩
  | k, .proj _ c, h => by
    simp only [toBvar, wfix] at h ⊢; exact wfix_toBvar k c h
  | k, .fix defs _, h => by
    simp only [toBvar, wfix] at h ⊢; exact wfix_toBvarDefs _ defs h
  | _, .prim _, _ => by simp [toBvar, wfix]
theorem wfix_toBvarList : ∀ (k : Nat) (l : List LBTerm), wfixL l = true →
    wfixL (toBvarList x k l) = true
  | _, [], _ => rfl
  | k, a :: as, h => by
    simp only [toBvarList, wfixL, Bool.and_eq_true] at h ⊢
    exact ⟨wfix_toBvar k a h.1, wfix_toBvarList k as h.2⟩
theorem wfix_toBvarAlts : ∀ (k : Nat) (l : List (List BinderName × LBTerm)), wfixB l = true →
    wfixB (toBvarAlts x k l) = true
  | _, [], _ => rfl
  | k, (ns, b) :: bs, h => by
    simp only [toBvarAlts, wfixB, Bool.and_eq_true] at h ⊢
    exact ⟨wfix_toBvar (k + ns.length) b h.1, wfix_toBvarAlts k bs h.2⟩
theorem wfix_toBvarDefs : ∀ (k : Nat) (l : List (@FixDef LBTerm)), wfixD l = true →
    wfixD (toBvarDefs x k l) = true
  | _, [], _ => rfl
  | k, ⟨_, b, r⟩ :: ds, h => by
    simp only [toBvarDefs, wfixD, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
    exact ⟨⟨h.1.1.imp id (lamsAtLeast_toBvar x r k b), wfix_toBvar k b h.1.2⟩,
      wfix_toBvarDefs k ds h.2⟩
end
end

/-! ## `recLets` and `recFix` -/

theorem wfix_recLets : ∀ (d : Nat) (ms : List (LBTerm × RecMinor)) (b : LBTerm),
    (∀ m ∈ ms, wfix m.1 = true) → wfix b = true → wfix (recLets d ms b) = true
  | _, [], _, _, hb => hb
  | d, (m, mi) :: ms, b, hm, hb => by
    simp only [recLets, wfix, Bool.and_eq_true]
    exact ⟨wfix_lbLift d 0 m (hm _ List.mem_cons_self),
      wfix_recLets (d + 1) ms b (fun m' hm' => hm m' (List.mem_cons_of_mem _ hm')) hb⟩

theorem all_wfix_of_forall {l : List LBTerm} (h : ∀ a ∈ l, wfix a = true) : l.all wfix = true :=
  List.all_eq_true.mpr h

theorem wfixD_of_forall : ∀ (ds : List (@FixDef LBTerm)),
    (∀ d ∈ ds, (d.principalArgIdx = 0 ∨ lamsAtLeast d.principalArgIdx d.body = true) ∧
      wfix d.body = true) → wfixD ds = true
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, h => by
    simp only [wfixD, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨h _ List.mem_cons_self, wfixD_of_forall ds fun d hd => h d (List.mem_cons_of_mem _ hd)⟩

/-- An argument of the alternative or the induction hypothesis built by `recFix`: no fixpoint. -/
theorem wfix_ih_spine (L : Nat) (call : LBTerm) (hc : wfix call = true) (fld : LBTerm)
    (hf : wfix fld = true) (bs : List Name) :
    wfix (bs.foldr (fun y b => .lambda (binderNameOf y) b)
      (.app call ((List.range L).foldl (fun a y => .app a (.bvar (L - 1 - y))) fld))) = true := by
  rw [wfix_foldr_lam]
  simp only [wfix, Bool.and_eq_true]
  refine ⟨hc, ?_⟩
  have : ∀ (l : List Nat) (a : LBTerm), wfix a = true →
      wfix (l.foldl (fun a y => .app a (.bvar (L - 1 - y))) a) = true := by
    intro l
    induction l with
    | nil => intro a ha; exact ha
    | cons y l ih =>
      intro a ha
      rw [List.foldl_cons]
      exact ih _ (by simp [wfix, ha])
  exact this _ _ hf

theorem wfix_replicate_box (k : Nat) (h : LBTerm) (hh : wfix h = true) :
    wfix ((List.replicate k LBTerm.box).foldl .app h) = true := by
  rw [wfix_foldl_app]
  simp only [Bool.and_eq_true]
  exact ⟨hh, List.all_eq_true.mpr fun a ha => by rw [(List.mem_replicate.mp ha).2]; rfl⟩

/-- The fixpoint of a recursor's block satisfies `wfix`. -/
theorem wfix_recFix (N npars : Nat) (direct : Bool) (members : List RecMember) (j : Nat) :
    wfix (recFix N npars direct members j) = true := by
  unfold recFix
  simp only [wfix]
  apply wfixD_of_forall
  intro d hd
  obtain ⟨mem, -, rfl⟩ := List.mem_map.mp hd
  refine ⟨?_, ?_⟩
  · rcases hb : mem.binders with _ | ⟨y, ys⟩
    · exact .inl (by simp)
    · exact .inr (lamsAtLeast_foldr _ _ _ (by simp))
  · rw [wfix_foldr_lam]
    split
    · apply wfix_replicate_box
      rw [wfix_foldr_lam']
      rw [wfix_foldl_app]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_append, List.mem_map]
      refine ⟨rfl, ?_⟩
      rintro a (⟨f, -, rfl⟩ | ⟨h, -, rfl⟩)
      · split <;> rfl
      · exact wfix_ih_spine _ _ (wfix_replicate_box _ _ rfl) _ (by split <;> rfl) _
    · simp only [wfix, Bool.and_eq_true]
      refine ⟨trivial, ?_⟩
      rw [wfixB_iff]
      refine List.all_eq_true.mpr fun br hbr => ?_
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hbr
      dsimp only
      rw [wfix_foldl_app]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_append, List.mem_map]
      refine ⟨rfl, ?_⟩
      rintro a (⟨f, -, rfl⟩ | ⟨h, -, rfl⟩)
      · split <;> rfl
      · exact wfix_ih_spine _ _ (wfix_replicate_box _ _ rfl) _ (by split <;> rfl) _

end LcnfProof.LBEnv.G0
