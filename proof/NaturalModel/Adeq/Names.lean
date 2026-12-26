import NaturalModel.Struct3.AnonNames

set_option autoImplicit false

/-!
# The declarations a λ□ term refers to

`nm K t`: every name `t` refers to (constants, and the block names of constructors, `case` and
projections) satisfies `K`. A run consults the declarations only at such names, so a run transfers
between declaration lists that agree on `K` (`AlphaSimK.lean`). This file gives the closure
properties of `nm`: substitution (`nm_csubst`, `nm_substl`), application spines (`nm_mkApps`),
anonymous binders (`nm_an`) and the unfolding of fixpoints (`nm_cunfoldFix`).
-/

namespace NaturalModel.Adeq

open EraseProof NaturalModel.Struct3.Anon

variable (K : Kername → Bool)

mutual
/-- The names a term refers to satisfy `K`. -/
def nm : LBTerm → Bool
  | .box => true
  | .bvar _ => true
  | .fvar _ => true
  | .lambda _ b => nm b
  | .letIn _ b b' => nm b && nm b'
  | .app u v => nm u && nm v
  | .const kn => K kn
  | .construct i _ args => K i.mutualBlockName && nmL args
  | .case ip c brs => K ip.1.mutualBlockName && nm c && nmB brs
  | .proj p c => K p.indType.mutualBlockName && nm c
  | .fix defs _ => nmD defs
  | .prim _ => true
def nmL : List LBTerm → Bool
  | [] => true
  | a :: as => nm a && nmL as
def nmB : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => nm b && nmB bs
def nmD : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => nm b && nmD ds
end

variable {K}

theorem nmL_iff : ∀ as : List LBTerm, nmL K as = true ↔ ∀ a ∈ as, nm K a = true
  | [] => by simp [nmL]
  | a :: as => by simp [nmL, nmL_iff as]

theorem nmB_iff : ∀ bs : List (List BinderName × LBTerm),
    nmB K bs = true ↔ ∀ b ∈ bs, nm K b.2 = true
  | [] => by simp [nmB]
  | (ns, b) :: bs => by simp [nmB, nmB_iff bs]

theorem nmD_iff : ∀ ds : List (@FixDef LBTerm), nmD K ds = true ↔ ∀ d ∈ ds, nm K d.body = true
  | [] => by simp [nmD]
  | ⟨_, b, _⟩ :: ds => by simp [nmD, nmD_iff ds]

mutual
theorem nm_csubst {t : LBTerm} (ht : nm K t = true) : ∀ (u : LBTerm) (k : Nat),
    nm K u = true → nm K (csubst t k u) = true
  | .box, _, _ => rfl
  | .bvar n, k, _ => by
    by_cases h1 : k = n <;> by_cases h2 : k < n <;> simp [csubst, nm, h1, h2, ht]
  | .fvar _, _, _ => rfl
  | .lambda na b, k, h => by simp only [csubst, nm] at h ⊢; exact nm_csubst ht b (k + 1) h
  | .letIn na b b', k, h => by
    simp only [csubst, nm, Bool.and_eq_true] at h ⊢
    exact ⟨nm_csubst ht b k h.1, nm_csubst ht b' (k + 1) h.2⟩
  | .app u v, k, h => by
    simp only [csubst, nm, Bool.and_eq_true] at h ⊢
    exact ⟨nm_csubst ht u k h.1, nm_csubst ht v k h.2⟩
  | .const _, _, h => h
  | .construct i c args, k, h => by
    simp only [csubst, nm, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, nmL_csubst ht args k h.2⟩
  | .case ip c brs, k, h => by
    simp only [csubst, nm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, nm_csubst ht c k h.1.2⟩, nmB_csubst ht brs k h.2⟩
  | .proj p c, k, h => by
    simp only [csubst, nm, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, nm_csubst ht c k h.2⟩
  | .fix defs i, k, h => by
    simp only [csubst, nm] at h ⊢
    exact nmD_csubst ht defs (k + defs.length) h
  | .prim _, _, _ => rfl
theorem nmL_csubst {t : LBTerm} (ht : nm K t = true) : ∀ (as : List LBTerm) (k : Nat),
    nmL K as = true → nmL K (csubstL t k as) = true
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [csubstL, nmL, Bool.and_eq_true] at h ⊢
    exact ⟨nm_csubst ht a k h.1, nmL_csubst ht as k h.2⟩
theorem nmB_csubst {t : LBTerm} (ht : nm K t = true) :
    ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    nmB K bs = true → nmB K (csubstB t k bs) = true
  | [], _, _ => rfl
  | (ns, b) :: bs, k, h => by
    simp only [csubstB, nmB, Bool.and_eq_true] at h ⊢
    exact ⟨nm_csubst ht b (k + ns.length) h.1, nmB_csubst ht bs k h.2⟩
theorem nmD_csubst {t : LBTerm} (ht : nm K t = true) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    nmD K ds = true → nmD K (csubstD t k ds) = true
  | [], _, _ => rfl
  | ⟨nm', b, r⟩ :: ds, k, h => by
    simp only [csubstD, nmD, Bool.and_eq_true] at h ⊢
    exact ⟨nm_csubst ht b k h.1, nmD_csubst ht ds k h.2⟩
end

theorem nm_substl : ∀ (ts : List LBTerm) (b : LBTerm), (∀ t ∈ ts, nm K t = true) →
    nm K b = true → nm K (substl ts b) = true
  | [], _, _, hb => hb
  | t :: ts, b, h, hb => by
    simp only [substl, List.foldl_cons] at *
    exact nm_substl ts (csubst t 0 b) (fun u hu => h u (List.mem_cons_of_mem _ hu))
      (nm_csubst (h t List.mem_cons_self) b 0 hb)

theorem nm_mkApps : ∀ (as : List LBTerm) (h : LBTerm),
    nm K (mkApps h as) = true ↔ nm K h = true ∧ ∀ a ∈ as, nm K a = true
  | [], h => by simp [mkApps]
  | a :: as, h => by
    rw [mkApps, nm_mkApps as]
    simp only [nm, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    exact and_assoc

mutual
theorem nm_an : ∀ t : LBTerm, nm K (an t) = nm K t
  | .box => rfl
  | .bvar _ => rfl
  | .fvar _ => rfl
  | .lambda _ b => by simp only [an, nm, nm_an b]
  | .letIn _ b b' => by simp only [an, nm, nm_an b, nm_an b']
  | .app u v => by simp only [an, nm, nm_an u, nm_an v]
  | .const _ => rfl
  | .construct _ _ args => by simp only [an, nm, nmL_anL args]
  | .case _ c brs => by simp only [an, nm, nm_an c, nmB_anB brs]
  | .proj _ c => by simp only [an, nm, nm_an c]
  | .fix defs _ => by simp only [an, nm, nmD_anD defs]
  | .prim _ => rfl
theorem nmL_anL : ∀ as : List LBTerm, nmL K (anL as) = nmL K as
  | [] => rfl
  | a :: as => by simp only [anL, nmL, nm_an a, nmL_anL as]
theorem nmB_anB : ∀ bs : List (List BinderName × LBTerm), nmB K (anB bs) = nmB K bs
  | [] => rfl
  | (_, b) :: bs => by simp only [anB, nmB, nm_an b, nmB_anB bs]
theorem nmD_anD : ∀ ds : List (@FixDef LBTerm), nmD K (anD ds) = nmD K ds
  | [] => rfl
  | ⟨_, b, _⟩ :: ds => by simp only [anD, nmD, nm_an b, nmD_anD ds]
end

theorem nm_fixSubst {ds : List (@FixDef LBTerm)} (h : nmD K ds = true) :
    ∀ t ∈ fixSubst ds, nm K t = true := by
  intro t ht
  simp only [fixSubst, List.mem_map, List.mem_reverse, List.mem_range] at ht
  obtain ⟨i, -, rfl⟩ := ht
  simpa [nm] using h

theorem nm_cunfoldFix {ds : List (@FixDef LBTerm)} (h : nmD K ds = true) {i narg : Nat}
    {fn : LBTerm} (hu : cunfoldFix ds i = some (narg, fn)) : nm K fn = true := by
  unfold cunfoldFix at hu
  cases hd : ds[i]? with
  | none => rw [hd] at hu; cases hu
  | some d =>
    rw [hd] at hu
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨-, rfl⟩ := hu
    exact nm_substl _ _ (nm_fixSubst h) ((nmD_iff ds).1 h d (List.mem_of_getElem? hd))

end NaturalModel.Adeq
