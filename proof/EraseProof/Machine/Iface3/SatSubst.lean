import EraseProof.Machine.Iface3.SatErase

/-!
# `opsSatT` under the substitution of a closed term

`opsSatT_csubst`: substituting a closed term with `opsSatT 0` for a bound variable keeps
`opsSatT` (the rule `recFix` of `ErasesMR` substitutes the erased minors into the recursor's
fixpoint, `substl`). Inside a `λ` the substituted index is at least one, so `bvar 0`, the binder of
the `λ`, and the limb spines are untouched (`csubst_of_spine`), and a near-spine after the
substitution was one before (`nearSpine_of_csubst`): `limbsOK` is kept (`limbsOK_csubst`).

Counterpart: none.
-/

open Lean EraseProof AsmNat
open LcnfProof.PassB.N

namespace EraseProof.Machine.Iface3

theorem nearSpine_of_closed : ∀ {w : LBTerm}, closedn 0 w = true → nearSpine w = false
  | .bvar i, h => by simp [closedn] at h
  | .app f a, h => by
    simp only [closedn, Bool.and_eq_true] at h
    have := nearSpine_of_closed h.1
    cases a with
    | prim _ => simp only [nearSpine]; exact this
    | bvar j =>
      cases j with
      | zero => simp [closedn] at h
      | succ j => simp [closedn] at h
    | _ => simp [nearSpine]
  | .box, _ => rfl
  | .fvar _, _ => rfl
  | .lambda _ _, _ => rfl
  | .letIn _ _ _, _ => rfl
  | .const _, _ => rfl
  | .construct _ _ _, _ => rfl
  | .case _ _ _, _ => rfl
  | .proj _ _, _ => rfl
  | .fix _ _, _ => rfl
  | .prim _, _ => rfl

theorem nearSpine_of_csubst {w : LBTerm} (hw : closedn 0 w = true) : ∀ {k : Nat} (b : LBTerm),
    1 ≤ k → nearSpine (csubst w k b) = true → nearSpine b = true
  | k, .bvar n, hk, h => by
    simp only [csubst] at h
    split at h
    · rw [nearSpine_of_closed hw] at h; cases h
    · split at h
      · rename_i h1 h2
        cases hn : n - 1 with
        | zero => omega
        | succ m => rw [hn] at h; simp [nearSpine] at h
      · exact h
  | k, .app f a, hk, h => by
    simp only [csubst] at h
    have hf : ∀ g, nearSpine (.app (csubst w k f) g) = true →
        (∃ p, g = .prim p) ∨ (∃ j, g = .bvar (j + 1)) := by
      intro g hg
      cases g with
      | prim p => exact .inl ⟨p, rfl⟩
      | bvar j =>
        cases j with
        | zero => simp [nearSpine] at hg
        | succ j => exact .inr ⟨j, rfl⟩
      | _ => simp [nearSpine] at hg
    rcases hf _ h with ⟨p, hp⟩ | ⟨j, hj⟩
    · rw [hp] at h
      simp only [nearSpine] at h
      have ihf := nearSpine_of_csubst hw f hk h
      cases a with
      | prim q => simp only [nearSpine]; exact ihf
      | bvar n =>
        cases n with
        | zero => simp [csubst] at hp; grind
        | succ n => simp only [nearSpine]; exact ihf
      | _ => simp [csubst] at hp
    · rw [hj] at h
      simp only [nearSpine] at h
      have ihf := nearSpine_of_csubst hw f hk h
      cases a with
      | prim q => simp only [nearSpine]; exact ihf
      | bvar n =>
        cases n with
        | zero =>
          simp only [csubst] at hj
          split at hj
          · omega
          · split at hj <;> [omega; cases hj]
        | succ n => simp only [nearSpine]; exact ihf
      | _ => simp [csubst] at hj
  | _, .box, _, h => h
  | _, .fvar _, _, h => h
  | _, .lambda _ _, _, h => by simp [csubst, nearSpine] at h
  | _, .letIn _ _ _, _, h => by simp [csubst, nearSpine] at h
  | _, .const _, _, h => h
  | _, .construct _ _ _, _, h => by simp [csubst, nearSpine] at h
  | _, .case _ _ _, _, h => by simp [csubst, nearSpine] at h
  | _, .proj _ _, _, h => by simp [csubst, nearSpine] at h
  | _, .fix _ _, _, h => by simp [csubst, nearSpine] at h
  | _, .prim _, _, h => h

theorem csubst_of_spine (w : LBTerm) : ∀ {k : Nat} (b : LBTerm) {ds : List Nat}, 1 ≤ k →
    AsmNat.spine b = some ds → csubst w k b = b
  | k, .bvar n, ds, hk, h => by
    cases n with
    | zero =>
      simp only [csubst]
      split
      · omega
      · split <;> first | omega | rfl
    | succ n => simp [AsmNat.spine] at h
  | k, .app f a, ds, hk, h => by
    simp only [AsmNat.spine] at h
    split at h
    · rename_i ds' d hf ha
      simp only [csubst]
      rw [csubst_of_spine w f hk hf]
      cases a with
      | prim p => rfl
      | _ => simp [primVal?] at ha
    · cases h
  | _, .box, _, _, h => by simp [AsmNat.spine] at h
  | _, .fvar _, _, _, h => by simp [AsmNat.spine] at h
  | _, .lambda _ _, _, _, h => by simp [AsmNat.spine] at h
  | _, .letIn _ _ _, _, _, h => by simp [AsmNat.spine] at h
  | _, .const _, _, _, h => by simp [AsmNat.spine] at h
  | _, .construct _ _ _, _, _, h => by simp [AsmNat.spine] at h
  | _, .case _ _ _, _, _, h => by simp [AsmNat.spine] at h
  | _, .proj _ _, _, _, h => by simp [AsmNat.spine] at h
  | _, .fix _ _, _, _, h => by simp [AsmNat.spine] at h
  | _, .prim _, _, _, h => by simp [AsmNat.spine] at h

theorem limbsOK_csubst {w : LBTerm} (hw : closedn 0 w = true) {k : Nat} (hk : 1 ≤ k)
    (na : BinderName) (b : LBTerm) (h : limbsOK na b = true) : limbsOK na (csubst w k b) = true := by
  cases na with
  | anon => rfl
  | named s =>
    simp only [limbsOK, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
      Option.isSome_iff_exists] at h ⊢
    rcases h with (h | h) | ⟨ds, hds⟩
    · exact .inl (.inl h)
    · by_cases hn : nearSpine (csubst w k b) = true
      · rw [nearSpine_of_csubst hw b hk hn] at h; cases h
      · exact .inl (.inr (by simpa using hn))
    · exact .inr ⟨ds, by rw [csubst_of_spine w b hk hds]; exact hds⟩

mutual
/-- **`opsSatT` under the substitution of a closed term with `opsSatT 0`.** -/
theorem opsSatT_csubst {w : LBTerm} (hw : closedn 0 w = true) (hw0 : opsSatT 0 w = true) :
    ∀ (j k : Nat) (t : LBTerm), opsSatT k t = true → opsSatT k (csubst w j t) = true
  | j, k, .app f a, h => by
    rw [opsSatT_app, Bool.and_eq_true] at h
    simp only [csubst]
    rw [opsSatT_app, Bool.and_eq_true]
    exact ⟨opsSatT_csubst hw hw0 j (k + 1) f h.1, opsSatT_csubst hw hw0 j 0 a h.2⟩
  | j, k, .lambda na b, h => by
    simp only [opsSatT, Bool.and_eq_true] at h
    simp only [csubst, opsSatT, Bool.and_eq_true]
    exact ⟨limbsOK_csubst hw (by omega) na b h.1, opsSatT_csubst hw hw0 (j + 1) 0 b h.2⟩
  | j, k, .letIn _ b b', h => by
    simp only [opsSatT, Bool.and_eq_true] at h
    simp only [csubst, opsSatT, Bool.and_eq_true]
    exact ⟨opsSatT_csubst hw hw0 j 0 b h.1, opsSatT_csubst hw hw0 (j + 1) 0 b' h.2⟩
  | j, k, .construct _ _ args, h => by
    simp only [opsSatT] at h
    simp only [csubst, opsSatT]
    exact opsSatTL_csubst hw hw0 j args h
  | j, k, .case _ c brs, h => by
    simp only [opsSatT, Bool.and_eq_true] at h
    simp only [csubst, opsSatT, Bool.and_eq_true]
    exact ⟨opsSatT_csubst hw hw0 j 0 c h.1, opsSatTB_csubst hw hw0 j brs h.2⟩
  | j, k, .proj _ c, h => by
    simp only [opsSatT] at h
    simp only [csubst, opsSatT]
    exact opsSatT_csubst hw hw0 j 0 c h
  | j, k, .fix defs _, h => by
    simp only [opsSatT] at h
    simp only [csubst, opsSatT]
    exact opsSatTD_csubst hw hw0 (j + defs.length) defs h
  | j, k, .bvar n, _ => by
    simp only [csubst]
    split
    · exact opsSatT_mono w (Nat.zero_le k) hw0
    · split <;> simp only [opsSatT]
  | _, _, .box, h => h
  | _, _, .fvar _, h => h
  | _, _, .const _, h => h
  | _, _, .prim _, h => h

theorem opsSatTL_csubst {w : LBTerm} (hw : closedn 0 w = true) (hw0 : opsSatT 0 w = true) :
    ∀ (j : Nat) (ts : List LBTerm), opsSatTL ts = true → opsSatTL (csubstL w j ts) = true
  | _, List.nil, _ => rfl
  | j, t :: ts, h => by
    simp only [opsSatTL, Bool.and_eq_true] at h
    simp only [csubstL, opsSatTL, Bool.and_eq_true]
    exact ⟨opsSatT_csubst hw hw0 j 0 t h.1, opsSatTL_csubst hw hw0 j ts h.2⟩

theorem opsSatTB_csubst {w : LBTerm} (hw : closedn 0 w = true) (hw0 : opsSatT 0 w = true) :
    ∀ (j : Nat) (bs : List (List BinderName × LBTerm)), opsSatTB bs = true →
      opsSatTB (csubstB w j bs) = true
  | _, List.nil, _ => rfl
  | j, (ns, b) :: bs, h => by
    simp only [opsSatTB, Bool.and_eq_true] at h
    simp only [csubstB, opsSatTB, Bool.and_eq_true]
    exact ⟨opsSatT_csubst hw hw0 (j + ns.length) 0 b h.1, opsSatTB_csubst hw hw0 j bs h.2⟩

theorem opsSatTD_csubst {w : LBTerm} (hw : closedn 0 w = true) (hw0 : opsSatT 0 w = true) :
    ∀ (j : Nat) (ds : List (@FixDef LBTerm)), opsSatTD ds = true → opsSatTD (csubstD w j ds) = true
  | _, List.nil, _ => rfl
  | j, ⟨nm, b, r⟩ :: ds, h => by
    simp only [opsSatTD, Bool.and_eq_true] at h
    simp only [csubstD, opsSatTD, Bool.and_eq_true]
    exact ⟨opsSatT_csubst hw hw0 j 0 b h.1, opsSatTD_csubst hw hw0 j ds h.2⟩
end

/-- `opsSatT` of `substl` (the rule `recFix`). -/
theorem opsSatT_substl : ∀ (ws : List LBTerm) (F : LBTerm) (k : Nat),
    (∀ w ∈ ws, closedn 0 w = true ∧ opsSatT 0 w = true) → opsSatT k F = true →
    opsSatT k (substl ws F) = true
  | List.nil, F, k, _, h => h
  | w :: ws, F, k, hw, h => by
    simp only [substl, List.foldl_cons]
    have hw1 := hw w (List.mem_cons_self ..)
    exact opsSatT_substl ws (csubst w 0 F) k (fun w' hw' => hw w' (List.mem_cons_of_mem _ hw'))
      (opsSatT_csubst hw1.1 hw1.2 0 k F h)

end EraseProof.Machine.Iface3
