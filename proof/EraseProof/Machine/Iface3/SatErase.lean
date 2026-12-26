import EraseProof.Machine.Iface3.SatT

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N Pipeline.Spec

namespace EraseProof.Machine.Iface3

theorem opsSatAux_mono : ∀ {k k' : Nat} (e : Lean.Expr), k ≤ k' → opsSatAux k e = true →
    opsSatAux k' e = true
  | k, k', .app f a, hk, h => by
    simp only [opsSatAux, Bool.and_eq_true] at h ⊢
    exact ⟨opsSatAux_mono f (by omega) h.1, h.2⟩
  | k, k', .const c _, hk, h => by
    simp only [opsSatAux] at h ⊢
    split at h <;> grind
  | k, k', .mdata _ e, hk, h => by
    simp only [opsSatAux] at h ⊢
    exact opsSatAux_mono e hk h
  | _, _, .lam _ _ _ _, _, h => h
  | _, _, .forallE _ _ _ _, _, h => h
  | _, _, .letE _ _ _ _ _, _, h => h
  | _, _, .proj _ _ _, _, h => h
  | _, _, .bvar _, _, h => h
  | _, _, .fvar _, _, h => h
  | _, _, .mvar _, _, h => h
  | _, _, .sort _, _, h => h
  | _, _, .lit _, _, h => h

theorem opsSatAux_foldl : ∀ (as : List Lean.Expr) (f : Lean.Expr) (k : Nat),
    opsSatAux k (as.foldl .app f) = (opsSatAux (k + as.length) f && as.all (opsSatAux 0 ·))
  | List.nil, f, k => by simp
  | a :: as, f, k => by
    rw [List.foldl_cons, opsSatAux_foldl as (.app f a) k]
    simp only [opsSatAux, List.length_cons, List.all_cons]
    rw [show k + as.length + 1 = k + (as.length + 1) by omega]
    cases opsSatAux (k + (as.length + 1)) f <;> cases opsSatAux 0 a <;> simp

theorem opsSatAux_mkAppN (as : List Lean.Expr) (f : Lean.Expr) (k : Nat) :
    opsSatAux k (mkAppN f as.toArray) = (opsSatAux (k + as.length) f && as.all (opsSatAux 0 ·)) := by
  rw [mkAppN_eq_foldl]
  exact opsSatAux_foldl as f k

theorem opsSatT_mono : ∀ {k k' : Nat} (t : LBTerm), k ≤ k' → opsSatT k t = true →
    opsSatT k' t = true
  | k, k', .app f a, hk, h => by
    rw [opsSatT_app] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨opsSatT_mono f (by omega) h.1, h.2⟩
  | k, k', .const c, hk, h => by
    simp only [opsSatT] at h ⊢
    split at h <;> grind
  | _, _, .lambda _ _, _, h => by simpa only [opsSatT] using h
  | _, _, .letIn _ _ _, _, h => by simpa only [opsSatT] using h
  | _, _, .construct _ _ _, _, h => by simpa only [opsSatT] using h
  | _, _, .case _ _ _, _, h => by simpa only [opsSatT] using h
  | _, _, .proj _ _, _, h => by simpa only [opsSatT] using h
  | _, _, .fix _ _, _, h => by simpa only [opsSatT] using h
  | _, _, .box, _, _ => by simp only [opsSatT]
  | _, _, .bvar _, _, _ => by simp only [opsSatT]
  | _, _, .fvar _, _, _ => by simp only [opsSatT]
  | _, _, .prim _, _, _ => by simp only [opsSatT]

theorem opsSatT_mkApps : ∀ (as : List LBTerm) (h : LBTerm) (k : Nat),
    opsSatT k (mkApps h as) = (opsSatT (k + as.length) h && as.all (opsSatT 0 ·))
  | List.nil, h, k => by simp [mkApps]
  | a :: as, h, k => by
    simp only [mkApps, List.length_cons, List.all_cons]
    rw [opsSatT_mkApps as (.app h a) k, opsSatT_app]
    rw [show k + as.length + 1 = k + (as.length + 1) by omega]
    cases opsSatT (k + (as.length + 1)) h <;> cases opsSatT 0 a <;> simp

/-! ## Invariance under `lbLift` -/

theorem nearSpine_lbLift (n : Nat) : ∀ {d : Nat} (b : LBTerm), 1 ≤ d →
    nearSpine (lbLift n d b) = nearSpine b
  | d, .bvar i, hd => by
    simp only [lbLift]
    split
    · rename_i h
      cases i with
      | zero => omega
      | succ i => simp [nearSpine]
    · rfl
  | d, .app f a, hd => by
    simp only [lbLift]
    cases a with
    | prim p => simp only [lbLift, nearSpine]; exact nearSpine_lbLift n f hd
    | bvar j =>
      cases j with
      | zero =>
        simp only [lbLift]
        split
        · omega
        · simp [nearSpine]
      | succ j =>
        simp only [lbLift]
        split
        · rw [show j + 1 + n = (j + n) + 1 by omega]
          simp only [nearSpine]; exact nearSpine_lbLift n f hd
        · simp only [nearSpine]; exact nearSpine_lbLift n f hd
    | _ => simp [lbLift, nearSpine]
  | _, .box, _ => rfl
  | _, .fvar _, _ => rfl
  | _, .lambda _ _, _ => rfl
  | _, .letIn _ _ _, _ => rfl
  | _, .const _, _ => rfl
  | _, .construct _ _ _, _ => rfl
  | _, .case _ _ _, _ => rfl
  | _, .proj _ _, _ => rfl
  | _, .fix _ _, _ => rfl
  | _, .prim _, _ => rfl

theorem primVal?_lbLift (n d : Nat) (a : LBTerm) (h : primVal? a = none) :
    primVal? (lbLift n d a) = none := by
  cases a with
  | prim p => simp only [lbLift]; exact h
  | bvar i => simp only [lbLift]; split <;> rfl
  | _ => rfl

theorem primVal?_lbLift_some (n d : Nat) (a : LBTerm) {v : Nat} (h : primVal? a = some v) :
    lbLift n d a = a := by
  cases a with
  | prim p => rfl
  | _ => simp [primVal?] at h

theorem spine_lbLift (n : Nat) : ∀ {d : Nat} (b : LBTerm), 1 ≤ d →
    AsmNat.spine (lbLift n d b) = AsmNat.spine b
  | d, .bvar i, hd => by
    simp only [lbLift]
    split
    · rename_i h
      cases i with
      | zero => omega
      | succ i => simp [AsmNat.spine]
    · rfl
  | d, .app f a, hd => by
    simp only [lbLift, AsmNat.spine]
    rw [spine_lbLift n f hd]
    cases hv : primVal? a with
    | none => rw [primVal?_lbLift n d a hv]
    | some v => rw [primVal?_lbLift_some n d a hv, hv]
  | _, .box, _ => rfl
  | _, .fvar _, _ => rfl
  | _, .lambda _ _, _ => rfl
  | _, .letIn _ _ _, _ => rfl
  | _, .const _, _ => rfl
  | _, .construct _ _ _, _ => rfl
  | _, .case _ _ _, _ => rfl
  | _, .proj _ _, _ => rfl
  | _, .fix _ _, _ => rfl
  | _, .prim _, _ => rfl

theorem limbsOK_lbLift (n : Nat) {d : Nat} (na : BinderName) (b : LBTerm) (hd : 1 ≤ d) :
    limbsOK na (lbLift n d b) = limbsOK na b := by
  cases na with
  | anon => rfl
  | named s => simp only [limbsOK, nearSpine_lbLift n b hd, spine_lbLift n b hd]

mutual
theorem opsSatT_lbLift (n : Nat) : ∀ (d k : Nat) (t : LBTerm),
    opsSatT k (lbLift n d t) = opsSatT k t
  | d, k, .app f a => by
    simp only [lbLift]
    rw [opsSatT_app, opsSatT_app, opsSatT_lbLift n d (k + 1) f, opsSatT_lbLift n d 0 a]
  | d, k, .lambda na b => by
    simp only [lbLift, opsSatT]
    rw [limbsOK_lbLift n na b (by omega), opsSatT_lbLift n (d + 1) 0 b]
  | d, k, .letIn _ b b' => by
    simp only [lbLift, opsSatT]
    rw [opsSatT_lbLift n d 0 b, opsSatT_lbLift n (d + 1) 0 b']
  | d, k, .construct _ _ args => by
    simp only [lbLift, opsSatT]
    exact opsSatTL_lbLift n d args
  | d, k, .case _ c brs => by
    simp only [lbLift, opsSatT]
    rw [opsSatT_lbLift n d 0 c, opsSatTB_lbLift n d brs]
  | d, k, .proj _ c => by
    simp only [lbLift, opsSatT]
    exact opsSatT_lbLift n d 0 c
  | d, k, .fix defs _ => by
    simp only [lbLift, opsSatT]
    exact opsSatTD_lbLift n (d + defs.length) defs
  | d, k, .bvar i => by simp only [lbLift]; split <;> simp only [opsSatT]
  | _, _, .box => rfl
  | _, _, .fvar _ => rfl
  | _, _, .const _ => rfl
  | _, _, .prim _ => rfl

theorem opsSatTL_lbLift (n : Nat) : ∀ (d : Nat) (ts : List LBTerm),
    opsSatTL (lbLiftL n d ts) = opsSatTL ts
  | _, List.nil => rfl
  | d, t :: ts => by
    simp only [lbLiftL, opsSatTL]
    rw [opsSatT_lbLift n d 0 t, opsSatTL_lbLift n d ts]

theorem opsSatTB_lbLift (n : Nat) : ∀ (d : Nat) (bs : List (List BinderName × LBTerm)),
    opsSatTB (lbLiftB n d bs) = opsSatTB bs
  | _, List.nil => rfl
  | d, (ns, b) :: bs => by
    simp only [lbLiftB, opsSatTB]
    rw [opsSatT_lbLift n (d + ns.length) 0 b, opsSatTB_lbLift n d bs]

theorem opsSatTD_lbLift (n : Nat) : ∀ (d : Nat) (ds : List (@FixDef LBTerm)),
    opsSatTD (lbLiftD n d ds) = opsSatTD ds
  | _, List.nil => rfl
  | d, ⟨nm, b, r⟩ :: ds => by
    simp only [lbLiftD, opsSatTD]
    rw [opsSatT_lbLift n d 0 b, opsSatTD_lbLift n d ds]
end

/-! ## Invariance under `toBvar` (rule `constFix`) -/

mutual
/-- Every `λ` named `limbs` has a body without the free variable `x`. -/
def limbsNoX (x : FVarId) : LBTerm → Bool
  | .lambda na b => (!Middle.LBoxNat.isLimbs na || !hasFVar x b) && limbsNoX x b
  | .letIn _ b b' => limbsNoX x b && limbsNoX x b'
  | .app f a => limbsNoX x f && limbsNoX x a
  | .construct _ _ args => limbsNoXL x args
  | .case _ d brs => limbsNoX x d && limbsNoXB x brs
  | .proj _ d => limbsNoX x d
  | .fix defs _ => limbsNoXD x defs
  | .box => true
  | .bvar _ => true
  | .fvar _ => true
  | .const _ => true
  | .prim _ => true
def limbsNoXL (x : FVarId) : List LBTerm → Bool
  | List.nil => true
  | t :: ts => limbsNoX x t && limbsNoXL x ts
def limbsNoXB (x : FVarId) : List (List BinderName × LBTerm) → Bool
  | List.nil => true
  | (_, b) :: bs => limbsNoX x b && limbsNoXB x bs
def limbsNoXD (x : FVarId) : List (@FixDef LBTerm) → Bool
  | List.nil => true
  | d :: ds => limbsNoX x d.body && limbsNoXD x ds
end

theorem limbsOK_toBvar (x : FVarId) (d : Nat) (na : BinderName) (b : LBTerm)
    (h : (!Middle.LBoxNat.isLimbs na || !hasFVar x b) = true) :
    limbsOK na (toBvar x d b) = limbsOK na b := by
  cases hl : Middle.LBoxNat.isLimbs na
  · rw [limbsOK_of_not_isLimbs hl, limbsOK_of_not_isLimbs hl]
  · rw [hl] at h
    simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h
    rw [EraseProof.TargetLift.toBvar_noFVar x b d h]

mutual
/-- **`opsSatT` is invariant under `toBvar`** when no `λ` named `limbs` has `x` free in its body. -/
theorem opsSatT_toBvar (x : FVarId) : ∀ (d k : Nat) (t : LBTerm), limbsNoX x t = true →
    opsSatT k (toBvar x d t) = opsSatT k t
  | d, k, .app f a, h => by
    simp only [limbsNoX, Bool.and_eq_true] at h
    simp only [toBvar]
    rw [opsSatT_app, opsSatT_app, opsSatT_toBvar x d (k + 1) f h.1, opsSatT_toBvar x d 0 a h.2]
  | d, k, .lambda na b, h => by
    simp only [limbsNoX, Bool.and_eq_true] at h
    simp only [toBvar, opsSatT]
    rw [limbsOK_toBvar x (d + 1) na b h.1, opsSatT_toBvar x (d + 1) 0 b h.2]
  | d, k, .letIn _ b b', h => by
    simp only [limbsNoX, Bool.and_eq_true] at h
    simp only [toBvar, opsSatT]
    rw [opsSatT_toBvar x d 0 b h.1, opsSatT_toBvar x (d + 1) 0 b' h.2]
  | d, k, .construct _ _ args, h => by
    simp only [limbsNoX] at h
    simp only [toBvar, opsSatT]
    exact opsSatTL_toBvar x d args h
  | d, k, .case (i, n) c brs, h => by
    simp only [limbsNoX, Bool.and_eq_true] at h
    simp only [toBvar, opsSatT]
    rw [opsSatT_toBvar x d 0 c h.1, opsSatTB_toBvar x d brs h.2]
  | d, k, .proj _ c, h => by
    simp only [limbsNoX] at h
    simp only [toBvar, opsSatT]
    exact opsSatT_toBvar x d 0 c h
  | d, k, .fix defs _, h => by
    simp only [limbsNoX] at h
    simp only [toBvar, opsSatT]
    exact opsSatTD_toBvar x (d + defs.length) defs h
  | d, k, .fvar y, _ => by simp only [toBvar]; split <;> simp only [opsSatT]
  | _, _, .box, _ => rfl
  | _, _, .bvar _, _ => rfl
  | _, _, .const _, _ => rfl
  | _, _, .prim _, _ => rfl

theorem opsSatTL_toBvar (x : FVarId) : ∀ (d : Nat) (ts : List LBTerm), limbsNoXL x ts = true →
    opsSatTL (toBvarList x d ts) = opsSatTL ts
  | _, List.nil, _ => rfl
  | d, t :: ts, h => by
    simp only [limbsNoXL, Bool.and_eq_true] at h
    simp only [toBvarList, opsSatTL]
    rw [opsSatT_toBvar x d 0 t h.1, opsSatTL_toBvar x d ts h.2]

theorem opsSatTB_toBvar (x : FVarId) : ∀ (d : Nat) (bs : List (List BinderName × LBTerm)),
    limbsNoXB x bs = true → opsSatTB (toBvarAlts x d bs) = opsSatTB bs
  | _, List.nil, _ => rfl
  | d, (ns, b) :: bs, h => by
    simp only [limbsNoXB, Bool.and_eq_true] at h
    simp only [toBvarAlts, opsSatTB]
    rw [opsSatT_toBvar x (d + ns.length) 0 b h.1, opsSatTB_toBvar x d bs h.2]

theorem opsSatTD_toBvar (x : FVarId) : ∀ (d : Nat) (ds : List (@FixDef LBTerm)),
    limbsNoXD x ds = true → opsSatTD (toBvarDefs x d ds) = opsSatTD ds
  | _, List.nil, _ => rfl
  | d, df :: ds, h => by
    simp only [limbsNoXD, Bool.and_eq_true] at h
    simp only [toBvarDefs, opsSatTD]
    rw [opsSatT_toBvar x d 0 df.body h.1, opsSatTD_toBvar x d ds h.2]
end

end EraseProof.Machine.Iface3
