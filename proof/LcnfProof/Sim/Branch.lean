import LcnfProof.Sim.Basic

/-!
# Instantiating the fields of a `case` branch

`iota_red` instantiates the fields of a branch with `substl (args.drop pars).reverse`. For a branch
`brBody ps tc` of the translation, this is the substitution of the field values for `ps`:

* `substl_subst_brBody`: `substl fs.reverse (subst g (brBody ps tc)) = subst (updMany g ps fs) tc`
  for closed `fs` and `g` without free variables and `ps.length = fs.length`.

It follows from the commutation of `csubst v d` with `toBvar p (l + 1)` (`csubst_toBvar_comm`)
and of `csubst` with `subst` (`csubst_subst_comm`).
-/

open Lean EraseProof

namespace LcnfProof.Sim

mutual
/-- The identity substitution. -/
theorem subst_fvar : ∀ t : LBTerm, subst .fvar t = t
  | .box => rfl
  | .bvar _ => rfl
  | .fvar _ => rfl
  | .lambda _ b => by simp only [subst, subst_fvar b]
  | .letIn _ b b' => by simp only [subst, subst_fvar b, subst_fvar b']
  | .app u v => by simp only [subst, subst_fvar u, subst_fvar v]
  | .const _ => rfl
  | .construct _ _ args => by simp only [subst, substL_fvar args]
  | .case _ c brs => by simp only [subst, subst_fvar c, substB_fvar brs]
  | .proj _ c => by simp only [subst, subst_fvar c]
  | .fix defs _ => by simp only [subst, substD_fvar defs]
  | .prim _ => rfl
theorem substL_fvar : ∀ as : List LBTerm, substL .fvar as = as
  | [] => rfl
  | a :: as => by simp only [substL, subst_fvar a, substL_fvar as]
theorem substB_fvar : ∀ bs : List (List BinderName × LBTerm), substB .fvar bs = bs
  | [] => rfl
  | (_, b) :: bs => by simp only [substB, subst_fvar b, substB_fvar bs]
theorem substD_fvar : ∀ ds : List (@FixDef LBTerm), substD .fvar ds = ds
  | [] => rfl
  | ⟨_, b, _⟩ :: ds => by simp only [substD, subst_fvar b, substD_fvar ds]
end

mutual
/-- `csubst` of a value without free variables commutes with a substitution by closed terms. -/
theorem csubst_subst_comm (v : LBTerm) (hv : NoFV v) (g : FVarId → LBTerm)
    (hg : ∀ z, closedn 0 (g z) = true) :
    ∀ (t : LBTerm) (k : Nat), csubst v k (subst g t) = subst g (csubst v k t)
  | .box, _ => rfl
  | .bvar n, k => by
    simp only [subst, csubst]
    split
    · exact (subst_noFVar g v hv).symm
    · split <;> rfl
  | .fvar y, k => by
    simp only [subst, csubst]
    exact TargetSubst.csubst_closedn v _ 0 k (hg y) (Nat.zero_le _)
  | .lambda _ b, k => by simp only [subst, csubst, csubst_subst_comm v hv g hg b (k + 1)]
  | .letIn _ b b', k => by
    simp only [subst, csubst, csubst_subst_comm v hv g hg b k,
      csubst_subst_comm v hv g hg b' (k + 1)]
  | .app u w, k => by
    simp only [subst, csubst, csubst_subst_comm v hv g hg u k, csubst_subst_comm v hv g hg w k]
  | .const _, _ => rfl
  | .construct _ _ args, k => by simp only [subst, csubst, csubstL_subst_comm v hv g hg args k]
  | .case _ c brs, k => by
    simp only [subst, csubst, csubst_subst_comm v hv g hg c k, csubstB_subst_comm v hv g hg brs k]
  | .proj _ c, k => by simp only [subst, csubst, csubst_subst_comm v hv g hg c k]
  | .fix defs _, k => by
    simp only [subst, csubst, length_substD, csubstD_subst_comm v hv g hg defs]
  | .prim _, _ => rfl
theorem csubstL_subst_comm (v : LBTerm) (hv : NoFV v) (g : FVarId → LBTerm)
    (hg : ∀ z, closedn 0 (g z) = true) :
    ∀ (as : List LBTerm) (k : Nat), csubstL v k (substL g as) = substL g (csubstL v k as)
  | [], _ => rfl
  | a :: as, k => by
    simp only [substL, csubstL, csubst_subst_comm v hv g hg a k, csubstL_subst_comm v hv g hg as k]
theorem csubstB_subst_comm (v : LBTerm) (hv : NoFV v) (g : FVarId → LBTerm)
    (hg : ∀ z, closedn 0 (g z) = true) :
    ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
      csubstB v k (substB g bs) = substB g (csubstB v k bs)
  | [], _ => rfl
  | (_, b) :: bs, k => by
    simp only [substB, csubstB, csubst_subst_comm v hv g hg b, csubstB_subst_comm v hv g hg bs k]
theorem csubstD_subst_comm (v : LBTerm) (hv : NoFV v) (g : FVarId → LBTerm)
    (hg : ∀ z, closedn 0 (g z) = true) :
    ∀ (ds : List (@FixDef LBTerm)) (k : Nat), csubstD v k (substD g ds) = substD g (csubstD v k ds)
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, k => by
    simp only [substD, csubstD, csubst_subst_comm v hv g hg b k, csubstD_subst_comm v hv g hg ds k]
end

mutual
/-- Instantiating the index `d` below the abstraction level `l + 1` of `p` lowers that level. -/
theorem csubst_toBvar_comm (v : LBTerm) (p : FVarId) (hv : hasFVar p v = false) :
    ∀ (t : LBTerm) (d l : Nat), d ≤ l → csubst v d (toBvar p (l + 1) t) = toBvar p l (csubst v d t)
  | .box, _, _, _ => rfl
  | .bvar n, d, l, _ => by
    simp only [toBvar, csubst]
    split
    · exact (toBvar_noFVar p v l hv).symm
    · split <;> rfl
  | .fvar y, d, l, hdl => by
    simp only [toBvar]
    split
    · rename_i hy
      simp only [csubst, toBvar, show ¬ d = l + 1 by omega, show d < l + 1 by omega, ite_true,
        ite_false, hy, Nat.add_sub_cancel]
    · rename_i hy
      simp only [csubst, toBvar, hy, Bool.false_eq_true, ite_false]
  | .lambda _ b, d, l, hdl => by
    simp only [toBvar, csubst, csubst_toBvar_comm v p hv b (d + 1) (l + 1) (by omega)]
  | .letIn _ b b', d, l, hdl => by
    simp only [toBvar, csubst, csubst_toBvar_comm v p hv b d l hdl,
      csubst_toBvar_comm v p hv b' (d + 1) (l + 1) (by omega)]
  | .app u w, d, l, hdl => by
    simp only [toBvar, csubst, csubst_toBvar_comm v p hv u d l hdl,
      csubst_toBvar_comm v p hv w d l hdl]
  | .const _, _, _, _ => rfl
  | .construct _ _ args, d, l, hdl => by
    simp only [toBvar, csubst, csubstL_toBvar_comm v p hv args d l hdl]
  | .case (_, _) c brs, d, l, hdl => by
    simp only [toBvar, csubst, csubst_toBvar_comm v p hv c d l hdl,
      csubstB_toBvar_comm v p hv brs d l hdl]
  | .proj _ c, d, l, hdl => by
    simp only [toBvar, csubst, csubst_toBvar_comm v p hv c d l hdl]
  | .fix defs _, d, l, hdl => by
    have h1 := length_toBvarDefs p (l + 1 + defs.length) defs
    have h2 : (csubstD v (d + defs.length) defs).length = defs.length := TargetSubst.length_csubstD _ _ _
    simp only [toBvar, csubst, h1, h2]
    rw [show l + 1 + defs.length = l + defs.length + 1 by omega]
    rw [csubstD_toBvar_comm v p hv defs (d + defs.length) (l + defs.length) (by omega)]
  | .prim _, _, _, _ => rfl
theorem csubstL_toBvar_comm (v : LBTerm) (p : FVarId) (hv : hasFVar p v = false) :
    ∀ (as : List LBTerm) (d l : Nat), d ≤ l →
      csubstL v d (toBvarList p (l + 1) as) = toBvarList p l (csubstL v d as)
  | [], _, _, _ => rfl
  | a :: as, d, l, hdl => by
    simp only [toBvarList, csubstL, csubst_toBvar_comm v p hv a d l hdl,
      csubstL_toBvar_comm v p hv as d l hdl]
theorem csubstB_toBvar_comm (v : LBTerm) (p : FVarId) (hv : hasFVar p v = false) :
    ∀ (bs : List (List BinderName × LBTerm)) (d l : Nat), d ≤ l →
      csubstB v d (toBvarAlts p (l + 1) bs) = toBvarAlts p l (csubstB v d bs)
  | [], _, _, _ => rfl
  | (ns, b) :: bs, d, l, hdl => by
    simp only [toBvarAlts, csubstB]
    rw [show l + 1 + ns.length = l + ns.length + 1 by omega,
      csubst_toBvar_comm v p hv b (d + ns.length) (l + ns.length) (by omega),
      csubstB_toBvar_comm v p hv bs d l hdl]
theorem csubstD_toBvar_comm (v : LBTerm) (p : FVarId) (hv : hasFVar p v = false) :
    ∀ (ds : List (@FixDef LBTerm)) (d l : Nat), d ≤ l →
      csubstD v d (toBvarDefs p (l + 1) ds) = toBvarDefs p l (csubstD v d ds)
  | [], _, _, _ => rfl
  | ⟨_, b, _⟩ :: ds, d, l, hdl => by
    simp only [toBvarDefs, csubstD, csubst_toBvar_comm v p hv b d l hdl,
      csubstD_toBvar_comm v p hv ds d l hdl]
end

theorem substl_cons (v : LBTerm) (vs : List LBTerm) (t : LBTerm) :
    substl (v :: vs) t = substl vs (csubst v 0 t) := rfl

theorem substl_append (vs ws : List LBTerm) (t : LBTerm) :
    substl (vs ++ ws) t = substl ws (substl vs t) := by
  simp [substl, List.foldl_append]

theorem substl_toBvar (p : FVarId) :
    ∀ (vs : List LBTerm), (∀ v ∈ vs, hasFVar p v = false) → ∀ (t : LBTerm) (j : Nat),
      substl vs (toBvar p (vs.length + j) t) = toBvar p j (substl vs t)
  | [], _, _, _ => by simp [substl]
  | v :: vs, h, t, j => by
    rw [substl_cons, substl_cons, List.length_cons,
      show vs.length + 1 + j = (vs.length + j) + 1 by omega,
      csubst_toBvar_comm v p (h v (.head _)) t 0 _ (Nat.zero_le _)]
    exact substl_toBvar p vs (fun w hw => h w (.tail _ hw)) _ j

theorem substl_subst_comm (g : FVarId → LBTerm) (hg : ∀ z, closedn 0 (g z) = true) :
    ∀ (vs : List LBTerm), (∀ v ∈ vs, NoFV v) → ∀ t, substl vs (subst g t) = subst g (substl vs t)
  | [], _, _ => rfl
  | v :: vs, h, t => by
    rw [substl_cons, substl_cons, csubst_subst_comm v (h v (.head _)) g hg t 0]
    exact substl_subst_comm g hg vs (fun w hw => h w (.tail _ hw)) _

theorem substl_closed : ∀ (vs : List LBTerm) (t : LBTerm), closedn 0 t = true → substl vs t = t
  | [], _, _ => rfl
  | v :: vs, t, h => by
    rw [substl_cons, TargetSubst.csubst_closedn v t 0 0 h (Nat.le_refl _)]
    exact substl_closed vs t h

theorem brBody_nil (t : LBTerm) : brBody [] t = t := rfl

theorem brBody_cons (p : FVarId) (ps : List FVarId) (t : LBTerm) :
    brBody (p :: ps) t = toBvar p ps.length (brBody ps t) := by
  simp [brBody, List.zipIdx_append, List.foldl_append]

/-- A substitution commutes with `updMany` of terms without free variables. -/
theorem subst_updMany (σ : FVarId → LBTerm) :
    ∀ (ps : List FVarId) (fs : List LBTerm), (∀ f ∈ fs, NoFV f) → ∀ (h : FVarId → LBTerm) z,
      subst σ (updMany h ps fs z) = updMany (fun z => subst σ (h z)) ps fs z
  | p :: ps, f :: fs, hf, h, z => by
    simp only [updMany]
    rw [subst_updMany σ ps fs (fun f' h' => hf f' (.tail _ h')) _ z]
    congr 1
    funext y
    unfold upd
    split
    · exact subst_noFVar σ f (hf f (.head _))
    · rfl
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl

theorem updMany_closed {g : FVarId → LBTerm} (hg : ∀ z, closedn 0 (g z) = true) :
    ∀ (ps : List FVarId) (fs : List LBTerm), (∀ f ∈ fs, closedn 0 f = true) →
      ∀ z, closedn 0 (updMany g ps fs z) = true
  | p :: ps, f :: fs, h => by
    simp only [updMany]
    refine updMany_closed (fun z => ?_) ps fs (fun f' h' => h f' (.tail _ h'))
    unfold upd; split
    · exact h f (.head _)
    · exact hg z
  | [], _, _ => hg
  | _ :: _, [], _ => hg

theorem substl_brBody :
    ∀ (ps : List FVarId) (fs : List LBTerm), (∀ f ∈ fs, CF f) → ps.length = fs.length →
      ∀ t, closedn 0 t = true → substl fs.reverse (brBody ps t) = subst (updMany .fvar ps fs) t
  | [], [], _, _, t, _ => by simp [brBody_nil, substl, updMany, subst_fvar]
  | p :: ps, f :: fs, hf, hlen, t, ht => by
    have hfs : ∀ f' ∈ fs, CF f' := fun f' h' => hf f' (.tail _ h')
    have hlen' : ps.length = fs.length := by simpa using hlen
    rw [brBody_cons, List.reverse_cons, substl_append]
    rw [show ps.length = fs.reverse.length + 0 by simp [hlen']]
    rw [substl_toBvar p fs.reverse (fun v hv => (hfs v (List.mem_reverse.1 hv)).2 p)]
    rw [substl_brBody ps fs hfs hlen' t ht]
    have hcl : closedn 0 (subst (updMany .fvar ps fs) t) = true :=
      closedn_subst _ (updMany_closed (fun _ => rfl) ps fs (fun f' h' => (hfs f' h').1)) t 0 ht
    simp only [substl, List.foldl_cons, List.foldl_nil]
    rw [csubst_toBvar f (hf f (.head _)).1 p _ 0 hcl, subst_subst]
    simp only [updMany]
    apply subst_congr
    intro z
    rw [subst_updMany _ ps fs (fun f' h' => (hfs f' h').2) .fvar z]
    rfl
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h

/-- **The instantiation of a branch by `iota_red`.** -/
theorem substl_subst_brBody {g : FVarId → LBTerm} (hg : ∀ z, CF (g z)) (ps : List FVarId)
    (fs : List LBTerm) (hf : ∀ f ∈ fs, CF f) (hlen : ps.length = fs.length) (t : LBTerm)
    (ht : closedn 0 t = true) :
    substl fs.reverse (subst g (brBody ps t)) = subst (updMany g ps fs) t := by
  rw [substl_subst_comm g (fun z => (hg z).1) _ (fun v hv => (hf v (List.mem_reverse.1 hv)).2),
    substl_brBody ps fs hf hlen t ht, subst_subst]
  apply subst_congr
  intro z
  rw [subst_updMany g ps fs (fun f' h' => (hf f' h').2) .fvar z]
  rfl

end LcnfProof.Sim
