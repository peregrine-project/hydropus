import EraseProof.TargetFacts

/-!
# Free-variable substitution on λ□ terms

The relation `ECode` of `KlSim/Rel.lean` relates λ□ terms of the kernel front, opened at LCNF's
variables (a binder of the kernel term that LCNF binds is instantiated with `.fvar x` for the LCNF
variable `x`), to LCNF code. The run-time environment of LCNF is matched on the λ□ side by the
substitution of closed λ□ values for those free variables. This file gives that substitution and
its algebra.

* `fmap g t`: every free variable `x` of `t` replaced by `g x` (no lifting: the images are closed,
  or free variables, wherever the substitution is used).
* `fmap_csubst`, `fmap_substl`: with closed images, `fmap` commutes with the closed substitution
  `csubst` of λ□ evaluation (as `NaturalModel.Unwind.fill_csubst`).
* `fmap_fmap`: composition; `fmap_congr`: only the free variables of the term matter;
  `fmap_fvar`: the identity.
* `tfind θ x` and `fsub θ = fmap (fun x => (tfind θ x).getD (.fvar x))`: the substitution of an
  association list, first binding first (as LCNF's `Env.find?`).
-/

open Lean

namespace LcnfProof.KlSim
open EraseProof EraseProof.TargetSubst

theorem fv_beq_iff (x y : FVarId) : (x == y) = true ↔ x = y := by
  cases x; cases y
  show instBEqFVarId.beq _ _ = true ↔ _
  simp [instBEqFVarId.beq]

mutual
/-- Replace every free variable `x` by `g x`. -/
def fmap (g : FVarId → LBTerm) : LBTerm → LBTerm
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => g x
  | .lambda na b => .lambda na (fmap g b)
  | .letIn na b b' => .letIn na (fmap g b) (fmap g b')
  | .app u v => .app (fmap g u) (fmap g v)
  | .const kn => .const kn
  | .construct i n args => .construct i n (fmapL g args)
  | .case ip c brs => .case ip (fmap g c) (fmapB g brs)
  | .proj p c => .proj p (fmap g c)
  | .fix defs i => .fix (fmapD g defs) i
  | .prim p => .prim p
/-- `fmap` on argument lists. -/
def fmapL (g : FVarId → LBTerm) : List LBTerm → List LBTerm
  | [] => []
  | a :: as => fmap g a :: fmapL g as
/-- `fmap` on case branches. -/
def fmapB (g : FVarId → LBTerm) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, fmap g b) :: fmapB g bs
/-- `fmap` on fixpoint bodies. -/
def fmapD (g : FVarId → LBTerm) : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, fmap g b, r⟩ :: fmapD g ds
end

theorem fmapL_eq (g : FVarId → LBTerm) : ∀ as : List LBTerm, fmapL g as = as.map (fmap g)
  | [] => rfl
  | a :: as => by simp [fmapL, fmapL_eq g as]

theorem fmapB_eq (g : FVarId → LBTerm) :
    ∀ bs : List (List BinderName × LBTerm), fmapB g bs = bs.map fun p => (p.1, fmap g p.2)
  | [] => rfl
  | (ns, b) :: bs => by simp [fmapB, fmapB_eq g bs]

theorem length_fmapD (g : FVarId → LBTerm) : ∀ ds : List (@FixDef LBTerm),
    (fmapD g ds).length = ds.length
  | [] => rfl
  | ⟨nm, b, r⟩ :: ds => by simp [fmapD, length_fmapD g ds]

theorem fmap_mkApps (g : FVarId → LBTerm) :
    ∀ (f : LBTerm) (args : List LBTerm), fmap g (mkApps f args) = mkApps (fmap g f) (args.map (fmap g))
  | _, [] => rfl
  | f, a :: as => by simp only [mkApps, List.map_cons]; rw [fmap_mkApps g (.app f a) as]; rfl

/-! ## Commutation with closed substitution -/

section Closed

variable {g : FVarId → LBTerm} (hg : ∀ x, closedn 0 (g x) = true)

include hg in
mutual
theorem fmap_csubst (a : LBTerm) : ∀ (b : LBTerm) (k : Nat),
    fmap g (csubst a k b) = csubst (fmap g a) k (fmap g b)
  | .box, _ => rfl
  | .bvar n, k => by
    by_cases h1 : k = n <;> by_cases h2 : k < n <;> simp [csubst, fmap, h1, h2]
  | .fvar x, k => by
    simp only [csubst, fmap]
    exact (csubst_closedn _ _ 0 k (hg x) (Nat.zero_le _)).symm
  | .lambda _ b, k => by simp only [csubst, fmap, fmap_csubst a b (k + 1)]
  | .letIn _ b b', k => by simp only [csubst, fmap, fmap_csubst a b k, fmap_csubst a b' (k + 1)]
  | .app u v, k => by simp only [csubst, fmap, fmap_csubst a u k, fmap_csubst a v k]
  | .const _, _ => rfl
  | .construct _ _ args, k => by simp only [csubst, fmap, fmapL_csubst a args k]
  | .case _ c brs, k => by simp only [csubst, fmap, fmap_csubst a c k, fmapB_csubst a brs k]
  | .proj _ c, k => by simp only [csubst, fmap, fmap_csubst a c k]
  | .fix defs _, k => by
    simp only [csubst, fmap, fmapD_csubst a defs (k + defs.length), length_fmapD]
  | .prim _, _ => rfl
theorem fmapL_csubst (a : LBTerm) : ∀ (as : List LBTerm) (k : Nat),
    fmapL g (csubstL a k as) = csubstL (fmap g a) k (fmapL g as)
  | [], _ => rfl
  | b :: bs, k => by simp only [csubstL, fmapL, fmap_csubst a b k, fmapL_csubst a bs k]
theorem fmapB_csubst (a : LBTerm) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    fmapB g (csubstB a k bs) = csubstB (fmap g a) k (fmapB g bs)
  | [], _ => rfl
  | (ns, b) :: bs, k => by
    simp only [csubstB, fmapB, fmap_csubst a b (k + ns.length), fmapB_csubst a bs k]
theorem fmapD_csubst (a : LBTerm) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    fmapD g (csubstD a k ds) = csubstD (fmap g a) k (fmapD g ds)
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by
    simp only [csubstD, fmapD, fmap_csubst a b k, fmapD_csubst a ds k]
end

include hg in
theorem fmap_substl : ∀ (ts : List LBTerm) (b : LBTerm),
    fmap g (substl ts b) = substl (ts.map (fmap g)) (fmap g b)
  | [], _ => rfl
  | t :: ts, b => by
    show fmap g (substl ts (csubst t 0 b)) = substl (ts.map (fmap g)) (csubst (fmap g t) 0 (fmap g b))
    rw [fmap_substl ts, fmap_csubst hg]

end Closed

/-! ## Composition, congruence, identity -/

mutual
theorem fmap_fmap (g h : FVarId → LBTerm) : ∀ t : LBTerm,
    fmap g (fmap h t) = fmap (fun x => fmap g (h x)) t
  | .box | .bvar _ | .const _ | .prim _ => rfl
  | .fvar _ => rfl
  | .lambda _ b => by simp only [fmap, fmap_fmap g h b]
  | .letIn _ b b' => by simp only [fmap, fmap_fmap g h b, fmap_fmap g h b']
  | .app u v => by simp only [fmap, fmap_fmap g h u, fmap_fmap g h v]
  | .construct _ _ args => by simp only [fmap, fmapL_fmapL g h args]
  | .case _ c brs => by simp only [fmap, fmap_fmap g h c, fmapB_fmapB g h brs]
  | .proj _ c => by simp only [fmap, fmap_fmap g h c]
  | .fix defs _ => by simp only [fmap, fmapD_fmapD g h defs]
theorem fmapL_fmapL (g h : FVarId → LBTerm) : ∀ as : List LBTerm,
    fmapL g (fmapL h as) = fmapL (fun x => fmap g (h x)) as
  | [] => rfl
  | a :: as => by simp only [fmapL, fmap_fmap g h a, fmapL_fmapL g h as]
theorem fmapB_fmapB (g h : FVarId → LBTerm) : ∀ bs : List (List BinderName × LBTerm),
    fmapB g (fmapB h bs) = fmapB (fun x => fmap g (h x)) bs
  | [] => rfl
  | (ns, b) :: bs => by simp only [fmapB, fmap_fmap g h b, fmapB_fmapB g h bs]
theorem fmapD_fmapD (g h : FVarId → LBTerm) : ∀ ds : List (@FixDef LBTerm),
    fmapD g (fmapD h ds) = fmapD (fun x => fmap g (h x)) ds
  | [] => rfl
  | ⟨nm, b, r⟩ :: ds => by simp only [fmapD, fmap_fmap g h b, fmapD_fmapD g h ds]
end

mutual
theorem fmap_congr {g h : FVarId → LBTerm} : ∀ t : LBTerm,
    (∀ x, hasFVar x t = true → g x = h x) → fmap g t = fmap h t
  | .box, _ | .bvar _, _ | .const _, _ | .prim _, _ => rfl
  | .fvar y, H => by simp only [fmap]; exact H y (by simp only [hasFVar]; exact (fv_beq_iff y y).mpr rfl)
  | .lambda _ b, H => by simp only [fmap, fmap_congr b fun x hx => H x (by simpa [hasFVar] using hx)]
  | .letIn _ b b', H => by
    simp only [fmap, fmap_congr b fun x hx => H x (by simp [hasFVar, hx]),
      fmap_congr b' fun x hx => H x (by simp [hasFVar, hx])]
  | .app u v, H => by
    simp only [fmap, fmap_congr u fun x hx => H x (by simp [hasFVar, hx]),
      fmap_congr v fun x hx => H x (by simp [hasFVar, hx])]
  | .construct _ _ args, H => by
    simp only [fmap, fmapL_congr args fun x hx => H x (by simpa [hasFVar] using hx)]
  | .case _ c brs, H => by
    simp only [fmap, fmap_congr c fun x hx => H x (by simp [hasFVar, hx]),
      fmapB_congr brs fun x hx => H x (by simp [hasFVar, hx])]
  | .proj _ c, H => by simp only [fmap, fmap_congr c fun x hx => H x (by simpa [hasFVar] using hx)]
  | .fix defs _, H => by
    simp only [fmap, fmapD_congr defs fun x hx => H x (by simpa [hasFVar] using hx)]
theorem fmapL_congr {g h : FVarId → LBTerm} : ∀ as : List LBTerm,
    (∀ x, hasFVarL x as = true → g x = h x) → fmapL g as = fmapL h as
  | [], _ => rfl
  | a :: as, H => by
    simp only [fmapL, fmap_congr a fun x hx => H x (by simp [hasFVarL, hx]),
      fmapL_congr as fun x hx => H x (by simp [hasFVarL, hx])]
theorem fmapB_congr {g h : FVarId → LBTerm} : ∀ bs : List (List BinderName × LBTerm),
    (∀ x, hasFVarB x bs = true → g x = h x) → fmapB g bs = fmapB h bs
  | [], _ => rfl
  | (ns, b) :: bs, H => by
    simp only [fmapB, fmap_congr b fun x hx => H x (by simp [hasFVarB, hx]),
      fmapB_congr bs fun x hx => H x (by simp [hasFVarB, hx])]
theorem fmapD_congr {g h : FVarId → LBTerm} : ∀ ds : List (@FixDef LBTerm),
    (∀ x, hasFVarD x ds = true → g x = h x) → fmapD g ds = fmapD h ds
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, H => by
    simp only [fmapD, fmap_congr b fun x hx => H x (by simp [hasFVarD, hx]),
      fmapD_congr ds fun x hx => H x (by simp [hasFVarD, hx])]
end

mutual
theorem fmap_fvar : ∀ t : LBTerm, fmap .fvar t = t
  | .box | .bvar _ | .const _ | .prim _ | .fvar _ => rfl
  | .lambda _ b => by simp only [fmap, fmap_fvar b]
  | .letIn _ b b' => by simp only [fmap, fmap_fvar b, fmap_fvar b']
  | .app u v => by simp only [fmap, fmap_fvar u, fmap_fvar v]
  | .construct _ _ args => by simp only [fmap, fmapL_fvar args]
  | .case _ c brs => by simp only [fmap, fmap_fvar c, fmapB_fvar brs]
  | .proj _ c => by simp only [fmap, fmap_fvar c]
  | .fix defs _ => by simp only [fmap, fmapD_fvar defs]
theorem fmapL_fvar : ∀ as : List LBTerm, fmapL .fvar as = as
  | [] => rfl
  | a :: as => by simp only [fmapL, fmap_fvar a, fmapL_fvar as]
theorem fmapB_fvar : ∀ bs : List (List BinderName × LBTerm), fmapB .fvar bs = bs
  | [] => rfl
  | (ns, b) :: bs => by simp only [fmapB, fmap_fvar b, fmapB_fvar bs]
theorem fmapD_fvar : ∀ ds : List (@FixDef LBTerm), fmapD .fvar ds = ds
  | [] => rfl
  | ⟨nm, b, r⟩ :: ds => by simp only [fmapD, fmap_fvar b, fmapD_fvar ds]
end

/-! ## Association lists -/

/-- The first binding of `x` in `θ`, as LCNF's `Env.find?`. -/
def tfind (θ : List (FVarId × LBTerm)) (x : FVarId) : Option LBTerm :=
  (θ.find? (·.1 == x)).map (·.2)

/-- The substitution of an association list. -/
def fsub (θ : List (FVarId × LBTerm)) : LBTerm → LBTerm :=
  fmap fun x => (tfind θ x).getD (.fvar x)

end LcnfProof.KlSim
