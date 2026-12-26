import EraseProof.TargetFacts
import EraseProof.TargetLift
import Middle.Shrink.Subst

/-!
# The shrink relation on λ□

`Sim lenv t t'`: the term `t'` is obtained from `t` by rewriting subterms with the rules of shrink
reduction, at any depth:
* `inline`: a constant of `lenv` with a body `b` becomes a closed term related to `b`;
* `betaLet`: `f a` becomes `let x := a' in b'` when `f` is related to `λ x. b'` (β to `let`);
* `betaSubst`: `f a` becomes `b'[a'/x]` when `f` is related to `λ x. b'` and `a` to `a'` with
  `VLike a'` (β by substitution);
* `letSubst`: `let x := b in c` becomes `c'[v'/x]` (`subst`) when `b` is related to `v'` that is
  a syntactic value (`IsSynVal`: `□`, a λ, a fixpoint, a primitive or a nullary constructor), a
  variable, or a closed λ□ value (`VLike`);
* `letDead`: `let x := b in c` with `x` not free in `c` becomes `c'` (lowered);
* `caseCtor`: a `case` whose scrutinee is related to a nullary constructor `C` becomes the related
  branch of `C` when that branch binds no field.

The rules read the redex on the target side (`f` related to a λ, rather than `f` a λ), so that a
redex created by inlining in a subterm is contracted in the same pass.

The other rules are the congruences. `Sim` is reflexive (`Sim.refl`) and preserves closedness
(`Sim.closedn`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift

namespace Middle

/-- Closed syntactic values of the `letVal` rule: terms that evaluate to themselves only. -/
def IsSynVal : LBTerm → Bool
  | .box | .lambda .. | .fix .. | .prim _ => true
  | .construct _ _ [] => true
  | _ => false

mutual
/-- The bound variable `k` does not occur. -/
def noOcc (k : Nat) : LBTerm → Bool
  | .box | .fvar _ | .const _ | .prim _ => true
  | .bvar n => n != k
  | .lambda _ b => noOcc (k + 1) b
  | .letIn _ b b' => noOcc k b && noOcc (k + 1) b'
  | .app u v => noOcc k u && noOcc k v
  | .construct _ _ args => noOccL k args
  | .case _ c brs => noOcc k c && noOccB k brs
  | .proj _ c => noOcc k c
  | .fix defs _ => noOccD (k + defs.length) defs
/-- `noOcc` on argument lists. -/
def noOccL (k : Nat) : List LBTerm → Bool
  | [] => true
  | a :: as => noOcc k a && noOccL k as
/-- `noOcc` on case branches. -/
def noOccB (k : Nat) : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (ns, b) :: bs => noOcc (k + ns.length) b && noOccB k bs
/-- `noOcc` on fixpoint bodies. -/
def noOccD (k : Nat) : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => noOcc k b && noOccD k ds
end

/-- The terms that `letSubst` substitutes: syntactic values, variables, closed λ□ values. -/
def VLike (v : LBTerm) : Prop :=
  IsSynVal v = true ∨ (∃ i, v = .bvar i) ∨ (closedn 0 v = true ∧ LBFixed v)

mutual
/-- The shrink relation (see the module docstring). -/
inductive Sim (lenv : GlobalDeclarations) : LBTerm → LBTerm → Prop
  | box : Sim lenv .box .box
  | bvar (n : Nat) : Sim lenv (.bvar n) (.bvar n)
  | fvar (x : FVarId) : Sim lenv (.fvar x) (.fvar x)
  | lambda {na : BinderName} {b b' : LBTerm} : Sim lenv b b' → Sim lenv (.lambda na b) (.lambda na b')
  | letIn {na : BinderName} {b b' c c' : LBTerm} : Sim lenv b b' → Sim lenv c c' →
      Sim lenv (.letIn na b c) (.letIn na b' c')
  | app {f f' a a' : LBTerm} : Sim lenv f f' → Sim lenv a a' → Sim lenv (.app f a) (.app f' a')
  | const (kn : Kername) : Sim lenv (.const kn) (.const kn)
  | construct {i : InductiveId} {c : Nat} {as as' : List LBTerm} : SimL lenv as as' →
      Sim lenv (.construct i c as) (.construct i c as')
  | case {ip : InductiveId × Nat} {d d' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      Sim lenv d d' → SimB lenv bs bs' → Sim lenv (.case ip d bs) (.case ip d' bs')
  | proj {p : ProjectionInfo} {d d' : LBTerm} : Sim lenv d d' → Sim lenv (.proj p d) (.proj p d')
  | fix {ds ds' : List (@FixDef LBTerm)} {i : Nat} : SimD lenv ds ds' →
      Sim lenv (.fix ds i) (.fix ds' i)
  | prim (p : PrimVal) : Sim lenv (.prim p) (.prim p)
  | inline {c : Kername} {cb : ConstantBody} {b b' : LBTerm} : lookupConst lenv c = some cb →
      cb.cst_body = some b → Sim lenv b b' → closedn 0 b' = true → Sim lenv (.const c) b'
  | betaLet {na : BinderName} {f b' a a' : LBTerm} : Sim lenv f (.lambda na b') → Sim lenv a a' →
      Sim lenv (.app f a) (.letIn na a' b')
  | betaSubst {na : BinderName} {f b' a a' : LBTerm} : Sim lenv f (.lambda na b') → Sim lenv a a' →
      VLike a' → Sim lenv (.app f a) (subst a' 0 b')
  | letSubst {na : BinderName} {b v' c c' : LBTerm} : VLike v' →
      Sim lenv b v' → Sim lenv c c' → Sim lenv (.letIn na b c) (subst v' 0 c')
  | letDead {na : BinderName} {b c c' : LBTerm} : noOcc 0 c = true → Sim lenv c c' →
      Sim lenv (.letIn na b c) (csubst .box 0 c')
  | caseCtor {ip : InductiveId × Nat} {ind : InductiveId} {c : Nat} {d : LBTerm}
      {brs brs' : List (List BinderName × LBTerm)} {b' : LBTerm} :
      Sim lenv d (.construct ind c []) → SimB lenv brs brs' → brs'[c]? = some ([], b') →
      Sim lenv (.case ip d brs) b'
/-- `Sim` on argument lists. -/
inductive SimL (lenv : GlobalDeclarations) : List LBTerm → List LBTerm → Prop
  | nil : SimL lenv [] []
  | cons {a a' : LBTerm} {as as' : List LBTerm} : Sim lenv a a' → SimL lenv as as' →
      SimL lenv (a :: as) (a' :: as')
/-- `Sim` on case branches (same binders). -/
inductive SimB (lenv : GlobalDeclarations) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Prop
  | nil : SimB lenv [] []
  | cons {ns : List BinderName} {b b' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      Sim lenv b b' → SimB lenv bs bs' → SimB lenv ((ns, b) :: bs) ((ns, b') :: bs')
/-- `Sim` on fixpoint bodies (same names and recursive-argument indices). -/
inductive SimD (lenv : GlobalDeclarations) : List (@FixDef LBTerm) → List (@FixDef LBTerm) → Prop
  | nil : SimD lenv [] []
  | cons {nm : BinderName} {b b' : LBTerm} {r : Nat} {ds ds' : List (@FixDef LBTerm)} :
      Sim lenv b b' → SimD lenv ds ds' → SimD lenv (⟨nm, b, r⟩ :: ds) (⟨nm, b', r⟩ :: ds')
end

variable {lenv : GlobalDeclarations}

/-! ## Reflexivity -/

mutual
theorem Sim.refl : ∀ t : LBTerm, Sim lenv t t
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda _ b => .lambda (Sim.refl b)
  | .letIn _ b c => .letIn (Sim.refl b) (Sim.refl c)
  | .app f a => .app (Sim.refl f) (Sim.refl a)
  | .const kn => .const kn
  | .construct _ _ as => .construct (SimL.refl as)
  | .case _ d bs => .case (Sim.refl d) (SimB.refl bs)
  | .proj _ d => .proj (Sim.refl d)
  | .fix ds _ => .fix (SimD.refl ds)
  | .prim p => .prim p
theorem SimL.refl : ∀ as : List LBTerm, SimL lenv as as
  | [] => .nil
  | a :: as => .cons (Sim.refl a) (SimL.refl as)
theorem SimB.refl : ∀ bs : List (List BinderName × LBTerm), SimB lenv bs bs
  | [] => .nil
  | (_, b) :: bs => .cons (Sim.refl b) (SimB.refl bs)
theorem SimD.refl : ∀ ds : List (@FixDef LBTerm), SimD lenv ds ds
  | [] => .nil
  | ⟨_, b, _⟩ :: ds => .cons (Sim.refl b) (SimD.refl ds)
end

/-! ## `noOcc` and closed substitution -/

mutual
/-- At an index that does not occur, `csubst` does not depend on the substituted term. -/
theorem csubst_noOcc (u w : LBTerm) : ∀ (t : LBTerm) (k : Nat), noOcc k t = true →
    csubst u k t = csubst w k t
  | .box, _, _ => rfl
  | .bvar n, k, h => by
    simp only [noOcc, bne_iff_ne, ne_eq] at h
    simp only [csubst]
    have hk : k ≠ n := Ne.symm h
    simp only [hk, ite_false]
  | .fvar _, _, _ => rfl
  | .lambda _ b, k, h => by
    simp only [noOcc] at h
    simp only [csubst, csubst_noOcc u w b (k + 1) h]
  | .letIn _ b b', k, h => by
    simp only [noOcc, Bool.and_eq_true] at h
    simp only [csubst, csubst_noOcc u w b k h.1, csubst_noOcc u w b' (k + 1) h.2]
  | .app f a, k, h => by
    simp only [noOcc, Bool.and_eq_true] at h
    simp only [csubst, csubst_noOcc u w f k h.1, csubst_noOcc u w a k h.2]
  | .const _, _, _ => rfl
  | .construct _ _ as, k, h => by
    simp only [noOcc] at h
    simp only [csubst, csubstL_noOcc u w as k h]
  | .case _ c bs, k, h => by
    simp only [noOcc, Bool.and_eq_true] at h
    simp only [csubst, csubst_noOcc u w c k h.1, csubstB_noOcc u w bs k h.2]
  | .proj _ c, k, h => by
    simp only [noOcc] at h
    simp only [csubst, csubst_noOcc u w c k h]
  | .fix ds _, k, h => by
    simp only [noOcc] at h
    simp only [csubst, csubstD_noOcc u w ds (k + ds.length) h]
  | .prim _, _, _ => rfl
theorem csubstL_noOcc (u w : LBTerm) : ∀ (as : List LBTerm) (k : Nat), noOccL k as = true →
    csubstL u k as = csubstL w k as
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [noOccL, Bool.and_eq_true] at h
    simp only [csubstL, csubst_noOcc u w a k h.1, csubstL_noOcc u w as k h.2]
theorem csubstB_noOcc (u w : LBTerm) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    noOccB k bs = true → csubstB u k bs = csubstB w k bs
  | [], _, _ => rfl
  | (ns, b) :: bs, k, h => by
    simp only [noOccB, Bool.and_eq_true] at h
    simp only [csubstB, csubst_noOcc u w b (k + ns.length) h.1, csubstB_noOcc u w bs k h.2]
theorem csubstD_noOcc (u w : LBTerm) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    noOccD k ds = true → csubstD u k ds = csubstD w k ds
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [noOccD, Bool.and_eq_true] at h
    simp only [csubstD, csubst_noOcc u w b k h.1, csubstD_noOcc u w ds k h.2]
end

mutual
/-- A closed substitution above an index that does not occur keeps it absent. -/
theorem noOcc_csubst {u : LBTerm} (hu : closedn 0 u = true) : ∀ (t : LBTerm) (i j : Nat),
    noOcc i t = true → i ≤ j → noOcc i (csubst u (j + 1) t) = true
  | .box, _, _, _, _ => rfl
  | .bvar n, i, j, h, hij => by
    simp only [noOcc, bne_iff_ne, ne_eq] at h
    simp only [csubst]
    split
    · exact noOcc_closed u 0 i hu (Nat.zero_le _)
    · split
      · simp only [noOcc, bne_iff_ne, ne_eq]; omega
      · simp only [noOcc, bne_iff_ne, ne_eq]; omega
  | .fvar _, _, _, _, _ => rfl
  | .lambda _ b, i, j, h, hij => by
    simp only [noOcc] at h
    simp only [csubst, noOcc]
    exact noOcc_csubst hu b (i + 1) (j + 1) h (by omega)
  | .letIn _ b b', i, j, h, hij => by
    simp only [noOcc, Bool.and_eq_true] at h
    simp only [csubst, noOcc, Bool.and_eq_true]
    exact ⟨noOcc_csubst hu b i j h.1 hij, noOcc_csubst hu b' (i + 1) (j + 1) h.2 (by omega)⟩
  | .app f a, i, j, h, hij => by
    simp only [noOcc, Bool.and_eq_true] at h
    simp only [csubst, noOcc, Bool.and_eq_true]
    exact ⟨noOcc_csubst hu f i j h.1 hij, noOcc_csubst hu a i j h.2 hij⟩
  | .const _, _, _, _, _ => rfl
  | .construct _ _ as, i, j, h, hij => by
    simp only [noOcc] at h
    simp only [csubst, noOcc]
    exact noOccL_csubst hu as i j h hij
  | .case _ c bs, i, j, h, hij => by
    simp only [noOcc, Bool.and_eq_true] at h
    simp only [csubst, noOcc, Bool.and_eq_true]
    exact ⟨noOcc_csubst hu c i j h.1 hij, noOccB_csubst hu bs i j h.2 hij⟩
  | .proj _ c, i, j, h, hij => by
    simp only [noOcc] at h
    simp only [csubst, noOcc]
    exact noOcc_csubst hu c i j h hij
  | .fix ds _, i, j, h, hij => by
    simp only [noOcc] at h
    simp only [csubst, noOcc, length_csubstD]
    have := noOccD_csubst hu ds (i + ds.length) (j + ds.length) h (by omega)
    rwa [Nat.add_right_comm] at this
  | .prim _, _, _, _, _ => rfl
theorem noOccL_csubst {u : LBTerm} (hu : closedn 0 u = true) : ∀ (as : List LBTerm) (i j : Nat),
    noOccL i as = true → i ≤ j → noOccL i (csubstL u (j + 1) as) = true
  | [], _, _, _, _ => rfl
  | a :: as, i, j, h, hij => by
    simp only [noOccL, Bool.and_eq_true] at h
    simp only [csubstL, noOccL, Bool.and_eq_true]
    exact ⟨noOcc_csubst hu a i j h.1 hij, noOccL_csubst hu as i j h.2 hij⟩
theorem noOccB_csubst {u : LBTerm} (hu : closedn 0 u = true) :
    ∀ (bs : List (List BinderName × LBTerm)) (i j : Nat),
    noOccB i bs = true → i ≤ j → noOccB i (csubstB u (j + 1) bs) = true
  | [], _, _, _, _ => rfl
  | (ns, b) :: bs, i, j, h, hij => by
    simp only [noOccB, Bool.and_eq_true] at h
    simp only [csubstB, noOccB, Bool.and_eq_true]
    have := noOcc_csubst hu b (i + ns.length) (j + ns.length) h.1 (by omega)
    rw [Nat.add_right_comm] at this
    exact ⟨this, noOccB_csubst hu bs i j h.2 hij⟩
theorem noOccD_csubst {u : LBTerm} (hu : closedn 0 u = true) :
    ∀ (ds : List (@FixDef LBTerm)) (i j : Nat),
    noOccD i ds = true → i ≤ j → noOccD i (csubstD u (j + 1) ds) = true
  | [], _, _, _, _ => rfl
  | ⟨_, b, _⟩ :: ds, i, j, h, hij => by
    simp only [noOccD, Bool.and_eq_true] at h
    simp only [csubstD, noOccD, Bool.and_eq_true]
    exact ⟨noOcc_csubst hu b i j h.1 hij, noOccD_csubst hu ds i j h.2 hij⟩
/-- No index at or above the closedness bound occurs. -/
theorem noOcc_closed : ∀ (t : LBTerm) (k i : Nat), closedn k t = true → k ≤ i → noOcc i t = true
  | .box, _, _, _, _ => rfl
  | .bvar n, k, i, h, hki => by
    simp only [closedn, decide_eq_true_eq] at h
    simp only [noOcc, bne_iff_ne, ne_eq]; omega
  | .fvar _, _, _, _, _ => rfl
  | .lambda _ b, k, i, h, hki => by
    simp only [closedn] at h
    exact noOcc_closed b (k + 1) (i + 1) h (by omega)
  | .letIn _ b b', k, i, h, hki => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [noOcc, Bool.and_eq_true]
    exact ⟨noOcc_closed b k i h.1 hki, noOcc_closed b' (k + 1) (i + 1) h.2 (by omega)⟩
  | .app f a, k, i, h, hki => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [noOcc, Bool.and_eq_true]
    exact ⟨noOcc_closed f k i h.1 hki, noOcc_closed a k i h.2 hki⟩
  | .const _, _, _, _, _ => rfl
  | .construct _ _ as, k, i, h, hki => by
    simp only [closedn] at h
    exact noOccL_closed as k i h hki
  | .case _ c bs, k, i, h, hki => by
    simp only [closedn, Bool.and_eq_true] at h
    simp only [noOcc, Bool.and_eq_true]
    exact ⟨noOcc_closed c k i h.1 hki, noOccB_closed bs k i h.2 hki⟩
  | .proj _ c, k, i, h, hki => by
    simp only [closedn] at h
    exact noOcc_closed c k i h hki
  | .fix ds _, k, i, h, hki => by
    simp only [closedn] at h
    exact noOccD_closed ds (k + ds.length) (i + ds.length) h (by omega)
  | .prim _, _, _, _, _ => rfl
theorem noOccL_closed : ∀ (as : List LBTerm) (k i : Nat), closednL k as = true → k ≤ i →
    noOccL i as = true
  | [], _, _, _, _ => rfl
  | a :: as, k, i, h, hki => by
    simp only [closednL, Bool.and_eq_true] at h
    simp only [noOccL, Bool.and_eq_true]
    exact ⟨noOcc_closed a k i h.1 hki, noOccL_closed as k i h.2 hki⟩
theorem noOccB_closed : ∀ (bs : List (List BinderName × LBTerm)) (k i : Nat),
    closednB k bs = true → k ≤ i → noOccB i bs = true
  | [], _, _, _, _ => rfl
  | (ns, b) :: bs, k, i, h, hki => by
    simp only [closednB, Bool.and_eq_true] at h
    simp only [noOccB, Bool.and_eq_true]
    exact ⟨noOcc_closed b (k + ns.length) (i + ns.length) h.1 (by omega),
      noOccB_closed bs k i h.2 hki⟩
theorem noOccD_closed : ∀ (ds : List (@FixDef LBTerm)) (k i : Nat), closednD k ds = true →
    k ≤ i → noOccD i ds = true
  | [], _, _, _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, i, h, hki => by
    simp only [closednD, Bool.and_eq_true] at h
    simp only [noOccD, Bool.and_eq_true]
    exact ⟨noOcc_closed b k i h.1 hki, noOccD_closed ds k i h.2 hki⟩
end

/-! ## Lengths and lookups -/

theorem SimL.length {as as' : List LBTerm} (h : SimL lenv as as') : as.length = as'.length := by
  induction as generalizing as' with
  | nil => cases h; rfl
  | cons a as ih => cases h with | cons _ h' => simp [ih h']

theorem SimD.length {ds ds' : List (@FixDef LBTerm)} (h : SimD lenv ds ds') :
    ds.length = ds'.length := by
  induction ds generalizing ds' with
  | nil => cases h; rfl
  | cons d ds ih => cases h with | cons _ h' => simp [ih h']

theorem SimL.get {as as' : List LBTerm} (h : SimL lenv as as') {i : Nat} {a : LBTerm}
    (hi : as[i]? = some a) : ∃ a', as'[i]? = some a' ∧ Sim lenv a a' := by
  induction as generalizing as' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem SimB.get {bs bs' : List (List BinderName × LBTerm)} (h : SimB lenv bs bs') {i : Nat}
    {br : List BinderName × LBTerm} (hi : bs[i]? = some br) :
    ∃ b', bs'[i]? = some (br.1, b') ∧ Sim lenv br.2 b' := by
  induction bs generalizing bs' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem SimD.get {ds ds' : List (@FixDef LBTerm)} (h : SimD lenv ds ds') {i : Nat}
    {d : @FixDef LBTerm} (hi : ds[i]? = some d) :
    ∃ b', ds'[i]? = some ⟨d.name, b', d.principalArgIdx⟩ ∧ Sim lenv d.body b' := by
  induction ds generalizing ds' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem SimL.append : ∀ {as as' bs bs' : List LBTerm}, SimL lenv as as' → SimL lenv bs bs' →
    SimL lenv (as ++ bs) (as' ++ bs')
  | [], [], _, _, .nil, h' => h'
  | _ :: _, _ :: _, _, _, .cons ha h, h' => .cons ha (SimL.append h h')

theorem SimL.drop : ∀ {as as' : List LBTerm}, SimL lenv as as' → ∀ n : Nat,
    SimL lenv (as.drop n) (as'.drop n)
  | [], [], .nil, _ => by simp only [List.drop_nil]; exact .nil
  | _ :: _, _ :: _, .cons ha h, 0 => .cons ha h
  | _ :: _, _ :: _, .cons _ h, n + 1 => SimL.drop h n

theorem SimL.reverse : ∀ {as as' : List LBTerm}, SimL lenv as as' →
    SimL lenv as.reverse as'.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ha h => by
    simp only [List.reverse_cons]
    exact (SimL.reverse h).append (.cons ha .nil)

theorem SimL.mem : ∀ {as as' : List LBTerm}, SimL lenv as as' → ∀ {a' : LBTerm}, a' ∈ as' →
    ∃ a ∈ as, Sim lenv a a'
  | [], [], .nil, _, ha => by simp at ha
  | a :: _, _ :: _, .cons hx h, _, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨a, List.mem_cons_self, hx⟩
    · obtain ⟨b, hb, hs⟩ := SimL.mem h ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hs⟩

theorem SimL.mem' : ∀ {as as' : List LBTerm}, SimL lenv as as' → ∀ {a : LBTerm}, a ∈ as →
    ∃ a' ∈ as', Sim lenv a a'
  | [], [], .nil, _, ha => by simp at ha
  | _ :: _, a' :: _, .cons hx h, _, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨a', List.mem_cons_self, hx⟩
    · obtain ⟨b, hb, hs⟩ := SimL.mem' h ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hs⟩

/-- Related spines. -/
theorem Sim.mkApps : ∀ {as as' : List LBTerm}, SimL lenv as as' → ∀ {f f' : LBTerm},
    Sim lenv f f' → Sim lenv (EraseProof.mkApps f as) (EraseProof.mkApps f' as')
  | [], [], .nil, _, _, hf => hf
  | _ :: _, _ :: _, .cons ha h, _, _, hf => Sim.mkApps h (.app hf ha)

/-! ## Closedness -/

mutual
/-- `Sim` preserves closedness. -/
theorem Sim.closedn {t t' : LBTerm} : Sim lenv t t' → ∀ k, closedn k t = true → closedn k t' = true
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .lambda hb, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact Sim.closedn hb _ h
  | .letIn hb hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨Sim.closedn hb _ h.1, Sim.closedn hc _ h.2⟩
  | .app hf ha, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨Sim.closedn hf _ h.1, Sim.closedn ha _ h.2⟩
  | .const _, _, h => h
  | .construct has, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact SimL.closedn has _ h
  | .case hd hbs, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨Sim.closedn hd _ h.1, SimB.closedn hbs _ h.2⟩
  | .proj hd, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact Sim.closedn hd _ h
  | .fix hds, k, h => by
    simp only [EraseProof.closedn] at h ⊢
    rw [← SimD.length hds]; exact SimD.closedn hds _ h
  | .prim _, _, h => h
  | .inline _ _ _ hb', k, _ => closedn_mono _ 0 k hb' (Nat.zero_le _)
  | .betaLet hf ha, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    have := Sim.closedn hf _ h.1
    simp only [EraseProof.closedn] at this
    exact ⟨Sim.closedn ha _ h.2, this⟩
  | .betaSubst hf ha _, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    have := Sim.closedn hf _ h.1
    simp only [EraseProof.closedn] at this
    exact closedn_subst _ 0 k this (Nat.zero_le _) (by rw [Nat.sub_zero]; exact Sim.closedn ha _ h.2)
  | .letSubst _ hb hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    exact closedn_subst _ 0 k (Sim.closedn hc _ h.2) (Nat.zero_le _)
      (by rw [Nat.sub_zero]; exact Sim.closedn hb _ h.1)
  | .letDead _ hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    exact closedn_csubst rfl _ k 0 (Sim.closedn hc _ h.2) (Nat.zero_le _)
  | .caseCtor _ hbs hbr, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    have := closednB_get (SimB.closedn hbs _ h.2) hbr
    simpa using this
theorem SimL.closedn {as as' : List LBTerm} : SimL lenv as as' → ∀ k, closednL k as = true →
    closednL k as' = true
  | .nil, _, h => h
  | .cons ha has, k, h => by
    simp only [closednL, Bool.and_eq_true] at h ⊢
    exact ⟨Sim.closedn ha _ h.1, SimL.closedn has _ h.2⟩
theorem SimB.closedn {bs bs' : List (List BinderName × LBTerm)} : SimB lenv bs bs' → ∀ k,
    closednB k bs = true → closednB k bs' = true
  | .nil, _, h => h
  | .cons hb hbs, k, h => by
    simp only [closednB, Bool.and_eq_true] at h ⊢
    exact ⟨Sim.closedn hb _ h.1, SimB.closedn hbs _ h.2⟩
theorem SimD.closedn {ds ds' : List (@FixDef LBTerm)} : SimD lenv ds ds' → ∀ k,
    closednD k ds = true → closednD k ds' = true
  | .nil, _, h => h
  | .cons hb hds, k, h => by
    simp only [closednD, Bool.and_eq_true] at h ⊢
    exact ⟨Sim.closedn hb _ h.1, SimD.closedn hds _ h.2⟩
/-- A branch of closed branches is closed under its binders. -/
theorem closednB_get {k : Nat} : ∀ {brs : List (List BinderName × LBTerm)} {c : Nat}
    {br : List BinderName × LBTerm}, closednB k brs = true → brs[c]? = some br →
    EraseProof.closedn (k + br.1.length) br.2 = true
  | [], _, _, _, h => by simp at h
  | (ns, b) :: bs, 0, br, hc, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [closednB, Bool.and_eq_true] at hc
    exact hc.1
  | (ns, b) :: bs, c + 1, br, hc, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [closednB, Bool.and_eq_true] at hc
    exact closednB_get hc.2 h
end

/-! ## Closed substitution -/

theorem csubstB_get {u : LBTerm} {k : Nat} : ∀ {brs : List (List BinderName × LBTerm)} {c : Nat}
    {br : List BinderName × LBTerm}, brs[c]? = some br →
    (csubstB u k brs)[c]? = some (br.1, csubst u (k + br.1.length) br.2)
  | [], _, _, h => by simp at h
  | (ns, b) :: bs, 0, br, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; rfl
  | (ns, b) :: bs, c + 1, br, h => by
    simp only [List.getElem?_cons_succ] at h
    exact csubstB_get (brs := bs) h

theorem IsSynVal.csubst {u v : LBTerm} (h : IsSynVal v = true) (k : Nat) :
    IsSynVal (EraseProof.csubst u k v) = true := by
  cases v with
  | construct i c args => cases args with
    | nil => rfl
    | cons => simp [IsSynVal] at h
  | _ => first | rfl | simp [IsSynVal] at h

theorem VLike.csubst {u v : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hfx : IsSynVal u = true ∨ LBFixed u) (h : VLike v) (k : Nat) :
    VLike (EraseProof.csubst u k v) := by
  rcases h with h | ⟨i, rfl⟩ | ⟨hc, hf⟩
  · exact .inl (IsSynVal.csubst h k)
  · simp only [EraseProof.csubst]
    split
    · rcases hfx with h | h
      · exact .inl h
      · exact .inr (.inr ⟨hu, h⟩)
    · split
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)
  · rw [csubst_closedn u v 0 k hc (Nat.zero_le _)]
    exact .inr (.inr ⟨hc, hf⟩)

mutual
/-- **`Sim` is closed under the closed substitution of related closed terms.** -/
theorem Sim.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (hfx : IsSynVal u' = true ∨ LBFixed u') (huu : Sim lenv u u') {t t' : LBTerm} :
    Sim lenv t t' → ∀ k, Sim lenv (EraseProof.csubst u k t) (EraseProof.csubst u' k t')
  | .box, _ => .box
  | .bvar n, k => by
    simp only [EraseProof.csubst]
    split
    · exact huu
    · split
      · exact .bvar _
      · exact .bvar _
  | .fvar x, _ => .fvar x
  | .lambda hb, k => .lambda (Sim.csubst hu hu' hfx huu hb (k + 1))
  | .letIn hb hc, k => .letIn (Sim.csubst hu hu' hfx huu hb k) (Sim.csubst hu hu' hfx huu hc (k + 1))
  | .app hf ha, k => .app (Sim.csubst hu hu' hfx huu hf k) (Sim.csubst hu hu' hfx huu ha k)
  | .const kn, _ => .const kn
  | .construct has, k => .construct (SimL.csubst hu hu' hfx huu has k)
  | .case hd hbs, k => .case (Sim.csubst hu hu' hfx huu hd k) (SimB.csubst hu hu' hfx huu hbs k)
  | .proj hd, k => .proj (Sim.csubst hu hu' hfx huu hd k)
  | .fix hds, k => by
    simp only [EraseProof.csubst]
    rw [← SimD.length hds]
    exact .fix (SimD.csubst hu hu' hfx huu hds _)
  | .prim p, _ => .prim p
  | .inline hc hb hs hb', k => by
    simp only [EraseProof.csubst]
    rw [csubst_closedn u' _ 0 k hb' (Nat.zero_le _)]
    exact .inline hc hb hs hb'
  | .betaLet hf ha, k => .betaLet (Sim.csubst hu hu' hfx huu hf k) (Sim.csubst hu hu' hfx huu ha k)
  | .betaSubst hf ha hv, k => by
    simp only [EraseProof.csubst]
    rw [csubst_subst hu' _ _ 0 k (Nat.zero_le _), Nat.sub_zero]
    have h1 := Sim.csubst hu hu' hfx huu hf k
    simp only [EraseProof.csubst] at h1
    exact .betaSubst h1 (Sim.csubst hu hu' hfx huu ha k) (VLike.csubst hu' hfx hv k)
  | .letSubst hv hs hc, k => by
    simp only [EraseProof.csubst]
    rw [csubst_subst hu' _ _ 0 k (Nat.zero_le _), Nat.sub_zero]
    exact .letSubst (VLike.csubst hu' hfx hv k) (Sim.csubst hu hu' hfx huu hs k)
      (Sim.csubst hu hu' hfx huu hc (k + 1))
  | .letDead hn hc, k => by
    simp only [EraseProof.csubst]
    rw [csubst_comm hu' rfl _ 0 k (Nat.zero_le _)]
    exact .letDead (noOcc_csubst hu _ 0 k hn (Nat.zero_le _)) (Sim.csubst hu hu' hfx huu hc (k + 1))
  | .caseCtor hd hbs hbr, k => by
    simp only [EraseProof.csubst]
    have h1 := Sim.csubst hu hu' hfx huu hd k
    simp only [EraseProof.csubst, csubstL] at h1
    have h2 := csubstB_get (u := u') (k := k) hbr
    simp only [List.length_nil, Nat.add_zero] at h2
    exact .caseCtor h1 (SimB.csubst hu hu' hfx huu hbs k) h2
theorem SimL.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (hfx : IsSynVal u' = true ∨ LBFixed u') (huu : Sim lenv u u') {as as' : List LBTerm} :
    SimL lenv as as' → ∀ k, SimL lenv (csubstL u k as) (csubstL u' k as')
  | .nil, _ => .nil
  | .cons ha has, k => .cons (Sim.csubst hu hu' hfx huu ha k) (SimL.csubst hu hu' hfx huu has k)
theorem SimB.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (hfx : IsSynVal u' = true ∨ LBFixed u') (huu : Sim lenv u u') {bs bs' : List (List BinderName × LBTerm)} :
    SimB lenv bs bs' → ∀ k, SimB lenv (csubstB u k bs) (csubstB u' k bs')
  | .nil, _ => .nil
  | .cons hb hbs, k => .cons (Sim.csubst hu hu' hfx huu hb _) (SimB.csubst hu hu' hfx huu hbs k)
theorem SimD.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (hfx : IsSynVal u' = true ∨ LBFixed u') (huu : Sim lenv u u') {ds ds' : List (@FixDef LBTerm)} :
    SimD lenv ds ds' → ∀ k, SimD lenv (csubstD u k ds) (csubstD u' k ds')
  | .nil, _ => .nil
  | .cons hb hds, k => .cons (Sim.csubst hu hu' hfx huu hb k) (SimD.csubst hu hu' hfx huu hds k)
end

/-- `Sim` is closed under `substl` of related closed terms. -/
theorem Sim.substl : ∀ {us us' : List LBTerm}, SimL lenv us us' →
    (∀ u ∈ us, EraseProof.closedn 0 u = true) → (∀ u ∈ us', EraseProof.closedn 0 u = true) →
    (∀ u ∈ us', IsSynVal u = true ∨ LBFixed u) →
    ∀ {t t' : LBTerm}, Sim lenv t t' → Sim lenv (EraseProof.substl us t) (EraseProof.substl us' t')
  | [], [], _, _, _, _, _, _, h => h
  | u :: us, u' :: us', .cons hu hus, hc, hc', hf, t, t', h => by
    show Sim lenv (EraseProof.substl us (EraseProof.csubst u 0 t))
      (EraseProof.substl us' (EraseProof.csubst u' 0 t'))
    exact Sim.substl hus (fun v hv => hc v (List.mem_cons_of_mem _ hv))
      (fun v hv => hc' v (List.mem_cons_of_mem _ hv)) (fun v hv => hf v (List.mem_cons_of_mem _ hv))
      (Sim.csubst (hc u List.mem_cons_self) (hc' u' List.mem_cons_self) (hf u' List.mem_cons_self) hu h 0)

end Middle
