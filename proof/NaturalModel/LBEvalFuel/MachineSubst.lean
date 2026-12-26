import NaturalModel.LBEvalFuel.Machine
import NaturalModel.LBEvalFuel.Sound
import EraseProof.TargetFacts
import EraseProof.TargetLift

/-!
# Substitution lemmas for the environment machine

`substlAt k ts` (the substitution of the closed terms `ts` for the indices `k, k+1, …`) pushed
through the term constructors, and the composition
`substl gs (substlAt gs.length ts b) = substl (gs ++ ts) b` (`substl_substlAt`), which relates an
environment extended by β, ζ, ι or a fixpoint unfolding to the substitution the rules of `LBEval`
perform.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift

namespace NaturalModel.LBEvalFuel

/-- Every term of the list is closed. -/
def AllClosed (ts : List LBTerm) : Prop := ∀ t ∈ ts, closedn 0 t = true

theorem AllClosed.cons {t : LBTerm} {ts : List LBTerm} (h : AllClosed (t :: ts)) :
    closedn 0 t = true ∧ AllClosed ts :=
  ⟨h t List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem AllClosed.append {gs ts : List LBTerm} (hg : AllClosed gs) (ht : AllClosed ts) :
    AllClosed (gs ++ ts) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hg x h
  · exact ht x h

theorem substl_append (gs ts : List LBTerm) (b : LBTerm) :
    substl (gs ++ ts) b = substl ts (substl gs b) := by
  simp [substl, List.foldl_append]

theorem substl_cons (t : LBTerm) (ts : List LBTerm) (b : LBTerm) :
    substl (t :: ts) b = substl ts (csubst t 0 b) := rfl

theorem substlAt_cons (k : Nat) (t : LBTerm) (ts : List LBTerm) (b : LBTerm) :
    substlAt k (t :: ts) b = substlAt k ts (csubst t k b) := rfl

theorem substl_eq_substlAt (ts : List LBTerm) (b : LBTerm) : substl ts b = substlAt 0 ts b := rfl

/-! ## Pushing `substlAt` through the constructors -/

theorem substlAt_box (k : Nat) : ∀ ts : List LBTerm, substlAt k ts .box = .box
  | [] => rfl
  | _ :: ts => substlAt_box k ts

theorem substlAt_prim (k : Nat) (p : PrimVal) : ∀ ts : List LBTerm, substlAt k ts (.prim p) = .prim p
  | [] => rfl
  | _ :: ts => substlAt_prim k p ts

theorem substlAt_const (k : Nat) (kn : Kername) :
    ∀ ts : List LBTerm, substlAt k ts (.const kn) = .const kn
  | [] => rfl
  | _ :: ts => substlAt_const k kn ts

theorem substlAt_construct_nil (k : Nat) (ind : InductiveId) (c : Nat) :
    ∀ ts : List LBTerm, substlAt k ts (.construct ind c []) = .construct ind c []
  | [] => rfl
  | _ :: ts => substlAt_construct_nil k ind c ts

theorem substlAt_lambda (k : Nat) (na : BinderName) :
    ∀ (ts : List LBTerm) (b : LBTerm),
      substlAt k ts (.lambda na b) = .lambda na (substlAt (k + 1) ts b)
  | [], _ => rfl
  | t :: ts, b => by
    rw [substlAt_cons, substlAt_cons]
    exact substlAt_lambda k na ts (csubst t (k + 1) b)

theorem substlAt_letIn (k : Nat) (na : BinderName) :
    ∀ (ts : List LBTerm) (b0 b1 : LBTerm),
      substlAt k ts (.letIn na b0 b1) = .letIn na (substlAt k ts b0) (substlAt (k + 1) ts b1)
  | [], _, _ => rfl
  | t :: ts, b0, b1 => by
    rw [substlAt_cons, substlAt_cons, substlAt_cons]
    exact substlAt_letIn k na ts _ _

theorem substlAt_app (k : Nat) :
    ∀ (ts : List LBTerm) (u v : LBTerm),
      substlAt k ts (.app u v) = .app (substlAt k ts u) (substlAt k ts v)
  | [], _, _ => rfl
  | t :: ts, u, v => by
    rw [substlAt_cons, substlAt_cons, substlAt_cons]
    exact substlAt_app k ts _ _

theorem substlAt_proj (k : Nat) (p : ProjectionInfo) :
    ∀ (ts : List LBTerm) (u : LBTerm), substlAt k ts (.proj p u) = .proj p (substlAt k ts u)
  | [], _ => rfl
  | t :: ts, u => by
    rw [substlAt_cons, substlAt_cons]
    exact substlAt_proj k p ts _

theorem csubstB_map (t : LBTerm) (k : Nat) :
    ∀ brs : List (List BinderName × LBTerm),
      csubstB t k brs = brs.map fun br => (br.1, csubst t (k + br.1.length) br.2)
  | [] => by simp [csubstB]
  | (ns, b) :: brs => by simp [csubstB, csubstB_map t k brs]

theorem csubstD_map (t : LBTerm) (k : Nat) :
    ∀ ds : List (@FixDef LBTerm), csubstD t k ds = ds.map fun d => { d with body := csubst t k d.body }
  | [] => by simp [csubstD]
  | ⟨nm, b, r⟩ :: ds => by simp [csubstD, csubstD_map t k ds]

theorem substlAt_case (k : Nat) (ip : InductiveId × Nat) :
    ∀ (ts : List LBTerm) (d : LBTerm) (brs : List (List BinderName × LBTerm)),
      substlAt k ts (.case ip d brs) =
        .case ip (substlAt k ts d) (brs.map fun br => (br.1, substlAt (k + br.1.length) ts br.2))
  | [], d, brs => by simp [substlAt]
  | t :: ts, d, brs => by
    rw [substlAt_cons, substlAt_cons]
    simp only [csubst, csubstB_map]
    rw [substlAt_case k ip ts]
    simp [List.map_map, Function.comp_def, substlAt_cons]

theorem substlAt_fix (k : Nat) :
    ∀ (ts : List LBTerm) (defs : List (@FixDef LBTerm)) (i : Nat),
      substlAt k ts (.fix defs i) = .fix (substlAtD (k + defs.length) ts defs) i
  | [], defs, i => by simp [substlAt, substlAtD]
  | t :: ts, defs, i => by
    rw [substlAt_cons]
    simp only [csubst, csubstD_map]
    rw [substlAt_fix k ts]
    simp [substlAtD, List.map_map, Function.comp_def, substlAt_cons]

theorem length_substlAtD (k : Nat) (ts : List LBTerm) (ds : List (@FixDef LBTerm)) :
    (substlAtD k ts ds).length = ds.length := by
  simp [substlAtD]

/-! ## Closed terms and variables -/

theorem substlAt_closed {t : LBTerm} (ht : closedn 0 t = true) (k : Nat) :
    ∀ ts : List LBTerm, substlAt k ts t = t
  | [] => rfl
  | u :: ts => by
    rw [substlAt_cons, csubst_closedn u t 0 k ht (Nat.zero_le _)]
    exact substlAt_closed ht k ts

theorem substl_bvar : ∀ (ts : List LBTerm) (i : Nat) (t : LBTerm), AllClosed ts →
    ts[i]? = some t → substl ts (.bvar i) = t
  | [], _, _, _, h => by cases h
  | u :: ts, 0, t, hc, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [substl_cons]
    simp only [csubst, ↓reduceIte]
    exact substlAt_closed (hc.cons.1) 0 ts
  | u :: ts, i + 1, t, hc, h => by
    simp only [List.getElem?_cons_succ] at h
    rw [substl_cons]
    have h1 : (0 = i + 1) = False := by simp
    have h2 : (0 < i + 1) = True := by simp
    simp only [csubst, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
    exact substl_bvar ts i t hc.cons.2 h

/-- The composition of substitutions: an environment `ts` below the closed terms `gs`. -/
theorem substl_substlAt {gs : List LBTerm} (hg : AllClosed gs) :
    ∀ (ts : List LBTerm) (b : LBTerm), AllClosed ts →
      substl gs (substlAt gs.length ts b) = substl (gs ++ ts) b
  | [], b, _ => by simp [substlAt]
  | t :: ts, b, ht => by
    rw [substlAt_cons, substl_substlAt hg ts _ ht.cons.2, substl_append, substl_append,
      ← csubst_substl ht.cons.1 gs b hg]
    rfl

/-! ## Closedness -/

theorem closedn_mkApps' {k : Nat} : ∀ {f : LBTerm} {as : List LBTerm},
    closedn k (mkApps f as) = true ↔ closedn k f = true ∧ ∀ a ∈ as, closedn k a = true
  | _, [] => by simp [mkApps]
  | f, a :: as => by
    rw [mkApps, closedn_mkApps']
    simp [closedn, and_assoc]

theorem closednB_get' {k : Nat} : ∀ {brs : List (List BinderName × LBTerm)} {i : Nat}
    {br : List BinderName × LBTerm}, closednB k brs = true → brs[i]? = some br →
      closedn (k + br.1.length) br.2 = true
  | [], _, _, _, h => by cases h
  | (ns, b) :: brs, 0, br, hc, h => by
    simp only [closednB, Bool.and_eq_true] at hc
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact hc.1
  | (ns, b) :: brs, i + 1, br, hc, h => by
    simp only [closednB, Bool.and_eq_true] at hc
    simp only [List.getElem?_cons_succ] at h
    exact closednB_get' hc.2 h

theorem closednD_get {k : Nat} : ∀ {ds : List (@FixDef LBTerm)} {i : Nat} {d : @FixDef LBTerm},
    closednD k ds = true → ds[i]? = some d → closedn k d.body = true
  | [], _, _, _, h => by cases h
  | ⟨nm, b, r⟩ :: ds, 0, d, hc, h => by
    simp only [closednD, Bool.and_eq_true] at hc
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact hc.1
  | ⟨nm, b, r⟩ :: ds, i + 1, d, hc, h => by
    simp only [closednD, Bool.and_eq_true] at hc
    simp only [List.getElem?_cons_succ] at h
    exact closednD_get hc.2 h

/-! ## Read-back -/

theorem rbL_eq_map : ∀ vs : List Val, rbL vs = vs.map rb
  | [] => rfl
  | v :: vs => by simp [rbL, rbL_eq_map vs]

theorem length_rbL (vs : List Val) : (rbL vs).length = vs.length := by simp [rbL_eq_map]

theorem rb_lam (na : BinderName) (b : LBTerm) (env : List Val) :
    rb (.lam na b env) = substl (rbL env) (.lambda na b) := by
  rw [substl_eq_substlAt, substlAt_lambda]; rfl

theorem rb_fix_nil (defs : List (@FixDef LBTerm)) (idx : Nat) (env : List Val) :
    rb (.fix defs idx env []) = substl (rbL env) (.fix defs idx) := by
  rw [substl_eq_substlAt, substlAt_fix, Nat.zero_add]; rfl

theorem rb_fix_snoc (defs : List (@FixDef LBTerm)) (idx : Nat) (env args : List Val) (va : Val) :
    rb (.fix defs idx env (args ++ [va])) = .app (rb (.fix defs idx env args)) (rb va) := by
  simp only [rb, rbL_eq_map, List.map_append, List.map_cons, List.map_nil]
  exact mkApps_append_single _ _ _

theorem rb_ctor_snoc (ind : InductiveId) (c : Nat) (args : List Val) (va : Val) :
    rb (.ctor ind c (args ++ [va])) = .app (rb (.ctor ind c args)) (rb va) := by
  simp only [rb, rbL_eq_map, List.map_append, List.map_cons, List.map_nil]
  exact mkApps_append_single _ _ _

theorem rbL_fixEnv (defs : List (@FixDef LBTerm)) (env : List Val) :
    rbL (fixEnv defs env) =
      fixSubst (substlAtD defs.length (rbL env) defs) ++ rbL env := by
  simp only [fixEnv, fixSubst, length_substlAtD, rbL_eq_map, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [rb, rbL, mkApps, rbL_eq_map]

end NaturalModel.LBEvalFuel
