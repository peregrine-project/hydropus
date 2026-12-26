import LcnfProof.LBEnv.Correct

/-!
# λ□env: read-back and first-order results

`rbE` reads a λ□env value back to a λ□ term; `Repr` is contained in its graph
(`Repr.eq_rbE`). For first-order results (trees of constructors with `□` and primitive values at
the leaves, `FOTerm`), the value is the same tree (`FOVal`, `Repr.fo`), and it is determined by
the term (`Repr.fo_unique`). With the correctness of λ□env: `lbox_env_correct_fo`.
-/

open Lean EraseProof NaturalModel.LBEvalFuel

namespace LcnfProof.LBEnv

mutual
/-- Read-back of a λ□env value. -/
def rbE : EVal → LBTerm
  | .box => .box
  | .prim p => .prim p
  | .clos ρ na b => .lambda na (substlAt 1 (rbEL ρ) b)
  | .cfix ρ mfix idx => .fix (substlAtD mfix.length (rbEL ρ) mfix) idx
  | .con ind c vs => mkApps (.construct ind c []) (rbEL vs)
/-- Read-back of a list of values. -/
def rbEL : List EVal → List LBTerm
  | [] => []
  | v :: vs => rbE v :: rbEL vs
end

theorem rbEL_eq_map : ∀ vs : List EVal, rbEL vs = vs.map rbE
  | [] => rfl
  | v :: vs => by simp [rbEL, rbEL_eq_map vs]

theorem forall₂_eq_rbEL {P : EVal → LBTerm → Prop} :
    ∀ {vs : List EVal} {ts : List LBTerm},
      List.Forall₂ (fun v t => ∃ _ : P v t, t = rbE v) vs ts → ts = rbEL vs
  | _, _, .nil => rfl
  | _, _, .cons ⟨_, h⟩ hs => by rw [rbEL, ← h, ← forall₂_eq_rbEL hs]

/-- A value represents its read-back only. -/
theorem Repr.eq_rbE {v : EVal} {t : LBTerm} (h : Repr v t) : t = rbE v := by
  induction h using Repr.ind with
  | box => rfl
  | prim => rfl
  | clos _ _ ih => rw [rbE, ← forall₂_eq_rbEL ih]
  | cfix _ _ ih => rw [rbE, ← forall₂_eq_rbEL ih]
  | con _ ih => rw [rbE, ← forall₂_eq_rbEL ih]

/-! ## First-order terms and values -/

/-- First-order λ□ values: constructor trees, with `□` and primitive values at the leaves. -/
inductive FOTerm : LBTerm → Prop
  | box : FOTerm .box
  | prim (p : PrimVal) : FOTerm (.prim p)
  | ctor {ind : InductiveId} {c : Nat} {args : List LBTerm} :
      (∀ a ∈ args, FOTerm a) → FOTerm (mkApps (.construct ind c []) args)

/-- First-order λ□env values: constructor values, `□` and primitive values; no closures. -/
inductive FOVal : EVal → Prop
  | box : FOVal .box
  | prim (p : PrimVal) : FOVal (.prim p)
  | con {ind : InductiveId} {c : Nat} {vs : List EVal} :
      (∀ w ∈ vs, FOVal w) → FOVal (.con ind c vs)

theorem FOTerm.inv_ctor {ind : InductiveId} {c : Nat} {args : List LBTerm}
    (h : FOTerm (mkApps (.construct ind c []) args)) : ∀ a ∈ args, FOTerm a := by
  generalize e : mkApps (.construct ind c []) args = t at h
  cases h with
  | box => exact absurd e (mkApps_ctor_ne (by simp [headOf]))
  | prim => exact absurd e (mkApps_ctor_ne (by simp [headOf]))
  | ctor ha =>
    obtain ⟨rfl, rfl, rfl⟩ := mkApps_ctor_inj e
    exact ha

theorem FOTerm.not_lambda {na : BinderName} {b : LBTerm} : ¬ FOTerm (.lambda na b) := by
  intro h
  generalize e : LBTerm.lambda na b = t at h
  cases h with
  | box => cases e
  | prim => cases e
  | ctor => exact mkApps_ctor_ne (by simp [headOf]) e.symm

theorem FOTerm.not_fix {mfix : List (@FixDef LBTerm)} {idx : Nat} : ¬ FOTerm (.fix mfix idx) := by
  intro h
  generalize e : LBTerm.fix mfix idx = t at h
  cases h with
  | box => cases e
  | prim => cases e
  | ctor => exact mkApps_ctor_ne (by simp [headOf]) e.symm

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → ∀ a ∈ as, ∃ b ∈ bs, R a b
  | _, _, .nil, _, ha => by cases ha
  | _, b :: _, .cons h hs, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, List.mem_cons_self, h⟩
    · obtain ⟨b', hb', h'⟩ := forall₂_mem_left hs a ha
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

/-- A value representing a first-order term is first-order. -/
theorem Repr.fo {v : EVal} {t : LBTerm} (h : Repr v t) (ht : FOTerm t) : FOVal v := by
  induction h using Repr.ind with
  | box => exact .box
  | prim p => exact .prim p
  | clos => exact absurd ht FOTerm.not_lambda
  | cfix => exact absurd ht FOTerm.not_fix
  | con _ ih =>
    have hargs := ht.inv_ctor
    refine .con fun w hw => ?_
    obtain ⟨t, htm, _, hmot⟩ := forall₂_mem_left ih w hw
    exact hmot (hargs t htm)

theorem rbEL_inj_of {vs vs' : List EVal} (ih : ∀ w ∈ vs, ∀ w', FOVal w' → rbE w = rbE w' → w = w')
    (hvs' : ∀ w ∈ vs', FOVal w) (h : rbEL vs = rbEL vs') : vs = vs' := by
  induction vs generalizing vs' with
  | nil => cases vs' with
    | nil => rfl
    | cons => simp [rbEL] at h
  | cons w ws ihl =>
    cases vs' with
    | nil => simp [rbEL] at h
    | cons w' ws' =>
      simp only [rbEL, List.cons.injEq] at h
      rw [ih w List.mem_cons_self w' (hvs' w' List.mem_cons_self) h.1,
        ihl (fun x hx => ih x (List.mem_cons_of_mem _ hx))
          (fun x hx => hvs' x (List.mem_cons_of_mem _ hx)) h.2]

/-- The read-back is injective on first-order values. -/
theorem FOVal.rbE_inj {w : EVal} (hw : FOVal w) : ∀ {w' : EVal}, FOVal w' → rbE w = rbE w' →
    w = w' := by
  induction hw with
  | box =>
    intro w' hw' h
    cases hw' with
    | box => rfl
    | prim => simp [rbE] at h
    | con => exact absurd h.symm (by simp only [rbE]; exact mkApps_ctor_ne (by simp [headOf]))
  | prim p =>
    intro w' hw' h
    cases hw' with
    | box => simp [rbE] at h
    | prim => simp only [rbE, LBTerm.prim.injEq] at h; rw [h]
    | con => exact absurd h.symm (by simp only [rbE]; exact mkApps_ctor_ne (by simp [headOf]))
  | con _ ih =>
    intro w' hw' h
    cases hw' with
    | box => exact absurd h (by simp only [rbE]; exact mkApps_ctor_ne (by simp [headOf]))
    | prim => exact absurd h (by simp only [rbE]; exact mkApps_ctor_ne (by simp [headOf]))
    | con hvs' =>
      simp only [rbE] at h
      obtain ⟨rfl, rfl, hl⟩ := mkApps_ctor_inj h
      rw [rbEL_inj_of (fun w hw w' hw' => ih w hw hw') hvs' hl]

/-- A first-order term is represented by one value only. -/
theorem Repr.fo_unique {v v' : EVal} {t : LBTerm} (h : Repr v t) (h' : Repr v' t)
    (ht : FOTerm t) : v = v' :=
  (h.fo ht).rbE_inj (h'.fo ht) (h.eq_rbE.symm.trans h'.eq_rbE)

/-- A first-order value represents its read-back. -/
theorem FOVal.repr {w : EVal} (hw : FOVal w) : Repr w (rbE w) := by
  induction hw with
  | box => exact .box
  | prim p => exact .prim p
  | con _ ih =>
    rename_i ind c vs _
    simp only [rbE]
    refine .con ?_
    clear * - ih
    induction vs with
    | nil => exact .nil
    | cons x xs ihl =>
      exact .cons (ih x List.mem_cons_self)
        (ihl fun y hy => ih y (List.mem_cons_of_mem _ hy))

/-- Pass A for first-order results: the environment evaluation of a closed term whose
substitution evaluation is a first-order `v` yields the same tree, as a first-order value whose
read-back is `v`. -/
theorem lbox_env_correct_fo {lenv : GlobalDeclarations} (hcl : BodiesClosedL lenv) {t v : LBTerm}
    (h : LBEval unguardedFlags lenv t v) (hc : closedn 0 t = true) (hv : FOTerm v) :
    ∃ rv, EvalEnv lenv [] t rv ∧ FOVal rv ∧ rbE rv = v ∧ ∀ rv', Repr rv' v → rv' = rv := by
  obtain ⟨rv, d, r⟩ := lbox_env_correct hcl h hc
  exact ⟨rv, d, r.fo hv, r.eq_rbE.symm, fun rv' r' => r'.fo_unique r hv⟩

end LcnfProof.LBEnv
