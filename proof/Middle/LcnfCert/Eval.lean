import Middle.LcnfCert.Table
import Middle.HeadlineL.RunE
import LcnfProof.KlSim.Check
import LcnfProof.KlSim.FunSim
import LcnfProof.KlSim.Rec
import LcnfProof.KlSim.Sim
import NaturalModel.EraseSim2.Closed

/-!
# Evaluation, and four cases of the soundness proof

1. facts on evaluation: a value has no new free variable (`eval_noFV`), the value of a scoped term (`scoped_val`), a new
   variable of type `top` (`kinv_top`)
2. the cases `letBody_case`, `clash_case`, `kinv_pre` (the precondition of an entry), `tag_case`
3. two counterexamples to weaker rules: `letBody_old_false` and `table_old_false`

The relation is `Rel.lean`, the check `Cert.lean`, the tables `Table.lean`.
-/

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof LcnfProof.KlSim LcnfProof.KlSim.UnwindP NaturalModel.Unwind

set_option linter.unusedVariables false
set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

/-! ## 1. Evaluation: a value has no new free variable -/

theorem nofv_getB {y : FVarId} : ∀ {brs : List (List BinderName × LBTerm)} {c : Nat} {br : List BinderName × LBTerm},
    hasFVarB y brs = false → brs[c]? = some br → hasFVar y br.2 = false
  | [], _, _, _, h => by simp at h
  | (ns, b) :: bs, 0, br, hc, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [hasFVarB, Bool.or_eq_false_iff] at hc
    exact hc.1
  | (ns, b) :: bs, c + 1, br, hc, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [hasFVarB, Bool.or_eq_false_iff] at hc
    exact nofv_getB hc.2 h

theorem nofv_getD {y : FVarId} : ∀ {ds : List (@FixDef LBTerm)} {i : Nat} {d : @FixDef LBTerm},
    hasFVarD y ds = false → ds[i]? = some d → hasFVar y d.body = false
  | [], _, _, _, h => by simp at h
  | ⟨nm, b, r⟩ :: ds, 0, d, hc, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [hasFVarD, Bool.or_eq_false_iff] at hc
    exact hc.1
  | ⟨nm, b, r⟩ :: ds, i + 1, d, hc, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [hasFVarD, Bool.or_eq_false_iff] at hc
    exact nofv_getD hc.2 h

theorem nofv_mkApps {y : FVarId} {f : LBTerm} {as : List LBTerm} :
    hasFVar y (mkApps f as) = false ↔ hasFVar y f = false ∧ ∀ a ∈ as, hasFVar y a = false := by
  rw [hasFVar_mkApps']
  simp [Bool.or_eq_false_iff, List.any_eq_false]

theorem nofv_cunfoldFix {y : FVarId} {mfix : List (@FixDef LBTerm)} {idx narg : Nat} {fn : LBTerm}
    (hc : hasFVar y (.fix mfix idx) = false) (h : cunfoldFix mfix idx = some (narg, fn)) : hasFVar y fn = false := by
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hd, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  simp only [hasFVar] at hc
  refine TargetLift.hasFVar_substl y _ _ (fun t ht => ?_) (nofv_getD hc hd)
  simp only [fixSubst, List.mem_map, List.mem_reverse, List.mem_range] at ht
  obtain ⟨i, -, rfl⟩ := ht
  simpa [hasFVar] using hc

/-- **The free variables of a value are free in the term** (the environment has none). -/
theorem eval_noFV {lenv : GlobalDeclarations} (hcl : LenvClosed lenv) (y : FVarId) {t v : LBTerm}
    (h : LBEval defaultFlags lenv t v) : hasFVar y t = false → hasFVar y v = false := by
  induction h using LBEval.ind with
  | box => intro _; rfl
  | beta _ _ _ ih₁ ih₂ ih₃ =>
    intro hc
    simp only [hasFVar, Bool.or_eq_false_iff] at hc
    exact ih₃ (TargetLift.hasFVar_csubst y (ih₂ hc.2) _ 0 (ih₁ hc.1))
  | zeta _ _ ih₁ ih₂ =>
    intro hc
    simp only [hasFVar, Bool.or_eq_false_iff] at hc
    exact ih₂ (TargetLift.hasFVar_csubst y (ih₁ hc.1) _ 0 hc.2)
  | iota _ _ _ h₄ _ _ _ ih₁ ih₂ =>
    intro hc
    simp only [hasFVar, Bool.or_eq_false_iff] at hc
    have hd := nofv_mkApps.mp (ih₁ hc.1)
    refine ih₂ (TargetLift.hasFVar_substl y _ _ (fun t ht => ?_) (nofv_getB hc.2 h₄))
    exact hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
  | iotaBlock h₁ => cases h₁
  | iotaSing _ _ _ h₄ _ ih₁ ih₂ =>
    intro hc
    simp only [hasFVar, Bool.or_eq_false_iff] at hc
    subst h₄
    refine ih₂ (TargetLift.hasFVar_substl y _ _ (fun t ht => ?_) (nofv_getB (c := 0) hc.2 rfl))
    rw [List.eq_of_mem_replicate ht]; rfl
  | fix _ _ _ h₄ _ ih₁ ih₂ ih₃ =>
    intro hc
    simp only [hasFVar, Bool.or_eq_false_iff] at hc
    have hf := nofv_mkApps.mp (ih₁ hc.1)
    apply ih₃
    simp only [hasFVar, Bool.or_eq_false_iff]
    exact ⟨nofv_mkApps.mpr ⟨nofv_cunfoldFix hf.1 h₄, hf.2⟩, ih₂ hc.2⟩
  | fixValue _ _ _ _ _ ih₁ ih₂ =>
    intro hc
    simp only [hasFVar, Bool.or_eq_false_iff] at hc ⊢
    exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | fix' h₁ => cases h₁
  | delta h₁ h₂ _ ih => intro _; exact ih ((hcl _ _ _ h₁ h₂).2 y)
  | proj _ _ _ _ h₅ _ ih₁ ih₂ =>
    intro hc
    simp only [hasFVar] at hc
    exact ih₂ ((nofv_mkApps.mp (ih₁ hc)).2 _ (List.mem_of_getElem? h₅))
  | projBlock h₁ => cases h₁
  | projProp => intro _; rfl
  | construct _ _ _ _ _ ih₁ ih₂ =>
    intro hc
    simp only [hasFVar, Bool.or_eq_false_iff] at hc ⊢
    exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | constructBlock h₁ => cases h₁
  | appCong _ _ _ ih₁ ih₂ =>
    intro hc
    simp only [hasFVar, Bool.or_eq_false_iff] at hc ⊢
    exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | prim => intro h; exact h
  | atom => intro h; exact h

section Subst
variable {T : Tab} {Γ : Ctx} {θ : List (FVarId × LBTerm)}

theorem KInvG.closedS (h : KInvG T Γ θ) : ClosedS θ := fun x v hx => (h.vals x v hx).1

/-- A scoped term is closed after the substitution. -/
theorem scoped_closed (h : KInvG T Γ θ) {s : LBTerm} (hs : Scoped Γ s) :
    closedn 0 (fsub θ s) = true ∧ ∀ y, hasFVar y (fsub θ s) = false := by
  refine ⟨closedn_fsub h.closedS hs.1, fun y => ?_⟩
  rw [fsub_eq]
  refine hasFVar_fmap s fun x hx => ?_
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h.dom x (hs.2 x hx))
  simp only [fsubF, hv, Option.getD_some]
  exact (h.vals x v hv).2.1 y

/-- The value of a scoped term is a closed value. -/
theorem scoped_val (hT : TabOK T) (h : KInvG T Γ θ) {s v : LBTerm} (hs : Scoped Γ s)
    (hv : LBEval defaultFlags T.lenv (fsub θ s) v) : KVal T v :=
  ⟨NaturalModel.EraseSim2.LBEval.closed hT.closed rfl hv (scoped_closed h hs).1,
    fun y => eval_noFV hT.closed y hv ((scoped_closed h hs).2 y), LBEval.idem hv⟩

theorem mem_vars_of_all {x : FVarId} {A : RT} (h : (x, A) ∈ Γ.all) : x ∈ Γ.vars :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)

theorem mem_vars_of_K {x : FVarId} {s : LBTerm} (h : (x, s) ∈ Γ.K) : x ∈ Γ.vars :=
  List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩)

/-- **A new variable of type `top`, with any equations that its value satisfies.** -/
theorem kinv_top (h : KInvG T Γ θ) {z : FVarId} {v : LBTerm} (hv : KVal T v) (hz : z ∉ Γ.vars)
    (hK : ∀ e ∈ Γ.K, hasFVar z e.2 = false) {ss : List LBTerm}
    (hss : ∀ s ∈ ss, hasFVar z s = false ∧ LBEval defaultFlags T.lenv (fsub θ s) v) :
    KInvG T { Γ with V := (z, RT.top) :: Γ.V, K := ss.map (z, ·) ++ Γ.K } ((z, v) :: θ) := by
  have hf : ∀ x u, tfind ((z, v) :: θ) x = some u → (x = z ∧ u = v) ∨ (x ≠ z ∧ tfind θ x = some u) := by
    intro x u hx
    by_cases e : x = z
    · subst e; rw [tfind_eq, afind_cons_self] at hx; cases hx; exact .inl ⟨rfl, rfl⟩
    · rw [tfind_eq, afind_cons_ne _ _ e] at hx; exact .inr ⟨e, hx⟩
  have hne : ∀ x, x ∈ Γ.vars → tfind ((z, v) :: θ) x = tfind θ x := by
    intro x hx
    have hxz : x ≠ z := fun e => hz (by rw [← e]; exact hx)
    rw [tfind_eq, afind_cons_ne _ _ hxz]; rfl
  have hself : tfind ((z, v) :: θ) z = some v := by rw [tfind_eq, afind_cons_self]
  refine ⟨fun x u hx => ?_, fun x hx => ?_, fun x s hx => ?_, fun x hx => ?_⟩
  · rcases hf x u hx with ⟨-, rfl⟩ | ⟨-, hx⟩
    · exact hv
    · exact h.vals x u hx
  · by_cases e : x = z
    · subst e; rw [hself]; rfl
    · have hx' : x ∈ Γ.vars := by
        simp only [Ctx.vars, Ctx.all, List.map_append, List.map_cons, List.mem_append, List.mem_cons, List.map_map,
          List.mem_map, Function.comp] at hx ⊢
        rcases hx with (hx | hx | hx) | ⟨_, _, hx⟩ | hx
        · exact .inl (.inl hx)
        · exact absurd hx e
        · exact .inl (.inr hx)
        · exact absurd hx.symm e
        · exact .inr hx
      rw [hne x hx']; exact h.dom x hx'
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨s', hs', e⟩ := List.mem_map.mp hx
      cases e
      exact ⟨v, hself, by rw [fsub_cons_not (hss _ hs').1]; exact (hss _ hs').2⟩
    · obtain ⟨u, hu, hev⟩ := h.eqs x s hx
      exact ⟨u, by rw [hne x (mem_vars_of_K hx)]; exact hu, by rw [fsub_cons_not (hK _ hx)]; exact hev⟩
  · have hx' : (x, RT.nat) ∈ Γ.all := by
      simp only [Ctx.all, List.mem_append, List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at hx ⊢
      exact hx
    obtain ⟨n, hn⟩ := h.nats x hx'
    exact ⟨n, by rw [hne x (mem_vars_of_all hx')]; exact hn⟩

/-- A body opened at a new variable, under the substitution that gives the variable the value `v`. -/
theorem fsub_open (h : ClosedS θ) {y : FVarId} {b v : LBTerm} (hy : hasFVar y b = false) (hv : closedn 0 v = true) :
    fsub ((y, v) :: θ) (csubst (.fvar y) 0 b) = csubst v 0 (fsub θ b) := by
  rw [← fsub_cons_not hy v, fsub_eq, fmap_csubst (closedS_fsubF (closedS_cons h y hv))]
  congr 1
  simp [fmap, fsubF_cons]

/-! ## 2. Four cases -/

/-- **`KStep.letBody`.** `ih` is the induction hypothesis of `kstep_sound` at the steps of the body. The variable has type
`top`: its value is only known to be a closed value. -/
theorem letBody_case (hT : TabOK T) (hθ : KInvG T Γ θ) {y : FVarId} {na : BinderName} {a b b' : LBTerm}
    (ha : Scoped Γ a) (hy : y ∉ Γ.vars) (hK : ∀ e ∈ Γ.K, hasFVar y e.2 = false) (hb : hasFVar y b = false)
    (hb' : hasFVar y b' = false)
    (ih : ∀ θ', KInvG T { Γ with V := (y, RT.top) :: Γ.V } θ' → ∀ r,
      LBEval defaultFlags T.lenv (fsub θ' (csubst (.fvar y) 0 b)) r →
      LBEval defaultFlags T.lenv (fsub θ' (csubst (.fvar y) 0 b')) r)
    {r : LBTerm} (hr : LBEval defaultFlags T.lenv (fsub θ (.letIn na a b)) r) :
    LBEval defaultFlags T.lenv (fsub θ (.letIn na a b')) r := by
  rw [fsub_letIn] at hr ⊢
  cases hr with
  | atom h => simp [lbAtom] at h
  | @zeta _ v _ _ _ h1 h2 =>
    have hv := scoped_val hT hθ ha h1
    have hI := kinv_top hθ hv hy hK (ss := []) (by simp)
    refine .zeta h1 ?_
    rw [← fsub_open hθ.closedS hb hv.1] at h2
    rw [← fsub_open hθ.closedS hb' hv.1]
    exact ih _ hI r h2

/-- A constructor applied to terms evaluates to the same constructor applied to values, if it has a value. -/
theorem ctor_eval_inv {lenv : GlobalDeclarations} {ind : InductiveId} {c : Nat} : ∀ (as : List LBTerm) {v : LBTerm},
    LBEval defaultFlags lenv (mkApps (.construct ind c []) as) v → ∃ vs, v = mkApps (.construct ind c []) vs := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro v h
    cases h with
    | constructBlock h => cases h
    | atom h => exact ⟨[], rfl⟩
  | append_singleton as a ih =>
    intro v h
    rw [mkApps_snoc] at h
    have key : ∀ {u : LBTerm}, LBEval defaultFlags lenv (mkApps (.construct ind c []) as) u →
        headOf u = .construct ind c [] := by
      intro u hu
      obtain ⟨vs, rfl⟩ := ih hu
      rw [headOf_mkApps]; rfl
    cases h with
    | box h1 _ => cases key h1
    | beta h1 _ _ => cases key h1
    | fix _ h1 _ _ _ => have := key h1; rw [headOf_mkApps] at this; cases this
    | fixValue _ h1 _ _ _ => have := key h1; rw [headOf_mkApps] at this; cases this
    | fix' h => cases h
    | @construct _ _ _ _ _ _ vs _ a' _ _ h1 _ _ =>
      have := key h1
      rw [headOf_mkApps] at this
      cases this
      exact ⟨vs ++ (a' :: []), (mkApps_snoc _ _ _).symm⟩
    | appCong h1 h2 _ =>
      have := key h1
      simp [isConstructApp, this] at h2
    | atom h => simp [lbAtom] at h

/-- **`CRel.clash`**: no substitution satisfies the context, so every run is as claimed. -/
theorem clash_case (hθ : KInvG T Γ θ) {x : FVarId} {ind ind' : InductiveId} {i j : Nat} {as bs : List LBTerm}
    (h1 : (x, mkApps (.construct ind i []) as) ∈ Γ.K) (h2 : (x, mkApps (.construct ind' j []) bs) ∈ Γ.K)
    (hij : i ≠ j) : False := by
  obtain ⟨v, hv, e1⟩ := hθ.eqs _ _ h1
  obtain ⟨v', hv', e2⟩ := hθ.eqs _ _ h2
  rw [hv] at hv'
  cases hv'
  rw [fsub_mkApps] at e1 e2
  obtain ⟨us, rfl⟩ := ctor_eval_inv _ e1
  obtain ⟨us', e⟩ := ctor_eval_inv _ e2
  exact hij (mkApps_construct_inj e).2.1

end Subst

/-! ### Preconditions -/

/-- The precondition of `e` at the values `vs`: the two sides of each pair have a common value. -/
def PreV (T : Tab) (e : Ent) (vs : List LBTerm) : Prop :=
  ∀ p ∈ e.pre, ∃ v, LBEval defaultFlags T.lenv (fsub (e.ps.zip vs) p.1) v ∧
    LBEval defaultFlags T.lenv (fsub (e.ps.zip vs) p.2) v

theorem ctx_pre_cons (Γ : Ctx) (z : FVarId) (zs : List FVarId) (p : LBTerm × LBTerm) (pre : List (LBTerm × LBTerm)) :
    Γ.pre (z :: zs) (p :: pre) = { Γ.pre zs pre with
      V := (z, RT.top) :: (Γ.pre zs pre).V
      K := (p.1 :: p.2 :: []).map (z, ·) ++ (Γ.pre zs pre).K } := by
  simp [Ctx.pre]

theorem mem_pre_vars {Γ : Ctx} : ∀ {zs : List FVarId} {pre : List (LBTerm × LBTerm)} {x : FVarId},
    x ∈ (Γ.pre zs pre).vars → x ∈ zs ∨ x ∈ Γ.vars := by
  intro zs pre x h
  simp only [Ctx.pre, Ctx.vars, Ctx.all, List.map_append, List.mem_append, List.map_map, List.mem_map,
    Function.comp, List.mem_flatMap] at h ⊢
  rcases h with (h | ⟨z, hz, rfl⟩ | h) | ⟨e, ⟨q, hq, he⟩, rfl⟩ | h
  · exact .inr (.inl (.inl h))
  · exact .inl hz
  · exact .inr (.inl (.inr h))
  · have hz := (List.of_mem_zip hq).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact .inl hz
  · exact .inr (.inr h)

/-- **The context of the body of an entry with a precondition holds at every call that shows the precondition.** The names
`zs` get the common values. -/
theorem kinv_pre {T : Tab} (hT : TabOK T) {Γ : Ctx} {θ : List (FVarId × LBTerm)} (h : KInvG T Γ θ)
    (hK : ∀ e ∈ Γ.K, Scoped Γ e.2) : ∀ (pre : List (LBTerm × LBTerm)) (zs : List FVarId), zs.length = pre.length →
    zs.Nodup → (∀ z ∈ zs, z ∉ Γ.vars) → (∀ p ∈ pre, Scoped Γ p.1 ∧ Scoped Γ p.2) →
    (∀ p ∈ pre, ∃ v, LBEval defaultFlags T.lenv (fsub θ p.1) v ∧ LBEval defaultFlags T.lenv (fsub θ p.2) v) →
    ∃ us, us.length = zs.length ∧ KInvG T (Γ.pre zs pre) (zs.zip us ++ θ) := by
  intro pre
  induction pre with
  | nil =>
    intro zs hl _ _ _ _
    have : zs = [] := List.length_eq_zero_iff.mp hl
    subst this
    exact ⟨[], rfl, by simpa [Ctx.pre] using h⟩
  | cons p pre ih =>
    intro zs hl hnd hz hsc hv
    cases zs with
    | nil => cases hl
    | cons z zs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      obtain ⟨hzz, hnd⟩ := List.nodup_cons.mp hnd
      obtain ⟨us, hus, hI⟩ := ih zs hl hnd (fun x hx => hz x (.tail _ hx)) (fun q hq => hsc q (.tail _ hq))
        (fun q hq => hv q (.tail _ hq))
      obtain ⟨v, h1, h2⟩ := hv p (.head _)
      obtain ⟨s1, s2⟩ := hsc p (.head _)
      have hzΓ := hz z (.head _)
      -- a term in the scope of `Γ` has none of the new names
      have hno : ∀ {s : LBTerm}, Scoped Γ s → ∀ x, x ∉ Γ.vars → hasFVar x s = false := by
        intro s hs x hx
        cases hb : hasFVar x s
        · rfl
        · exact absurd (hs.2 x hb) hx
      have hth : ∀ {s : LBTerm}, Scoped Γ s → fsub (zs.zip us ++ θ) s = fsub θ s := by
        intro s hs
        rw [fsub_eq, fsub_eq]
        refine fmap_congr s fun x hx => ?_
        unfold fsubF
        rw [tfind_eq, tfind_eq, afind_append_of_not]
        intro hm
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
        exact hz _ (.tail _ (List.of_mem_zip hq).1) (hs.2 _ hx)
      refine ⟨v :: us, by simp [hus], ?_⟩
      rw [ctx_pre_cons]
      refine kinv_top hI (scoped_val hT h s1 h1) ?_ ?_ ?_
      · intro hx
        rcases mem_pre_vars hx with hx | hx
        · exact hzz hx
        · exact hzΓ hx
      · intro e he
        simp only [Ctx.pre, List.mem_append, List.mem_flatMap] at he
        rcases he with ⟨q, hq, he⟩ | he
        · have hq2 := hsc _ (.tail _ (List.of_mem_zip hq).2)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact hno hq2.1 z hzΓ
          · exact hno hq2.2 z hzΓ
        · exact hno (hK e he) z hzΓ
      · intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact ⟨hno s1 z hzΓ, by rw [hth s1]; exact h1⟩
        · exact ⟨hno s2 z hzΓ, by rw [hth s2]; exact h2⟩

/-! ### The rule for `getObjTagNat` -/

/-- The run of the builtin `getObjTagNat`. -/
theorem tag_run {P : Prog} {n : Name} {i : Nat} (h : TagOf P n i) {ρ : LcnfProof.Env} {us : List Level}
    {args : Array (Arg .pure)} {u : Val} {ws : List Val}
    (hargs : argVals ρ args = .ok (u :: .ctor n ws :: [])) :
    evalLet P 4 ρ (.const `getObjTagNat us args) = .ok (.nat i) := by
  obtain ⟨h1, h2, f, h3, h4⟩ := h
  rw [Keq.evalLet_const, hargs]
  simp only [Res.bind, Keq.constApp, h1, h2]
  simp only [applyVal, h2, h3, List.nil_append, List.length_cons, List.length_nil]
  simp [Res.ofOption, h4, bind, Res.bind, applyVal]

/-- **`LetR.tag`**: `case y of 0 | 1 | …` gives the number of the constructor of `y`, as the builtin does. -/
theorem tag_case {T : Tab} (hT : TabOK T) {I : RT → SemR} {bl : Block} {j np : Nat} {ctors : List (Name × List RT)}
    {ind : InductiveId} {ci : Name → Nat} {brs : List (List BinderName × LBTerm)} (hj : bl[j]? = some ctors)
    (hc : ∀ n Fs, (n, Fs) ∈ ctors → ∃ nf ns, T.P.ctor? n = some (np, nf) ∧ T.cn ind (ci n) = some n ∧
      (∀ ind' c, T.cn ind' c = some n → ind' = ind ∧ c = ci n) ∧ TagOf T.P n (ci n) ∧
      brs[ci n]? = some (ns, LM.Init.numL T.iid (ci n)) ∧ ns.length = nf)
    {θ ρ} {y : FVarId} {a : Arg .pure} {us : List Level} {args : Array (Arg .pure)} {v : LBTerm} {w u : Val}
    (hv : tfind θ y = some v) (hw : ρ.find? y = some w) (hu : argVal ρ a = .ok u) (hR : MuR T I bl j v w)
    (hval : LBEval defaultFlags T.lenv v v) (hargs : args.toList = a :: .fvar y :: []) :
    ∃ n i, LBEval defaultFlags T.lenv (fsub θ (.case (ind, np) (.fvar y) brs)) (LM.Init.numL T.iid i) ∧
      evalLet T.P n ρ (.const `getObjTagNat us args) = .ok (.nat i) := by
  cases hR with
  | @ctor _ cs name Fs ind' c np' nf args' ws m i cd h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hF =>
    rw [hj] at h1
    cases h1
    obtain ⟨nf', ns, e1, e2, e3, e4, e5, e6⟩ := hc name Fs h2
    rw [h7] at e1
    cases e1
    obtain ⟨rfl, rfl⟩ := e3 _ _ h4
    refine ⟨4, ci name, ?_, tag_run e4 (u := u) (ws := ws) ?_⟩
    · have hlen : args'.length = np + nf := by
        have : ∀ {Fs vs ws}, FldsR T I bl Fs vs ws → vs.length = Fs.length := by
          intro Fs
          induction Fs with
          | nil => intro vs ws h; cases h; rfl
          | cons A Fs ih => intro vs ws h; cases h <;> simp [ih (by assumption)]
        rw [this hF, h8]
      rw [fsub_case]
      have hy : fsub θ (.fvar y) = mkApps (.construct ind' (ci name) []) args' := by
        rw [fsub_eq]; simp [fmap, fsubF, hv]
      rw [hy]
      have hb : (fmapB (fsubF θ) brs)[ci name]? = some (ns, LM.Init.numL T.iid (ci name)) := by
        rw [fmapB_eq, List.getElem?_map, e5]
        simp [← fsub_eq, fsub_numL]
      refine .iota (cdecl := cd) rfl hval ?_ hb (by rw [hlen, h11]) (by simp [hlen, e6]) ?_
      · simp [ctorIsPropParsDecl, h9, h10, h12]
      · have hn := VRelE.numL T (ci name)
        rw [iotaRed, LcnfProof.Sim.substl_closed _ _ hn.closed]
        exact hn.self hT.nat
    · have hy : argVal ρ (.fvar y) = .ok (.ctor name ws) := by simp [argVal, hw, Res.ofOption]
      unfold argVals
      rw [hargs]
      simp only [List.mapM_cons, List.mapM_nil, hu, hy, bind, Res.bind, pure]

/-! ## 3. Counterexamples to weaker rules -/

/-- **`KStep.letBody` without the premise on the equations of `Γ` is false**, for every table: with the known equation
`x = y` for the new name `y`, the body `y` of `let y := λ. 0; y` steps to `x`, and `x` is `□`. (`y ∉ Γ.vars` holds: nothing
says that the terms of the equations are scoped.) -/
theorem letBody_old_false (T : Tab) : ∃ (Γ : Ctx) (θ : List (FVarId × LBTerm)) (y : FVarId) (a b b' r : LBTerm),
    KInvG T Γ θ ∧ Scoped Γ a ∧ y ∉ Γ.vars ∧ hasFVar y b = false ∧ hasFVar y b' = false ∧ closedn 1 b' = true ∧
    KStep T [] { Γ with V := (y, RT.top) :: Γ.V } (csubst (.fvar y) 0 b) (csubst (.fvar y) 0 b') ∧
    LBEval defaultFlags T.lenv (fsub θ (.letIn .anon a b)) r ∧
    ¬ LBEval defaultFlags T.lenv (fsub θ (.letIn .anon a b')) r := by
  let x : FVarId := ⟨.num .anonymous 0⟩
  let y : FVarId := ⟨.num .anonymous 1⟩
  have hbox : LBEval defaultFlags T.lenv .box .box := .atom rfl
  have hKb : KVal T .box := ⟨rfl, fun _ => rfl, hbox⟩
  have hlam : LBEval defaultFlags T.lenv (.lambda .anon (.bvar 0)) (.lambda .anon (.bvar 0)) := .atom rfl
  refine ⟨{ K := (x, .fvar y) :: [] }, (x, .box) :: (y, .box) :: [], y, .lambda .anon (.bvar 0), .bvar 0, .fvar x,
    .lambda .anon (.bvar 0), ⟨?_, ?_, ?_, ?_⟩, ⟨rfl, fun z h => by simp [hasFVar] at h⟩, by
      simp [Ctx.vars, Ctx.all, x, y], rfl, by decide, rfl, ?_, ?_, ?_⟩
  · intro z v h
    simp only [tfind, List.find?] at h
    split at h
    · cases h; exact hKb
    · split at h
      · cases h; exact hKb
      · cases h
  · intro z hz
    simp only [Ctx.vars, Ctx.all, List.map_nil, List.append_nil, List.map_cons, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    subst hz; rfl
  · intro z s h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.box, rfl, hbox⟩
  · intro z h; simp [Ctx.all] at h
  · exact .eqR (x := x) (s := .fvar y) (.head _)
  · exact .zeta hlam hlam
  · intro h
    have h' : LBEval defaultFlags T.lenv (.letIn .anon (.lambda .anon (.bvar 0)) .box) .box := .zeta hlam hbox
    cases Test.LBEval.deterministic h h'

/-- A call of the entry `e` on related values that satisfy its precondition returns a related value. `θ` gives the values of
the free variables of `e.t` that are not parameters (recursive references). -/
def EntOK (T : Tab) (θ : List (FVarId × LBTerm)) (e : Ent) : Prop :=
  ∀ σ : Nat → SemR, (∀ i, Cand T (σ i)) → ∀ (vs : List LBTerm) (ws : List Val),
    vs.length = e.ps.length → ws.length = e.ps.length →
    (∀ (i : Nat) A v w, e.As[i]? = some A → vs[i]? = some v → ws[i]? = some w → VRT T σ A v w) →
    PreV T e vs →
    ∀ r, LBEval defaultFlags T.lenv (fsub (e.ps.zip vs ++ θ) e.t) r →
      ∃ n w, Keq.constApp T.P n e.g ws = .ok w ∧ VRT T σ e.B r w

section OldTable
open Erasure

/-- An environment whose `Nat.add` returns its first argument. -/
def badEnv : GlobalDeclarations :=
  (toKername ``Nat.add, .constantDecl ⟨some (.lambda .anon (.lambda .anon (.bvar 1)))⟩) ::
  (Middle.AllProg.natIndP'.mutualBlockName, .inductiveDecl ⟨.finite, 0,
    ⟨"Nat", false, .IntoAny, ⟨"Nat.zero", 0⟩ :: ⟨"Nat.succ", 1⟩ :: [], []⟩ :: []⟩) :: []

/-- A program without declarations. -/
def emptyProg : Prog := ⟨fun _ => none, fun n => if n == ``Nat.zero then some (0, 0) else none, fun _ => none⟩

/-- **The table without the tests of the bodies is not sound**: the entry that it would have for `Nat.add` in the environment
`badEnv`. (`bodyOK` refuses this body, in `builtinEnts` also.) -/
theorem table_old_false : TabOK (tabOf none badEnv emptyProg) ∧ ∃ b, builtinTerm badEnv ``Nat.add = some b ∧
    ¬ EntOK (tabOf none badEnv emptyProg) List.nil (Ent.mk ``Nat.add (pv 0 :: pv 1 :: List.nil) (.nat :: .nat :: List.nil)
      .nat (mkApps b (.fvar (pv 0) :: .fvar (pv 1) :: List.nil)) List.nil) := by
  have hl : lookupConst badEnv (toKername ``Nat.add) = some ⟨some (.lambda .anon (.lambda .anon (.bvar 1)))⟩ := by
    simp [lookupConst, badEnv]
  have hb : builtinTerm badEnv ``Nat.add = some (.lambda .anon (.lambda .anon (.bvar 1))) := by
    simp [builtinTerm, bodyVia, hl]
  have hT : TabOK (tabOf none badEnv emptyProg) :=
    ⟨natOKB_sound ⟨Keq.succInf, rfl, fun _ => rfl⟩ (by decide), lenvClosedB_sound (by decide)⟩
  refine ⟨hT, _, hb, fun h => ?_⟩
  let T := tabOf none badEnv emptyProg
  let one := LM.Init.numL T.iid 1
  have h1 : LBEval defaultFlags T.lenv one one := (VRelE.numL T 1).self hT.nat
  obtain ⟨n, w, hw, hv⟩ := h (fun _ _ _ => False)
    (fun _ => ⟨fun _ _ h => h.elim, fun _ _ _ _ _ _ h => by obtain ⟨_, _, _, h⟩ := h 0; exact h⟩)
    (one :: one :: []) (.nat 1 :: .nat 1 :: []) rfl rfl
    (by
      intro i A v w hA hv hw
      rcases i with _ | _ | i
      · cases hA; cases hv; cases hw; simp only [VRT]; exact ⟨1, rfl, rfl⟩
      · cases hA; cases hv; cases hw; simp only [VRT]; exact ⟨1, rfl, rfl⟩
      · simp at hA)
    (fun _ h => by cases h) one
    (.beta (.beta (.atom rfl) h1 (.atom rfl)) h1 h1)
  change VRT T _ .nat one w at hv
  simp only [VRT] at hv
  obtain ⟨m, hm, rfl⟩ := hv
  have hm1 : m = 1 := by
    have := congrArg (LcnfProof.AllProg.numOfL? T.iid) hm
    rw [LcnfProof.AllProg.numOfL?_numL, LcnfProof.AllProg.numOfL?_numL] at this
    cases this; rfl
  subst hm1
  have hP : Keq.constApp T.P n ``Nat.add (.nat 1 :: .nat 1 :: []) = .ok (.nat 1) := hw
  have hrun : Keq.constApp T.P 2 ``Nat.add (.nat 1 :: .nat 1 :: []) = .ok (.nat 2) := by rfl
  have : ∀ k, applyVal T.P k (.fn ``Nat.add []) (.nat 1 :: .nat 1 :: []) ≠ .ok (.nat 1) := by
    intro k hk
    have e1 := applyVal_mono hk (Nat.le_max_left k 2)
    have e2 := applyVal_mono (P := T.P) (n := 2) (v := .nat 2) (f := .fn ``Nat.add [])
      (vs := .nat 1 :: .nat 1 :: []) hrun (Nat.le_max_right k 2)
    rw [e1] at e2
    cases e2
  exact this n hP

end OldTable

end LcnfGen
