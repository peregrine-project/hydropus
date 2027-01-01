import Middle.LcnfCert.Let

/-!
# Code

* `InvG`: the run-time environment and the substitution agree
* `ext_all`: new names keep `InvG`, the entries and the term; `pars_ext`, `fields_ext`: for parameters, and for the fields of
  an alternative
* **`crel_sound`**: if `CRel T L C Γ B t c` and `t` has a value, the code `c` runs to a related value
-/

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof LcnfProof.KlSim LcnfProof.KlSim.UnwindP NaturalModel.Unwind
open LcnfProof.Init.CloRel (applyVal_append applyVal_nil_ok bindParams_split)

set_option linter.unusedVariables false
set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

/-! ## 1. The invariant -/

/-- The run-time environment and the substitution agree. -/
structure InvG (T : Tab) (σ : Nat → SemR) (B : RT) (Γ : Ctx) (θ : List (FVarId × LBTerm)) (ρ : LcnfProof.Env) : Prop where
  k : KInvG T Γ θ
  d : EnvR T σ Γ.D θ ρ
  v : ∀ x A, (x, A) ∈ Γ.V → ∃ v w, tfind θ x = some v ∧ VRT T σ A v w
  j : ∀ x J, (x, J) ∈ Γ.J → ∃ ρ' body, ρ.find? x = some (.clo ρ' J.ps body) ∧ J.As.length = J.ps.length ∧
    ∀ (vs : List LBTerm) (ws : List Val), RelL T σ J.As vs ws →
      ∀ r, LBEval defaultFlags T.lenv (fsub (J.ps.zip vs ++ θ) J.t) r →
        ∃ n w, evalCode T.P n (bindParams ρ' J.ps ws) body = .ok w ∧ VRT T σ B r w

section
variable {T : Tab} {σ : Nat → SemR} {B : RT} {Γ : Ctx} {θ : List (FVarId × LBTerm)} {ρ : LcnfProof.Env} {C : List Ent}

theorem InvG.noJ (h : InvG T σ B Γ θ ρ) (A : RT) : InvG T σ A { Γ with J := [] } θ ρ :=
  ⟨⟨h.k.vals, h.k.dom, h.k.eqs, h.k.nats⟩, h.d, h.v, fun _ _ h => by cases h⟩

/-- An environment for a list of variables without a repetition. -/
theorem env_exists : ∀ (l : List (FVarId × RT)), (l.map (·.1)).Nodup →
    (∀ x A, (x, A) ∈ l → ∃ v w, tfind θ x = some v ∧ VRT T σ A v w) → ∃ ρ', EnvR T σ l θ ρ'
  | [], _, _ => ⟨[], fun _ _ h => by cases h⟩
  | (x, A) :: l, hnd, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hnd
    obtain ⟨ρ', hρ⟩ := env_exists l h2 fun y B hy => h y B (.tail _ hy)
    obtain ⟨v, w, e1, e2⟩ := h x A (.head _)
    refine ⟨(x, w) :: ρ', fun y B hy => ?_⟩
    rcases List.mem_cons.mp hy with e | hy
    · cases e
      exact ⟨v, w, e1, by rw [find?_eq, afind_cons_self], e2⟩
    · obtain ⟨v', w', g1, g2, g3⟩ := hρ y B hy
      have hne : y ≠ x := fun e => h1 (by rw [← e]; exact List.mem_map.mpr ⟨_, hy, rfl⟩)
      exact ⟨v', w', g1, by rw [find?_eq, afind_cons_ne _ _ hne]; exact g2, g3⟩

/-- The invariant with all variables on the LCNF side. -/
theorem InvG.all (h : InvG T σ B Γ θ ρ) (hnd : (Γ.all.map (·.1)).Nodup) (A : RT) :
    ∃ ρ', EnvR T σ Γ.all θ ρ' ∧ InvG T σ A { Γ with D := Γ.all, V := [], J := [] } θ ρ' := by
  obtain ⟨ρ', hρ⟩ := env_exists (T := T) (σ := σ) (θ := θ) Γ.all hnd fun x A hx => by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨v, w, h1, -, h2⟩ := h.d x A hx; exact ⟨v, w, h1, h2⟩
    · exact h.v x A hx
  refine ⟨ρ', hρ, ⟨h.k.vals, fun x hx => h.k.dom x ?_, h.k.eqs, fun x hx => h.k.nats x ?_⟩, hρ, fun _ _ h => (by cases h),
    fun _ _ h => (by cases h)⟩
  · simpa [Ctx.vars, Ctx.all] using hx
  · simpa [Ctx.all] using hx

/-- **New names**, with the values `θn`: they keep the invariant, the entries and the term. -/
theorem ext_all (hI : InvG T σ B Γ θ ρ) (hC : ∀ e ∈ C, EntOK T θ e) {t : LBTerm} {N : List FVarId}
    {θn : List (FVarId × LBTerm)} {ρ' : LcnfProof.Env} {Dn Vn : List (FVarId × RT)} {Kn : List (FVarId × LBTerm)}
    (hN : ∀ x ∈ N, Fresh C Γ t x) (hθn : ∀ x ∈ θn.map (·.1), x ∈ N) (hρ : ∀ x, x ∉ N → ρ'.find? x = ρ.find? x)
    (hval : ∀ x v, tfind θn x = some v → KVal T v)
    (hD : EnvR T σ Dn θn ρ') (hV : ∀ x A, (x, A) ∈ Vn → ∃ v w, tfind θn x = some v ∧ VRT T σ A v w)
    (hK : ∀ x s, (x, s) ∈ Kn → ∃ v, tfind (θn ++ θ) x = some v ∧ LBEval defaultFlags T.lenv (fsub (θn ++ θ) s) v) :
    InvG T σ B ⟨Dn ++ Γ.D, Vn ++ Γ.V, Kn ++ Γ.K, Γ.J⟩ (θn ++ θ) ρ' ∧ (∀ e ∈ C, EntOK T (θn ++ θ) e) ∧
      fsub (θn ++ θ) t = fsub θ t := by
  have new : ∀ x v, tfind θn x = some v → tfind (θn ++ θ) x = some v := fun x v h => by rw [tfind_append, h]; rfl
  have old : ∀ x, x ∉ N → tfind (θn ++ θ) x = tfind θ x := fun x hx => by
    rw [tfind_eq, afind_append_of_not fun hm => hx (hθn x hm)]; rfl
  have oldv : ∀ x, x ∈ Γ.vars → x ∉ N := fun x hx hm => (hN x hm).1 hx
  have hDm : ∀ x A, (x, A) ∈ Γ.D → x ∈ Γ.vars := fun x A h => mem_vars_of_all (List.mem_append_left _ h)
  have hVm : ∀ x A, (x, A) ∈ Γ.V → x ∈ Γ.vars := fun x A h => mem_vars_of_all (List.mem_append_right _ h)
  have hD' : EnvR T σ (Dn ++ Γ.D) (θn ++ θ) ρ' := by
    intro x A hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨v, w, h1, h2, h3⟩ := hD x A hx
      exact ⟨v, w, new x v h1, h2, h3⟩
    · obtain ⟨v, w, h1, h2, h3⟩ := hI.d x A hx
      have := oldv x (hDm x A hx)
      exact ⟨v, w, by rw [old x this]; exact h1, by rw [hρ x this]; exact h2, h3⟩
  have hV' : ∀ x A, (x, A) ∈ Vn ++ Γ.V → ∃ v w, tfind (θn ++ θ) x = some v ∧ VRT T σ A v w := by
    intro x A hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨v, w, h1, h3⟩ := hV x A hx
      exact ⟨v, w, new x v h1, h3⟩
    · obtain ⟨v, w, h1, h3⟩ := hI.v x A hx
      exact ⟨v, w, by rw [old x (oldv x (hVm x A hx))]; exact h1, h3⟩
  have hK' : ∀ x s, (x, s) ∈ Kn ++ Γ.K → ∃ v, tfind (θn ++ θ) x = some v ∧
      LBEval defaultFlags T.lenv (fsub (θn ++ θ) s) v := by
    intro x s hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hK x s hx
    · obtain ⟨v, h1, h2⟩ := hI.k.eqs x s hx
      refine ⟨v, by rw [old x (oldv x (mem_vars_of_K hx))]; exact h1, ?_⟩
      rw [fsub_new fun y hy => (hN y (hθn y hy)).2.2.2.1 _ hx]; exact h2
  refine ⟨⟨⟨fun x v hx => ?_, fun x hx => ?_, hK', fun x hx => ?_⟩, hD', hV', fun x J hx => ?_⟩, fun e he => ?_, ?_⟩
  · rw [tfind_append] at hx
    cases h : tfind θn x with
    | some u => rw [h] at hx; cases hx; exact hval x _ h
    | none => rw [h] at hx; exact hI.k.vals x v hx
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨⟨y, A⟩, hy, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp (show (y, A) ∈ (Dn ++ Γ.D) ++ (Vn ++ Γ.V) from hy) with hy | hy
      · obtain ⟨v, w, h1, -⟩ := hD' y A hy; simp only [h1]; rfl
      · obtain ⟨v, w, h1, -⟩ := hV' y A hy; simp only [h1]; rfl
    · obtain ⟨⟨y, s⟩, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, h1, -⟩ := hK' y s hy; simp only [h1]; rfl
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨v, w, h1, -, h3⟩ := hD' _ _ hx
      simp only [VRT] at h3
      obtain ⟨n, rfl, -⟩ := h3; exact ⟨n, h1⟩
    · obtain ⟨v, w, h1, h3⟩ := hV' _ _ hx
      simp only [VRT] at h3
      obtain ⟨n, rfl, -⟩ := h3; exact ⟨n, h1⟩
  · obtain ⟨ρj, body, h1, h2, h3⟩ := hI.j x J hx
    have hxN : x ∉ N := fun hm => (hN x hm).2.1 (List.mem_map.mpr ⟨_, hx, rfl⟩)
    refine ⟨ρj, body, by rw [hρ x hxN]; exact h1, h2, fun vs ws hrel r hr => h3 vs ws hrel r ?_⟩
    rwa [fsub_zip_new (by rw [hrel.len1, h2]) fun y hy => (hN y (hθn y hy)).2.2.2.2.1 _ hx] at hr
  · exact entOK_new (fun y hy => (hN y (hθn y hy)).2.2.2.2.2 e he) (hC e he)
  · exact fsub_new fun y hy => (hN y (hθn y hy)).2.2.1

theorem nodup_ext {Dn Vn : List (FVarId × RT)} (h : (Γ.all.map (·.1)).Nodup) (hn : ((Dn ++ Vn).map (·.1)).Nodup)
    (hN : ∀ x ∈ (Dn ++ Vn).map (·.1), x ∉ Γ.vars) : (((Dn ++ Γ.D) ++ (Vn ++ Γ.V)).map (·.1)).Nodup := by
  have hp : List.Perm ((Dn ++ Γ.D) ++ (Vn ++ Γ.V)) ((Dn ++ Vn) ++ Γ.all) := by
    unfold Ctx.all
    rw [List.append_assoc, List.append_assoc]
    refine List.Perm.append_left Dn ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right Γ.V List.perm_append_comm
  refine (hp.map _).nodup_iff.mpr ?_
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨hn, h, fun a ha b hb e => hN a ha ?_⟩
  subst e
  exact List.mem_append_left _ hb

/-- The value of a parameter. -/
theorem tfind_zip_get {ps : List FVarId} {vs : List LBTerm} (hnd : ps.Nodup) (hl : ps.length = vs.length) {i : Nat} {p : FVarId}
    {v : LBTerm} (hp : ps[i]? = some p) (hv : vs[i]? = some v) : tfind (ps.zip vs) p = some v := by
  rw [tfind_eq]
  exact afind_of_mem (by rw [List.map_fst_zip (by omega)]; exact hnd)
    (List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.mpr ⟨hp, hv⟩))

theorem find_bind_get {ps : List FVarId} {ws : List Val} (hnd : ps.Nodup) (hl : ps.length = ws.length) {i : Nat} {p : FVarId}
    {w : Val} (hp : ps[i]? = some p) (hw : ws[i]? = some w) : (bindParams ρ ps ws).find? p = some w := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hw
  exact afind_zip_rev ρ hnd hl i h1

theorem find_bind_not {ps : List FVarId} {ws : List Val} (hl : ps.length = ws.length) {x : FVarId} (hx : x ∉ ps) :
    (bindParams ρ ps ws).find? x = ρ.find? x := afind_zip_rev_not ρ hl hx

/-- A parameter with its type, value and LCNF value. -/
theorem RelL.at {As : List RT} {vs : List LBTerm} {ws : List Val} (h : RelL T σ As vs ws) {ps : List FVarId}
    (hl : As.length = ps.length) {x : FVarId} {A : RT} (hx : (x, A) ∈ ps.zip As) :
    ∃ (i : Nat) (v : LBTerm) (w : Val), ps[i]? = some x ∧ As[i]? = some A ∧ vs[i]? = some v ∧ ws[i]? = some w ∧ VRT T σ A v w := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hi
  have hlt := (List.getElem?_eq_some_iff.mp h1).1
  obtain ⟨e1, e2, h3⟩ := relL_iff.mp h
  have hv : vs[i]? = some vs[i] := List.getElem?_eq_getElem (by omega)
  have hw : ws[i]? = some ws[i] := List.getElem?_eq_getElem (by omega)
  exact ⟨i, _, _, h1, h2, hv, hw, h3 i _ _ _ h2 hv hw⟩

/-- **New parameters.** -/
theorem pars_ext (hT : TabOK T) (hσ : ∀ i, Cand T (σ i)) (hI : InvG T σ B Γ θ ρ) (hC : ∀ e ∈ C, EntOK T θ e)
    (hnd : (Γ.all.map (·.1)).Nodup) {t : LBTerm} {ps : List FVarId} {As : List RT} {vs : List LBTerm} {ws : List Val}
    (hps : ps.Nodup) (hl : As.length = ps.length) (hN : ∀ p ∈ ps, Fresh C Γ t p) (hrel : RelL T σ As vs ws) :
    InvG T σ B (Γ.pars ps As) (ps.zip vs ++ θ) (bindParams ρ ps ws) ∧ (∀ e ∈ C, EntOK T (ps.zip vs ++ θ) e) ∧
      fsub (ps.zip vs ++ θ) t = fsub θ t ∧ ((Γ.pars ps As).all.map (·.1)).Nodup := by
  have l1 : ps.length = vs.length := by rw [hrel.len1, hl]
  have l2 : ps.length = ws.length := by rw [hrel.len2, hl]
  obtain ⟨h1, h2, h3⟩ := ext_all (Dn := ps.zip As) (Vn := []) (Kn := []) (θn := ps.zip vs) (ρ' := bindParams ρ ps ws) hI hC hN
    (fun x hx => map_fst_zip_sub hx) (fun x hx => find_bind_not l2 hx)
    (fun x v h => hrel.kval hT hσ v (mem_of_tfind_zip h))
    (fun x A hx => by
      obtain ⟨i, v, w, g1, g2, g3, g4, g5⟩ := hrel.at hl hx
      exact ⟨v, w, tfind_zip_get hps l1 g1 g3, find_bind_get hps l2 g1 g4, g5⟩)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  refine ⟨h1, h2, h3, ?_⟩
  refine nodup_ext (Dn := ps.zip As) (Vn := []) hnd ?_ fun x hx => ?_
  · rw [List.append_nil, List.map_fst_zip (by omega)]; exact hps
  · rw [List.append_nil] at hx; exact (hN x (map_fst_zip_sub hx)).1

/-- One new name of the λ□ side with an equation. -/
theorem ghost_ext (hI : InvG T σ B Γ θ ρ) (hC : ∀ e ∈ C, EntOK T θ e) (hnd : (Γ.all.map (·.1)).Nodup)
    {t s v : LBTerm} {z : FVarId} {A : RT} {w : Val} (hz : Fresh C Γ t z) (hs : hasFVar z s = false) (hk : KVal T v)
    (hv : LBEval defaultFlags T.lenv (fsub θ s) v) (hr : VRT T σ A v w) :
    InvG T σ B (Γ.ghost z A s) ((z, v) :: θ) ρ ∧ (∀ e ∈ C, EntOK T ((z, v) :: θ) e) ∧
      fsub ((z, v) :: θ) t = fsub θ t ∧ ((Γ.ghost z A s).all.map (·.1)).Nodup := by
  have hself : ∀ l : List (FVarId × LBTerm), tfind ((z, v) :: l) z = some v := fun l => by rw [tfind_eq, afind_cons_self]
  obtain ⟨h1, h2, h3⟩ := ext_all (N := z :: []) (Dn := []) (Vn := (z, A) :: []) (Kn := (z, s) :: []) (θn := (z, v) :: [])
    (ρ' := ρ) (t := t) hI hC (fun x hx => by rw [List.mem_singleton.mp hx]; exact hz) (fun x hx => hx) (fun x _ => rfl)
    (fun x u h => by
      rw [tfind_cons] at h
      split at h
      · cases h; exact hk
      · cases h)
    (fun _ _ h => by cases h)
    (fun x A' hx => by
      cases List.mem_singleton.mp hx
      exact ⟨v, w, hself [], hr⟩)
    (fun x s' hx => by
      cases List.mem_singleton.mp hx
      exact ⟨v, hself θ, by
        show LBEval defaultFlags T.lenv (fsub ((z, v) :: θ) s) v
        rw [fsub_cons_not hs]; exact hv⟩)
  refine ⟨h1, h2, h3, ?_⟩
  refine nodup_ext (Dn := []) (Vn := (z, A) :: []) hnd (by simp) fun x hx => ?_
  rw [List.mem_singleton.mp hx]; exact hz.1

/-- One new LCNF variable with an equation. -/
theorem bind_ext (hI : InvG T σ B Γ θ ρ) (hC : ∀ e ∈ C, EntOK T θ e) (hnd : (Γ.all.map (·.1)).Nodup)
    {t s v : LBTerm} {z : FVarId} {A : RT} {w : Val} (hz : Fresh C Γ t z) (hs : hasFVar z s = false) (hk : KVal T v)
    (hv : LBEval defaultFlags T.lenv (fsub θ s) v) (hr : VRT T σ A v w) :
    InvG T σ B (Γ.bind z A s) ((z, v) :: θ) ((z, w) :: ρ) ∧ (∀ e ∈ C, EntOK T ((z, v) :: θ) e) ∧
      fsub ((z, v) :: θ) t = fsub θ t ∧ ((Γ.bind z A s).all.map (·.1)).Nodup := by
  have hself : ∀ l : List (FVarId × LBTerm), tfind ((z, v) :: l) z = some v := fun l => by rw [tfind_eq, afind_cons_self]
  obtain ⟨h1, h2, h3⟩ := ext_all (N := z :: []) (Dn := (z, A) :: []) (Vn := []) (Kn := (z, s) :: []) (θn := (z, v) :: [])
    (ρ' := (z, w) :: ρ) (t := t) hI hC (fun x hx => by rw [List.mem_singleton.mp hx]; exact hz) (fun x hx => hx)
    (fun x hx => by rw [find?_eq, afind_cons_ne _ _ (fun e => hx (List.mem_singleton.mpr e))]; rfl)
    (fun x u h => by
      rw [tfind_cons] at h
      split at h
      · cases h; exact hk
      · cases h)
    (fun x A' hx => by
      cases List.mem_singleton.mp hx
      exact ⟨v, w, hself [], by rw [find?_eq, afind_cons_self], hr⟩)
    (fun _ _ h => by cases h)
    (fun x s' hx => by
      cases List.mem_singleton.mp hx
      exact ⟨v, hself θ, by
        show LBEval defaultFlags T.lenv (fsub ((z, v) :: θ) s) v
        rw [fsub_cons_not hs]; exact hv⟩)
  refine ⟨h1, h2, h3, ?_⟩
  refine nodup_ext (Dn := (z, A) :: []) (Vn := []) hnd (by simp) fun x hx => ?_
  rw [List.mem_singleton.mp hx]; exact hz.1

/-- An equation of an old variable. -/
theorem eqn_ext (hI : InvG T σ B Γ θ ρ) {x : FVarId} {s v : LBTerm} (hx : tfind θ x = some v)
    (hv : LBEval defaultFlags T.lenv (fsub θ s) v) : InvG T σ B (Γ.eqn x s) θ ρ := by
  refine ⟨⟨hI.k.vals, fun y hy => ?_, fun y s' hy => ?_, hI.k.nats⟩, hI.d, hI.v, hI.j⟩
  · have : y ∈ Γ.vars ∨ y = x := by
      simp only [Ctx.vars, Ctx.eqn, Ctx.all, List.map_cons, List.mem_append, List.mem_cons] at hy ⊢
      rcases hy with h | h | h
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)
    rcases this with h | rfl
    · exact hI.k.dom y h
    · rw [hx]; rfl
  · rcases List.mem_cons.mp hy with e | hy
    · cases e; exact ⟨v, hx, hv⟩
    · exact hI.k.eqs y s' hy

theorem scoped_not {s : LBTerm} (hs : Scoped Γ s) {z : FVarId} (hz : z ∉ Γ.vars) : hasFVar z s = false := by
  cases hb : hasFVar z s
  · rfl
  · exact absurd (hs.2 z hb) hz

/-! ## 2. The fields of an alternative -/

theorem parVars_mem : ∀ {vs : List FVarId} {As : List RT} {x : FVarId} {A : RT}, (x, A) ∈ parVars vs As →
    ∃ i : Nat, vs[i]? = some x ∧ As[i]? = some A
  | [], _, _, _, h => by simp [parVars] at h
  | v :: vs, [], _, _, h => by simp [parVars] at h
  | v :: vs, B :: As, x, A, h => by
    have key : (x, A) = (v, B) ∨ (x, A) ∈ parVars vs As := by
      cases B with
      | erased => exact .inr (by simpa [parVars] using h)
      | _ => simpa [parVars] using h
    rcases key with e | h
    · cases e; exact ⟨0, rfl, rfl⟩
    · obtain ⟨i, h1, h2⟩ := parVars_mem h
      exact ⟨i + 1, h1, h2⟩

theorem parVars_sub : ∀ (vs : List FVarId) (As : List RT), ((parVars vs As).map (·.1)).Sublist vs
  | [], _ => by simp [parVars]
  | v :: vs, [] => by simp [parVars]
  | v :: vs, B :: As => by
    cases B with
    | erased => simp only [parVars]; exact (parVars_sub vs As).cons _
    | _ => simp only [parVars, List.map_cons]; exact (parVars_sub vs As).cons_cons _

theorem parTerms_val {f : LBTerm → LBTerm} (hbox : f .box = .box) : ∀ {vs : List FVarId} {As : List RT} {us : List LBTerm}
    {ws : List Val}, vs.length = As.length → RelL T σ As us ws →
    (∀ (i : Nat) x u, vs[i]? = some x → us[i]? = some u → f (.fvar x) = u) → (parTerms vs As).map f = us
  | [], [], _, _, _, h, _ => by cases h; rfl
  | [], _ :: _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | v :: vs, B :: As, _, _, hl, h, hf => by
    cases h with
    | cons h1 h2 =>
      have ih := parTerms_val hbox (vs := vs) (by simpa using hl) h2 fun i x u hx hu => hf (i + 1) x u hx hu
      cases B with
      | erased =>
        simp only [VRT] at h1
        simp only [parTerms, List.map_cons, ih, hbox, h1.1]
      | _ => simp only [parTerms, List.map_cons, ih, hf 0 v _ rfl rfl]

/-- **The context of an alternative**, for a value of the discriminant with this constructor. -/
theorem fields_ext (hT : TabOK T) (hσ : ∀ i, Cand T (σ i)) (hI : InvG T σ B Γ θ ρ) (hC : ∀ e ∈ C, EntOK T θ e)
    (hnd : (Γ.all.map (·.1)).Nodup) {t : LBTerm} {x : FVarId} {ind : InductiveId} {c np : Nat} {args : List LBTerm}
    {ws : List Val} {As : List RT} {ps qs vs : List FVarId}
    (hxv : tfind θ x = some (mkApps (.construct ind c []) args)) (hx : x ∈ Γ.vars)
    (hk : KVal T (mkApps (.construct ind c []) args)) (hrel : RelL T σ As args ws)
    (hps : ps = [] ∨ ps = qs) (hl : np + qs.length = As.length) (hq : (vs ++ qs).Nodup) (hvl : vs.length = np)
    (hN : ∀ q ∈ vs ++ qs, Fresh C Γ t q) :
    ∃ θ', InvG T σ B ((({ Γ with V := parVars vs (As.take np) ++ Γ.V } : Ctx).fields ps qs (As.drop np)).eqn x
        (mkApps (.construct ind c []) (parTerms vs (As.take np) ++ qs.map .fvar))) θ'
        (if ps.isEmpty then ρ else bindParams ρ ps (ws.drop np)) ∧
      (∀ e ∈ C, EntOK T θ' e) ∧ fsub θ' t = fsub θ t ∧
      (((({ Γ with V := parVars vs (As.take np) ++ Γ.V } : Ctx).fields ps qs (As.drop np)).eqn x
        (mkApps (.construct ind c []) (parTerms vs (As.take np) ++ qs.map .fvar))).all.map (·.1)).Nodup := by
  obtain ⟨hvs, hqs, hdis⟩ := List.nodup_append.mp hq
  have l1 := hrel.len1
  have l2 := hrel.len2
  have lz : (vs ++ qs).length = args.length := by simp; omega
  -- the two parts
  have hrel' : RelL T σ (As.take np ++ As.drop np) args ws := by rw [List.take_append_drop]; exact hrel
  obtain ⟨a1, a2, w1, w2, rfl, rfl, r1, r2⟩ := hrel'.split
  have la1 : a1.length = np := by rw [r1.len1]; simp; omega
  have lw1 : w1.length = np := by rw [r1.len2]; simp; omega
  have la2 : qs.length = a2.length := by simp at lz; omega
  have lw2 : qs.length = w2.length := by simp at l2; omega
  have lA1 : vs.length = (As.take np).length := by simp; omega
  have lA2 : (As.drop np).length = qs.length := by simp; omega
  have hdrop : (w1 ++ w2).drop np = w2 := by rw [← lw1]; exact List.drop_left
  have get1 : ∀ (i : Nat) y u, vs[i]? = some y → a1[i]? = some u → tfind ((vs ++ qs).zip (a1 ++ a2)) y = some u := by
    intro i y u hy hu
    have h1 := (List.getElem?_eq_some_iff.mp hy).1
    have h2 := (List.getElem?_eq_some_iff.mp hu).1
    exact tfind_zip_get hq lz (i := i) (by rw [List.getElem?_append_left h1]; exact hy) (by rw [List.getElem?_append_left h2]; exact hu)
  have get2 : ∀ (i : Nat) y u, qs[i]? = some y → a2[i]? = some u → tfind ((vs ++ qs).zip (a1 ++ a2)) y = some u := by
    intro i y u hy hu
    refine tfind_zip_get hq lz (i := np + i) ?_ ?_
    · rw [List.getElem?_append_right (by omega), hvl, Nat.add_sub_cancel_left]; exact hy
    · rw [List.getElem?_append_right (by omega), la1, Nat.add_sub_cancel_left]; exact hu
  have getθ : ∀ y u, tfind ((vs ++ qs).zip (a1 ++ a2)) y = some u → fsub ((vs ++ qs).zip (a1 ++ a2) ++ θ) (.fvar y) = u :=
    fun y u h => fsub_fvar_of (by rw [tfind_append, h]; rfl)
  -- the equation of the discriminant
  have hterm : fsub ((vs ++ qs).zip (a1 ++ a2) ++ θ) (mkApps (.construct ind c []) (parTerms vs (As.take np) ++ qs.map .fvar)) =
      mkApps (.construct ind c []) (a1 ++ a2) := by
    rw [fsub_mkApps, List.map_append]
    congr 2
    · exact parTerms_val rfl lA1 r1 fun i y u hy hu => getθ y u (get1 i y u hy hu)
    · refine List.ext_getElem? fun i => ?_
      rw [List.getElem?_map, List.getElem?_map]
      cases hy : qs[i]? with
      | none =>
        have := List.getElem?_eq_none_iff.mp hy
        rw [List.getElem?_eq_none (by omega)]; rfl
      | some y =>
        have h1 := (List.getElem?_eq_some_iff.mp hy).1
        have hu : a2[i]? = some a2[i] := List.getElem?_eq_getElem (by omega)
        rw [hu]
        simp only [Option.map_some, Option.some.injEq]
        exact getθ y _ (get2 i y _ hy hu)
  have hxN : x ∉ vs ++ qs := fun h => (hN x h).1 hx
  have hxθ : tfind ((vs ++ qs).zip (a1 ++ a2) ++ θ) x = some (mkApps (.construct ind c []) (a1 ++ a2)) := by
    rw [tfind_append, tfind_zip_none hxN]; exact hxv
  have hKn : ∀ y s, (y, s) ∈ (x, mkApps (.construct ind c []) (parTerms vs (As.take np) ++ qs.map .fvar)) :: [] →
      ∃ v, tfind ((vs ++ qs).zip (a1 ++ a2) ++ θ) y = some v ∧
        LBEval defaultFlags T.lenv (fsub ((vs ++ qs).zip (a1 ++ a2) ++ θ) s) v := by
    intro y s h
    cases List.mem_singleton.mp h
    exact ⟨_, hxθ, by rw [hterm]; exact hk.2.2⟩
  have hval : ∀ y v, tfind ((vs ++ qs).zip (a1 ++ a2)) y = some v → KVal T v :=
    fun y v h => hrel.kval hT hσ v (mem_of_tfind_zip h)
  have hpar : ∀ y A, (y, A) ∈ parVars vs (As.take np) → ∃ v w, tfind ((vs ++ qs).zip (a1 ++ a2)) y = some v ∧ VRT T σ A v w := by
    intro y A h
    obtain ⟨i, h1, h2⟩ := parVars_mem h
    have hi := (List.getElem?_eq_some_iff.mp h1).1
    have hu : a1[i]? = some a1[i] := List.getElem?_eq_getElem (by omega)
    have hw : w1[i]? = some w1[i] := List.getElem?_eq_getElem (by omega)
    exact ⟨_, _, get1 i y _ h1 hu, (relL_iff.mp r1).2.2 i _ _ _ h2 hu hw⟩
  have hvN : ∀ y ∈ (parVars vs (As.take np)).map (·.1), y ∈ vs := fun y h => (parVars_sub _ _).subset h
  have hvnd : ((parVars vs (As.take np)).map (·.1)).Nodup := (parVars_sub _ _).nodup hvs
  have hqz : ((qs.zip (As.drop np)).map (·.1)) = qs := List.map_fst_zip (by omega)
  refine ⟨(vs ++ qs).zip (a1 ++ a2) ++ θ, ?_⟩
  cases hpe : ps.isEmpty with
  | true =>
    obtain rfl := List.isEmpty_iff.mp hpe
    obtain ⟨h1, h2, h3⟩ := ext_all (N := vs ++ qs) (Dn := []) (Vn := qs.zip (As.drop np) ++ parVars vs (As.take np))
      (Kn := (x, mkApps (.construct ind c []) (parTerms vs (As.take np) ++ qs.map .fvar)) :: [])
      (θn := (vs ++ qs).zip (a1 ++ a2)) (ρ' := ρ) hI hC hN (fun y hy => map_fst_zip_sub hy) (fun _ _ => rfl) hval
      (fun _ _ h => by cases h)
      (fun y A h => by
        rcases List.mem_append.mp h with h | h
        · obtain ⟨i, v, w, g1, g2, g3, g4, g5⟩ := r2.at lA2 h
          exact ⟨v, w, get2 i y v g1 g3, g5⟩
        · exact hpar y A h) hKn
    have hnn := nodup_ext (Γ := Γ) (Dn := []) (Vn := qs.zip (As.drop np) ++ parVars vs (As.take np)) hnd
      (by
        rw [List.nil_append, List.map_append, hqz]
        exact List.nodup_append.mpr ⟨hqs, hvnd, fun a ha b hb e => hdis b (hvN b hb) a ha e.symm⟩)
      (fun y hy => by
        rw [List.nil_append, List.map_append, hqz] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact (hN y (List.mem_append_right _ hy)).1
        · exact (hN y (List.mem_append_left _ (hvN y hy))).1)
    rw [List.append_assoc (qs.zip (As.drop np))] at h1 hnn
    exact ⟨h1, h2, h3, hnn⟩
  | false =>
    obtain rfl : ps = qs := by
      rcases hps with rfl | h
      · simp at hpe
      · exact h
    have hfl : ({ Γ with V := parVars vs (As.take np) ++ Γ.V } : Ctx).fields ps ps (As.drop np) =
        ⟨ps.zip (As.drop np) ++ Γ.D, parVars vs (As.take np) ++ Γ.V, Γ.K, Γ.J⟩ := by
      simp [Ctx.fields, hpe, Ctx.pars]
    rw [hfl, hdrop]
    obtain ⟨h1, h2, h3⟩ := ext_all (N := vs ++ ps) (Dn := ps.zip (As.drop np)) (Vn := parVars vs (As.take np))
      (Kn := (x, mkApps (.construct ind c []) (parTerms vs (As.take np) ++ ps.map .fvar)) :: [])
      (θn := (vs ++ ps).zip (a1 ++ a2)) (ρ' := bindParams ρ ps w2) hI hC hN (fun y hy => map_fst_zip_sub hy)
      (fun y hy => find_bind_not lw2 fun h => hy (List.mem_append_right _ h)) hval
      (fun y A h => by
        obtain ⟨i, v, w, g1, g2, g3, g4, g5⟩ := r2.at lA2 h
        exact ⟨v, w, get2 i y v g1 g3, find_bind_get hqs lw2 g1 g4, g5⟩)
      hpar hKn
    have hnn := nodup_ext (Γ := Γ) (Dn := ps.zip (As.drop np)) (Vn := parVars vs (As.take np)) hnd
      (by
        rw [List.map_append, hqz]
        exact List.nodup_append.mpr ⟨hqs, hvnd, fun a ha b hb e => hdis b (hvN b hb) a ha e.symm⟩)
      (fun y hy => by
        rw [List.map_append, hqz] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact (hN y (List.mem_append_right _ hy)).1
        · exact (hN y (List.mem_append_left _ (hvN y hy))).1)
    exact ⟨h1, h2, h3, hnn⟩

/-! ## 3. Local functions -/

/-- What the relation on code says at one context, term and code. -/
def CodeOK (T : Tab) (σ : Nat → SemR) (C : List Ent) (Γ : Ctx) (B : RT) (t : LBTerm) (c : Code .pure) : Prop :=
  ∀ (θ : List (FVarId × LBTerm)) (ρ : LcnfProof.Env) (r : LBTerm), (Γ.all.map (·.1)).Nodup → (∀ e ∈ C, EntOK T θ e) →
    InvG T σ B Γ θ ρ → LBEval defaultFlags T.lenv (fsub θ t) r →
    ∃ n w, evalCode T.P n ρ c = .ok w ∧ VRT T σ B r w

/-- **The value of a local function**, from the relation on its body. -/
theorem fun_val (hT : TabOK T) (hσ : ∀ i, Cand T (σ i)) {A : RT} (hI : InvG T σ A Γ θ ρ) (hC : ∀ e ∈ C, EntOK T θ e)
    (hnd : (Γ.all.map (·.1)).Nodup) {s v : LBTerm} {ps : List FVarId} {As : List RT} {body : Code .pure}
    (hne : ps ≠ []) (hps : ps.Nodup) (hl : As.length = ps.length) (hN : ∀ p ∈ ps, Fresh C Γ s p)
    (hb : CodeOK T σ C (Γ.pars ps As) A (mkApps s (ps.map .fvar)) body)
    (hk : KVal T v) (hv : LBEval defaultFlags T.lenv (fsub θ s) v) : VRT T σ (arrs As A) v (.clo ρ ps body) := by
  refine vrt_clo hT hσ hk hl hne fun vs ws hrel r hr => ?_
  obtain ⟨h1, h2, h3, h4⟩ := pars_ext hT hσ hI hC hnd hps hl hN hrel
  refine hb _ _ r h4 h2 h1 ?_
  rw [fsub_mkApps, h3, map_fvar_zip hps (by rw [hrel.len1, hl])]
  exact mkApps_congr (fun r hr => by rw [hk.eq hr]; exact hv) vs r hr

theorem relL_erased : ∀ ps : List FVarId,
    RelL T σ (ps.map fun _ => RT.erased) (ps.map fun _ => LBTerm.box) (ps.map fun _ => Val.erased)
  | [] => .nil
  | _ :: ps => .cons (by simp [VRT]) (relL_erased ps)

/-! ## 4. The theorem -/

/-- **The fundamental theorem of the relation**, for all substitutions and environments. -/
theorem crel_core (hT : TabOK T) {L : List Lem} (hL : ∀ l ∈ L, LemOK T l) (hCs : ∀ e ∈ C, PreScoped e) (hσ : ∀ i, Cand T (σ i))
    {t : LBTerm} {c : Code .pure} (h : CRel T L C Γ B t c) : CodeOK T σ C Γ B t c := by
  induction h with
  | conv hs _ _ ih =>
    intro θ ρ r hnd hC hI hr
    exact ih θ ρ r hnd hC hI (kstep_sound hT hL hs hI.k hr)
  | ghost he hs hz _ ih =>
    intro θ ρ r hnd hC hI hr
    obtain ⟨v, hv⟩ := evals_sound hT hL he hI.k hr
    have hk := scoped_val hT hI.k hs hv
    obtain ⟨h1, h2, h3, h4⟩ := ghost_ext (A := .top) (w := .erased) hI hC hnd hz (scoped_not hs hz.1) hk hv (by simp only [VRT]; exact hk)
    exact ih _ _ r h4 h2 h1 (by rw [h3]; exact hr)
  | ghostLet hlv hs hz _ ih =>
    intro θ ρ r hnd hC hI hr
    obtain ⟨ρ', hρ, -⟩ := hI.all hnd .top
    obtain ⟨v, hv, n, w, -, hw⟩ := letr_sound hT hL hCs (fun _ h => h) hlv hs hσ hC hI.k hρ hr
    obtain ⟨h1, h2, h3, h4⟩ := ghost_ext hI hC hnd hz (scoped_not hs hz.1) (scoped_val hT hI.k hs hv) hv hw
    exact ih _ _ r h4 h2 h1 (by rw [h3]; exact hr)
  | @ghostFun Γ B A t s z d c As hs hne hps hl hN _ hz _ ihb ih =>
    intro θ ρ r hnd hC hI hr
    obtain ⟨ρ', -, hI'⟩ := hI.all hnd A
    have hk := vform_val hT hI.k hs
    have hvars : ({ Γ with D := Γ.all, V := [], J := [] } : Ctx).vars = Γ.vars := by simp [Ctx.vars, Ctx.all]
    have hw := fun_val hT hσ hI' hC (by simpa [Ctx.all] using hnd) hne hps hl
      (fun p hp => by
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hN p hp
        exact ⟨by rw [hvars]; exact g1, by simp, g3, g4, by simp, g6⟩) ihb hk hk.2.2
    obtain ⟨h1, h2, h3, h4⟩ := ghost_ext hI hC hnd hz (vform_scope hs hz.1) hk hk.2.2 hw
    exact ih _ _ r h4 h2 h1 (by rw [h3]; exact hr)
  | absurd hn =>
    intro θ ρ r hnd hC hI hr
    exact absurd hr (noEval_sound hn θ r)
  | clash h1 h2 hij =>
    intro θ ρ r hnd hC hI hr
    exact (clash_case hI.k h1 h2 hij).elim
  | ret hx =>
    intro θ ρ r hnd hC hI hr
    obtain ⟨v, w, h1, h2, h3⟩ := hI.d _ _ hx
    rw [fsub_fvar_of h1] at hr
    rw [(vrt_val hT hσ _ _ _ h3).eq hr]
    exact ⟨1, w, by simp [evalCode, h2, Res.ofOption], h3⟩
  | letv hlv hs hz _ ih =>
    intro θ ρ r hnd hC hI hr
    obtain ⟨v, hv, n, w, hn, hw⟩ := letr_sound hT hL hCs (fun _ h => List.mem_append_left _ h) hlv hs hσ hC hI.k hI.d hr
    obtain ⟨h1, h2, h3, h4⟩ := bind_ext hI hC hnd hz (scoped_not hs hz.1) (scoped_val hT hI.k hs hv) hv hw
    obtain ⟨m, w', h5, h6⟩ := ih _ _ r h4 h2 h1 (by rw [h3]; exact hr)
    exact ⟨_, w', evalCode_let hn h5, h6⟩
  | @func Γ B A t s d k As hp he hs hne hps hl hN _ hz _ ihb ih =>
    intro θ ρ r hnd hC hI hr
    obtain ⟨v, hv⟩ := evals_sound hT hL he hI.k hr
    have hk := scoped_val hT hI.k hs hv
    have hw := fun_val hT hσ (hI.noJ A) hC hnd hne hps hl
      (fun p hp => by
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hN p hp
        exact ⟨g1, by simp, g3, g4, by simp, g6⟩) ihb hk hv
    obtain ⟨h1, h2, h3, h4⟩ := bind_ext hI hC hnd hz (scoped_not hs hz.1) hk hv hw
    obtain ⟨m, w', h5, h6⟩ := ih _ _ r h4 h2 h1 (by rw [h3]; exact hr)
    exact ⟨m + 1, w', by simp only [evalCode]; exact h5, h6⟩
  | @jp Γ B t tj d k As hps hl hN hsj _ hz hzj _ ihb ih =>
    intro θ ρ r hnd hC hI hr
    have hI' : InvG T σ B { Γ with J := (d.fvarId, ⟨funParams d, As, tj⟩) :: Γ.J } θ
        ((d.fvarId, .clo ρ (funParams d) d.value) :: ρ) := by
      refine ⟨⟨hI.k.vals, hI.k.dom, hI.k.eqs, hI.k.nats⟩, fun x A hx => ?_, hI.v, fun x J hx => ?_⟩
      · obtain ⟨v, w, h1, h2, h3⟩ := hI.d x A hx
        have hne : x ≠ d.fvarId := fun e => hz.1 (by
          rw [← e]; exact mem_vars_of_all (List.mem_append_left _ hx))
        exact ⟨v, w, h1, by rw [find?_eq, afind_cons_ne _ _ hne]; exact h2, h3⟩
      · rcases List.mem_cons.mp hx with e | hx
        · cases e
          refine ⟨ρ, d.value, by rw [find?_eq, afind_cons_self], hl, fun vs ws hrel r hr => ?_⟩
          obtain ⟨h1, h2, h3, h4⟩ := pars_ext hT hσ hI hC hnd hps hl hN hrel
          exact ihb _ _ r h4 h2 h1 hr
        · obtain ⟨ρj, body, h1, h2, h3⟩ := hI.j x J hx
          have hne : x ≠ d.fvarId := fun e => hz.2.1 (by rw [← e]; exact List.mem_map.mpr ⟨_, hx, rfl⟩)
          exact ⟨ρj, body, by rw [find?_eq, afind_cons_ne _ _ hne]; exact h1, h2, h3⟩
    obtain ⟨m, w', h5, h6⟩ := ih _ _ r hnd hC hI' hr
    exact ⟨m + 1, w', by simp only [evalCode]; exact h5, h6⟩
  | @jmp Γ B j J args as hj hA =>
    intro θ ρ r hnd hC hI hr
    obtain ⟨ρj, body, h1, h2, h3⟩ := hI.j _ _ hj
    obtain ⟨ws, h4, hrel⟩ := args_sound hT hI.k hI.d hA
    rw [fsub_zip] at hr
    obtain ⟨n, w, h5, h6⟩ := h3 _ ws hrel r hr
    refine ⟨n + 1, w, ?_, h6⟩
    have h7 : argVals ρ args = .ok ws := h4
    have h8 : (J.ps.length == ws.length) = true := by rw [beq_iff_eq, hrel.len2, h2]
    simp only [evalCode, h7, h1, h8, bind, Res.bind, ite_true]
    exact h5
  | @casesNat Γ B t cs psz ps cz c' p hd hz hs hps hp _ _ ihz ihs =>
    intro θ ρ r hnd hC hI hr
    obtain ⟨v, w, h1, h2, h3⟩ := hI.d _ _ hd
    simp only [VRT] at h3
    obtain ⟨m, rfl, rfl⟩ := h3
    have hdv : cs.discr ∈ Γ.vars := mem_vars_of_all (List.mem_append_left _ hd)
    cases m with
    | zero =>
      have hI' := eqn_ext (s := .construct T.iid 0 []) hI h1 (kval_numL hT 0).2.2
      obtain ⟨n, w, h5, h6⟩ := ihz _ _ r hnd hC hI' hr
      exact ⟨n + 1, w, by simp only [evalCode, h2, hz]; exact h5, h6⟩
    | succ m =>
      have hkm := kval_numL hT m
      have hself : tfind ((p, LM.Init.numL T.iid m) :: θ) p = some (LM.Init.numL T.iid m) := by rw [tfind_eq, afind_cons_self]
      have hne : cs.discr ≠ p := fun e => hp.1 (by rw [← e]; exact hdv)
      have hdθ : tfind ((p, LM.Init.numL T.iid m) :: θ) cs.discr = some (LM.Init.numL T.iid (m + 1)) := by
        rw [tfind_eq, afind_cons_ne _ _ hne]; exact h1
      have heq : fsub ((p, LM.Init.numL T.iid m) :: θ) (.app (.construct T.iid 1 []) (.fvar p)) = LM.Init.numL T.iid (m + 1) := by
        rw [fsub_app, fsub_fvar_of hself]; rfl
      have hrel : RelL T σ (.nat :: []) (LM.Init.numL T.iid m :: []) (.nat m :: []) :=
        .cons (by simp only [VRT]; exact ⟨m, rfl, rfl⟩) .nil
      obtain ⟨g1, g2, g3, g4⟩ := pars_ext hT hσ hI hC hnd (ps := p :: []) (by simp) rfl
        (fun q hq => by rw [List.mem_singleton.mp hq]; exact hp) hrel
      rcases hps with rfl | rfl
      · have hI' : InvG T σ B (Γ.fields [] (p :: []) (.nat :: [])) ((p, LM.Init.numL T.iid m) :: θ) ρ := by
          obtain ⟨g5, -, -⟩ := ext_all (N := p :: []) (Dn := []) (Vn := (p, .nat) :: []) (Kn := [])
            (θn := (p, LM.Init.numL T.iid m) :: []) (ρ' := ρ) (t := t) hI hC
            (fun q hq => by rw [List.mem_singleton.mp hq]; exact hp) (fun x hx => hx) (fun x _ => rfl)
            (fun x u h => by
              rw [tfind_cons] at h
              split at h
              · cases h; exact hkm
              · cases h)
            (fun _ _ h => by cases h)
            (fun x A' hx => by
              cases List.mem_singleton.mp hx
              exact ⟨_, .nat m, by rw [tfind_eq, afind_cons_self], by simp only [VRT]; exact ⟨m, rfl, rfl⟩⟩)
            (fun _ _ h => by cases h)
          exact g5
        have hI'' := eqn_ext (s := .app (.construct T.iid 1 []) (.fvar p)) hI' hdθ
          (by rw [heq]; exact (kval_numL hT (m + 1)).2.2)
        have hnn := nodup_ext (Γ := Γ) (Dn := []) (Vn := (p, .nat) :: []) hnd (by simp) fun x hx => by
          rw [List.mem_singleton.mp hx]; exact hp.1
        obtain ⟨n, w, h5, h6⟩ := ihs _ _ r hnn g2 hI'' (by rw [g3]; exact hr)
        exact ⟨n + 1, w, by simp only [evalCode, h2, hs]; exact h5, h6⟩
      · have hI'' := eqn_ext (s := .app (.construct T.iid 1 []) (.fvar p)) g1 hdθ
          (by
            have : fsub ((p :: []).zip (LM.Init.numL T.iid m :: []) ++ θ) (.app (.construct T.iid 1 []) (.fvar p)) =
              LM.Init.numL T.iid (m + 1) := heq
            rw [this]; exact (kval_numL hT (m + 1)).2.2)
        obtain ⟨n, w, h5, h6⟩ := ihs _ _ r g4 g2 hI'' (by rw [g3]; exact hr)
        exact ⟨n + 1, w, by simp only [evalCode, h2, hs]; exact h5, h6⟩
  | @cases Γ B t cs bl j ctors ps qs vs code np ind ci hd hj hcn hc _ ih =>
    intro θ ρ r hnd hC hI hr
    obtain ⟨v, w, h1, h2, h3⟩ := hI.d _ _ hd
    have hk := vrt_val hT hσ _ _ _ h3
    obtain ⟨name, Fs, ind', c, np', nf', args, ws, hat, rfl, rfl, l1, l2, hall⟩ := vrt_mu.mp h3
    obtain ⟨⟨cs', hj', hm⟩, -, hcn', -, -, hct', hlen, -⟩ := hat
    rw [hj] at hj'
    cases hj'
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hc _ _ hm
    obtain ⟨rfl, rfl⟩ := g9 _ _ hcn'
    rw [g7] at hct'
    cases hct'
    have hrel : RelL T σ (Fs.map (fldTy bl)) args ws := relL_iff.mpr ⟨by simp [l1], by simp [l2], fun i A a u hA ha hu => by
      rw [List.getElem?_map, Option.map_eq_some_iff] at hA
      obtain ⟨F, hF, rfl⟩ := hA
      exact hall i F a u hF ha hu⟩
    obtain ⟨θ', h5, h6, h7, h8⟩ := fields_ext hT hσ hI hC hnd h1 (mem_vars_of_all (List.mem_append_left _ hd)) hk hrel g2
      (by simpa using g3) g4 g5 g6
    rw [← List.map_take, ← List.map_drop] at h5 h8
    obtain ⟨n, w, h9, h10⟩ := ih _ _ hm _ _ r h8 h6 h5 (by rw [h7]; exact hr)
    refine ⟨n + 1, w, ?_, h10⟩
    simp only [evalCode, h2, g1, g7]
    split at h9
    · rename_i he; rw [ite_eq_left he]; exact h9
    · rename_i he; rw [ite_eq_right he]; exact h9
  | @split Γ B t code x bl j ctors qs vs np ind ci hd hj hcn hc _ ih =>
    intro θ ρ r hnd hC hI hr
    obtain ⟨v, w, h1, h3⟩ : ∃ v w, tfind θ x = some v ∧ VRT T σ (.mu bl j) v w := by
      rcases List.mem_append.mp hd with h | h
      · obtain ⟨v, w, h1, -, h3⟩ := hI.d _ _ h; exact ⟨v, w, h1, h3⟩
      · exact hI.v _ _ h
    have hk := vrt_val hT hσ _ _ _ h3
    obtain ⟨name, Fs, ind', c, np', nf', args, ws, hat, rfl, rfl, l1, l2, hall⟩ := vrt_mu.mp h3
    obtain ⟨⟨cs', hj', hm⟩, -, hcn', -, -, hct', hlen, -⟩ := hat
    rw [hj] at hj'
    cases hj'
    obtain ⟨g3, g4, g5, g6, g7, g8, g9⟩ := hc _ _ hm
    obtain ⟨rfl, rfl⟩ := g9 _ _ hcn'
    have hrel : RelL T σ (Fs.map (fldTy bl)) args ws := relL_iff.mpr ⟨by simp [l1], by simp [l2], fun i A a u hA ha hu => by
      rw [List.getElem?_map, Option.map_eq_some_iff] at hA
      obtain ⟨F, hF, rfl⟩ := hA
      exact hall i F a u hF ha hu⟩
    obtain ⟨θ', h5, h6, h7, h8⟩ := fields_ext (ps := []) hT hσ hI hC hnd h1 (mem_vars_of_all hd) hk hrel (.inl rfl)
      (by simpa using g3) g4 g5 g6
    rw [← List.map_take, ← List.map_drop] at h5 h8
    exact ih _ _ hm _ _ r h8 h6 h5 (by rw [h7]; exact hr)
  | @casesErased Γ B t cs ps code hd ho hps hN _ ih =>
    intro θ ρ r hnd hC hI hr
    obtain ⟨v, w, h1, h2, h3⟩ := hI.d _ _ hd
    simp only [VRT] at h3
    obtain ⟨rfl, rfl⟩ := h3
    have hrel : RelL T σ (ps.map fun _ => RT.erased) (ps.map fun _ => LBTerm.box) (ps.map fun _ => Val.erased) := relL_erased ps
    obtain ⟨g1, g2, g3, g4⟩ := pars_ext hT hσ hI hC hnd hps (by simp) hN hrel
    obtain ⟨n, w, h5, h6⟩ := ih _ _ r g4 g2 g1 (by rw [g3]; exact hr)
    exact ⟨n + 1, w, by simp only [evalCode, h2, ho]; exact h5, h6⟩

/-- **The fundamental theorem of the relation.** `hnd`: no name twice. The invariant of `ghostFun` needs it; it holds where the
relation starts and every rule keeps it. The term `t` need not be scoped. -/
theorem crel_sound (hT : TabOK T) {L : List Lem} (hL : ∀ l ∈ L, LemOK T l) (hCs : ∀ e ∈ C, PreScoped e)
    {t : LBTerm} {c : Code .pure} (h : CRel T L C Γ B t c) (hnd : (Γ.all.map (·.1)).Nodup)
    (hσ : ∀ i, Cand T (σ i)) (hC : ∀ e ∈ C, EntOK T θ e) (hI : InvG T σ B Γ θ ρ) {r : LBTerm}
    (hr : LBEval defaultFlags T.lenv (fsub θ t) r) : ∃ n w, evalCode T.P n ρ c = .ok w ∧ VRT T σ B r w :=
  crel_core hT hL hCs hσ h θ ρ r hnd hC hI hr

end

end LcnfGen
