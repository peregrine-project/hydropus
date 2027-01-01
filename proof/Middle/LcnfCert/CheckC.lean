import Middle.LcnfCert.CheckL

/-!
# The check of code

* `altCtx`: the context of an alternative; it is `Good` again
* `chk_ok`: a certificate that `chk` accepts gives the relation (`CRel`)
-/

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof LcnfProof.KlSim LcnfProof.KlSim.UnwindP NaturalModel.Unwind

set_option linter.unusedVariables false
set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

/-! ## 1. Helpers -/

instance fvLawful : LawfulBEq FVarId where
  eq_of_beq h := (fv_beq_iff _ _).mp h
  rfl := (fv_beq_iff _ _).mpr rfl

theorem ok_bind {α β : Type} {x : Chk α} {f : α → Chk β} {b : β} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | «ok» a => exact ⟨a, rfl, h⟩

theorem need_ok {b : Bool} {m : String} {u : Unit} (h : need b m = .ok u) : b = true := by
  cases b with
  | false => cases h
  | true => rfl

theorem scoped_apps {Γ : Ctx} {f : LBTerm} {as : List LBTerm} (hf : Scoped Γ f) (ha : ∀ a ∈ as, Scoped Γ a) :
    Scoped Γ (mkApps f as) := by
  constructor
  · rw [closedn_mkApps, Bool.and_eq_true, List.all_eq_true]; exact ⟨hf.1, fun a h => (ha a h).1⟩
  · intro y hy
    rw [hasFVar_mkApps', Bool.or_eq_true, List.any_eq_true] at hy
    rcases hy with h | ⟨a, h1, h2⟩
    · exact hf.2 y h
    · exact (ha a h1).2 y h2

theorem scoped_fvar {Γ : Ctx} {x : FVarId} (h : x ∈ Γ.vars) : Scoped Γ (.fvar x) :=
  ⟨rfl, fun y hy => by rw [(fv_beq_iff y x).mp hy]; exact h⟩

theorem scoped_vform {T : Tab} {Γ : Ctx} {s : LBTerm} (h : VForm T Γ s) : Scoped Γ s := by
  refine ⟨vform_closed h, fun y hy => ?_⟩
  by_contra hn
  rw [vform_scope h hn] at hy; cases hy

theorem zip_fst_mem {α β : Type} : ∀ {xs : List α} {ys : List β} {x : α}, x ∈ xs → ys.length = xs.length → x ∈ (xs.zip ys).map (·.1)
  | _ :: xs, [], _, _, h => by cases h
  | x' :: xs, y :: ys, x, hx, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.mem_cons]
    exact (List.mem_cons.mp hx).imp id fun h1 => zip_fst_mem h1 (by simpa using h)

theorem pars_mem {Γ : Ctx} {ps : List FVarId} {As : List RT} (hl : As.length = ps.length) {x : FVarId} (hx : x ∈ ps) :
    x ∈ (Γ.pars ps As).vars := by
  simp only [Ctx.pars, Ctx.vars, Ctx.all, List.map_append, List.mem_append]
  exact .inl (.inl (.inl (zip_fst_mem hx hl)))

theorem scoped_body {Γ : Ctx} {ps : List FVarId} {As : List RT} {s : LBTerm} (hs : Scoped Γ s) (hl : As.length = ps.length) :
    Scoped (Γ.pars ps As) (mkApps s (ps.map .fvar)) := by
  refine scoped_apps (hs.mono pars_vars) fun a ha => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact scoped_fvar (pars_mem hl hx)

section
variable {Cl : List Ent} {Γ : Ctx}

theorem ghost_vars {z : FVarId} {A : RT} {s : LBTerm} : ∀ x ∈ Γ.vars, x ∈ (Γ.ghost z A s).vars := by
  intro x hx
  simp only [Ctx.ghost, Ctx.vars, Ctx.all, List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
  tauto

theorem bind_vars {z : FVarId} {A : RT} {s : LBTerm} : ∀ x ∈ Γ.vars, x ∈ (Γ.bind z A s).vars := by
  intro x hx
  simp only [Ctx.bind, Ctx.vars, Ctx.all, List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
  tauto

theorem eqn_vars {z : FVarId} {s : LBTerm} : ∀ x ∈ Γ.vars, x ∈ (Γ.eqn z s).vars := by
  intro x hx
  simp only [Ctx.eqn, Ctx.vars, Ctx.all, List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
  tauto

theorem Good.ghost (h : Good Cl Γ) {z : FVarId} {A : RT} {s : LBTerm} (hs : Scoped Γ s) : Good Cl (Γ.ghost z A s) :=
  h.mono ghost_vars (fun _ h => h) fun _ he => (List.mem_cons.mp he).elim (fun e => e ▸ .inr (hs.mono ghost_vars)) .inl

theorem Good.bind (h : Good Cl Γ) {z : FVarId} {A : RT} {s : LBTerm} (hs : Scoped Γ s) : Good Cl (Γ.bind z A s) :=
  h.mono bind_vars (fun _ h => h) fun _ he => (List.mem_cons.mp he).elim (fun e => e ▸ .inr (hs.mono bind_vars)) .inl

theorem Good.eqn (h : Good Cl Γ) {z : FVarId} {s : LBTerm} (hs : Scoped Γ s) : Good Cl (Γ.eqn z s) :=
  h.mono eqn_vars (fun _ h => h) fun _ he => (List.mem_cons.mp he).elim (fun e => e ▸ .inr (hs.mono eqn_vars)) .inl

/-! ## 2. The context of an alternative -/

theorem fields_vars {ps qs : List FVarId} {As : List RT} : ∀ x ∈ Γ.vars, x ∈ (Γ.fields ps qs As).vars := by
  intro x hx
  unfold Ctx.fields
  split
  · simp only [Ctx.vars, Ctx.all, List.map_append, List.mem_append] at hx ⊢
    tauto
  · exact pars_vars x hx

theorem fields_mem {ps qs : List FVarId} {As : List RT} (hl : As.length = qs.length) {x : FVarId} (hx : x ∈ qs) :
    x ∈ (Γ.fields ps qs As).vars := by
  unfold Ctx.fields
  split
  · simp only [Ctx.vars, Ctx.all, List.map_append, List.mem_append]
    exact .inl (.inr (.inl (zip_fst_mem hx hl)))
  · exact pars_mem hl hx

theorem fields_J {ps qs : List FVarId} {As : List RT} : (Γ.fields ps qs As).J = Γ.J := by
  unfold Ctx.fields; split <;> rfl

theorem fields_K {ps qs : List FVarId} {As : List RT} : (Γ.fields ps qs As).K = Γ.K := by
  unfold Ctx.fields; split <;> rfl

theorem Good.fields (h : Good Cl Γ) (ps qs : List FVarId) (As : List RT) : Good Cl (Γ.fields ps qs As) :=
  h.mono fields_vars (fun _ h => by rwa [fields_J] at h) fun _ h => .inl (by rwa [fields_K] at h)

theorem parTerms_mem : ∀ {vs : List FVarId} {As : List RT} {a : LBTerm}, a ∈ parTerms vs As →
    a = .box ∨ ∃ v, v ∈ (parVars vs As).map (·.1) ∧ a = .fvar v
  | [], _, _, h => by simp [parTerms] at h
  | _ :: _, [], _, h => by simp [parTerms] at h
  | v :: vs, B :: As, a, h => by
    cases B with
    | erased =>
      simp only [parTerms, List.mem_cons] at h
      simp only [parVars]
      exact h.elim .inl parTerms_mem
    | _ =>
      simp only [parTerms, List.mem_cons] at h
      simp only [parVars, List.map_cons, List.mem_cons]
      rcases h with rfl | h
      · exact .inr ⟨v, .inl rfl, rfl⟩
      · exact (parTerms_mem h).imp id fun ⟨w, h1, h2⟩ => ⟨w, .inr h1, h2⟩

/-- The context of an alternative. -/
abbrev altCtx (Γ : Ctx) (ps qs vs : List FVarId) (bl : Block) (np : Nat) (Fs : List RT) (x : FVarId) (ind : InductiveId)
    (ci : Nat) : Ctx :=
  (({ Γ with V := parVars vs ((Fs.take np).map (fldTy bl)) ++ Γ.V } : Ctx).fields ps qs ((Fs.drop np).map (fldTy bl))).eqn x
    (mkApps (.construct ind ci []) (parTerms vs ((Fs.take np).map (fldTy bl)) ++ qs.map .fvar))

theorem addV_vars {W : List (FVarId × RT)} : ∀ x ∈ Γ.vars, x ∈ ({ Γ with V := W ++ Γ.V } : Ctx).vars := by
  intro x hx
  simp only [Ctx.vars, Ctx.all, List.map_append, List.mem_append] at hx ⊢
  tauto

theorem altCtx_vars {ps qs vs : List FVarId} {bl : Block} {np : Nat} {Fs : List RT} {x : FVarId} {ind : InductiveId}
    {ci : Nat} : ∀ y ∈ Γ.vars, y ∈ (altCtx Γ ps qs vs bl np Fs x ind ci).vars :=
  fun y hy => eqn_vars y (fields_vars y (addV_vars y hy))

theorem Good.alt (h : Good Cl Γ) {ps qs vs : List FVarId} {bl : Block} {np : Nat} {Fs : List RT} {x : FVarId}
    {ind : InductiveId} {ci : Nat} (hl : np + qs.length = Fs.length) : Good Cl (altCtx Γ ps qs vs bl np Fs x ind ci) := by
  have h1 : Good Cl ({ Γ with V := parVars vs ((Fs.take np).map (fldTy bl)) ++ Γ.V } : Ctx) :=
    h.mono addV_vars (fun _ h => h) fun _ h => .inl h
  refine (h1.fields ps qs _).eqn (scoped_apps ⟨rfl, fun y hy => by simp [hasFVar, hasFVarL] at hy⟩ fun a ha => ?_)
  rcases List.mem_append.mp ha with ha | ha
  · rcases parTerms_mem ha with rfl | ⟨v, hv, rfl⟩
    · exact ⟨rfl, fun y hy => by simp [hasFVar] at hy⟩
    · refine scoped_fvar (fields_vars v ?_)
      simp only [Ctx.vars, Ctx.all, List.map_append, List.mem_append]
      exact .inl (.inr (.inl hv))
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact scoped_fvar (fields_mem (by rw [List.length_map, List.length_drop]; omega) hq)

/-- The data of an alternative. -/
structure AltD where
  ps : List FVarId := []
  qs : List FVarId := []
  vs : List FVarId := []
  code : Code .pure := .return ⟨.anonymous⟩
  np : Nat := 0
  ind : InductiveId := default
  ci : Nat := 0

/-- What the rules `cases` and `split` ask of an alternative. -/
def AltOK (T : Tab) (Cl : List Ent) (Γ : Ctx) (t : LBTerm) (n : Name) (Fs : List RT) (d : AltD) : Prop :=
  d.np + d.qs.length = Fs.length ∧ (d.vs ++ d.qs).Nodup ∧ d.vs.length = d.np ∧
    (∀ q ∈ d.vs ++ d.qs, Fresh Cl Γ t q) ∧ T.P.ctor? n = some (d.np, d.qs.length) ∧
    T.cn d.ind d.ci = some n ∧ ∀ ind' c, T.cn ind' c = some n → ind' = d.ind ∧ c = d.ci

theorem nodup_fst {ctors : List (Name × List RT)} (h : (ctors.map (·.1)).Nodup) {n : Name} {Fs Gs : List RT}
    (h1 : (n, Fs) ∈ ctors) (h2 : (n, Gs) ∈ ctors) : Fs = Gs := by
  induction ctors with
  | nil => cases h1
  | cons c cs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp h1 with e1 | h1 <;> rcases List.mem_cons.mp h2 with e2 | h2
    · rw [← e1] at e2; exact ((Prod.mk.inj e2).2).symm
    · exact absurd (List.mem_map.mpr ⟨_, h2, by rw [← e1]⟩) h.1
    · exact absurd (List.mem_map.mpr ⟨_, h1, by rw [← e2]⟩) h.1
    · exact ih h.2 h1 h2

/-- The names of the constructors are distinct, so the data of the alternatives are functions of the name. -/
theorem choose_alts {ctors : List (Name × List RT)} (hn : (ctors.map (·.1)).Nodup) {P : Name → List RT → AltD → Prop}
    (h : ∀ n Fs, (n, Fs) ∈ ctors → ∃ d, P n Fs d) : ∃ f : Name → AltD, ∀ n Fs, (n, Fs) ∈ ctors → P n Fs (f n) := by
  have key : ∀ n, ∃ d, ∀ Fs, (n, Fs) ∈ ctors → P n Fs d := by
    intro n
    by_cases hx : ∃ Fs, (n, Fs) ∈ ctors
    · obtain ⟨Fs, hF⟩ := hx
      obtain ⟨d, hd⟩ := h n Fs hF
      exact ⟨d, fun Gs hG => nodup_fst hn hF hG ▸ hd⟩
    · exact ⟨{}, fun Fs hF => absurd ⟨Fs, hF⟩ hx⟩
  exact ⟨fun n => (key n).choose, fun n Fs hF => (key n).choose_spec Fs hF⟩

end

/-! ## 3. Code -/

section
variable {E : CEnv} {C : CEnts} {Cl : List Ent}

theorem alt_ok (hE : CEnvOK E) {Γ : Ctx} {t : LBTerm} {n : Name} {Fs : List RT} {ps vs qs : List FVarId} {code : Code .pure}
    {ind : InductiveId} {ci np nf : Nat} (hG : Good Cl Γ) (ht : Scoped Γ t) (h1 : E.ctorOf n = some (ind, ci))
    (h2 : E.T.P.ctor? n = some (np, nf)) (h3 : np + qs.length = Fs.length) (h4 : nf = qs.length) (h5 : vs.length = np)
    (h6 : freshAll Γ (vs ++ qs) = true) : AltOK E.T Cl Γ t n Fs ⟨ps, qs, vs, code, np, ind, ci⟩ := by
  obtain ⟨n1, n2⟩ := freshAll_ok h6
  obtain ⟨c1, c2⟩ := hE.ctors _ _ _ h1
  exact ⟨h3, n1, h5, fun q hq => fresh_ok hG (scoped_not ht (freshB_not (n2 q hq)).1) (n2 q hq), by rw [h2, h4], c1, c2⟩

mutual
/-- **An accepted certificate gives the relation.** `Cl` is the list of the entries that `C` has. -/
theorem chk_ok (hE : CEnvOK E) (hC : ∀ r e, C.get? r = some e → e ∈ Cl) : ∀ (c : CC) {Γ : Ctx} {B : RT} {t : LBTerm}
    {code : Code .pure}, Good Cl Γ → Scoped Γ t → chk E C c Γ B t code = .ok () → CRel E.T E.L.toList Cl Γ B t code
  | .conv k c, Γ, B, t, code, hG, ht, h => by
    simp only [chk] at h
    split at h
    · rename_i t' h1
      split at h
      · rename_i h2; exact .conv (kstep_ok hE hG.k h1) (scopedB_ok h2) (chk_ok hE hC c hG (scopedB_ok h2) h)
      · cases h
    · cases h
  | .ghost z e c, Γ, B, t, code, hG, ht, h => by
    simp only [chk] at h
    split at h
    · rename_i s h1
      split at h
      · rename_i h2
        rw [Bool.and_eq_true] at h2
        have hs := scopedB_ok h2.1
        exact .ghost (evalsOut_ok hE hG.k h1) hs (fresh_ok hG (scoped_not ht (freshB_not h2.2).1) h2.2)
          (chk_ok hE hC c (hG.ghost hs) (ht.mono ghost_vars) h)
      · cases h
    · cases h
  | .ghostLet z lv l c, Γ, B, t, code, hG, ht, h => by
    simp only [chk] at h
    split at h
    · rename_i A s h1
      split at h
      · rename_i h2
        rw [Bool.and_eq_true] at h2
        have hs := scopedB_ok h2.1
        exact .ghostLet (letOut_ok hE hC hG ht h1) hs (fresh_ok hG (scoped_not ht (freshB_not h2.2).1) h2.2)
          (chk_ok hE hC c (hG.ghost hs) (ht.mono ghost_vars) h)
      · cases h
    · cases h
  | .ghostFun z d s As A b c, Γ, B, t, code, hG, ht, h => by
    simp only [chk] at h
    obtain ⟨_, h1, h⟩ := ok_bind h
    obtain ⟨_, h2, h3⟩ := ok_bind h
    have h1 := need_ok h1
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq] at h1
    obtain ⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩ := h1
    have hv := vformB_ok q1
    have hs := scoped_vform hv
    obtain ⟨n1, n2⟩ := freshAll_ok q4
    have hv0 : ∀ x ∈ Γ.vars, x ∈ ({ Γ with D := Γ.all, V := [], J := [] } : Ctx).vars := fun x hx => by
      simpa only [Ctx.vars, Ctx.all, List.append_nil] using hx
    have hG0 : Good Cl ({ Γ with D := Γ.all, V := [], J := [] } : Ctx) :=
      hG.mono hv0 (fun _ h => by cases h) fun _ h => .inl h
    exact .ghostFun hv q2 n1 q3 (fun p hp => fresh_ok hG (scoped_not hs (freshB_not (n2 p hp)).1) (n2 p hp))
      (chk_ok hE hC b (hG0.pars _ _) (scoped_body (hs.mono hv0) q3) h2)
      (fresh_ok hG (scoped_not ht (freshB_not q5).1) q5) (chk_ok hE hC c (hG.ghost hs) (ht.mono ghost_vars) h3)
  | .absurd p, Γ, B, t, code, hG, ht, h => by
    simp only [chk] at h; exact .absurd (noEvalB_ok (need_ok h))
  | .clash i j, Γ, B, t, code, hG, ht, h => by
    simp only [chk] at h
    obtain ⟨x, ind, ind', c, c', as, bs, h1, h2, h3⟩ := clashB_ok (need_ok h)
    exact .clash h1 h2 h3
  | .ret, Γ, B, t, code, hG, ht, h => by
    cases code with
    | «return» x =>
      cases t with
      | fvar y =>
        have h1 := need_ok (b := x == y && typeIn Γ.D x == some B) h
        rw [Bool.and_eq_true] at h1
        rw [← (fv_beq_iff _ _).mp h1.1]
        exact .ret (typeIn_mem (optRT_sound h1.2))
      | _ => cases h
    | _ => cases h
  | .letv l c, Γ, B, t, code, hG, ht, h => by
    cases code with
    | «let» d k =>
      simp only [chk] at h
      split at h
      · rename_i A s h1
        split at h
        · rename_i h2
          rw [Bool.and_eq_true] at h2
          have hs := scopedB_ok h2.1
          exact .letv (letOut_ok hE hC hG ht h1) hs (fresh_ok hG (scoped_not ht (freshB_not h2.2).1) h2.2)
            (chk_ok hE hC c (hG.bind hs) (ht.mono bind_vars) h)
        · cases h
      · cases h
    | _ => cases h
  | .func e As A b c, Γ, B, t, code, hG, ht, h => by
    cases code with
    | «fun» d k hp =>
      simp only [chk] at h
      split at h
      · rename_i s h0
        obtain ⟨_, h1, h⟩ := ok_bind h
        obtain ⟨_, h2, h3⟩ := ok_bind h
        have h1 := need_ok h1
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq] at h1
        obtain ⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩ := h1
        have hs := scopedB_ok q1
        obtain ⟨n1, n2⟩ := freshAll_ok q4
        have hG0 : Good Cl ({ Γ with J := [] } : Ctx) := hG.mono (fun _ h => h) (fun _ h => by cases h) fun _ h => .inl h
        exact .func (evalsOut_ok hE hG.k h0) hs q2 n1 q3
          (fun p hp => fresh_ok hG (scoped_not hs (freshB_not (n2 p hp)).1) (n2 p hp))
          (chk_ok hE hC b (hG0.pars _ _) (scoped_body (Γ := { Γ with J := [] }) hs q3) h2)
          (fresh_ok hG (scoped_not ht (freshB_not q5).1) q5) (chk_ok hE hC c (hG.bind hs) (ht.mono bind_vars) h3)
      · cases h
    | _ => cases h
  | .jp As tj b c, Γ, B, t, code, hG, ht, h => by
    cases code with
    | jp d k =>
      simp only [chk] at h
      obtain ⟨_, h1, h⟩ := ok_bind h
      obtain ⟨_, h2, h3⟩ := ok_bind h
      have h1 := need_ok h1
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
      obtain ⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩ := h1
      have hs := scopedB_ok q3
      obtain ⟨n1, n2⟩ := freshAll_ok q2
      have hv : ∀ y ∈ (Γ.pars (funParams d) As).vars, y ∈ Γ.vars ∨ y ∈ funParams d := by
        intro y hy
        simp only [Ctx.pars, Ctx.vars, Ctx.all, List.map_append, List.mem_append] at hy
        rcases hy with ((hy | hy) | hy) | hy
        · obtain ⟨⟨a, b⟩, h1, rfl⟩ := List.mem_map.mp hy
          exact .inr (List.of_mem_zip h1).1
        · exact .inl (by simp only [Ctx.vars, Ctx.all, List.map_append, List.mem_append]; exact .inl (.inl hy))
        · exact .inl (by simp only [Ctx.vars, Ctx.all, List.map_append, List.mem_append]; exact .inl (.inr hy))
        · exact .inl (by simp only [Ctx.vars, Ctx.all, List.map_append, List.mem_append]; exact .inr hy)
      have hj : hasFVar d.fvarId tj = false := by
        refine scoped_not hs fun hx => ?_
        exact (hv _ hx).elim (freshB_not q4).1 (notMem_of_contains q5)
      have hG' : Good Cl ({ Γ with J := (d.fvarId, ⟨funParams d, As, tj⟩) :: Γ.J } : Ctx) :=
        { k := hG.k
          c := hG.c
          j := fun p hp y hy => by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hv y (hs.2 y hy)
            · exact hG.j p hp y hy }
      exact .jp n1 q1 (fun p hp => fresh_ok hG (scoped_not ht (freshB_not (n2 p hp)).1) (n2 p hp)) hs
        (chk_ok hE hC b (hG.pars _ _) hs h2) (fresh_ok hG (scoped_not ht (freshB_not q4).1) q4) hj
        (chk_ok hE hC c hG' ht h3)
    | _ => cases h
  | .jmp cs, Γ, B, t, code, hG, ht, h => by
    cases code with
    | jmp j args =>
      simp only [chk] at h
      split at h
      · rename_i j' J h1
        split at h
        · rename_i as h2
          rw [teq_sound (need_ok h)]
          have e := List.find?_some h1
          simp only at e
          have e := (fv_beq_iff _ _).mp e
          subst e
          exact .jmp (List.mem_of_find?_eq_some h1) (argsOut_ok h2)
        · cases h
      · cases h
    | _ => cases h
  | .casesNat p cz cs, Γ, B, t, code, hG, ht, h => by
    cases code with
    | cases c =>
      simp only [chk] at h
      split at h
      · rename_i psz kz ps ks h1 h2
        obtain ⟨_, h3, h⟩ := ok_bind h
        obtain ⟨_, h4, h5⟩ := ok_bind h
        have h3 := need_ok h3
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq (α := List FVarId)] at h3
        obtain ⟨⟨q1, q2⟩, q3⟩ := h3
        have hp : p ∈ (Γ.fields ps (p :: []) (.nat :: [])).vars := fields_mem rfl (List.mem_cons_self ..)
        have hs : Scoped (Γ.fields ps (p :: []) (.nat :: [])) (.app (.construct E.T.iid 1 []) (.fvar p)) :=
          scoped_apps (as := .fvar p :: []) ⟨rfl, fun y hy => by simp [hasFVar, hasFVarL] at hy⟩ fun a ha => by
            rw [List.mem_singleton.mp ha]; exact scoped_fvar hp
        exact .casesNat (typeIn_mem (optRT_sound q1)) h1 h2 q2 (fresh_ok hG (scoped_not ht (freshB_not q3).1) q3)
          (chk_ok hE hC cz (hG.eqn ⟨rfl, fun y hy => by simp [hasFVar, hasFVarL] at hy⟩) (ht.mono eqn_vars) h4)
          (chk_ok hE hC cs ((hG.fields _ _ _).eqn hs) ((ht.mono fields_vars).mono eqn_vars) h5)
      · cases h
    | _ => cases h
  | .cases alts, Γ, B, t, code, hG, ht, h => by
    cases code with
    | cases c =>
      simp only [chk] at h
      split at h
      · rename_i bl j h1
        split at h
        · rename_i ctors h2
          obtain ⟨_, h3, h4⟩ := ok_bind h
          have hn := of_decide_eq_true (need_ok h3)
          obtain ⟨f, hf⟩ := choose_alts hn (chkAlts_ok hE hC alts hG ht h4)
          refine .cases (ps := fun n => (f n).ps) (qs := fun n => (f n).qs) (vs := fun n => (f n).vs)
            (code := fun n => (f n).code) (np := fun n => (f n).np) (ind := fun n => (f n).ind) (ci := fun n => (f n).ci)
            (typeIn_mem h1) h2 hn (fun n Fs hm => ?_) fun n Fs hm => (hf n Fs hm).2.2.2
          obtain ⟨g1, g2, ⟨g3, g4, g5, g6, g7, g8, g9⟩, -⟩ := hf n Fs hm
          exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
        · cases h
      · cases h
    | _ => cases h
  | .casesErased cc, Γ, B, t, code, hG, ht, h => by
    cases code with
    | cases c =>
      simp only [chk] at h
      split at h
      · rename_i ps code h1
        obtain ⟨_, h3, h4⟩ := ok_bind h
        have h3 := need_ok h3
        rw [Bool.and_eq_true] at h3
        obtain ⟨n1, n2⟩ := freshAll_ok h3.2
        exact .casesErased (typeIn_mem (optRT_sound h3.1)) h1 n1
          (fun p hp => fresh_ok hG (scoped_not ht (freshB_not (n2 p hp)).1) (n2 p hp))
          (chk_ok hE hC cc (hG.pars _ _) (ht.mono pars_vars) h4)
      · cases h
    | _ => cases h
  | .split x alts, Γ, B, t, code, hG, ht, h => by
    simp only [chk] at h
    split at h
    · rename_i bl j h1
      split at h
      · rename_i ctors h2
        obtain ⟨_, h3, h4⟩ := ok_bind h
        have hn := of_decide_eq_true (need_ok h3)
        obtain ⟨f, hf⟩ := choose_alts hn (chkSplit_ok hE hC alts hG ht h4)
        exact .split (qs := fun n => (f n).qs) (vs := fun n => (f n).vs)
          (np := fun n => (f n).np) (ind := fun n => (f n).ind) (ci := fun n => (f n).ci)
          (typeIn_mem h1) h2 hn (fun n Fs hm => (hf n Fs hm).1) fun n Fs hm => (hf n Fs hm).2
      · cases h
    · cases h
theorem chkSplit_ok (hE : CEnvOK E) (hC : ∀ r e, C.get? r = some e → e ∈ Cl) : ∀ (a : CAlts) {Γ : Ctx} {B : RT} {t : LBTerm}
    {code : Code .pure} {x : FVarId} {bl : Block} {ctors : List (Name × List RT)}, Good Cl Γ → Scoped Γ t →
    chkSplit E C a Γ B t code x bl ctors = .ok () → ∀ n Fs, (n, Fs) ∈ ctors → ∃ d : AltD, AltOK E.T Cl Γ t n Fs d ∧
      CRel E.T E.L.toList Cl (altCtx Γ [] d.qs d.vs bl d.np Fs x d.ind d.ci) B t code
  | .nil, Γ, B, t, code, x, bl, ctors, hG, ht, h => by
    cases ctors with
    | nil => intro n Fs hm; cases hm
    | cons _ _ => cases h
  | .cons vs qs cc rest, Γ, B, t, code, x, bl, ctors, hG, ht, h => by
    cases ctors with
    | nil => cases h
    | cons c ctors =>
      obtain ⟨n, Fs⟩ := c
      simp only [chkSplit] at h
      split at h
      · rename_i ind ci np nf h1 h2
        obtain ⟨_, h3, h⟩ := ok_bind h
        obtain ⟨_, h4, h5⟩ := ok_bind h
        have h3 := need_ok h3
        simp only [Bool.and_eq_true, beq_iff_eq] at h3
        obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := h3
        intro n' Fs' hm
        rcases List.mem_cons.mp hm with e | hm
        · cases e
          exact ⟨⟨[], qs, vs, code, np, ind, ci⟩, alt_ok hE hG ht h1 h2 q1 q2 q3 q4,
            chk_ok hE hC cc (hG.alt q1) (ht.mono altCtx_vars) h4⟩
        · exact chkSplit_ok hE hC rest hG ht h5 n' Fs' hm
      · cases h
theorem chkAlts_ok (hE : CEnvOK E) (hC : ∀ r e, C.get? r = some e → e ∈ Cl) : ∀ (a : CAlts) {Γ : Ctx} {B : RT} {t : LBTerm}
    {c : Cases .pure} {bl : Block} {ctors : List (Name × List RT)}, Good Cl Γ → Scoped Γ t →
    chkAlts E C a Γ B t c bl ctors = .ok () → ∀ n Fs, (n, Fs) ∈ ctors → ∃ d : AltD,
      altFor c.alts.toList n = some (d.ps, d.code) ∧ (d.ps = [] ∨ d.ps = d.qs) ∧ AltOK E.T Cl Γ t n Fs d ∧
      CRel E.T E.L.toList Cl (altCtx Γ d.ps d.qs d.vs bl d.np Fs c.discr d.ind d.ci) B t d.code
  | .nil, Γ, B, t, c, bl, ctors, hG, ht, h => by
    cases ctors with
    | nil => intro n Fs hm; cases hm
    | cons _ _ => cases h
  | .cons vs qs cc rest, Γ, B, t, c, bl, ctors, hG, ht, h => by
    cases ctors with
    | nil => cases h
    | cons ct ctors =>
      obtain ⟨n, Fs⟩ := ct
      simp only [chkAlts] at h
      split at h
      · rename_i ps code ind ci np nf h0 h1 h2
        obtain ⟨_, h3, h⟩ := ok_bind h
        obtain ⟨_, h4, h5⟩ := ok_bind h
        have h3 := need_ok h3
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at h3
        obtain ⟨⟨⟨⟨q0, q1⟩, q2⟩, q3⟩, q4⟩ := h3
        intro n' Fs' hm
        rcases List.mem_cons.mp hm with e | hm
        · cases e
          exact ⟨⟨ps, qs, vs, code, np, ind, ci⟩, h0, q0, alt_ok hE hG ht h1 h2 q1 q2 q3 q4,
            chk_ok hE hC cc (hG.alt q1) (ht.mono altCtx_vars) h4⟩
        · exact chkAlts_ok hE hC rest hG ht h5 n' Fs' hm
      · cases h
end

end

end LcnfGen
