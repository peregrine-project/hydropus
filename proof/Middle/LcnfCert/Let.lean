import Middle.LcnfCert.Step
import LcnfProof.Init.CloRel

/-!
# `let` values

* `RelL`: lists of values related at a list of types; `args_sound`: the arguments of a call
* `vrt_arrs_app`: a function value on several arguments; `vrt_arrs_intro`: the converse, for a value that collects its
  arguments; `vrt_clo` and `vrt_fn`: the two instances, a closure and a global name
* **`letr_sound`**: an LCNF `let` value related to a term by `LetR` runs to a value related to the value of the term
-/

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof LcnfProof.KlSim LcnfProof.KlSim.UnwindP NaturalModel.Unwind
open LcnfProof.Init.CloRel (applyVal_append applyVal_nil_ok bindParams_split)

set_option linter.unusedVariables false
set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

/-! ## 1. Lists of related values -/

/-- Values related pointwise at a list of types. -/
inductive RelL (T : Tab) (σ : Nat → SemR) : List RT → List LBTerm → List Val → Prop
  | nil : RelL T σ [] [] []
  | cons {A : RT} {v : LBTerm} {w : Val} {As : List RT} {vs : List LBTerm} {ws : List Val} :
      VRT T σ A v w → RelL T σ As vs ws → RelL T σ (A :: As) (v :: vs) (w :: ws)

section
variable {T : Tab} {σ : Nat → SemR}

theorem relL_iff : ∀ {As : List RT} {vs : List LBTerm} {ws : List Val}, RelL T σ As vs ws ↔
    vs.length = As.length ∧ ws.length = As.length ∧
      ∀ (i : Nat) A v w, As[i]? = some A → vs[i]? = some v → ws[i]? = some w → VRT T σ A v w
  | [], vs, ws => by
    constructor
    · intro h; cases h; exact ⟨rfl, rfl, fun i A v w h => by simp at h⟩
    · rintro ⟨h1, h2, -⟩
      obtain rfl := List.length_eq_zero_iff.mp h1
      obtain rfl := List.length_eq_zero_iff.mp h2
      exact .nil
  | A :: As, vs, ws => by
    constructor
    · intro h
      cases h with
      | cons h1 h2 =>
        obtain ⟨e1, e2, h⟩ := relL_iff.mp h2
        refine ⟨by simp [e1], by simp [e2], fun i A v w hA hv hw => ?_⟩
        cases i with
        | zero => cases hA; cases hv; cases hw; exact h1
        | succ i => exact h i A v w hA hv hw
    · rintro ⟨h1, h2, h⟩
      cases vs with
      | nil => simp at h1
      | cons v vs =>
        cases ws with
        | nil => simp at h2
        | cons w ws =>
          exact .cons (h 0 A v w rfl rfl rfl) (relL_iff.mpr ⟨by simpa using h1, by simpa using h2,
            fun i A v w hA hv hw => h (i + 1) A v w hA hv hw⟩)

theorem RelL.len1 {As : List RT} {vs : List LBTerm} {ws : List Val} (h : RelL T σ As vs ws) : vs.length = As.length :=
  (relL_iff.mp h).1
theorem RelL.len2 {As : List RT} {vs : List LBTerm} {ws : List Val} (h : RelL T σ As vs ws) : ws.length = As.length :=
  (relL_iff.mp h).2.1

theorem RelL.append {As As' : List RT} {vs vs' : List LBTerm} {ws ws' : List Val} (h : RelL T σ As vs ws)
    (h' : RelL T σ As' vs' ws') : RelL T σ (As ++ As') (vs ++ vs') (ws ++ ws') := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact .cons h1 ih

theorem RelL.split {As' : List RT} : ∀ {As : List RT} {vs : List LBTerm} {ws : List Val}, RelL T σ (As ++ As') vs ws →
    ∃ v1 v2 w1 w2, vs = v1 ++ v2 ∧ ws = w1 ++ w2 ∧ RelL T σ As v1 w1 ∧ RelL T σ As' v2 w2
  | [], vs, ws, h => ⟨[], vs, [], ws, rfl, rfl, .nil, h⟩
  | A :: As, _, _, h => by
    cases h with
    | cons h1 h2 =>
      obtain ⟨v1, v2, w1, w2, rfl, rfl, h3, h4⟩ := RelL.split h2
      exact ⟨_ :: v1, v2, _ :: w1, w2, rfl, rfl, .cons h1 h3, h4⟩

theorem RelL.subst {τ : Nat → RT} (hτ : ∀ i k, τ i ≠ .self k) : ∀ {As : List RT} {vs : List LBTerm} {ws : List Val},
    RelL T σ (As.map (·.subst τ)) vs ws → RelL T (fun i => VRT T σ (τ i)) As vs ws
  | [], _, _, h => by cases h; exact .nil
  | A :: As, _, _, h => by
    cases h with
    | cons h1 h2 => exact .cons ((vrt_subst hτ A _ _).mp h1) (RelL.subst hτ h2)

theorem RelL.kval (hT : TabOK T) (hσ : ∀ i, Cand T (σ i)) {As : List RT} {vs : List LBTerm} {ws : List Val}
    (h : RelL T σ As vs ws) : ∀ v ∈ vs, KVal T v := by
  induction h with
  | nil => intro v hv; cases hv
  | cons h1 _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact vrt_val hT hσ _ _ _ h1
    · exact ih v hv

/-! ## 2. Arguments -/

variable {Γ : Ctx} {θ : List (FVarId × LBTerm)} {ρ : LcnfProof.Env} {Δ : List (FVarId × RT)}

/-- The environment and the substitution agree on `Δ`. -/
def EnvR (T : Tab) (σ : Nat → SemR) (Δ : List (FVarId × RT)) (θ : List (FVarId × LBTerm)) (ρ : LcnfProof.Env) : Prop :=
  ∀ x A, (x, A) ∈ Δ → ∃ v w, tfind θ x = some v ∧ ρ.find? x = some w ∧ VRT T σ A v w

theorem arg_sound (hT : TabOK T) (hθ : KInvG T Γ θ) (hΔ : EnvR T σ Δ θ ρ) {s : LBTerm} {a : Arg .pure} {A : RT}
    (h : ArgR T Δ Γ s a A) : ∃ w, argVal ρ a = .ok w ∧ VRT T σ A (fsub θ s) w := by
  cases h with
  | @fvar y A hy =>
    obtain ⟨v, w, h1, h2, h3⟩ := hΔ _ _ hy
    exact ⟨w, by simp [argVal, h2, Res.ofOption], by rw [fsub_fvar_of h1]; exact h3⟩
  | erased ha =>
    refine ⟨.erased, ?_, by simp only [VRT]; exact ⟨rfl, trivial⟩⟩
    cases a with
    | fvar y =>
      obtain ⟨v, w, h1, h2, h3⟩ := hΔ _ _ (ha y rfl)
      simp only [VRT] at h3
      simp [argVal, h2, Res.ofOption, h3.2]
    | _ => rfl
  | top hs ha =>
    have hv := vform_val hT hθ hs
    cases a with
    | fvar y =>
      obtain ⟨⟨_, A⟩, hm, rfl⟩ := List.mem_map.mp (ha y rfl)
      obtain ⟨v, w, h1, h2, h3⟩ := hΔ _ _ hm
      exact ⟨w, by simp [argVal, h2, Res.ofOption], by simp only [VRT]; exact hv⟩
    | erased => exact ⟨.erased, rfl, by simp only [VRT]; exact hv⟩
    | type e h => exact ⟨.erased, rfl, by simp only [VRT]; exact hv⟩

theorem args_sound (hT : TabOK T) (hθ : KInvG T Γ θ) (hΔ : EnvR T σ Δ θ ρ) {ss : List LBTerm} {as : List (Arg .pure)}
    {As : List RT} (h : ArgsR T Δ Γ ss as As) :
    ∃ ws, as.mapM (argVal ρ) = .ok ws ∧ RelL T σ As (ss.map (fsub θ)) ws := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons h1 _ ih =>
    obtain ⟨w, e1, r1⟩ := arg_sound hT hθ hΔ h1
    obtain ⟨ws, e2, r2⟩ := ih
    exact ⟨w :: ws, by simp only [List.mapM_cons, e1, e2, bind, Res.bind, pure], .cons r1 r2⟩

/-! ## 3. Functions -/

/-- If an application has a value, so has its function, and the application of that value. -/
theorem mkApps_value {f r : LBTerm} : ∀ (us : List LBTerm), LBEval defaultFlags T.lenv (mkApps f us) r →
    ∃ v, LBEval defaultFlags T.lenv f v ∧ LBEval defaultFlags T.lenv (mkApps v us) r := by
  intro us
  have ex : ∀ (us : List LBTerm) (f r : LBTerm), LBEval defaultFlags T.lenv (mkApps f us) r →
      ∃ v, LBEval defaultFlags T.lenv f v := by
    intro us
    induction us with
    | nil => intro f r h; exact ⟨r, h⟩
    | cons u us ih =>
      intro f r h
      obtain ⟨v, hv⟩ := ih (.app f u) r h
      exact (app_inv hv).1
  intro h
  obtain ⟨v, hv⟩ := ex us f r h
  exact ⟨v, hv, mkApps_congr (fun r hr => by rw [Test.LBEval.deterministic hr hv]; exact LBEval.idem hv) us r h⟩

/-- The value of an application of closed values. -/
theorem kval_mkApps (hT : TabOK T) {r : LBTerm} : ∀ (us : List LBTerm) {f : LBTerm}, KVal T f → (∀ u ∈ us, KVal T u) →
    LBEval defaultFlags T.lenv (mkApps f us) r → KVal T r
  | [], f, hf, _, h => by rw [hf.eq h]; exact hf
  | u :: us, f, hf, hu, h => by
    obtain ⟨v, h1, h2⟩ := mkApps_value (f := .app f u) us h
    exact kval_mkApps hT us (kval_app hT hf (hu u (.head _)) h1) (fun x hx => hu x (.tail _ hx)) h2

/-- **A function value on several arguments.** -/
theorem vrt_arrs_app {A : RT} : ∀ {As : List RT} {us : List LBTerm} {ws : List Val} {f r : LBTerm} {w : Val},
    VRT T σ (arrs As A) f w → KVal T f → RelL T σ As us ws → LBEval defaultFlags T.lenv (mkApps f us) r →
    ∃ n r', applyVal T.P n w ws = .ok r' ∧ VRT T σ A r r'
  | [], _, _, f, r, w, hf, hk, h, hr => by
    cases h
    rw [hk.eq hr]
    exact ⟨1, w, rfl, hf⟩
  | B :: As, _, _, f, r, w, hf, hk, h, hr => by
    cases h with
    | @cons _ u u' _ us ws h1 h2 =>
      obtain ⟨g, h3, h4⟩ := mkApps_value (f := .app f u) us hr
      change VRT T σ (.arr B (arrs As A)) f w at hf
      simp only [VRT] at hf
      obtain ⟨n, g', h5, h6⟩ := hf.2 u u' h1 g h3
      have hg : KVal T g → ∃ n r', applyVal T.P n g' ws = .ok r' ∧ VRT T σ A r r' :=
        fun hg => vrt_arrs_app h6 hg h2 h4
      -- `g` is a value; that it is closed is needed only if there are no more arguments
      cases h2 with
      | nil =>
        have : r = g := Test.LBEval.deterministic h4 (LBEval.idem h3)
        subst this
        exact ⟨n, g', h5, h6⟩
      | @cons B' _ _ As' _ _ h7 h8 =>
        have hkg : KVal T g := by
          change VRT T σ (.arr B' (arrs As' A)) g g' at h6
          simp only [VRT] at h6; exact h6.1
        obtain ⟨m, r', h9, h10⟩ := hg hkg
        obtain ⟨k, hk⟩ := applyVal_append n h5 h9
        exact ⟨k, r', hk, h10⟩

/-- **A function type from a value `W` that collects its arguments.** -/
theorem vrt_arrs_intro (hT : TabOK T) (hσ : ∀ i, Cand T (σ i)) {A : RT} {As : List RT} {f : LBTerm} {W : List Val → Val}
    (hf : KVal T f)
    (hstep : ∀ ws u, ws.length + 1 < As.length → ∃ n, applyVal T.P n (W ws) (u :: []) = .ok (W (ws ++ u :: [])))
    (hlast : ∀ vs ws u, RelL T σ As vs (ws ++ u :: []) → ∀ r, LBEval defaultFlags T.lenv (mkApps f vs) r →
      ∃ n r', applyVal T.P n (W ws) (u :: []) = .ok r' ∧ VRT T σ A r r')
    (hne : As ≠ []) : VRT T σ (arrs As A) f (W []) := by
  suffices key : ∀ (A2 A1 : List RT) (vs : List LBTerm) (ws : List Val) (g : LBTerm), As = A1 ++ A2 → A2 ≠ [] →
      RelL T σ A1 vs ws → LBEval defaultFlags T.lenv (mkApps f vs) g → KVal T g → VRT T σ (arrs A2 A) g (W ws) from
    key As [] [] [] f rfl hne .nil hf.2.2 hf
  intro A2
  induction A2 with
  | nil => intro _ _ _ _ _ h; exact absurd rfl h
  | cons B A2 ih =>
    intro A1 vs ws g hAs _ hrel hg hkg
    change VRT T σ (.arr B (arrs A2 A)) g (W ws)
    simp only [VRT]
    refine ⟨hkg, fun x u hx r hr => ?_⟩
    have hrel' := hrel.append (.cons hx .nil)
    have hev : LBEval defaultFlags T.lenv (mkApps f (vs ++ x :: [])) r := by
      rw [mkApps_snoc]
      exact mkApps_congr (fun r hr => by rw [hkg.eq hr]; exact hg) (x :: []) r hr
    cases A2 with
    | nil => subst hAs; exact hlast _ _ _ hrel' r hev
    | cons B' A2 =>
      obtain ⟨n, hn⟩ := hstep ws u (by rw [hrel.len2, hAs]; simp)
      exact ⟨n, _, hn, ih _ _ _ r (by rw [hAs]; simp) (by simp) hrel' hev
        (kval_app hT hkg (vrt_val hT hσ _ _ _ hx) hr)⟩

theorem applyVal_nil {P : Prog} (v : Val) : applyVal P 1 v [] = .ok v := rfl

/-- **A closure has a function type** when its body computes the application of the λ□ value. -/
theorem vrt_clo (hT : TabOK T) (hσ : ∀ i, Cand T (σ i)) {A : RT} {As : List RT} {f : LBTerm} {ps : List FVarId}
    {body : Code .pure} (hf : KVal T f) (hl : As.length = ps.length) (hne : ps ≠ [])
    (hb : ∀ vs ws, RelL T σ As vs ws → ∀ r, LBEval defaultFlags T.lenv (mkApps f vs) r →
      ∃ n r', evalCode T.P n (bindParams ρ ps ws) body = .ok r' ∧ VRT T σ A r r') :
    VRT T σ (arrs As A) f (.clo ρ ps body) := by
  refine vrt_arrs_intro (W := fun ws => .clo (bindParams ρ (ps.take ws.length) ws) (ps.drop ws.length) body) hT hσ hf
    ?_ ?_ (fun e => hne (List.length_eq_zero_iff.mp (by rw [← hl, e]; rfl)))
  · intro ws u h
    refine ⟨1, ?_⟩
    have h1 : (u :: [] : List Val).length < (ps.drop ws.length).length := by simp; omega
    simp only [applyVal]
    rw [ite_eq_left h1]
    congr 2
    · rw [List.length_append]
      have e1 : ps.take (ws.length + (u :: [] : List Val).length) =
          ps.take ws.length ++ (ps.drop ws.length).take (u :: [] : List Val).length := List.take_add
      rw [e1]
      simp only [bindParams]
      rw [List.zip_append (by simp; omega), List.reverse_append, List.append_assoc]
    · rw [List.drop_drop, List.length_append]
  · intro vs ws u hrel r hr
    obtain ⟨n, r', h1, h2⟩ := hb _ _ hrel r hr
    have hlen : ws.length + 1 = ps.length := by have := hrel.len2; simp at this; omega
    refine ⟨n + 2, r', ?_, h2⟩
    have h3 : ¬ (u :: [] : List Val).length < (ps.drop ws.length).length := by simp; omega
    simp only [applyVal]
    rw [ite_eq_right h3]
    have h4 : (ps.drop ws.length).length = 1 := by simp; omega
    have h5 : bindParams (bindParams ρ (ps.take ws.length) ws) (ps.drop ws.length) (u :: []) = bindParams ρ ps (ws ++ u :: []) :=
      bindParams_split ρ ps ws _ (by omega)
    rw [h4]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    rw [h5, evalCode_mono h1 (Nat.le_succ n)]
    rfl

/-- The application of a global name in two parts. -/
theorem applyVal_fn_split {P : Prog} {g : Name} {N : Nat} (ha : ArityOf P g N) {ws : List Val} {u r : Val}
    (hl : ws.length + 1 = N) {n : Nat} (h : applyVal P n (.fn g []) (ws ++ u :: []) = .ok r) :
    applyVal P n (.fn g ws) (u :: []) = .ok r := by
  cases n with
  | zero => simp [applyVal] at h
  | succ n =>
    have e : ∃ y ys, ws ++ u :: [] = y :: ys := by cases ws <;> simp
    obtain ⟨y, ys, e⟩ := e
    rw [e] at h
    simp only [applyVal, List.nil_append, e] at h ⊢
    exact h

theorem applyVal_fn_more {P : Prog} {g : Name} {N : Nat} (ha : ArityOf P g N) {ws : List Val} {u : Val}
    (hl : ws.length + 1 < N) : applyVal P 1 (.fn g ws) (u :: []) = .ok (.fn g (ws ++ u :: [])) := by
  obtain ⟨-, ⟨d, body, h1, h2, h3⟩ | ⟨h1, f, h2⟩⟩ := ha
  · simp only [applyVal, h1, h2]
    rw [ite_eq_left (by simp; omega)]
  · simp only [applyVal, h1, h2]
    rw [ite_eq_left (by simp; omega)]

/-- With parameters, a call is the application of the name. -/
theorem constApp_fn {P : Prog} {g : Name} {N : Nat} (ha : ArityOf P g N) (hN : N ≠ 0) (n : Nat) (ws : List Val) :
    Keq.constApp P n g ws = applyVal P n (.fn g []) ws := by
  obtain ⟨h0, ⟨d, body, h1, h2, h3⟩ | ⟨h1, f, h2⟩⟩ := ha
  · have : d.params.isEmpty = false := by
      rw [Array.isEmpty_eq_false_iff, ← Array.size_pos_iff]; omega
    simp [Keq.constApp, h0, h1, h2, this]
  · simp [Keq.constApp, h0, h1]

theorem applyVal_fn_part {P : Prog} {g : Name} {N : Nat} (ha : ArityOf P g N) {ws : List Val} (hl : ws.length < N) :
    applyVal P 1 (.fn g []) ws = .ok (.fn g ws) := by
  cases ws with
  | nil => rfl
  | cons w ws =>
    obtain ⟨-, ⟨d, body, h1, h2, h3⟩ | ⟨h1, f, h2⟩⟩ := ha
    · simp only [applyVal, h1, h2, List.nil_append]
      rw [ite_eq_left (by omega)]
    · simp only [applyVal, h1, h2, List.nil_append]
      rw [ite_eq_left (by omega)]

/-- **A partial application of a global name has a function type** when the full call computes the application of the λ□
value. -/
theorem vrt_fn (hT : TabOK T) (hσ : ∀ i, Cand T (σ i)) {A : RT} {As : List RT} {f : LBTerm} {g : Name} {us : List Val}
    {N : Nat} (ha : ArityOf T.P g N) (hf : KVal T f) (hl : us.length + As.length = N) (hne : As ≠ [])
    (hb : ∀ vs ws, RelL T σ As vs ws → ∀ r, LBEval defaultFlags T.lenv (mkApps f vs) r →
      ∃ n r', Keq.constApp T.P n g (us ++ ws) = .ok r' ∧ VRT T σ A r r') :
    VRT T σ (arrs As A) f (.fn g us) := by
  have hpos : 0 < As.length := List.length_pos_iff.mpr hne
  have key := vrt_arrs_intro (W := fun ws => .fn g (us ++ ws)) hT hσ (A := A) (As := As) hf ?_ ?_ hne
  · simpa using key
  · intro ws u h
    refine ⟨1, ?_⟩
    show applyVal T.P 1 (.fn g (us ++ ws)) (u :: []) = .ok (.fn g (us ++ (ws ++ u :: [])))
    rw [applyVal_fn_more ha (by simp; omega), List.append_assoc]
  · intro vs ws u hrel r hr
    obtain ⟨n, r', h1, h2⟩ := hb _ _ hrel r hr
    have hlen : ws.length + 1 = As.length := by have := hrel.len2; simpa using this
    rw [constApp_fn ha (by omega), ← List.append_assoc] at h1
    exact ⟨n, r', applyVal_fn_split ha (by simp; omega) h1, h2⟩

/-- A call with more arguments. -/
theorem constApp_append {P : Prog} {g : Name} {n m : Nat} {ws ws' : List Val} {w r : Val} (hg : ws' = [] ∨ P.ctor? g = none)
    (h1 : Keq.constApp P n g ws = .ok w) (h2 : applyVal P m w ws' = .ok r) : ∃ k, Keq.constApp P k g (ws ++ ws') = .ok r := by
  rcases hg with rfl | hg
  · rw [applyVal_nil_ok h2]; exact ⟨n, by simpa using h1⟩
  · simp only [Keq.constApp, hg] at h1 ⊢
    cases hd : P.decl? g with
    | none => simp only [hd] at h1 ⊢; exact applyVal_append n h1 h2
    | some d =>
      simp only [hd] at h1 ⊢
      cases hv : d.value with
      | extern _ => simp [hv] at h1
      | code body =>
        simp only [hv] at h1 ⊢
        by_cases he : d.params.isEmpty
        · simp only [he, ite_true] at h1 ⊢
          rcases hb : evalCode P n [] body with v | _ | _
          · rw [hb] at h1
            obtain ⟨k, hk⟩ := applyVal_append n h1 h2
            refine ⟨max n k, ?_⟩
            rw [evalCode_mono hb (Nat.le_max_left n k)]
            exact applyVal_mono hk (Nat.le_max_right n k)
          · rw [hb] at h1; cases h1
          · rw [hb] at h1; cases h1
        · simp only [he, Bool.false_eq_true, ite_false] at h1 ⊢
          exact applyVal_append n h1 h2

/-! ## 4. New names -/

/-- Bindings of names that are not in the term do not matter. -/
theorem fsub_new {θn : List (FVarId × LBTerm)} {t : LBTerm} (h : ∀ x ∈ θn.map (·.1), hasFVar x t = false) :
    fsub (θn ++ θ) t = fsub θ t :=
  fsub_congr fun x hx => by
    rw [tfind_eq, afind_append_of_not]
    · rfl
    · intro hm; rw [h x hm] at hx; cases hx

theorem map_fst_zip_sub {α : Type} {ps : List FVarId} {vs : List α} {x : FVarId} (h : x ∈ (ps.zip vs).map (·.1)) : x ∈ ps := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  exact (List.of_mem_zip hq).1

/-- **Substitution of parameters under new names**: a new name may be a parameter. -/
theorem fsub_zip_new {θn : List (FVarId × LBTerm)} {ps : List FVarId} {vs : List LBTerm} (hl : ps.length = vs.length)
    {t : LBTerm} (h : ∀ x ∈ θn.map (·.1), hasFVar x t = false ∨ x ∈ ps) :
    fsub (ps.zip vs ++ (θn ++ θ)) t = fsub (ps.zip vs ++ θ) t :=
  fsub_congr fun x hx => by
    rw [tfind_append, tfind_append (ps.zip vs) θ]
    by_cases hp : x ∈ ps
    · obtain ⟨a, -, e⟩ := tfind_zip_some hl hp
      rw [e]; rfl
    · congr 1
      rw [tfind_eq, afind_append_of_not]
      · rfl
      · intro hm
        rcases h x hm with h | h
        · rw [h] at hx; cases hx
        · exact hp h

/-- **New names keep the entries.** -/
theorem entOK_new {θn : List (FVarId × LBTerm)} {e : Ent} (h : ∀ x ∈ θn.map (·.1), hasFVar x e.t = false ∨ x ∈ e.ps)
    (hE : EntOK T θ e) : EntOK T (θn ++ θ) e := by
  intro σ hσ vs ws h1 h2 h3 h4 r hr
  rw [fsub_zip_new h1.symm h] at hr
  exact hE σ hσ vs ws h1 h2 h3 h4 r hr

/-- The parameters of a list of variables, substituted. -/
theorem map_fvar_zip {ps : List FVarId} {vs : List LBTerm} (hnd : ps.Nodup) (hl : ps.length = vs.length)
    (θ : List (FVarId × LBTerm)) : (ps.map LBTerm.fvar).map (fsub (ps.zip vs ++ θ)) = vs := by
  induction ps generalizing vs with
  | nil => cases vs with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons p ps ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp hnd
      simp only [List.zip_cons_cons, List.map_cons, List.cons_append]
      congr 1
      · exact fsub_here p v _
      · refine Eq.trans ?_ (ih h2 (by simpa using hl))
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun q hq => fsub_cons_not ?_ _
        simp only [hasFVar]
        cases hb : (p == q)
        · rfl
        · rw [← (fv_beq_iff p q).mp hb] at hq; exact absurd hq h1

/-- **New parameters keep the invariant of the λ□ side.** -/
theorem kinv_pars (hT : TabOK T) (hσ : ∀ i, Cand T (σ i)) (hθ : KInvG T Γ θ) {ps : List FVarId} {As : List RT}
    {vs : List LBTerm} {ws : List Val} (hl : As.length = ps.length) (hrel : RelL T σ As vs ws) (hnd : ps.Nodup)
    (hp : ∀ p ∈ ps, p ∉ Γ.vars ∧ ∀ e ∈ Γ.K, hasFVar p e.2 = false) : KInvG T (Γ.pars ps As) (ps.zip vs ++ θ) := by
  have hlv : ps.length = vs.length := by rw [hrel.len1, hl]
  have old : ∀ x, x ∉ ps → tfind (ps.zip vs ++ θ) x = tfind θ x := fun x hx => by
    rw [tfind_append, tfind_zip_none hx]; rfl
  have notin : ∀ x, x ∈ Γ.vars → x ∉ ps := fun x hx hm => (hp x hm).1 hx
  refine ⟨fun x v hx => ?_, fun x hx => ?_, fun x s hx => ?_, fun x hx => ?_⟩
  · by_cases hm : x ∈ ps
    · obtain ⟨a, ha, e⟩ := tfind_zip_some hlv hm
      rw [tfind_append, e] at hx
      cases hx
      exact hrel.kval hT hσ v ha
    · rw [old x hm] at hx; exact hθ.vals x v hx
  · by_cases hm : x ∈ ps
    · obtain ⟨a, ha, e⟩ := tfind_zip_some hlv hm
      rw [tfind_append, e]; rfl
    · rw [old x hm]
      refine hθ.dom x ?_
      simp only [Ctx.vars, Ctx.all, Ctx.pars, List.map_append, List.mem_append] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact absurd (map_fst_zip_sub hx) hm
      · exact .inl (.inl hx)
      · exact .inl (.inr hx)
      · exact .inr hx
  · obtain ⟨v, h1, h2⟩ := hθ.eqs x s hx
    refine ⟨v, by rw [old x (notin x (mem_vars_of_K hx))]; exact h1, ?_⟩
    rw [fsub_new fun y hy => (hp y (map_fst_zip_sub hy)).2 _ hx]; exact h2
  · rcases List.mem_append.mp (show (x, RT.nat) ∈ (ps.zip As ++ Γ.D) ++ Γ.V from hx) with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨i, hi⟩ := List.getElem?_of_mem h
        obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hi
        obtain ⟨-, e2, hr⟩ := relL_iff.mp hrel
        have hlt := (List.getElem?_eq_some_iff.mp h1).1
        obtain ⟨w, hw⟩ : ∃ w, ws[i]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have hv : vs[i]? = some vs[i] := List.getElem?_eq_getElem (by omega)
        have h3 := hr i _ _ _ h2 hv hw
        simp only [VRT] at h3
        obtain ⟨n, hn, -⟩ := h3
        refine ⟨n, ?_⟩
        rw [← hn, tfind_eq]
        refine afind_append_of_some (afind_of_mem (by rw [List.map_fst_zip (by omega)]; exact hnd) ?_)
        exact List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.mpr ⟨h1, hv⟩)
      · have hx' : (x, RT.nat) ∈ Γ.all := List.mem_append_left _ h
        obtain ⟨n, hn⟩ := hθ.nats x hx'
        exact ⟨n, by rw [old x (notin x (mem_vars_of_all hx'))]; exact hn⟩
    · have hx' : (x, RT.nat) ∈ Γ.all := List.mem_append_right _ h
      obtain ⟨n, hn⟩ := hθ.nats x hx'
      exact ⟨n, by rw [old x (notin x (mem_vars_of_all hx'))]; exact hn⟩

/-! ## 5. `let` values -/

/-- The free variables of a `VForm` are in scope. -/
theorem vform_scope {s : LBTerm} (h : VForm T Γ s) {x : FVarId} (hx : x ∉ Γ.vars) : hasFVar x s = false := by
  induction h with
  | @fvar y hy =>
    simp only [hasFVar]
    cases hb : (x == y)
    · rfl
    · rw [← (fv_beq_iff x y).mp hb] at hy; exact absurd hy hx
  | box => rfl
  | lambda hs =>
    cases hb : hasFVar x (.lambda _ _)
    · rfl
    · exact absurd (hs.2 x hb) hx
  | fix hs =>
    cases hb : hasFVar x (.fix _ _)
    · rfl
    · exact absurd (hs.2 x hb) hx
  | ctor _ _ _ ih => exact nofv_mkApps.mpr ⟨rfl, fun a ha => ih a ha⟩

theorem argsR_new (hsub : ∀ p ∈ Δ, p ∈ Γ.all) {ss : List LBTerm} {as : List (Arg .pure)} {As : List RT}
    (h : ArgsR T Δ Γ ss as As) {x : FVarId} (hx : x ∉ Γ.vars) : ∀ s ∈ ss, hasFVar x s = false := by
  induction h with
  | nil => intro s hs; cases hs
  | cons h1 _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · cases h1 with
      | fvar hy => exact vform_scope (T := T) (.fvar (mem_vars_of_all (hsub _ hy))) hx
      | erased => rfl
      | top hv => exact vform_scope hv hx
    · exact ih s hs

/-- The precondition at the values of the arguments. -/
theorem preR_sound (hT : TabOK T) {L : List Lem} (hL : ∀ l ∈ L, LemOK T l) (hθ : KInvG T Γ θ) {t r : LBTerm} {e : Ent}
    (he : PreScoped e) {as : List LBTerm} (hl : as.length = e.ps.length) (h : PreR T L Γ t e as)
    (hr : LBEval defaultFlags T.lenv (fsub θ t) r) : PreV T e (as.map (fsub θ)) := by
  intro p hp
  obtain ⟨h1, h2⟩ := h p hp
  obtain ⟨s1, s2⟩ := he p hp
  obtain ⟨v, hv⟩ := evals_sound hT hL h1 hθ hr
  have hv' := kstep_sound hT hL h2 hθ hv
  have hl' : e.ps.length = (as.map (fsub θ)).length := by simp [hl]
  rw [fsub_zip, fsub_zip_scoped hl' s1.2] at hv
  rw [fsub_zip, fsub_zip_scoped hl' s2.2] at hv'
  exact ⟨v, hv, hv'⟩

/-- `EntOK` with related lists. -/
theorem EntOK.rel {e : Ent} (h : EntOK T θ e) (hσ : ∀ i, Cand T (σ i)) (hl : e.As.length = e.ps.length) {vs : List LBTerm}
    {ws : List Val} (hrel : RelL T σ e.As vs ws) (hp : PreV T e vs) {r : LBTerm}
    (hr : LBEval defaultFlags T.lenv (fsub (e.ps.zip vs ++ θ) e.t) r) :
    ∃ n w, Keq.constApp T.P n e.g ws = .ok w ∧ VRT T σ e.B r w := by
  obtain ⟨h1, h2, h3⟩ := relL_iff.mp hrel
  exact h σ hσ vs ws (by omega) (by omega) h3 hp r hr

/-- **`LetR.pap`**: a partial application. -/
theorem pap_case (hT : TabOK T) {L : List Lem} (hL : ∀ l ∈ L, LemOK T l) {C : List Ent} (hσ : ∀ i, Cand T (σ i))
    (hC : ∀ e ∈ C, EntOK T θ e) (hθ : KInvG T Γ θ) {t s : LBTerm} (hs : Scoped Γ s) {e : Ent} {τ : Nat → RT}
    {qs : List FVarId} {as : List LBTerm} {us : List Val} (he : e ∈ C) (hpre : e.pre = [])
    (har : ArityOf T.P e.g e.ps.length) (hτ : ∀ i j, τ i ≠ .self j) (hl : as.length + qs.length = e.ps.length)
    (hlA : e.As.length = e.ps.length) (hne : qs ≠ []) (hnd : qs.Nodup)
    (hq : ∀ q ∈ qs, Fresh C Γ t q ∧ hasFVar q s = false)
    (hrel : RelL T σ ((e.As.take as.length).map (·.subst τ)) (as.map (fsub θ)) us)
    (hK : KStep T L (Γ.pars qs ((e.As.drop as.length).map (·.subst τ))) (mkApps s (qs.map .fvar))
        (fsub (e.ps.zip (as ++ qs.map .fvar)) e.t))
    {v : LBTerm}
    (hnew : ∀ vs' : List LBTerm, (as.map (fsub (qs.zip vs' ++ θ))) = as.map (fsub θ))
    (hv : LBEval defaultFlags T.lenv (fsub θ s) v) :
    VRT T σ (arrs ((e.As.drop as.length).map (·.subst τ)) (e.B.subst τ)) v (.fn e.g us) := by
  have hqpos : 0 < qs.length := List.length_pos_iff.mpr hne
  have hld : ((e.As.drop as.length).map (·.subst τ)).length = qs.length := by simp; omega
  have hu : us.length = as.length := by rw [hrel.len2]; simp; omega
  refine vrt_fn hT hσ har (scoped_val hT hθ hs hv) (by omega) (fun h => by rw [h] at hld; simp at hld; omega) ?_
  intro vs ws h r hr
  have hlv : qs.length = vs.length := by rw [h.len1, hld]
  have hθ' := kinv_pars hT hσ hθ hld h hnd fun p hp => ⟨(hq p hp).1.1, (hq p hp).1.2.2.2.1⟩
  have e1 : fsub (qs.zip vs ++ θ) (mkApps s (qs.map .fvar)) = mkApps (fsub θ s) vs := by
    rw [fsub_mkApps, map_fvar_zip hnd hlv, fsub_new fun x hx => (hq x (map_fst_zip_sub hx)).2]
  have h1 : LBEval defaultFlags T.lenv (fsub (qs.zip vs ++ θ) (mkApps s (qs.map .fvar))) r := by
    rw [e1]
    exact mkApps_congr (fun r hr => by rw [(scoped_val hT hθ hs hv).eq hr]; exact hv) vs r hr
  have h2 := kstep_sound hT hL hK hθ' h1
  rw [fsub_zip, List.map_append, hnew, map_fvar_zip hnd hlv,
    fsub_zip_new (by simp; omega) fun x hx => (hq x (map_fst_zip_sub hx)).1.2.2.2.2.2 e he] at h2
  have h3 : RelL T (fun i => VRT T σ (τ i)) e.As (as.map (fsub θ) ++ vs) (us ++ ws) := by
    refine RelL.subst hτ ?_
    have := hrel.append h
    rwa [← List.map_append, List.take_append_drop] at this
  obtain ⟨n, w, h4, h5⟩ := (hC e he).rel (fun i => vrt_cand hT hσ (τ i)) hlA h3 (by intro p hp; rw [hpre] at hp; cases hp) h2
  exact ⟨n, w, h4, (vrt_subst hτ _ _ _).mpr h5⟩

/-- **A `let` value**: when `t` has a value, `s` has one, and `lv` runs to a related value.

Without `hsub` the statement is false (`letr_unsub_false` below): a new parameter of `pap` may then be a name of `Δ` that is
not in scope. -/
theorem letr_sound (hT : TabOK T) {L : List Lem} (hL : ∀ l ∈ L, LemOK T l) {C : List Ent}
    (hCs : ∀ e ∈ C, PreScoped e) (hsub : ∀ p ∈ Δ, p ∈ Γ.all) {t s : LBTerm} {lv : LetValue .pure} {A : RT}
    (h : LetR T L C Δ Γ t lv A s) (hs : Scoped Γ s) (hσ : ∀ i, Cand T (σ i))
    (hC : ∀ e ∈ C, EntOK T θ e) (hθ : KInvG T Γ θ) (hΔ : EnvR T σ Δ θ ρ) {r : LBTerm}
    (hr : LBEval defaultFlags T.lenv (fsub θ t) r) :
    ∃ v, LBEval defaultFlags T.lenv (fsub θ s) v ∧ ∃ n w, evalLet T.P n ρ lv = .ok w ∧ VRT T σ A v w := by
  cases h with
  | @lit n =>
    rw [fsub_numL]
    exact ⟨_, (kval_numL hT n).2.2, 1, .nat n, rfl, by simp only [VRT]; exact ⟨n, rfl, rfl⟩⟩
  | @litE n _ h1 h2 h3 =>
    exact ⟨LM.Init.numL T.iid n, by rw [fsub_noFV h2]; exact h3, 1, .nat n, rfl, by simp only [VRT]; exact ⟨n, rfl, rfl⟩⟩
  | erased => exact ⟨.box, .atom rfl, 1, .erased, rfl, by simp [VRT]⟩
  | zero =>
    refine ⟨_, (kval_numL hT 0).2.2, 2, .nat 0, ?_, by simp only [VRT]; exact ⟨0, rfl, rfl⟩⟩
    rw [Keq.evalLet_const]
    have : argVals ρ #[] = .ok [] := rfl
    rw [this]
    have hz : T.P.ctor? ``Nat.zero = some (0, 0) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hz, -⟩ := hT.nat
      exact hz
    simp [Res.bind, Keq.constApp, hz, mkCtor]
  | @ctor us name args as bl j np nf c cs Fs ind m i cd h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hA =>
    obtain ⟨ws, e1, hrel⟩ := args_sound hT hθ hΔ hA
    have hl1 := hrel.len1
    have hl2 := hrel.len2
    simp only [List.length_map] at hl1 hl2
    have hk : KVal T (mkApps (.construct ind c []) (as.map (fsub θ))) :=
      kval_ctor h9 (by rw [List.length_map]; omega) (hrel.kval hT hσ)
    refine ⟨mkApps (.construct ind c []) (as.map (fsub θ)), by rw [fsub_mkApps]; exact hk.2.2, 1, .ctor name ws, ?_, ?_⟩
    · rw [Keq.evalLet_const]
      have : argVals ρ args = .ok ws := e1
      rw [this]
      simp [Res.bind, Keq.constApp, h7, hl2, h8, mkCtor, h5, h6]
    · refine vrt_mu.mpr ⟨name, Fs, ind, c, np, nf, _, ws, ⟨⟨cs, h1, h2⟩, h3, h4, h5, h6, h7, h8, m, i, cd, h9, h10, h11, h12⟩,
        rfl, rfl, by simp [hl1], hl2, fun k A a u hA ha hu => ?_⟩
      exact (relL_iff.mp hrel).2.2 k _ a u (by rw [List.getElem?_map, hA]; rfl) ha hu
  | @call us args as as' e τ As' A he hτ hl hlA hB hg hA hev hp =>
    obtain ⟨ws, e1, hrel⟩ := args_sound hT hθ hΔ hA
    rw [List.map_append] at hrel
    obtain ⟨v1, v2, w1, w2, e2, rfl, r1, r2⟩ := hrel.split
    have hlen1 : (as.map (fsub θ)).length = v1.length := by rw [r1.len1]; simp; omega
    obtain ⟨rfl, rfl⟩ := List.append_inj e2 hlen1
    obtain ⟨v, hv⟩ := evals_sound hT hL hev hθ hr
    refine ⟨v, hv, ?_⟩
    rw [fsub_mkApps, fsub_zip] at hv
    obtain ⟨f, hf, hfv⟩ := mkApps_value _ hv
    obtain ⟨n, w, h1, h2⟩ := (hC e he).rel (fun i => vrt_cand hT hσ (τ i)) hlA (r1.subst hτ)
      (preR_sound hT hL hθ (hCs e he) hl hp hr) hf
    have h3 := (vrt_subst hτ _ _ _).mpr h2
    have hkf := vrt_val hT hσ _ _ _ h3
    rw [hB] at h3
    obtain ⟨m, r', h4, h5⟩ := vrt_arrs_app h3 hkf r2 hfv
    have hg' : w2 = [] ∨ T.P.ctor? e.g = none := by
      rcases hg with rfl | hg
      · have h6 := r2.len1
        have h7 := r2.len2
        simp only [List.map_nil, List.length_nil] at h6
        exact .inl (List.length_eq_zero_iff.mp (by omega))
      · exact .inr hg
    obtain ⟨k, hk⟩ := constApp_append hg' h1 h4
    refine ⟨k + 1, r', ?_, h5⟩
    rw [Keq.evalLet_const]
    have : argVals ρ args = .ok (w1 ++ w2) := e1
    rw [this]; exact hk
  | @pap us args as s e τ qs he hpre har hτ hl hlA hne hnd hq hA hev hK =>
    obtain ⟨ws, e1, hrel⟩ := args_sound hT hθ hΔ hA
    obtain ⟨v, hv⟩ := evals_sound hT hL hev hθ hr
    have hlt : ws.length < e.ps.length := by
      have h1 := hrel.len1
      have h2 := hrel.len2
      have := List.length_pos_iff.mpr hne
      simp only [List.length_map] at h1 h2
      omega
    refine ⟨v, hv, 2, .fn e.g ws, ?_, ?_⟩
    · rw [Keq.evalLet_const]
      have : argVals ρ args = .ok ws := e1
      rw [this]
      simp only [Res.bind]
      rw [constApp_fn har (by omega)]; exact applyVal_fn_part har hlt
    · refine pap_case hT hL hσ hC hθ hs he hpre har hτ hl hlA hne hnd hq hrel hK (fun vs' => ?_) hv
      -- the arguments are scoped in `Γ`, the names `qs` are new
      refine List.map_congr_left fun a ha => fsub_new fun x hx => ?_
      have hx' := (hq x (map_fst_zip_sub hx)).1.1
      exact argsR_new hsub hA hx' a ha
  | @app f args as As A hf hA hev =>
    obtain ⟨ws, e1, hrel⟩ := args_sound hT hθ hΔ hA
    obtain ⟨v, hv⟩ := evals_sound hT hL hev hθ hr
    refine ⟨v, hv, ?_⟩
    obtain ⟨g, w, h1, h2, h3⟩ := hΔ _ _ hf
    rw [fsub_mkApps, fsub_fvar_of h1] at hv
    obtain ⟨n, r', h4, h5⟩ := vrt_arrs_app h3 (vrt_val hT hσ _ _ _ h3) hrel hv
    refine ⟨n + 1, r', ?_, h5⟩
    have : argVals ρ args = .ok ws := e1
    simp only [evalLet, this, h2, bind, Res.bind]
    exact h4
  | @proj tn name i j np nf y hp bl Fs F ind hy hj hF hcn hu hct hl =>
    obtain ⟨v, w, h1, h2, h3⟩ := hΔ _ _ hy
    obtain ⟨name', Fs', ind', c, np', nf', args, ws, hc, rfl, rfl, l1, l2, hall⟩ := vrt_mu.mp h3
    have hk := vrt_val hT hσ _ _ _ h3
    obtain ⟨⟨cs, hj', hm⟩, -, hcn', -, -, hct', hlen, m, id, cd, hlook, m1, m2, m3⟩ := hc
    rw [hj] at hj'
    cases hj'
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨rfl, rfl⟩ := hu _ _ hcn'
    rw [hct] at hct'
    cases hct'
    have hi := (List.getElem?_eq_some_iff.mp hF).1
    have ha : args[np + i]? = some args[np + i] := List.getElem?_eq_getElem (by omega)
    have hw : ws[np + i]? = some ws[np + i] := List.getElem?_eq_getElem (by omega)
    refine ⟨args[np + i], ?_, 1, ws[np + i], ?_, hall _ _ _ _ hF ha hw⟩
    · rw [fsub_proj, fsub_fvar_of h1]
      refine .proj (cdecl := cd) rfl hk.2.2 ?_ ?_ ha (kval_args hk _ (List.mem_of_getElem? ha)).2.2
      · simp [ctorIsPropParsDecl, hlook, m1, m3]
      · simp only; omega
    · simp only [evalLet, h2, hct, hw, Res.ofOption]
  | @tag us args a y bl j np ctors ind ci brs hargs ha hy hj hc =>
    obtain ⟨v, w, h1, h2, h3⟩ := hΔ _ _ hy
    have hk := vrt_val hT hσ _ _ _ h3
    obtain ⟨u, hu⟩ : ∃ u, argVal ρ a = .ok u := by
      cases a with
      | fvar x =>
        obtain ⟨⟨_, A⟩, hm, rfl⟩ := List.mem_map.mp (ha x rfl)
        obtain ⟨v, w, _, h2, _⟩ := hΔ _ _ hm
        exact ⟨w, by simp [argVal, h2, Res.ofOption]⟩
      | erased => exact ⟨_, rfl⟩
      | type e h => exact ⟨_, rfl⟩
    simp only [VRT] at h3
    obtain ⟨n, i, h4, h5⟩ := tag_case (us := us) hT hj hc h1 h2 hu h3 hk.2.2 hargs
    exact ⟨_, h4, n, _, h5, by simp only [VRT]; exact ⟨i, rfl, rfl⟩⟩

end

/-! ## 6. The statement without `hsub` -/

section Unsub

/-- The table of `table_old_false` with a builtin `fst` that returns the first of its two arguments. -/
def fstTab : Tab :=
  let T := tabOf none badEnv emptyProg
  { T with P := { T.P with prim? := fun g => if g == `fst then some (2, fun | a :: _ :: .nil => some a | _ => none) else T.P.prim? g } }

theorem fstTab_ok : TabOK fstTab := by
  obtain ⟨⟨m0, i0, c0, m1, i1, c1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, f, h12, h13⟩, hcl⟩ := table_old_false.1
  exact ⟨⟨m0, i0, c0, m1, i1, c1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, f, h12, h13⟩, hcl⟩

def fstEnt : Ent := { g := `fst, ps := pv 0 :: pv 1 :: [], As := .nat :: .nat :: [], B := .nat, t := .fvar (pv 0) }

theorem fstEnt_ok (θ : List (FVarId × LBTerm)) : EntOK fstTab θ fstEnt := by
  intro σ hσ vs ws l1 l2 h _ r hr
  match vs, ws, l1, l2 with
  | v0 :: v1 :: .nil, w0 :: w1 :: .nil, _, _ =>
    have h0 := h 0 .nat v0 w0 rfl rfl rfl
    have e : fsub (fstEnt.ps.zip (v0 :: v1 :: []) ++ θ) fstEnt.t = v0 := fsub_here (pv 0) v0 _
    rw [e] at hr
    have hk := vrt_val fstTab_ok hσ _ _ _ h0
    rw [hk.eq hr]
    exact ⟨3, w0, rfl, h0⟩

/-- **`letr_sound` without `hsub` is false**: `let g := fst y` is accepted for the λ□ value `λx. x`, since the new parameter
of the rule `pap` may be `y` itself, which `Δ` has and `Γ` has not. -/
theorem letr_unsub_false : ∃ (T : Tab) (C : List Ent) (Δ : List (FVarId × RT)) (Γ : Ctx) (t s : LBTerm) (lv : LetValue .pure)
    (A : RT) (σ : Nat → SemR) (θ : List (FVarId × LBTerm)) (ρ : LcnfProof.Env) (r : LBTerm),
    TabOK T ∧ (∀ e ∈ C, PreScoped e) ∧ LetR T [] C Δ Γ t lv A s ∧ Scoped Γ s ∧ (∀ i, Cand T (σ i)) ∧
    (∀ e ∈ C, EntOK T θ e) ∧ KInvG T Γ θ ∧ EnvR T σ Δ θ ρ ∧ LBEval defaultFlags T.lenv (fsub θ t) r ∧
    ¬ ∃ v, LBEval defaultFlags T.lenv (fsub θ s) v ∧ ∃ n w, evalLet T.P n ρ lv = .ok w ∧ VRT T σ A v w := by
  let y : FVarId := ⟨`y⟩
  let id' : LBTerm := .lambda .anon (.bvar 0)
  let N := LM.Init.numL fstTab.iid
  have hval : ∀ {l}, LBEval defaultFlags l id' id' := .atom rfl
  refine ⟨fstTab, fstEnt :: [], (y, .nat) :: [], {}, id', id', .const `fst [] #[.fvar y], .arr .nat .nat, fun _ _ _ => False,
    (y, N 0) :: [], (y, .nat 0) :: [], id', fstTab_ok, ?_, ?_, ⟨rfl, fun x h => by simp [id', hasFVar] at h⟩, ?_, ?_,
    ⟨?_, ?_, ?_, ?_⟩, ?_, hval, ?_⟩
  · intro e he p hp
    simp only [List.mem_singleton] at he; subst he; cases hp
  · refine LetR.pap (e := fstEnt) (τ := fun _ => .top) (qs := y :: []) (as := .fvar y :: []) (.head _) rfl ?_ (by simp) rfl rfl
      (by simp) (by simp) ?_ ?_ (.vform (.lambda ⟨rfl, fun x h => by simp [hasFVar] at h⟩)) ?_
    · exact ⟨rfl, .inr ⟨rfl, _, rfl⟩⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      refine ⟨⟨by simp [Ctx.vars, Ctx.all], by simp, rfl, by simp, by simp, ?_⟩, rfl⟩
      intro e he
      simp only [List.mem_singleton] at he; subst he
      exact .inl (by decide)
    · exact .cons (.fvar (.head _)) .nil
    · exact .beta (.fvar (by simp [Ctx.vars, Ctx.all, Ctx.pars, fstEnt]))
  · exact fun _ => ⟨fun _ _ h => h.elim, fun _ _ _ _ _ _ h => by obtain ⟨_, _, _, h⟩ := h 0; exact h⟩
  · intro e he
    simp only [List.mem_singleton] at he; subst he; exact fstEnt_ok _
  · intro x v h
    rw [tfind_cons] at h
    split at h
    · cases h; exact kval_numL fstTab_ok 0
    · cases h
  · intro x h; simp [Ctx.vars, Ctx.all] at h
  · intro x s h; simp at h
  · intro x h; simp [Ctx.all] at h
  · intro x A h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨N 0, .nat 0, rfl, rfl, by simp only [VRT]; exact ⟨0, rfl, rfl⟩⟩
  · rintro ⟨v, h1, n, w, h2, h3⟩
    cases Test.LBEval.deterministic h1 hval
    have e1 : evalLet fstTab.P 3 ((y, .nat 0) :: []) (.const `fst [] #[.fvar y]) = .ok (.fn `fst (.nat 0 :: [])) := by rfl
    have e2 := evalLet_mono h2 (Nat.le_max_left n 3)
    rw [evalLet_mono e1 (Nat.le_max_right n 3)] at e2
    cases e2
    have hn1 := kval_numL fstTab_ok 1
    simp only [VRT] at h3
    obtain ⟨m, r', h4, k, h5, rfl⟩ := h3.2 (N 1) (.nat 1) ⟨1, rfl, rfl⟩ (N 1) (.beta hval hn1.2.2 hn1.2.2)
    have hk : k = 1 := by
      have := congrArg (LcnfProof.AllProg.numOfL? fstTab.iid) h5
      rw [LcnfProof.AllProg.numOfL?_numL, LcnfProof.AllProg.numOfL?_numL] at this
      cases this; rfl
    subst hk
    have e3 : applyVal fstTab.P 3 (.fn `fst (.nat 0 :: [])) (.nat 1 :: []) = .ok (.nat 0) := by rfl
    have e4 := applyVal_mono h4 (Nat.le_max_left m 3)
    rw [applyVal_mono e3 (Nat.le_max_right m 3)] at e4
    cases e4

end Unsub

end LcnfGen
