import LcnfProof.KlSim.Values
import LcnfProof.Clock
import NaturalModel.EraseSim2.Closed

/-!
# The forward simulation from λ□ evaluation to LCNF evaluation

`ecode_sim`: if `ECode T C D N t c`, the substitution `θ` and the LCNF environment `ρ` agree on
`D` and `N` (`Inv`), and the closed kernel term `fsub θ t` evaluates in λ□ (`LBEval defaultFlags`)
to `v`, then LCNF's `evalCode` of `c` in `ρ` returns, at some clock, a value related to `v`. The
proof is by induction on `ECode`, one case per rule, as KEQ's `vcode_sim` by induction on `VCode`:

* `ret`: the value of the variable (λ□ values evaluate only to themselves).
* `letV`: `fsub θ (fsub [(x, s)] t') = fsub ((x, fsub θ s) :: θ) t'`; the value `fsub θ s` is
  related to the result of LCNF's `let` (`eval_sound`).
* `letC`: the call at the strict position of `x` is evaluated by every evaluation of the term
  (`strict_eval`); the call's simulation is `CallOK` (a hypothesis per call of `C`).
* `cases`, `casesNat`: λ□'s `iota` on the discriminant's value, LCNF's `cases` on the related value;
  the fields are bound on both sides to related values (`substl` of the fields against
  `bindParams`).

The simulation of a call (`CallOK`) is a hypothesis of the theorem.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof

variable {T : Tab} {C : List (LBTerm × Name × Bool × List Bool)}

/-! ## Association lists -/

/-- First binding, as `Env.find?` and `tfind`. -/
def afind {α : Type} (l : List (FVarId × α)) (x : FVarId) : Option α :=
  (l.find? (·.1 == x)).map (·.2)

theorem tfind_eq (θ : List (FVarId × LBTerm)) (x : FVarId) : tfind θ x = afind θ x := rfl
theorem find?_eq (ρ : Env) (x : FVarId) : ρ.find? x = afind ρ x := rfl

theorem afind_of_mem {α : Type} : ∀ {l : List (FVarId × α)} {x : FVarId} {v : α},
    (l.map Prod.fst).Nodup → (x, v) ∈ l → afind l x = some v
  | [], _, _, _, h => by simp at h
  | (y, u) :: l, x, v, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold afind
    by_cases hyx : (y == x) = true
    · have e := (fv_beq_iff y x).mp hyx
      subst e
      simp only [List.find?, hyx, Option.map_some]
      rcases List.mem_cons.mp h with h | h
      · cases h; rfl
      · exact absurd (List.mem_map.mpr ⟨_, h, rfl⟩) hnd.1
    · simp only [List.find?, hyx]
      rcases List.mem_cons.mp h with h | h
      · cases h; exact absurd ((fv_beq_iff y y).mpr rfl) hyx
      · exact afind_of_mem hnd.2 h

theorem afind_append_of_some {α : Type} {l l' : List (FVarId × α)} {x : FVarId} {v : α}
    (h : afind l x = some v) : afind (l ++ l') x = some v := by
  unfold afind at *
  rw [List.find?_append]
  cases hf : l.find? (·.1 == x) with
  | none => rw [hf] at h; cases h
  | some p => rw [hf] at h; simpa using h

theorem afind_append_of_not {α : Type} {l l' : List (FVarId × α)} {x : FVarId}
    (h : x ∉ l.map Prod.fst) : afind (l ++ l') x = afind l' x := by
  unfold afind
  rw [List.find?_append]
  have : l.find? (·.1 == x) = none := by
    rw [List.find?_eq_none]
    intro p hp hpx
    exact h (List.mem_map.mpr ⟨p, hp, (fv_beq_iff _ _).mp hpx⟩)
  rw [this]; rfl

theorem afind_cons_self {α : Type} (x : FVarId) (v : α) (l : List (FVarId × α)) :
    afind ((x, v) :: l) x = some v := by
  simp [afind, List.find?, (fv_beq_iff x x).mpr rfl]

theorem afind_cons_ne {α : Type} {x y : FVarId} (v : α) (l : List (FVarId × α)) (h : y ≠ x) :
    afind ((x, v) :: l) y = afind l y := by
  have : (x == y) = false := by
    cases hxy : (x == y)
    · rfl
    · exact absurd ((fv_beq_iff x y).mp hxy).symm h
  simp [afind, List.find?, this]

/-! ## Substitutions -/

theorem fsubF_nil (y : FVarId) : fsubF [] y = .fvar y := rfl

theorem fsub_fsub1 (θ : List (FVarId × LBTerm)) (x : FVarId) (s t : LBTerm) :
    fsub θ (fsub ((x, s) :: List.nil) t) = fsub ((x, fsub θ s) :: θ) t := by
  rw [fsub_eq, fsub_eq, fsub_eq, fmap_fmap]
  congr 1
  funext y
  rw [fsubF_cons, fsubF_cons]
  by_cases h : (x == y) = true
  · simp [h, fsub_eq]
  · simp [h, fsubF_nil, fmap]

/-- The images of a substitution are closed. -/
def ClosedS (θ : List (FVarId × LBTerm)) : Prop := ∀ x v, tfind θ x = some v → closedn 0 v = true

theorem closedS_fsubF {θ : List (FVarId × LBTerm)} (h : ClosedS θ) (y : FVarId) :
    closedn 0 (fsubF θ y) = true := by
  unfold fsubF
  cases hy : tfind θ y with
  | none => rfl
  | some v => exact h y v hy

/-! ## The `let` step -/

theorem evalCode_let {P : Prog} {n m : Nat} {ρ : Env} {d : LetDecl .pure} {k : Code .pure}
    {w w' : Val} (h1 : evalLet P n ρ d.value = .ok w)
    (h2 : evalCode P m ((d.fvarId, w) :: ρ) k = .ok w') :
    evalCode P (max n m + 1) ρ (.let d k) = .ok w' := by
  simp only [evalCode]
  rw [evalLet_mono h1 (Nat.le_max_left n m)]
  exact evalCode_mono h2 (Nat.le_max_right n m)

theorem inv_bind {D N : List FVarId} {θ : List (FVarId × LBTerm)} {ρ : Env} (h : Inv T D N θ ρ)
    (x : FVarId) {v : LBTerm} {w : Val} (hr : VRelE T v w) (b : Bool)
    (hb : b = true → ∃ m, w = .nat m) :
    Inv T (x :: D) (bindN N x b) ((x, v) :: θ) ((x, w) :: ρ) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      exact ⟨v, w, by rw [tfind_eq, afind_cons_self], by rw [find?_eq, afind_cons_self], hr⟩
    · have hy' : y ∈ D := by simpa [hyx] using hy
      obtain ⟨v', w', h1, h2, h3⟩ := h.1 y hy'
      refine ⟨v', w', ?_, ?_, h3⟩
      · rw [tfind_eq, afind_cons_ne _ _ hyx]; exact h1
      · rw [find?_eq, afind_cons_ne _ _ hyx]; exact h2
  · unfold bindN at hy
    by_cases hbt : b = true
    · rw [if_pos hbt] at hy
      by_cases hyx : y = x
      · subst hyx
        obtain ⟨m, rfl⟩ := hb hbt
        exact ⟨m, v, by rw [tfind_eq, afind_cons_self], by rw [find?_eq, afind_cons_self], hr⟩
      · have hy' : y ∈ N := by simpa [hyx] using hy
        obtain ⟨n, v', h1, h2, h3⟩ := h.2 y hy'
        refine ⟨n, v', ?_, ?_, h3⟩
        · rw [tfind_eq, afind_cons_ne _ _ hyx]; exact h1
        · rw [find?_eq, afind_cons_ne _ _ hyx]; exact h2
    · rw [if_neg hbt] at hy
      simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at hy
      have hyx : y ≠ x := fun e => by subst e; simp [(fv_beq_iff y y).mpr rfl] at hy
      obtain ⟨n, v', h1, h2, h3⟩ := h.2 y hy.1
      refine ⟨n, v', ?_, ?_, h3⟩
      · rw [tfind_eq, afind_cons_ne _ _ hyx]; exact h1
      · rw [find?_eq, afind_cons_ne _ _ hyx]; exact h2

theorem afind_zip_rev {α : Type} {ps : List FVarId} {vs : List α} (l : List (FVarId × α))
    (hnd : ps.Nodup) (hl : ps.length = vs.length) (i : Nat) (hi : i < ps.length) :
    afind ((ps.zip vs).reverse ++ l) ps[i] = some (vs[i]'(by omega)) := by
  apply afind_append_of_some
  apply afind_of_mem
  · rw [List.map_reverse, List.map_fst_zip (by omega)]; exact List.nodup_reverse.mpr hnd
  · rw [List.mem_reverse]
    exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩

theorem afind_zip_rev_not {α : Type} {ps : List FVarId} {vs : List α} (l : List (FVarId × α))
    (hl : ps.length = vs.length) {y : FVarId} (hy : y ∉ ps) :
    afind ((ps.zip vs).reverse ++ l) y = afind l y := by
  apply afind_append_of_not
  rw [List.map_reverse, List.map_fst_zip (by omega)]
  simpa using hy

theorem fsub_cons_not {θ : List (FVarId × LBTerm)} {p : FVarId} {s : LBTerm}
    (hp : hasFVar p s = false) (v : LBTerm) : fsub ((p, v) :: θ) s = fsub θ s := by
  rw [fsub_eq, fsub_eq]
  refine fmap_congr s fun y hy => ?_
  have hyp : y ≠ p := fun e => by subst e; rw [hp] at hy; cases hy
  unfold fsubF
  rw [tfind_eq, tfind_eq, afind_cons_ne _ _ hyp]

/-- The fields of an alternative, bound on both sides. -/
theorem fsub_fields {θ : List (FVarId × LBTerm)} (hθ : ClosedS θ) {ps : List FVarId}
    {fs : List LBTerm} {b : LBTerm} (hnd : ps.Nodup) (hl : ps.length = fs.length)
    (hfs : fs.all (closedn 0) = true) (hfr : ∀ p ∈ ps, hasFVar p b = false) :
    fsub ((ps.zip fs).reverse ++ θ) (substl (ps.map .fvar).reverse b) = substl fs.reverse (fsub θ b) := by
  have hcl : ClosedS ((ps.zip fs).reverse ++ θ) := by
    intro y u hy
    rw [tfind_eq] at hy
    by_cases hyp : y ∈ ps
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hyp
      rw [afind_zip_rev θ hnd hl i hi] at hy
      cases hy
      simp only [List.all_eq_true] at hfs
      exact hfs _ (List.getElem_mem _)
    · rw [afind_zip_rev_not θ hl hyp] at hy; exact hθ y u hy
  rw [fsub_eq, fmap_substl (closedS_fsubF hcl), ← fsub_eq]
  congr 1
  · rw [List.map_reverse, List.map_map]
    congr 1
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp only [List.getElem_map, Function.comp]
    have := afind_zip_rev θ hnd hl i (by simpa using h1)
    exact fsub_fvar_of (by rw [tfind_eq]; exact this)
  · rw [fsub_eq, fsub_eq]
    refine fmap_congr b fun y hy => ?_
    have hyp : y ∉ ps := fun hm => by rw [hfr y hm] at hy; cases hy
    unfold fsubF
    rw [tfind_eq, tfind_eq, afind_zip_rev_not θ hl hyp]

theorem closedS_cons {θ : List (FVarId × LBTerm)} (h : ClosedS θ) (x : FVarId) {v : LBTerm}
    (hv : closedn 0 v = true) : ClosedS ((x, v) :: θ) := by
  intro y u hy
  by_cases hyx : y = x
  · subst hyx; rw [tfind_eq, afind_cons_self] at hy; cases hy; exact hv
  · rw [tfind_eq, afind_cons_ne _ _ hyx] at hy; exact h y u hy

/-! ## Head steps -/

theorem mkApps_congr {h h' : LBTerm} (hh : ∀ r, LBEval defaultFlags T.lenv h r → LBEval defaultFlags T.lenv h' r) :
    ∀ (as : List LBTerm) (r : LBTerm), LBEval defaultFlags T.lenv (mkApps h as) r →
      LBEval defaultFlags T.lenv (mkApps h' as) r := by
  intro as
  induction as generalizing h h' with
  | nil => exact hh
  | cons a as ih =>
    exact ih (h := .app h a) (h' := .app h' a) fun r hr => app_congr hh (fun _ x => x) hr

theorem lambda_eval {na : BinderName} {b r : LBTerm} (h : LBEval defaultFlags T.lenv (.lambda na b) r) :
    r = .lambda na b := by
  cases h with
  | atom _ => rfl

theorem mkApps_eq_lambda {f : LBTerm} {as : List LBTerm} {na : BinderName} {b : LBTerm}
    (h : mkApps f as = .lambda na b) : as = [] ∧ f = .lambda na b := by
  cases as using List.reverseRecOn with
  | nil => exact ⟨rfl, h⟩
  | append_singleton as a _ => rw [mkApps_snoc] at h; cases h

theorem beta_inv {na : BinderName} {b a r : LBTerm}
    (ha : ∀ a', LBEval defaultFlags T.lenv a a' → a' = a)
    (h : LBEval defaultFlags T.lenv (.app (.lambda na b) a) r) :
    LBEval defaultFlags T.lenv (csubst a 0 b) r := by
  cases h with
  | box h1 _ => cases lambda_eval h1
  | beta h1 h2 h3 =>
    cases lambda_eval h1
    rw [ha _ h2] at h3; exact h3
  | fix _ h1 _ _ _ => have := lambda_eval h1; exact absurd (mkApps_eq_lambda this).2 (by simp)
  | fixValue _ h1 _ _ _ => have := lambda_eval h1; exact absurd (mkApps_eq_lambda this).2 (by simp)
  | fix' e => cases e
  | construct _ _ h1 _ _ => have := lambda_eval h1; exact absurd (mkApps_eq_lambda this).2 (by simp)
  | appCong h1 h2 _ => cases lambda_eval h1; simp [isLambdaT] at h2
  | atom h => simp [lbAtom] at h

theorem const_inv {kn : Kername} {cb : ConstantBody} {B r : LBTerm}
    (hl : lookupConst T.lenv kn = some cb) (hb : cb.cst_body = some B)
    (h : LBEval defaultFlags T.lenv (.const kn) r) : LBEval defaultFlags T.lenv B r := by
  cases h with
  | delta h1 h2 h3 => rw [hl] at h1; cases h1; rw [hb] at h2; cases h2; exact h3
  | atom h => simp [lbAtom] at h

theorem fsub_noFV {B : LBTerm} (h : ∀ x, hasFVar x B = false) (θ : List (FVarId × LBTerm)) :
    fsub θ B = B := by
  rw [fsub_eq, ← fmap_fvar B]
  rw [fmap_fvar]
  refine (fmap_congr B fun x hx => ?_).trans (fmap_fvar B)
  rw [h x] at hx; cases hx

theorem fsub_cons_same {θ : List (FVarId × LBTerm)} {y : FVarId} {Z : LBTerm} (h : tfind θ y = some Z)
    (t : LBTerm) : fsub ((y, Z) :: θ) t = fsub θ t := by
  rw [fsub_eq, fsub_eq]
  congr 1
  funext x
  rw [fsubF_cons]
  by_cases hyx : (y == x) = true
  · have e := (fv_beq_iff y x).mp hyx; subst e
    simp [hyx, fsubF, h]
  · simp [hyx]

theorem beta_inv' {na : BinderName} {b a w r : LBTerm}
    (ha : ∀ a', LBEval defaultFlags T.lenv a a' → a' = w)
    (h : LBEval defaultFlags T.lenv (.app (.lambda na b) a) r) :
    LBEval defaultFlags T.lenv (csubst w 0 b) r := by
  cases h with
  | box h1 _ => cases lambda_eval h1
  | beta h1 h2 h3 =>
    cases lambda_eval h1
    rw [ha _ h2] at h3; exact h3
  | fix _ h1 _ _ _ => have := lambda_eval h1; exact absurd (mkApps_eq_lambda this).2 (by simp)
  | fixValue _ h1 _ _ _ => have := lambda_eval h1; exact absurd (mkApps_eq_lambda this).2 (by simp)
  | fix' e => cases e
  | construct _ _ h1 _ _ => have := lambda_eval h1; exact absurd (mkApps_eq_lambda this).2 (by simp)
  | appCong h1 h2 _ => cases lambda_eval h1; simp [isLambdaT] at h2
  | atom h => simp [lbAtom] at h

theorem zeta_inv' {na : BinderName} {b a w r : LBTerm}
    (ha : ∀ a', LBEval defaultFlags T.lenv a a' → a' = w)
    (h : LBEval defaultFlags T.lenv (.letIn na a b) r) :
    LBEval defaultFlags T.lenv (csubst w 0 b) r := by
  cases h with
  | zeta h1 h2 => rw [ha _ h1] at h2; exact h2
  | atom h => simp [lbAtom] at h

/-- An argument of `EArgV` evaluates to its value. -/
theorem earg_eval (hN : NatOK T) {D N : List FVarId} {θ : List (FVarId × LBTerm)} {ρ : Env}
    (hI : Inv T D N θ ρ) : ∀ {a w : LBTerm}, EArgV T D a w →
      ∀ a', LBEval defaultFlags T.lenv (fsub θ a) a' → a' = fsub θ w
  | _, _, .fvar hy, a', h' => by
    obtain ⟨v0, w0, g1, _, g3⟩ := hI.1 _ hy
    rw [fsub_fvar_of g1] at h' ⊢
    exact VRelE.eq_of_eval hN g3 h'
  | _, _, .box, a', h' => Test.LBEval.deterministic h' (.atom rfl)
  | _, _, .lambda, a', h' => lambda_eval h'
  | _, _, .numL, a', h' => by
    rw [fsub_numL] at h' ⊢
    exact VRelE.eq_of_eval hN (VRelE.numL T _) h'
  | _, _, .ctor0 hl, a', h' => by
    change LBEval _ _ (.construct _ _ List.nil) a' at h'
    exact Test.LBEval.deterministic h' (.atom (by simp [lbAtom, defaultFlags, hl]))
  | _, _, .const hl hb hnf hB, a', h' => by
    change LBEval _ _ (.const _) a' at h'
    have h2 := const_inv hl hb h'
    rw [← fsub_noFV hnf θ] at h2
    exact earg_eval hN hI hB a' h2

/-! ## Known equations -/

theorem mem_dropK {K : List (FVarId × LBTerm)} {x y : FVarId} {u : LBTerm}
    (h : (y, u) ∈ dropK K x) : (y, u) ∈ K ∧ y ≠ x ∧ hasFVar x u = false := by
  unfold dropK at h
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  refine ⟨h.1, fun e => ?_, h.2.2⟩
  subst e
  have := h.2.1
  rw [(fv_beq_iff y y).mpr rfl] at this; cases this

theorem mem_dropKs : ∀ {ps : List FVarId} {K : List (FVarId × LBTerm)} {y : FVarId} {u : LBTerm},
    (y, u) ∈ dropKs K ps → (y, u) ∈ K ∧ y ∉ ps ∧ ∀ p ∈ ps, hasFVar p u = false
  | [], _, _, _, h => ⟨h, by simp, by simp⟩
  | p :: ps, K, y, u, h => by
    obtain ⟨h1, h2, h3⟩ := mem_dropKs (ps := ps) (K := dropK K p) h
    obtain ⟨g1, g2, g3⟩ := mem_dropK h1
    refine ⟨g1, ?_, ?_⟩
    · simp only [List.mem_cons, not_or]; exact ⟨g2, h2⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact g3
      · exact h3 q hq

theorem kinv_drop {K : List (FVarId × LBTerm)} {θ : List (FVarId × LBTerm)} (h : KInv T K θ)
    (x : FVarId) (v : LBTerm) : KInv T (dropK K x) ((x, v) :: θ) := by
  intro y u hy
  obtain ⟨h1, h2, h3⟩ := mem_dropK hy
  obtain ⟨w, hw, hev⟩ := h y u h1
  refine ⟨w, ?_, ?_⟩
  · rw [tfind_eq, afind_cons_ne _ _ h2, ← tfind_eq, hw]
  · rw [fsub_cons_not h3]; exact hev

theorem kinv_add {K : List (FVarId × LBTerm)} {θ : List (FVarId × LBTerm)} (h : KInv T K θ)
    (x : FVarId) (s sv : LBTerm) (hs : LBEval defaultFlags T.lenv (fsub θ s) sv) :
    KInv T (addK K x s) ((x, sv) :: θ) := by
  unfold addK
  split
  · exact kinv_drop h x _
  · rename_i hn
    intro y u hy
    rcases List.mem_cons.mp hy with e | hy
    · cases e
      refine ⟨sv, by rw [tfind_eq, afind_cons_self], ?_⟩
      rw [fsub_cons_not (by simpa using hn)]; exact hs
    · exact kinv_drop h x _ y u hy

/-! ## Run-time types -/

open LcnfProof.Total (RTy HasTy)

theorem tinv_bind {D : List FVarId} {ρ : Env} (h : TInv T D ρ) (x : FVarId) {w : Val}
    (hw : ∀ u, T.ty x = some u → HasTy u w) : TInv T (x :: D) ((x, w) :: ρ) := by
  intro y hy u hu
  by_cases hyx : y = x
  · subst hyx
    exact ⟨w, by rw [find?_eq, afind_cons_self], hw u hu⟩
  · have hy' : y ∈ D := by simpa [hyx] using hy
    obtain ⟨w', h1, h2⟩ := h y hy' u hu
    exact ⟨w', by rw [find?_eq, afind_cons_ne _ _ hyx]; exact h1, h2⟩

/-- A typed variable holds a value of its type. -/
theorem tyVar_val {D N : List FVarId} {θ : List (FVarId × LBTerm)} {ρ : Env}
    (hI : Inv T D N θ ρ) (hT : TInv T D ρ) {y : FVarId} {u : RTy} (h : TyVar T D N y u) :
    ∃ w, ρ.find? y = some w ∧ HasTy u w := by
  obtain ⟨hyD, h | ⟨rfl, hyN⟩⟩ := h
  · exact hT y hyD u h
  · obtain ⟨m, _, _, hm, _⟩ := hI.2 y hyN
    exact ⟨_, hm, .nat m⟩

theorem argVals_fvar {ρ : Env} : ∀ {as : List (Arg .pure)} {vs : List Val},
    as.mapM (argVal ρ) = .ok vs → vs.length = as.length ∧
      ∀ (j : Nat) (x : FVarId), as[j]? = some (.fvar x) → ∃ w, vs[j]? = some w ∧ ρ.find? x = some w
  | [], vs, h => by
    simp only [List.mapM_nil] at h; cases h; exact ⟨rfl, fun _ _ h => by simp at h⟩
  | a :: as, vs, h => by
    rw [List.mapM_cons] at h
    cases ha : argVal ρ a with
    | stuck => rw [ha] at h; cases h
    | timeout => rw [ha] at h; cases h
    | «ok» v =>
      rw [ha] at h
      cases has : as.mapM (argVal ρ) with
      | stuck => rw [has] at h; cases h
      | timeout => rw [has] at h; cases h
      | «ok» vs' =>
        rw [has] at h
        cases h
        obtain ⟨hl, hj⟩ := argVals_fvar has
        refine ⟨by simp [hl], fun j x hj' => ?_⟩
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj' ⊢
          subst hj'
          cases hx : ρ.find? x with
          | none => simp [argVal, hx, Res.ofOption] at ha
          | some w' => simp [argVal, hx, Res.ofOption] at ha; exact ⟨w', ha.symm, rfl⟩
        | succ j => simpa using hj j x (by simpa using hj')

/-- The value of a constructor other than `Nat`'s. -/
theorem evalLet_ctor {P : Prog} {k : Nat} {ρ : Env} {name : Name} {us : List Level}
    {args : Array (Arg .pure)} {np nf : Nat} {w : Val} (hc : P.ctor? name = some (np, nf))
    (hz : name ≠ ``Nat.zero) (hs : name ≠ ``Nat.succ) (h : evalLet P k ρ (.const name us args) = .ok w) :
    ∃ ws, argVals ρ args = .ok ws ∧ w = .ctor name ws := by
  cases k with
  | zero => simp [evalLet] at h
  | succ k =>
    simp only [evalLet] at h
    cases hav : argVals ρ args with
    | stuck => rw [hav] at h; cases h
    | timeout => rw [hav] at h; cases h
    | «ok» ws =>
      rw [hav] at h
      change (match P.ctor? name with
        | some (np, nf) => if (ws.length == np + nf) = true then mkCtor name ws else Res.stuck
        | none => _) = _ at h
      rw [hc] at h
      split at h
      · simp only [mkCtor, hz, hs, beq_iff_eq, if_false] at h
        split at h
        · exact ⟨ws, rfl, by injection h with h; exact h.symm⟩
        · cases h
      · simp_all

theorem eval_ctor_of {D N : List FVarId} {s : LBTerm} {lv : LetValue .pure} {b : Bool}
    (he : EVal T D N s lv b) {name : Name} {us : List Level} {args : Array (Arg .pure)}
    (hl : lv = .const name us args) (hz : name ≠ ``Nat.zero) (hs : name ≠ ``Nat.succ) :
    ∃ np nf, T.P.ctor? name = some (np, nf) := by
  cases he with
  | erased => cases hl
  | lit => cases hl
  | zero => simp only [LetValue.const.injEq] at hl; exact absurd hl.1.symm hz
  | succ => simp only [LetValue.const.injEq] at hl; exact absurd hl.1.symm hs
  | ctor _ _ _ _ hc =>
    simp only [LetValue.const.injEq] at hl
    obtain ⟨rfl, -, -⟩ := hl
    exact ⟨_, _, hc⟩

/-- **The type of a `let` value.** -/
theorem letTy_sound (hN : NatOK T) {D N : List FVarId} {θ : List (FVarId × LBTerm)} {ρ : Env}
    (hI : Inv T D N θ ρ) (hT : TInv T D ρ) {s : LBTerm} {lv : LetValue .pure} {b : Bool}
    (he : EVal T D N s lv b) {k : Nat} {w : Val} (hw : evalLet T.P k ρ lv = .ok w)
    (hb : b = true → ∃ m, w = .nat m) : ∀ u, LetTy T D N lv b u → HasTy u w
  | .nat, h => by obtain ⟨m, rfl⟩ := hb h; exact .nat m
  | .erased, h => by
    subst h
    cases k with
    | zero => simp [evalLet] at hw
    | succ k => simp only [evalLet] at hw; cases hw; exact .erased
  | .list u, .inl ⟨us, args, hl⟩ => by
    obtain ⟨np, nf, hc⟩ := eval_ctor_of he hl (by decide) (by decide)
    subst hl
    obtain ⟨ws, -, rfl⟩ := evalLet_ctor hc (by decide) (by decide) hw; exact .nil
  | .list u, .inr ⟨us, args, a, h, tl, hl, ha, hh, htl⟩ => by
    obtain ⟨np, nf, hc⟩ := eval_ctor_of he hl (by decide) (by decide)
    subst hl
    · obtain ⟨ws, hws, rfl⟩ := evalLet_ctor hc (by decide) (by decide) hw
      obtain ⟨hl, hj⟩ := argVals_fvar (ρ := ρ) (as := args.toList) hws
      rw [ha] at hl hj
      obtain ⟨wa, wh, wt, rfl⟩ : ∃ wa wh wt, ws = List.cons wa (List.cons wh (List.cons wt List.nil)) := by
        match ws, hl with
        | [wa, wh, wt], _ => exact ⟨wa, wh, wt, rfl⟩
      obtain ⟨w1, e1, f1⟩ := hj 1 h rfl
      obtain ⟨w2, e2, f2⟩ := hj 2 tl rfl
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at e1 e2
      subst e1 e2
      obtain ⟨v1, g1, t1⟩ := tyVar_val hI hT hh
      obtain ⟨v2, g2, t2⟩ := tyVar_val hI hT htl
      rw [f1] at g1; cases g1
      rw [f2] at g2; cases g2
      exact .cons t1 t2
  | .prod a' b', ⟨us, args, x, y, p, q, hl, ha, hp, hq⟩ => by
    obtain ⟨np, nf, hc⟩ := eval_ctor_of he hl (by decide) (by decide)
    subst hl
    · obtain ⟨ws, hws, rfl⟩ := evalLet_ctor hc (by decide) (by decide) hw
      obtain ⟨hl, hj⟩ := argVals_fvar (ρ := ρ) (as := args.toList) hws
      rw [ha] at hl hj
      obtain ⟨w0, w1', wp, wq, rfl⟩ : ∃ w0 w1' wp wq,
          ws = List.cons w0 (List.cons w1' (List.cons wp (List.cons wq List.nil))) := by
        match ws, hl with
        | [w0, w1', wp, wq], _ => exact ⟨w0, w1', wp, wq, rfl⟩
      obtain ⟨u1, e1, f1⟩ := hj 2 p rfl
      obtain ⟨u2, e2, f2⟩ := hj 3 q rfl
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at e1 e2
      subst e1 e2
      obtain ⟨v1, g1, t1⟩ := tyVar_val hI hT hp
      obtain ⟨v2, g2, t2⟩ := tyVar_val hI hT hq
      rw [f1] at g1; cases g1
      rw [f2] at g2; cases g2
      exact .prod t1 t2

theorem altFor_code {alts : List (Alt .pure)} {c : Name} {ps : List FVarId} {code : Code .pure}
    (h : altFor alts c = some (ps, code)) : ∃ a ∈ alts, altCode a = code := by
  unfold altFor at h
  rw [Option.orElse_eq_or] at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · obtain ⟨a, ha, hr⟩ := List.exists_of_findSome?_eq_some h
    refine ⟨a, ha, ?_⟩
    cases a with
    | alt n ps' code' _ =>
      simp only at hr
      split at hr
      · cases hr; rfl
      · cases hr
    | default code' => simp at hr
    | ctorAlt _ _ h => cases h
  · obtain ⟨a, ha, hr⟩ := List.exists_of_findSome?_eq_some h
    refine ⟨a, ha, ?_⟩
    cases a with
    | alt => simp at hr
    | default code' => simp only [Option.some.injEq, Prod.mk.injEq] at hr; exact hr.2
    | ctorAlt _ _ h => cases h

theorem retTyK_alt {cs : Cases .pure} {c : Name} {ps : List FVarId} {code : Code .pure}
    (h : altFor cs.alts.toList c = some (ps, code)) {f : Nat} {u : RTy}
    (hr : retTyK T.ty (f + 1) (.cases cs) u = true) : retTyK T.ty f code u = true := by
  obtain ⟨a, ha, rfl⟩ := altFor_code h
  simp only [retTyK, List.all_eq_true] at hr
  exact hr a ha

theorem retTyK_let {d : LetDecl .pure} {k : Code .pure} {f : Nat} {u : RTy}
    (hr : retTyK T.ty f (.let d k) u = true) : ∃ f', retTyK T.ty f' k u = true := by
  cases f with
  | zero => simp [retTyK] at hr
  | succ f => exact ⟨f, hr⟩

/-! ## The simulation -/

/-- **The forward simulation from λ□ evaluation to LCNF evaluation.** -/
theorem csubst_mkApps_closed (s : LBTerm) : ∀ (h : LBTerm) (l : List LBTerm),
    (∀ a ∈ l, closedn 0 a = true) → csubst s 0 (mkApps h l) = mkApps (csubst s 0 h) l
  | h, [], _ => rfl
  | h, a :: l, hl => by
    simp only [mkApps]
    rw [csubst_mkApps_closed s (.app h a) l (fun b hb => hl b (List.mem_cons_of_mem _ hb))]
    show mkApps (.app (csubst s 0 h) (csubst s 0 a)) l = _
    rw [EraseProof.TargetSubst.csubst_closedn s a 0 0 (hl a List.mem_cons_self) (Nat.le_refl 0)]

theorem substl_mkApps_closed : ∀ (σ : List LBTerm) (h : LBTerm) (l : List LBTerm),
    (∀ a ∈ l, closedn 0 a = true) → substl σ (mkApps h l) = mkApps (substl σ h) l
  | [], _, _, _ => rfl
  | s :: σ, h, l, hl => by
    show substl σ (csubst s 0 (mkApps h l)) = mkApps (substl σ (csubst s 0 h)) l
    rw [csubst_mkApps_closed s h l hl]
    exact substl_mkApps_closed σ _ l hl

theorem mkApps_head_eval' : ∀ (as : List LBTerm) {h r : LBTerm},
    LBEval defaultFlags T.lenv (mkApps h as) r → ∃ r', LBEval defaultFlags T.lenv h r'
  | [], _, _, hr => ⟨_, hr⟩
  | a :: as, _, _, hr => by
    obtain ⟨r1, h1⟩ := mkApps_head_eval' as hr
    exact (app_inv h1).1

/-- A `case` applied to closed values evaluates as the `case` with the branches applied. -/
theorem caseApp_eval {ip : InductiveId × Nat} {dt : LBTerm} {bs : List (List BinderName × LBTerm)}
    {as : List LBTerm} {r : LBTerm} (has : ∀ a ∈ as, closedn 0 a = true)
    (hnp : ∀ pr n, indIsPropAndPars T.lenv ip.1 = some (pr, n) → pr = false)
    (h : LBEval defaultFlags T.lenv (mkApps (.case ip dt bs) as) r) :
    LBEval defaultFlags T.lenv (.case ip dt (bs.map fun b => (b.1, mkApps b.2 as))) r := by
  obtain ⟨hv, hh⟩ := mkApps_head_eval' as h
  have h1 : LBEval defaultFlags T.lenv (mkApps hv as) r :=
    mkApps_congr (fun r' hr' => by rw [Test.LBEval.deterministic hr' hh]; exact LBEval.idem hh) as r h
  obtain ⟨ind, pars⟩ := ip
  cases hh with
  | iota e hd hcp hbr hlen hlen2 hred =>
    refine .iota e hd hcp (by rw [List.getElem?_map, hbr]; rfl) hlen (by simpa using hlen2) ?_
    unfold iotaRed at hred ⊢
    rw [substl_mkApps_closed _ _ _ has]
    exact mkApps_congr (fun r' hr' => by
      rw [Test.LBEval.deterministic hr' (LBEval.idem hred)]; exact hred) as r h1
  | iotaBlock e => cases e
  | iotaSing _ _ hpr => exact absurd (hnp _ _ hpr) (by simp)
  | atom h => simp [lbAtom] at h

/-- A variable bound in the substitution only (`betaK`'s argument value). -/
theorem inv_ghost {D N : List FVarId} {θ : List (FVarId × LBTerm)} {ρ : Env} (h : Inv T D N θ ρ)
    {x : FVarId} (hD : x ∉ D) (hN : x ∉ N) (v : LBTerm) : Inv T D N ((x, v) :: θ) ρ := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have hyx : y ≠ x := fun e => hD (e ▸ hy)
    obtain ⟨v', w', h1, h2, h3⟩ := h.1 y hy
    exact ⟨v', w', by rw [tfind_eq, afind_cons_ne _ _ hyx]; exact h1, h2, h3⟩
  · have hyx : y ≠ x := fun e => hN (e ▸ hy)
    obtain ⟨n, v', h1, h2, h3⟩ := h.2 y hy
    exact ⟨n, v', by rw [tfind_eq, afind_cons_ne _ _ hyx]; exact h1, h2, h3⟩

theorem fsub_lambda (θ : List (FVarId × LBTerm)) (na : BinderName) (b : LBTerm) :
    fsub θ (.lambda na b) = .lambda na (fsub θ b) := by
  rw [fsub_eq]; rfl

/-! ## Closedness under a closed substitution -/

mutual
theorem closedn_fmap {g : FVarId → LBTerm} (hg : ∀ x, closedn 0 (g x) = true) :
    ∀ (t : LBTerm) (k : Nat), closedn k t = true → closedn k (fmap g t) = true
  | .box, _, _ | .const _, _, _ | .prim _, _, _ => rfl
  | .bvar _, _, h => by simpa [fmap] using h
  | .fvar x, k, _ => by
    simp only [fmap]; exact TargetLift.closedn_mono _ 0 k (hg x) (Nat.zero_le _)
  | .lambda _ b, k, h => by simp only [fmap, closedn] at h ⊢; exact closedn_fmap hg b _ h
  | .letIn _ b b', k, h => by
    simp only [fmap, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_fmap hg b _ h.1, closedn_fmap hg b' _ h.2⟩
  | .app u v, k, h => by
    simp only [fmap, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_fmap hg u _ h.1, closedn_fmap hg v _ h.2⟩
  | .construct _ _ args, k, h => by
    simp only [fmap, closedn] at h ⊢; exact closednL_fmap hg args _ h
  | .case _ c brs, k, h => by
    simp only [fmap, closedn, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_fmap hg c _ h.1, closednB_fmap hg brs _ h.2⟩
  | .proj _ c, k, h => by simp only [fmap, closedn] at h ⊢; exact closedn_fmap hg c _ h
  | .fix defs _, k, h => by
    simp only [fmap, closedn, length_fmapD] at h ⊢; exact closednD_fmap hg defs _ h
theorem closednL_fmap {g : FVarId → LBTerm} (hg : ∀ x, closedn 0 (g x) = true) :
    ∀ (as : List LBTerm) (k : Nat), closednL k as = true → closednL k (fmapL g as) = true
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [fmapL, closednL, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_fmap hg a _ h.1, closednL_fmap hg as _ h.2⟩
theorem closednB_fmap {g : FVarId → LBTerm} (hg : ∀ x, closedn 0 (g x) = true) :
    ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), closednB k bs = true →
      closednB k (fmapB g bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, k, h => by
    simp only [fmapB, closednB, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_fmap hg b _ h.1, closednB_fmap hg bs _ h.2⟩
theorem closednD_fmap {g : FVarId → LBTerm} (hg : ∀ x, closedn 0 (g x) = true) :
    ∀ (ds : List (@FixDef LBTerm)) (k : Nat), closednD k ds = true →
      closednD k (fmapD g ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [fmapD, closednD, Bool.and_eq_true] at h ⊢
    exact ⟨closedn_fmap hg b _ h.1, closednD_fmap hg ds _ h.2⟩
end

theorem closedn_fsub {θ : List (FVarId × LBTerm)} (hθ : ClosedS θ) {t : LBTerm}
    (h : closedn 0 t = true) : closedn 0 (fsub θ t) = true := by
  rw [fsub_eq]; exact closedn_fmap (closedS_fsubF hθ) t 0 h

/-! ## Substitution of the fields into a closed context (`caseFloatF`) -/

/-- A closed substitution into a term without the variable `x` and closed at level `k` is closed
at `k`, and `csubst` at `k` leaves it unchanged, whatever `x` stands for. -/
theorem csubst_fsub_closed {θ : List (FVarId × LBTerm)} (hθ : ClosedS θ) (a : LBTerm) {x : FVarId}
    {t : LBTerm} (hx : hasFVar x t = false) {k : Nat} (hcl : closedn k t = true) (B B' : LBTerm) :
    csubst a k (fsub ((x, B) :: θ) t) = fsub ((x, B') :: θ) t := by
  rw [fsub_cons_of_not hx B .box, fsub_cons_of_not hx B' .box]
  have hc : closedn k (fsub ((x, .box) :: θ) t) = true := by
    rw [fsub_eq]
    exact closedn_fmap (closedS_fsubF (closedS_cons hθ x rfl)) t k hcl
  exact TargetSubst.csubst_closedn a _ k k hc le_rfl

theorem csubstB_fsub_closed {θ : List (FVarId × LBTerm)} (hθ : ClosedS θ) (a : LBTerm) {x : FVarId}
    (B B' : LBTerm) :
    ∀ {brs : List (List BinderName × LBTerm)}, hasFVarB x brs = false → closednB 0 brs = true →
      csubstB a 0 (fmapB (fsubF ((x, B) :: θ)) brs) = fmapB (fsubF ((x, B') :: θ)) brs
  | List.nil, _, _ => rfl
  | (ns, b) :: bs, hx, hcl => by
    simp only [hasFVarB, Bool.or_eq_false_iff] at hx
    simp only [closednB, Bool.and_eq_true] at hcl
    show (ns, csubst a (0 + ns.length) (fmap (fsubF ((x, B) :: θ)) b)) ::
      csubstB a 0 (fmapB (fsubF ((x, B) :: θ)) bs) = (ns, fmap (fsubF ((x, B') :: θ)) b) ::
      fmapB (fsubF ((x, B') :: θ)) bs
    rw [← fsub_eq, ← fsub_eq, csubst_fsub_closed hθ a hx.1 hcl.1 B B',
      csubstB_fsub_closed hθ a B B' hx.2 hcl.2]

/-- `csubst` commutes with a closed context whose hole is at a strict position (not under a
binder). -/
theorem csubst_fsub_strict {θ : List (FVarId × LBTerm)} (hθ : ClosedS θ) (a B : LBTerm)
    {x : FVarId} {t : LBTerm} (hs : StrictAt x t) (hcl : closedn 0 t = true) :
    csubst a 0 (fsub ((x, B) :: θ) t) = fsub ((x, csubst a 0 B) :: θ) t := by
  induction hs with
  | here => rw [fsub_here, fsub_here]
  | @appL f a' _ ha ih =>
    simp only [closedn, Bool.and_eq_true] at hcl
    rw [fsub_app, fsub_app]
    show LBTerm.app (csubst a 0 _) (csubst a 0 _) = _
    rw [ih hcl.1, csubst_fsub_closed hθ a ha hcl.2]
  | @appR f a' hf _ ih =>
    simp only [closedn, Bool.and_eq_true] at hcl
    rw [fsub_app, fsub_app]
    show LBTerm.app (csubst a 0 _) (csubst a 0 _) = _
    rw [ih hcl.2, csubst_fsub_closed hθ a hf hcl.1]
  | @letIn na b c _ hc ih =>
    simp only [closedn, Bool.and_eq_true] at hcl
    rw [fsub_letIn, fsub_letIn]
    show LBTerm.letIn na (csubst a 0 _) (csubst a (0 + 1) _) = _
    rw [ih hcl.1, csubst_fsub_closed hθ a hc hcl.2]
  | @case ip d brs _ hb ih =>
    simp only [closedn, Bool.and_eq_true] at hcl
    rw [fsub_case, fsub_case]
    show LBTerm.case ip (csubst a 0 _) (csubstB a 0 _) = _
    rw [ih hcl.1, csubstB_fsub_closed hθ a B (csubst a 0 B) hb hcl.2]
  | @proj p d _ ih =>
    simp only [closedn] at hcl
    rw [fsub_proj, fsub_proj]
    show LBTerm.proj p (csubst a 0 _) = _
    rw [ih hcl]

/-- **The fields substituted into a branch commute with a closed strict context.** -/
theorem substl_fsub_strict {θ : List (FVarId × LBTerm)} (hθ : ClosedS θ) {x : FVarId}
    {t : LBTerm} (hs : StrictAt x t) (hcl : closedn 0 t = true) :
    ∀ (σ : List LBTerm) (B : LBTerm),
      substl σ (fsub ((x, B) :: θ) t) = fsub ((x, substl σ B) :: θ) t
  | List.nil, _ => rfl
  | a :: σ, B => by
    show substl σ (csubst a 0 (fsub ((x, B) :: θ) t)) = fsub ((x, substl σ (csubst a 0 B)) :: θ) t
    rw [csubst_fsub_strict hθ a B hs hcl]
    exact substl_fsub_strict hθ hs hcl σ (csubst a 0 B)

/-- A term whose only free variable is `y`, under a substitution with the value `u` for `y`. -/
theorem fsub_only {θ : List (FVarId × LBTerm)} {y : FVarId} {u s : LBTerm}
    (hs : ∀ z, z ≠ y → hasFVar z s = false) (hu : tfind θ y = some u) :
    fsub θ s = fsub (List.cons (y, u) List.nil) s := by
  rw [fsub_eq, fsub_eq]
  refine fmap_congr s fun z hz => ?_
  have hzy : z = y := by
    by_contra hne
    rw [hs z hne] at hz; cases hz
  subst hzy
  unfold fsubF
  rw [hu, tfind_eq, afind_cons_self]

/-- The numeric variables of `Inv` hold unary numerals. -/
theorem inv_numL {D N : List FVarId} {θ : List (FVarId × LBTerm)} {ρ : Env}
    (hI : Inv T D N θ ρ) : ∀ x ∈ N, ∃ n, tfind θ x = some (LM.Init.numL T.iid n) := by
  intro x hx
  obtain ⟨n, v, h1, -, h3⟩ := hI.2 x hx
  exact ⟨n, by rw [h1, VRelE.nat_inv h3 rfl]⟩

theorem ecode_sim (hN : NatOK T) :
    ∀ {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)} {t : LBTerm} {c : Code .pure},
      ECode T C R D N K t c →
      ∀ (θ : List (FVarId × LBTerm)) (ρ : Env) (v : LBTerm), Inv T D N θ ρ → TInv T D ρ →
        ClosedS θ → KInv T K θ →
        (∀ e ∈ C, CallOK T (fsub θ e.1) e.2.1 e.2.2.1 e.2.2.2) →
        LBEval defaultFlags T.lenv (fsub θ t) v →
        ∃ n w, evalCode T.P n ρ c = .ok w ∧ VRelE T v w ∧ (R = true → ∃ m, w = .nat m) ∧
          ∀ f u, retTyK T.ty f c u = true → HasTy u w := by
  intro R D N K t c0 hc
  induction hc with
  | ret hx hR =>
    intro θ ρ v hI hT _ _ _ hev
    obtain ⟨v0, w, h1, h2, h3⟩ := hI.1 _ hx
    rw [fsub_fvar_of h1] at hev
    rw [VRelE.eq_of_eval hN h3 hev]
    refine ⟨1, w, by simp [evalCode, h2, Res.ofOption], h3, fun hr => ?_, fun f u hu => ?_⟩
    · obtain ⟨m, _, _, hm, _⟩ := hI.2 _ (hR hr)
      rw [h2] at hm; cases hm; exact ⟨m, rfl⟩
    · cases f with
      | zero => simp [retTyK] at hu
      | succ f =>
        simp only [retTyK, beq_iff_eq] at hu
        obtain ⟨w1, g1, g2⟩ := hT _ hx u hu
        rw [h2] at g1; cases g1; exact g2
  | retK hk hx hR =>
    intro θ ρ v hI hT _ hK _ hev
    obtain ⟨v0, w, h1, h2, h3⟩ := hI.1 _ hx
    obtain ⟨u, hu, hue⟩ := hK _ _ hk
    rw [hu] at h1
    cases h1
    rw [Test.LBEval.deterministic hev hue]
    refine ⟨1, w, by simp [evalCode, h2, Res.ofOption], h3, fun hr => ?_, fun f u hu => ?_⟩
    · obtain ⟨m, _, _, hm, _⟩ := hI.2 _ (hR hr)
      rw [h2] at hm; cases hm; exact ⟨m, rfl⟩
    · cases f with
      | zero => simp [retTyK] at hu
      | succ f =>
        simp only [retTyK, beq_iff_eq] at hu
        obtain ⟨w1, g1, g2⟩ := hT _ hx u hu
        rw [h2] at g1; cases g1; exact g2
  | letV hval hfC hty _ ht ih =>
    intro θ ρ v hI hT hθ hK hC hev
    subst ht
    rw [fsub_fsub1] at hev
    obtain ⟨_, w, hw, hr, hb⟩ := eval_sound hN hI.1 hI.2 hval
    have hT' := tinv_bind hT _ (fun u hu => letTy_sound hN hI hT hval hw hb u (hty u hu))
    obtain ⟨n, w', h1, h2, h2', h3⟩ := ih _ _ v (inv_bind hI _ hr _ hb) hT'
      (closedS_cons hθ _ hr.closed)
      (kinv_add hK _ _ _ (VRelE.self hN hr)) (fun e he => by rw [fsub_cons_not (hfC e he)]; exact hC e he) hev
    refine ⟨_, w', evalCode_let hw h1, h2, h2', fun f u hu => ?_⟩
    obtain ⟨f', hf'⟩ := retTyK_let hu
    exact h3 f' u hf'
  | @letC D N K t t' d k h g us as args b nb hd hcall hargs hal hnb hfC hs hty hsa _ ht ih =>
    intro θ ρ v hI hT hθ hK hC hev
    subst ht
    rw [fsub_fsub1] at hev
    obtain ⟨sv, hsv, hev'⟩ := strict_eval hs θ hev
    obtain ⟨ws, hws, hrel, hix⟩ := eargs_sound hI.1 hargs
    rw [fsub_mkApps] at hsv
    have hnat : ∀ i : Nat, _ → ∃ m, ws[i]? = some (Val.nat m) := fun i hi => by
      obtain ⟨y, hy, hyN⟩ := hnb i hi
      obtain ⟨m, _, _, hm, _⟩ := hI.2 y hyN
      exact ⟨m, by rw [hix i y hy, hm]⟩
    have hsig : SigArgs T g ws := by
      intro dg hdg i p u w0 hp hpu hw0
      obtain ⟨y, hy, hyt⟩ := hsa dg hdg i p u hp hpu
      obtain ⟨w1, g1, g2⟩ := tyVar_val hI hT hyt
      obtain ⟨w2, e1, e2⟩ := (argVals_fvar hws).2 i y hy
      rw [hw0] at e1; cases e1
      rw [e2] at g1; cases g1; exact g2
    obtain ⟨n1, w, hw, hr, hb, hsr⟩ :=
      hC _ hcall ρ _ _ _ ws sv hws hrel (by simpa using hal) hnat hsv hsig
    have hcl : closedn 0 sv = true := hr.closed
    have hT' := tinv_bind hT d.fvarId (w := w) (fun u hu => by
      rcases hty u hu with ⟨rfl, hb1⟩ | ⟨dg, body, f, h1, h2, h3⟩
      · obtain ⟨m, rfl⟩ := hb hb1; exact .nat m
      · exact hsr dg body f u h1 h2 h3)
    obtain ⟨n, w', h1, h2, h2', h3⟩ := ih _ _ v (inv_bind hI _ hr _ hb) hT' (closedS_cons hθ _ hcl)
      (kinv_add hK _ _ _ (by rw [fsub_mkApps]; exact hsv)) (fun e he => by rw [fsub_cons_not (hfC e he)]; exact hC e he) hev'
    rw [← hd] at hw
    refine ⟨_, w', evalCode_let hw h1, h2, h2', fun f u hu => ?_⟩
    obtain ⟨f', hf'⟩ := retTyK_let hu
    exact h3 f' u hf'
  | @cases D N K ind pars brs cs hx hi hpr hex _ ih =>
    intro θ ρ v hI hT hθ hK hC hev
    obtain ⟨v0, w0, h1, h2, h3⟩ := hI.1 _ hx
    rw [fsub_case, fsub_fvar_of h1] at hev
    cases hev with
    | @iota _ _ ci args _ _ _ _ _ e hd hcp hbr hlen hlen2 hred =>
      have e0 := VRelE.eq_of_eval hN h3 hd
      rw [← e0] at h3
      obtain ⟨name, np, nf, ws, mdecl, idecl, cdecl', rfl, hcn, _, _, hc, hl, hm, hcd, hlen', hrel⟩ :=
        h3.inv_ctor hi
      rw [fmapB_eq, List.getElem?_map] at hbr
      cases hb0 : brs[ci]? with
      | none => rw [hb0] at hbr; cases hbr
      | some br =>
        rw [hb0] at hbr
        cases hbr
        obtain ⟨name', ps, code, hcn', halt, hpl, hnd, hfr, hnN, hpC, hfty⟩ := hex _ br hb0
        rw [hcn] at hcn'; cases hcn'
        have hpars : pars = np := by
          simp only [ctorIsPropParsDecl, hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcp
          omega
        subst hpars
        have hfl : ps.length = (args.drop pars).length := by rw [hlen2, hpl]
        have hwl : ps.length = (ws.drop pars).length := by
          rw [hfl, List.length_drop, List.length_drop, hrel.length]
        have hfc : (args.drop pars).all (closedn 0) = true := by
          have := VRelEL.closed hrel
          simp only [List.all_eq_true] at this ⊢
          exact fun a ha => this a (List.mem_of_mem_drop ha)
        -- the fields' types, from the discriminant's
        have hfT : ∀ (i : Nat) (hi : i < ps.length) (u : RTy), T.ty ps[i] = some u →
            HasTy u ((ws.drop pars)[i]'(by omega)) := by
          intro i hi u hu
          obtain ⟨td, fts, hd1, hd2, hd3⟩ := hfty i ps[i] u (by simp [hi]) hu
          obtain ⟨w1, g1, g2⟩ := hT _ hx td hd1
          rw [h2] at g1; cases g1
          exact g2.fields hd2 i u _ hd3 (by simp)
        have hI' : Inv T (ps ++ D) (natF T ps ++ N) ((ps.zip (args.drop pars)).reverse ++ θ)
            ((ps.zip (ws.drop pars)).reverse ++ ρ) := by
          refine ⟨fun y hy => ?_, fun y hy => ?_⟩
          · by_cases hyp : y ∈ ps
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hyp
              refine ⟨_, _, by rw [tfind_eq, afind_zip_rev θ hnd hfl i hi],
                by rw [find?_eq, afind_zip_rev ρ hnd hwl i hi], ?_⟩
              exact (hrel.drop pars).get i _ _ (by simp) (by simp)
            · have hyD : y ∈ D := by simpa [hyp] using hy
              obtain ⟨v1, w1, g1, g2, g3⟩ := hI.1 y hyD
              exact ⟨v1, w1, by rw [tfind_eq, afind_zip_rev_not θ hfl hyp]; exact g1,
                by rw [find?_eq, afind_zip_rev_not ρ hwl hyp]; exact g2, g3⟩
          · rcases List.mem_append.mp hy with hy | hy
            · unfold natF at hy
              obtain ⟨hyp, hyt⟩ := List.mem_filter.mp hy
              simp only [beq_iff_eq] at hyt
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hyp
              have hn := hfT i hi .nat hyt
              generalize hwi : (ws.drop pars)[i]'(by omega) = wi at hn
              cases hn with
              | nat m =>
                refine ⟨m, (args.drop pars)[i]'(by omega), by rw [tfind_eq, afind_zip_rev θ hnd hfl i hi],
                  by rw [find?_eq, afind_zip_rev ρ hnd hwl i hi, hwi], ?_⟩
                have := (hrel.drop pars).get i ((args.drop pars)[i]'(by omega))
                  ((ws.drop pars)[i]'(by omega)) (by simp) (by simp)
                rwa [hwi] at this
            · have hyp : y ∉ ps := fun hm => hnN y hm hy
              obtain ⟨m, v1, g1, g2, g3⟩ := hI.2 y hy
              exact ⟨m, v1, by rw [tfind_eq, afind_zip_rev_not θ hfl hyp]; exact g1,
                by rw [find?_eq, afind_zip_rev_not ρ hwl hyp]; exact g2, g3⟩
        have hT' : TInv T (ps ++ D) ((ps.zip (ws.drop pars)).reverse ++ ρ) := by
          intro y hy u hu
          by_cases hyp : y ∈ ps
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hyp
            exact ⟨_, by rw [find?_eq, afind_zip_rev ρ hnd hwl i hi], hfT i hi u hu⟩
          · have hyD : y ∈ D := by simpa [hyp] using hy
            obtain ⟨w1, g1, g2⟩ := hT y hyD u hu
            exact ⟨w1, by rw [find?_eq, afind_zip_rev_not ρ hwl hyp]; exact g1, g2⟩
        have hθ' : ClosedS ((ps.zip (args.drop pars)).reverse ++ θ) := by
          intro y u hy
          rw [tfind_eq] at hy
          by_cases hyp : y ∈ ps
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hyp
            rw [afind_zip_rev θ hnd hfl i hi] at hy
            cases hy
            simp only [List.all_eq_true] at hfc
            exact hfc _ (List.getElem_mem _)
          · rw [afind_zip_rev_not θ hfl hyp] at hy; exact hθ y u hy
        have hred' : LBEval defaultFlags T.lenv
            (fsub ((ps.zip (args.drop pars)).reverse ++ θ) (substl (ps.map .fvar).reverse br.2)) v := by
          rw [fsub_fields hθ hnd hfl hfc hfr]
          exact hred
        have hC' : ∀ e ∈ C, CallOK T (fsub ((ps.zip (args.drop pars)).reverse ++ θ) e.1) e.2.1 e.2.2.1
            e.2.2.2 := by
          intro e he
          have : fsub ((ps.zip (args.drop pars)).reverse ++ θ) e.1 = fsub θ e.1 := by
            rw [fsub_eq, fsub_eq]
            refine fmap_congr _ fun y hy => ?_
            have hyp : y ∉ ps := fun hm => by rw [hpC y hm e he] at hy; cases hy
            unfold fsubF
            rw [tfind_eq, tfind_eq, afind_zip_rev_not θ hfl hyp]
          rw [this]; exact hC e he
        have hK0 : KInv T (dropKs K ps) ((ps.zip (args.drop pars)).reverse ++ θ) := by
          intro y u hy
          obtain ⟨g1, g2, g3⟩ := mem_dropKs hy
          obtain ⟨u0, hu0, hue⟩ := hK y u g1
          refine ⟨u0, by rw [tfind_eq, afind_zip_rev_not θ hfl g2, ← tfind_eq, hu0], ?_⟩
          have e : fsub ((ps.zip (args.drop pars)).reverse ++ θ) u = fsub θ u := by
            rw [fsub_eq, fsub_eq]
            refine fmap_congr _ fun z hz => ?_
            have hzp : z ∉ ps := fun hm => by rw [g3 z hm] at hz; cases hz
            unfold fsubF
            rw [tfind_eq, tfind_eq, afind_zip_rev_not θ hfl hzp]
          rw [e]; exact hue
        have hK' : KInv T (altK K cs.discr ind pars ci ps) ((ps.zip (args.drop pars)).reverse ++ θ) := by
          unfold altK
          split
          · rename_i hpp
            simp only [List.isEmpty_iff] at hpp
            subst hpp
            have hlen0 : args.length = pars := by
              have := hlen2; simp only [List.length_drop] at this
              simp only [List.length_nil] at hpl; omega
            have hbx := VRelE.inv_ctor_box h3 hi hl
            rw [hm] at hbx
            have hargs : args = List.replicate pars .box := by
              apply List.eq_replicate_iff.mpr
              refine ⟨hlen0, fun a ha => hbx a ?_⟩
              rwa [List.take_of_length_le (by omega)]
            intro y u hy
            rcases List.mem_cons.mp hy with e | hy
            · cases e
              refine ⟨_, by simpa using h1, ?_⟩
              rw [fsub_noFV (fun x => hasFVar_mkApps_box x _ _ rfl), ← e0, ← hargs]
              exact LBEval.idem hd
            · simpa using hK0 y u (by simpa [dropKs] using hy)
          · exact hK0
        obtain ⟨n, w, g1, g2, g2', g3⟩ := ih _ br name ps code hb0 hcn halt _ _ v hI' hT' hθ' hK' hC' hred'
        refine ⟨n + 1, w, ?_, g2, g2', fun f u hu => ?_⟩
        · simp only [evalCode, h2, halt, hc]
          cases ps with
          | nil => simpa [bindParams] using g1
          | cons _ _ => simpa [bindParams] using g1
        · cases f with
          | zero => simp [retTyK] at hu
          | succ f => exact g3 f u (retTyK_alt halt hu)
    | iotaBlock e => cases e
    | iotaSing _ _ hpr' => rw [hpr] at hpr'; cases hpr'
    | atom h => simp [lbAtom] at h
  | @casesNat D N K nz ns z z0 s s0 cs psz cz p cs' hx hz hs hp hpd hpC hpty hz0 hs0 _ _ ihz ihs =>
    intro θ ρ v hI hT hθ hK hC hev
    obtain ⟨v0, w0, h1, h2, h3⟩ := hI.1 _ hx
    rw [fsub_case, fsub_fvar_of h1] at hev
    cases hev with
    | @iota _ _ ci args _ _ _ _ _ e hd hcp hbr hlen hlen2 hred =>
      have e1 := VRelE.eq_of_eval hN h3 hd
      rw [← e1] at h3 h1
      obtain ⟨n0, rfl, e2⟩ := VRelE.inv_natCtor h3
      rw [e2] at h1 h3
      obtain ⟨-, hcase⟩ := numL_eq_mkApps e2.symm
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl⟩
      · -- zero
        simp only [fmapB, List.getElem?_cons_zero, Option.some.injEq] at hbr
        subst hbr
        subst hz0
        change LBEval _ _ (fsub θ (fsub _ z0)) v at hred
        rw [fsub_fsub1] at hred
        change LBEval _ _ (fsub ((cs.discr, LM.Init.numL T.iid 0) :: θ) z0) v at hred
        rw [fsub_cons_same h1] at hred
        have hK' : KInv T ((cs.discr, .construct T.iid 0 List.nil) :: K) θ := by
          intro y u hy
          rcases List.mem_cons.mp hy with e | hy
          · cases e
            exact ⟨_, h1, VRelE.self hN (VRelE.numL T 0)⟩
          · exact hK y u hy
        obtain ⟨n, w, g1, g2, g2', g3⟩ := ihz θ ρ v hI hT hθ hK' hC hred
        refine ⟨n + 1, w, ?_, g2, g2', fun f u hu => ?_⟩
        · simp only [evalCode, h2, hz]
          exact g1
        · cases f with
          | zero => simp [retTyK] at hu
          | succ f => exact g3 f u (retTyK_alt hz hu)
      · -- successor
        simp only [fmapB, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hbr
        subst hbr
        have hcl : closedn 0 (LM.Init.numL T.iid m) = true := (VRelE.numL T m).closed
        have hI' := inv_bind hI p (VRelE.numL T m) true (fun _ => ⟨m, rfl⟩)
        have hred' : LBEval defaultFlags T.lenv
            (fsub ((p, LM.Init.numL T.iid m) :: θ) (substl (List.cons (.fvar p) List.nil) s)) v := by
          rw [fsub_eq, fmap_substl (closedS_fsubF (closedS_cons hθ p hcl)), ← fsub_eq,
            fsub_cons_not hp]
          have e2 : List.map (fsub ((p, LM.Init.numL T.iid m) :: θ))
              (List.cons (LBTerm.fvar p) List.nil) = List.cons (LM.Init.numL T.iid m) List.nil := by
            simp [fsub_here]
          rw [e2]
          exact hred
        rw [hs0, fsub_fsub1] at hred'
        have hdp : tfind ((p, LM.Init.numL T.iid m) :: θ) cs.discr =
            some (LM.Init.numL T.iid (m + 1)) := by
          rw [tfind_eq, afind_cons_ne _ _ (Ne.symm hpd)]; exact h1
        have e3 : fsub ((p, LM.Init.numL T.iid m) :: θ)
            (.app (.construct T.iid 1 List.nil) (.fvar p)) = LM.Init.numL T.iid (m + 1) := by
          show LBTerm.app (fsub _ (.construct T.iid 1 List.nil)) (fsub _ (.fvar p)) = _
          rw [fsub_here]; rfl
        rw [e3, fsub_cons_same hdp] at hred'
        have hK' : KInv T ((cs.discr, .app (.construct T.iid 1 List.nil) (.fvar p)) :: dropK K p)
            ((p, LM.Init.numL T.iid m) :: θ) := by
          intro y u hy
          rcases List.mem_cons.mp hy with e | hy
          · cases e
            exact ⟨_, hdp, by rw [e3]; exact VRelE.self hN (VRelE.numL T (m + 1))⟩
          · exact kinv_drop hK p _ y u hy
        have hT' := tinv_bind hT p (w := .nat m) (fun u hu => by rw [hpty u hu]; exact .nat m)
        obtain ⟨n, w, g1, g2, g2', g3⟩ := ihs _ _ v hI' hT' (closedS_cons hθ p hcl) hK'
          (fun e he => by rw [fsub_cons_not (hpC e he)]; exact hC e he) hred'
        refine ⟨n + 1, w, ?_, g2, g2', fun f u hu => ?_⟩
        · simp only [evalCode, h2, hs]
          simpa [bindParams] using g1
        · cases f with
          | zero => simp [retTyK] at hu
          | succ f => exact g3 f u (retTyK_alt hs hu)
    | iotaBlock e => cases e
    | iotaSing _ _ hpr' _ _ =>
      rw [natOK_indProp hN] at hpr'; cases hpr'
    | atom h => simp [lbAtom] at h

  | @caseProj D N K ind pars ns br d k tn i x hp name np nf ps hd hx hi hpr hcn hP hpl hnd hpi hfr
      hpC hps hty _ ih =>
    intro θ ρ v hI hT hθ hK hC hev
    obtain ⟨v0, w0, h1, h2, h3⟩ := hI.1 _ hx
    rw [fsub_case, fsub_fvar_of h1] at hev
    cases hev with
    | @iota _ _ ci args _ _ _ _ _ e hdv hcp hbr hlen hlen2 hred =>
      have e0 := VRelE.eq_of_eval hN h3 hdv
      rw [← e0] at h3
      obtain ⟨name', np', nf', ws, mdecl, idecl, cdecl', rfl, hcn', _, _, hc, hl, hm, hcd, hlen', hrel⟩ :=
        h3.inv_ctor hi
      have hci : ci = 0 := by
        cases ci with
        | zero => rfl
        | succ c => simp [fmapB] at hbr
      subst hci
      simp only [fmapB, List.getElem?_cons_zero, Option.some.injEq] at hbr
      subst hbr
      rw [hcn] at hcn'; cases hcn'
      rw [hP] at hc; cases hc
      have hpars : pars = np := by
        simp only [ctorIsPropParsDecl, hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcp
        omega
      subst hpars
      have hfl : ps.length = (args.drop pars).length := by rw [hlen2, hpl]
      have hwl : ps.length = (ws.drop pars).length := by
        rw [hfl, List.length_drop, List.length_drop, hrel.length]
      have hfc : (args.drop pars).all (closedn 0) = true := by
        have := VRelEL.closed hrel
        simp only [List.all_eq_true] at this ⊢
        exact fun a ha => this a (List.mem_of_mem_drop ha)
      obtain ⟨hil, hyi⟩ := List.getElem?_eq_some_iff.mp hpi
      have hrelI := (hrel.drop pars).get i ((args.drop pars)[i]'(by omega))
        ((ws.drop pars)[i]'(by omega)) (by simp) (by simp)
      have hnotps : ∀ y, y ≠ d.fvarId → (y ∈ D ∨ y ∈ N) → y ∉ ps := by
        intro y hyd hy hyp
        obtain ⟨g1, g2⟩ := hps y hyp hyd
        rcases hy with hy | hy
        · exact g1 hy
        · exact g2 hy
      have hI' : Inv T (d.fvarId :: D) (bindN N d.fvarId false) ((ps.zip (args.drop pars)).reverse ++ θ)
          ((d.fvarId, (ws.drop pars)[i]'(by omega)) :: ρ) := by
        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · by_cases hyd : y = d.fvarId
          · subst hyd
            refine ⟨_, _, ?_, by rw [find?_eq, afind_cons_self], hrelI⟩
            rw [tfind_eq, ← hyi, afind_zip_rev θ hnd hfl i hil]
          · have hyD : y ∈ D := by simpa [hyd] using hy
            obtain ⟨v1, w1, g1, g2, g3⟩ := hI.1 y hyD
            exact ⟨v1, w1, by rw [tfind_eq, afind_zip_rev_not θ hfl (hnotps y hyd (.inl hyD))]; exact g1,
              by rw [find?_eq, afind_cons_ne _ _ hyd]; exact g2, g3⟩
        · unfold bindN at hy
          simp only [Bool.false_eq_true, ite_false, List.mem_filter, Bool.not_eq_eq_eq_not,
            Bool.not_true] at hy
          have hyd : y ≠ d.fvarId := fun e => by rw [e] at hy; simp at hy
          obtain ⟨m, v1, g1, g2, g3⟩ := hI.2 y hy.1
          exact ⟨m, v1, by rw [tfind_eq, afind_zip_rev_not θ hfl (hnotps y hyd (.inr hy.1))]; exact g1,
            by rw [find?_eq, afind_cons_ne _ _ hyd]; exact g2, g3⟩
      have hT' : TInv T (d.fvarId :: D) ((d.fvarId, (ws.drop pars)[i]'(by omega)) :: ρ) :=
        tinv_bind hT _ (fun u hu => by rw [hty] at hu; cases hu)
      have hθ' : ClosedS ((ps.zip (args.drop pars)).reverse ++ θ) := by
        intro y u hy
        rw [tfind_eq] at hy
        by_cases hyp : y ∈ ps
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hyp
          rw [afind_zip_rev θ hnd hfl j hj] at hy
          cases hy
          simp only [List.all_eq_true] at hfc
          exact hfc _ (List.getElem_mem _)
        · rw [afind_zip_rev_not θ hfl hyp] at hy; exact hθ y u hy
      have hred' : LBEval defaultFlags T.lenv
          (fsub ((ps.zip (args.drop pars)).reverse ++ θ) (substl (ps.map .fvar).reverse br)) v := by
        rw [fsub_fields hθ hnd hfl hfc hfr]
        exact hred
      have hC' : ∀ e ∈ C, CallOK T (fsub ((ps.zip (args.drop pars)).reverse ++ θ) e.1) e.2.1 e.2.2.1
          e.2.2.2 := by
        intro e he
        have : fsub ((ps.zip (args.drop pars)).reverse ++ θ) e.1 = fsub θ e.1 := by
          rw [fsub_eq, fsub_eq]
          refine fmap_congr _ fun y hy => ?_
          have hyp : y ∉ ps := fun hm => by rw [hpC y hm e he] at hy; cases hy
          unfold fsubF
          rw [tfind_eq, tfind_eq, afind_zip_rev_not θ hfl hyp]
        rw [this]; exact hC e he
      have hK' : KInv T (dropKs K ps) ((ps.zip (args.drop pars)).reverse ++ θ) := by
        intro y u hy
        obtain ⟨g1, g2, g3⟩ := mem_dropKs hy
        obtain ⟨u0, hu0, hue⟩ := hK y u g1
        refine ⟨u0, by rw [tfind_eq, afind_zip_rev_not θ hfl g2, ← tfind_eq, hu0], ?_⟩
        have e : fsub ((ps.zip (args.drop pars)).reverse ++ θ) u = fsub θ u := by
          rw [fsub_eq, fsub_eq]
          refine fmap_congr _ fun z hz => ?_
          have hzp : z ∉ ps := fun hm => by rw [g3 z hm] at hz; cases hz
          unfold fsubF
          rw [tfind_eq, tfind_eq, afind_zip_rev_not θ hfl hzp]
        rw [e]; exact hue
      obtain ⟨n, w, g1, g2, g2', g3⟩ := ih _ _ v hI' hT' hθ' hK' hC' hred'
      have hlet : evalLet T.P 1 ρ d.value = .ok ((ws.drop pars)[i]'(by omega)) := by
        rw [hd]
        simp only [evalLet, h2, hP, Res.ofOption, List.getElem_drop]
        have hb : pars + i < ws.length := by
          have := hwl; simp only [List.length_drop] at this; omega
        rw [List.getElem?_eq_getElem hb]
      refine ⟨_, w, evalCode_let hlet g1, g2, g2', fun f u hu => ?_⟩
      obtain ⟨f', hf'⟩ := retTyK_let hu
      exact g3 f' u hf'
    | iotaBlock e => cases e
    | iotaSing _ _ hpr' => rw [hpr] at hpr'; cases hpr'
    | atom h => simp [lbAtom] at h
  | @letProj D N K t t' s d k tn i x hp p hd hx hpi hi hnp hS hfC hs hty _ ht ih =>
    intro θ ρ v hI hT hθ hK hC hev
    subst ht
    rw [fsub_fsub1] at hev
    obtain ⟨sv, hsv, hev'⟩ := strict_eval hs θ hev
    obtain ⟨v0, w0, h1, h2, h3⟩ := hI.1 _ hx
    have hpv := hS θ v0 sv h1 h3.closed (fun v' h' => VRelE.eq_of_eval hN h3 h') hsv
    cases hpv with
    | proj e hdv hcp hlen hai ha =>
      have e0 := VRelE.eq_of_eval hN h3 hdv
      rw [← e0] at h3
      obtain ⟨name', np', nf', ws, mdecl, idecl, cdecl', rfl, hcn', _, _, hc, hl, hm, hcd, hlen', hrel⟩ :=
        h3.inv_ctor hi
      have hpc : p.paramCount = np' := by
        simp only [ctorIsPropParsDecl, hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcp
        omega
      have hai' := hai
      rw [hpc, hpi] at hai'
      have hb : np' + i < ws.length := by
        have := (List.getElem?_eq_some_iff.mp hai').1
        rw [← hrel.length]; exact this
      have hrelA := hrel.get (np' + i) _ (ws[np' + i]'hb) hai' (List.getElem?_eq_getElem hb)
      have e1 := VRelE.eq_of_eval hN hrelA ha
      subst e1
      have hlet : evalLet T.P 1 ρ d.value = .ok (ws[np' + i]'hb) := by
        rw [hd]
        simp only [evalLet, h2, hc, Res.ofOption]
        rw [List.getElem?_eq_getElem hb]
      have hT' := tinv_bind hT d.fvarId (w := ws[np' + i]'hb) (fun u hu => by rw [hty] at hu; cases hu)
      obtain ⟨n, w', g1, g2, g2', g3⟩ := ih _ _ v (inv_bind hI _ hrelA false (fun e => by cases e))
        hT' (closedS_cons hθ _ hrelA.closed) (kinv_add hK _ _ _ hsv)
        (fun e he => by rw [fsub_cons_not (hfC e he)]; exact hC e he) hev'
      refine ⟨_, w', evalCode_let hlet g1, g2, g2', fun f u hu => ?_⟩
      obtain ⟨f', hf'⟩ := retTyK_let hu
      exact g3 f' u hf'
    | projBlock e => cases e
    | projProp _ _ h2 => exact absurd (hnp _ _ h2) (by simp)
    | atom h => simp [lbAtom] at h
  | caseApp has hnp _ ih =>
    intro θ ρ v hI hT hθ hK hC hev
    rw [fsub_mkApps, fsub_case] at hev
    have hm : ∀ a ∈ _, fsub θ a = a := fun a ha => fsub_noFV (has a ha).2 θ
    rw [List.map_congr_left hm, List.map_id'] at hev
    have h2 := caseApp_eval (fun a ha => (has a ha).1) hnp hev
    apply ih θ ρ v hI hT hθ hK hC
    rw [fsub_case]
    convert h2 using 2
    rw [fmapB_eq, fmapB_eq, List.map_map, List.map_map]
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp, Prod.mk.injEq, true_and]
    rw [← fsub_eq, fsub_mkApps, List.map_congr_left hm, List.map_id']
  | unfold hl hb hnf _ ih =>
    intro θ ρ v hI hT hθ hK hC hev
    rw [fsub_mkApps] at hev
    refine ih θ ρ v hI hT hθ hK hC ?_
    rw [fsub_mkApps, fsub_noFV hnf]
    exact mkApps_congr (fun r hr => const_inv hl hb hr) _ _ hev
  | closedR hs hs' hS hst _ ht ih =>
    intro θ ρ v hI hT hθ hK hC hev
    subst ht
    rw [fsub_fsub1, fsub_noFV hs] at hev
    have h2 := strict_congr hst θ hS v hev
    rw [← fsub_noFV hs' θ, ← fsub_fsub1] at h2
    exact ih θ ρ v hI hT hθ hK hC h2
  | reuse hk hx hst _ ht ih =>
    intro θ ρ v hI hT hθ hK hC hev
    subst ht
    rw [fsub_fsub1] at hev
    obtain ⟨u, hu, hue⟩ := hK _ _ hk
    have h2 := strict_congr hst θ (S' := u) (fun w hw => by
      rw [Test.LBEval.deterministic hw hue]; exact LBEval.idem hue) v hev
    refine ih θ ρ v hI hT hθ hK hC ?_
    rw [fsub_fsub1, fsub_fvar_of hu]
    exact h2
  | zeta ha _ ih =>
    intro θ ρ v hI hT hθ hK hC hev
    rw [fsub_mkApps] at hev
    refine ih θ ρ v hI hT hθ hK hC ?_
    rw [fsub_mkApps, fsub_eq, fmap_csubst (closedS_fsubF hθ), ← fsub_eq]
    exact mkApps_congr (fun r hr => zeta_inv' (earg_eval hN hI ha) hr) _ _ hev
  | beta ha _ ih =>
    intro θ ρ v hI hT hθ hK hC hev
    rw [fsub_mkApps] at hev
    refine ih θ ρ v hI hT hθ hK hC ?_
    rw [fsub_mkApps, fsub_eq, fmap_csubst (closedS_fsubF hθ), ← fsub_eq]
    exact mkApps_congr (fun r hr => beta_inv' (earg_eval hN hI ha) hr) _ _ hev
  | @betaK D N K na b a as c z hcl hca hzD hzN hza hzb hzas hzC _ ih =>
    intro θ ρ v hI hT hθ hK hC hev
    rw [fsub_mkApps, fsub_app, fsub_lambda] at hev
    obtain ⟨r1, h1⟩ := mkApps_head_eval' _ hev
    obtain ⟨-, va, hva⟩ := app_inv h1
    have hvc : closedn 0 va = true :=
      NaturalModel.EraseSim2.LBEval.closed hcl rfl hva (closedn_fsub hθ hca)
    have hmap : (as.map fun a' => fsub ((z, va) :: θ) a') = as.map (fsub θ) :=
      List.map_congr_left fun a' ha' => fsub_cons_not (hzas a' ha') va
    refine ih ((z, va) :: θ) ρ v (inv_ghost hI hzD hzN va) hT (closedS_cons hθ z hvc)
      (kinv_add hK z a va hva) (fun e he => by rw [fsub_cons_not (hzC e he)]; exact hC e he) ?_
    rw [fsub_mkApps, hmap, fsub_eq, fmap_csubst (closedS_fsubF (closedS_cons hθ z hvc)), ← fsub_eq,
      fsub_here, fsub_cons_not hzb]
    exact mkApps_congr (fun r hr => beta_inv' (fun a' h' => Test.LBEval.deterministic h' hva) hr)
      _ _ hev
  | unK hk hst _ ht ih =>
    intro θ ρ v hI hT hθ hK hC hev
    subst ht
    rw [fsub_fsub1] at hev
    obtain ⟨u, hu, hue⟩ := hK _ _ hk
    rw [fsub_fvar_of hu] at hev
    have h2 := strict_congr hst θ (S' := fsub θ _) (fun w hw => by
      rw [Test.LBEval.deterministic hw (LBEval.idem hue)]; exact hue) v hev
    refine ih θ ρ v hI hT hθ hK hC ?_
    rw [fsub_fsub1]
    exact h2
  | caseB hV hs hvals hst _ ht ih =>
    intro θ ρ v hI hT hθ hK hC hev
    subst ht
    rw [fsub_fsub1] at hev
    obtain ⟨s0, hk, hS⟩ := hV
    obtain ⟨u, hu, hue⟩ := hK _ _ hk
    have huV := hS θ u hθ (inv_numL hI) hK hue
    have hsu := fsub_only hs hu
    have hu' := hvals u huV
    have h2 := strict_congr hst θ (S' := u) (fun w hw => by
      rw [hsu] at hw
      rw [Test.LBEval.deterministic hw hu']
      exact LBEval.idem hue) v hev
    refine ih θ ρ v hI hT hθ hK hC ?_
    rw [fsub_fsub1, fsub_fvar_of hu]
    exact h2
  | iotaC hd hdfv hafv hdv hnp hbr _ ih =>
    intro θ ρ v hI hT hθ hK hC hev
    rw [fsub_case, fsub_noFV hdfv] at hev
    cases hev with
    | iota e hd' hcp hbr' hlen hlen2 hred =>
      have e1 := hdv _ hd'
      rw [hd] at e1
      obtain ⟨-, rfl, rfl⟩ := mkApps_construct_inj e1
      rw [fmapB_eq, List.getElem?_map, hbr] at hbr'
      cases hbr'
      refine ih θ ρ v hI hT hθ hK hC ?_
      unfold iotaRed at hred ⊢
      rw [fsub_eq, fmap_substl (closedS_fsubF hθ), ← fsub_eq]
      rw [List.map_congr_left (fun a ha => fsub_noFV (hafv a
        (List.mem_of_mem_drop (List.mem_reverse.mp ha))) θ), List.map_id']
      exact hred
    | iotaBlock e => cases e
    | iotaSing _ _ hpr => exact absurd (hnp _ _ hpr) (by simp)
    | atom h => simp [lbAtom] at h
  | @ghostS D N K t t' s x z c hcl hcs hzD hzN hzs hzt hzx hzC hst _ ht ih =>
    intro θ ρ v hI hT hθ hK hC hev
    subst ht
    rw [fsub_fsub1] at hev
    obtain ⟨sv, hsv, hev'⟩ := strict_eval hst θ hev
    have hvc : closedn 0 sv = true :=
      NaturalModel.EraseSim2.LBEval.closed hcl rfl hsv (closedn_fsub hθ hcs)
    refine ih ((z, sv) :: θ) ρ v (inv_ghost hI hzD hzN sv) hT (closedS_cons hθ z hvc)
      (kinv_add hK z s sv hsv) (fun e he => by rw [fsub_cons_not (hzC e he)]; exact hC e he) ?_
    rw [fsub_fsub1, fsub_here]
    have e : fsub ((x, sv) :: (z, sv) :: θ) t' = fsub ((x, sv) :: θ) t' := by
      rw [fsub_eq, fsub_eq]
      refine fmap_congr t' fun y hy => ?_
      have hyz : y ≠ z := fun e => by subst e; rw [hzt] at hy; cases hy
      have hzy : (z == y) = false := by
        cases h : (z == y)
        · rfl
        · exact absurd ((fv_beq_iff z y).mp h).symm hyz
      simp only [fsubF_cons, hzy, Bool.false_eq_true, ↓reduceIte]
    rw [e]
    exact hev'
  | caseC hV hs hu hvals hst _ ht ih =>
    intro θ ρ v hI hT hθ hK hC hev
    subst ht
    rw [fsub_fsub1] at hev
    obtain ⟨s0, hk, hS⟩ := hV
    obtain ⟨w0, hw0, hwe⟩ := hK _ _ hk
    have hwV := hS θ w0 hθ (inv_numL hI) hK hwe
    have hsu := fsub_only hs hw0
    have hu' := hvals w0 hwV
    have h2 := strict_congr hst θ (S' := _) (fun w hw => by
      rw [hsu] at hw
      rw [Test.LBEval.deterministic hw hu']
      exact LBEval.idem hu') v hev
    refine ih θ ρ v hI hT hθ hK hC ?_
    rw [fsub_fsub1, fsub_noFV hu]
    exact h2
  | betaS ha hst _ ht ih =>
    intro θ ρ v hI hT hθ hK hC hev
    subst ht
    rw [fsub_fsub1] at hev
    have h2 := strict_congr hst θ (S' := fsub θ (csubst _ 0 _)) (fun r hr => by
      rw [fsub_eq, fmap_csubst (closedS_fsubF hθ), ← fsub_eq]
      exact beta_inv' (earg_eval hN hI ha) hr) v hev
    refine ih θ ρ v hI hT hθ hK hC ?_
    rw [fsub_fsub1]
    exact h2
  | @caseFloat D N K t' x ip s brs c hst hbr _ ih =>
    intro θ ρ v hI hT hθ hK hC hev
    rw [fsub_fsub1] at hev
    obtain ⟨sv, hsv, hev'⟩ := strict_eval hst θ hev
    rw [fsub_case] at hsv
    refine ih θ ρ v hI hT hθ hK hC ?_
    rw [fsub_case]
    cases hsv with
    | iota e hd hcp hbr' hlen hlen2 hred =>
      rw [fmapB_eq, List.getElem?_map] at hbr'
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hbr'
      have h0 : b0.1 = List.nil := hbr b0 (List.mem_of_getElem? hb0)
      have hnil := List.length_eq_zero_iff.mp (hlen2.trans (by rw [h0]; rfl))
      refine .iota e hd hcp (br := (b0.1, fmap (fsubF θ) (fsub (List.cons (x, b0.2) List.nil) t')))
        ?_ hlen (by rw [hnil, h0]; rfl) ?_
      · rw [fmapB_eq, List.getElem?_map, List.getElem?_map, hb0]; rfl
      · unfold iotaRed at hred ⊢
        rw [hnil] at hred ⊢
        change LBEval defaultFlags T.lenv (fmap (fsubF θ) b0.2) _ at hred
        change LBEval defaultFlags T.lenv (fmap (fsubF θ) _) v
        rw [← fsub_eq, fsub_fsub1]
        rw [← fsub_eq] at hred
        exact strict_congr hst θ (S' := fsub θ b0.2) (fun w hw => by
          rw [Test.LBEval.deterministic hw (LBEval.idem hred)]; exact hred) v hev'
    | iotaBlock e => cases e
    | iotaSing hp hd hpr hbrs hred =>
      rw [fmapB_eq] at hbrs
      obtain ⟨b0, rfl⟩ : ∃ b0, brs = List.cons b0 List.nil := by
        cases brs with
        | nil => cases hbrs
        | cons b0 bs => cases bs with
          | nil => exact ⟨b0, rfl⟩
          | cons _ _ => cases hbrs
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hbrs
      obtain ⟨rfl, rfl⟩ := hbrs
      have h0 : b0.1 = List.nil := hbr b0 List.mem_cons_self
      refine .iotaSing hp hd hpr (n := b0.1)
        (f := fmap (fsubF θ) (fsub (List.cons (x, b0.2) List.nil) t')) (by rw [fmapB_eq]; rfl) ?_
      rw [h0] at hred ⊢
      change LBEval defaultFlags T.lenv (fmap (fsubF θ) b0.2) _ at hred
      change LBEval defaultFlags T.lenv (fmap (fsubF θ) _) v
      rw [← fsub_eq, fsub_fsub1]
      rw [← fsub_eq] at hred
      exact strict_congr hst θ (S' := fsub θ b0.2) (fun w hw => by
        rw [Test.LBEval.deterministic hw (LBEval.idem hred)]; exact hred) v hev'
    | atom h => simp [lbAtom] at h
  | @caseFloatF D N K t' x ip s brs c hst hcl _ ih =>
    intro θ ρ v hI hT hθ hK hC hev
    rw [fsub_fsub1] at hev
    obtain ⟨sv, hsv, hev'⟩ := strict_eval hst θ hev
    rw [fsub_case] at hsv
    refine ih θ ρ v hI hT hθ hK hC ?_
    rw [fsub_case]
    cases hsv with
    | iota e hd hcp hbr' hlen hlen2 hred =>
      rw [fmapB_eq, List.getElem?_map] at hbr'
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hbr'
      refine .iota e hd hcp (br := (b0.1, fmap (fsubF θ) (fsub (List.cons (x, b0.2) List.nil) t')))
        ?_ hlen hlen2 ?_
      · rw [fmapB_eq, List.getElem?_map, List.getElem?_map, hb0]; rfl
      · unfold iotaRed at hred ⊢
        change LBEval defaultFlags T.lenv (substl _ (fmap (fsubF θ) b0.2)) _ at hred
        change LBEval defaultFlags T.lenv (substl _ (fmap (fsubF θ) _)) v
        rw [← fsub_eq, fsub_fsub1, substl_fsub_strict hθ hst hcl]
        rw [← fsub_eq] at hred
        exact strict_congr hst θ (fun w hw => by
          rw [Test.LBEval.deterministic hw (LBEval.idem hred)]; exact hred) v hev'
    | iotaBlock e => cases e
    | iotaSing hp hd hpr hbrs hred =>
      rw [fmapB_eq] at hbrs
      obtain ⟨b0, rfl⟩ : ∃ b0, brs = List.cons b0 List.nil := by
        cases brs with
        | nil => cases hbrs
        | cons b0 bs => cases bs with
          | nil => exact ⟨b0, rfl⟩
          | cons _ _ => cases hbrs
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hbrs
      obtain ⟨rfl, rfl⟩ := hbrs
      refine .iotaSing hp hd hpr (n := b0.1)
        (f := fmap (fsubF θ) (fsub (List.cons (x, b0.2) List.nil) t')) (by rw [fmapB_eq]; rfl) ?_
      change LBEval defaultFlags T.lenv (substl _ (fmap (fsubF θ) b0.2)) _ at hred
      rw [← fsub_eq, fsub_fsub1, substl_fsub_strict hθ hst hcl]
      rw [← fsub_eq] at hred
      exact strict_congr hst θ (fun w hw => by
        rw [Test.LBEval.deterministic hw (LBEval.idem hred)]; exact hred) v hev'
    | atom h => simp [lbAtom] at h
  | replS hR hst _ ht ih =>
    intro θ ρ v hI hT hθ hK hC hev
    subst ht
    rw [fsub_fsub1] at hev
    have h2 := strict_congr hst θ (S' := fsub θ _)
      (fun r hr => hR θ r hθ (inv_numL hI) hK hr) v hev
    refine ih θ ρ v hI hT hθ hK hC ?_
    rw [fsub_fsub1]
    exact h2
  | @caseV D N K t cs V hx hV hshape _ ih =>
    intro θ ρ v hI hT hθ hK hC hev
    obtain ⟨v0, w0, h1, h2, h3⟩ := hI.1 _ hx
    obtain ⟨s0, hk, hS⟩ := hV
    obtain ⟨u, hu, hue⟩ := hK _ _ hk
    rw [h1] at hu
    cases hu
    have huV := hS θ v0 hθ (inv_numL hI) hK hue
    obtain ⟨ind, c, name, code, rfl, hne, hcn, halt⟩ := hshape _ huV
    obtain ⟨name', np, nf, ws, mdecl, idecl, cdecl, rfl, hcn', -, -, hc, -, -, -, -, hrel⟩ :=
      VRelE.inv_ctor (args := List.nil) h3 hne
    rw [hcn] at hcn'
    cases hcn'
    cases hrel
    have hred : LBEval defaultFlags T.lenv
        (fsub θ (fsub (List.cons (cs.discr, .construct ind c List.nil) List.nil) t)) v := by
      rw [fsub_fsub1, fsub_noFV (B := .construct ind c List.nil) (fun _ => rfl), fsub_cons_same h1]
      exact hev
    have hK' : KInv T ((cs.discr, .construct ind c List.nil) :: K) θ := by
      intro y u hy
      rcases List.mem_cons.mp hy with e | hy
      · cases e
        exact ⟨_, h1, by rw [fsub_noFV (B := .construct ind c List.nil) (fun _ => rfl)]; exact VRelE.self hN h3⟩
      · exact hK y u hy
    obtain ⟨n, w, g1, g2, g2', g3⟩ := ih _ ind c name code huV rfl hcn halt θ ρ v hI hT hθ hK' hC hred
    refine ⟨n + 1, w, ?_, g2, g2', fun f u hu => ?_⟩
    · simp only [evalCode, h2, halt, hc]
      simpa [bindParams] using g1
    · cases f with
      | zero => simp [retTyK] at hu
      | succ f => exact g3 f u (retTyK_alt halt hu)

end LcnfProof.KlSim
