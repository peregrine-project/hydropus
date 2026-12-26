import LcnfProof.KlSim.Subst
import EraseProof.Test.LBEval

/-!
# Strict positions of λ□ evaluation

LCNF evaluates the value of a `let` before its continuation; the kernel front's term has the
corresponding subterm in place. Where that subterm sits at a position that weak call-by-value
evaluation always evaluates (`StrictAt x t`: the variable `x` occurs exactly once in `t`, in the
function or the argument of an application, the bound value of a `let`, the discriminant of a
`case` or of a projection), every evaluation of the term evaluates the subterm, and replacing the
subterm by a term with the same values does not change the result.

* `app_congr`, `letIn_congr`, `case_congr`, `proj_congr`: evaluation depends on the evaluated
  subterms only through their values (one case per rule of `LBEval`).
* `strict_exists`, `strict_congr`, `strict_eval`: the subterm at a strict position evaluates, and
  the term with that value in its place evaluates to the same result.
-/

open Lean

namespace LcnfProof.KlSim
open EraseProof

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-! ## Congruence -/

theorem app_congr {f f' a a' r : LBTerm} (hf : ∀ v, LBEval fl lenv f v → LBEval fl lenv f' v)
    (ha : ∀ v, LBEval fl lenv a v → LBEval fl lenv a' v) (h : LBEval fl lenv (.app f a) r) :
    LBEval fl lenv (.app f' a') r := by
  cases h with
  | box h1 h2 => exact .box (hf _ h1) (ha _ h2)
  | beta h1 h2 h3 => exact .beta (hf _ h1) (ha _ h2) h3
  | fix e h1 h2 h3 h4 => exact .fix e (hf _ h1) (ha _ h2) h3 h4
  | fixValue e h1 h2 h3 h4 => exact .fixValue e (hf _ h1) (ha _ h2) h3 h4
  | fix' e h1 h2 h3 h4 => exact .fix' e (hf _ h1) h2 (ha _ h3) h4
  | construct e h0 h1 h2 h3 => exact .construct e h0 (hf _ h1) h2 (ha _ h3)
  | appCong h1 h2 h3 => exact .appCong (hf _ h1) h2 (ha _ h3)
  | atom h => simp [lbAtom] at h

theorem app_inv {f a r : LBTerm} (h : LBEval fl lenv (.app f a) r) :
    (∃ f', LBEval fl lenv f f') ∧ ∃ a', LBEval fl lenv a a' := by
  cases h with
  | box h1 h2 => exact ⟨⟨_, h1⟩, _, h2⟩
  | beta h1 h2 _ => exact ⟨⟨_, h1⟩, _, h2⟩
  | fix _ h1 h2 _ _ => exact ⟨⟨_, h1⟩, _, h2⟩
  | fixValue _ h1 h2 _ _ => exact ⟨⟨_, h1⟩, _, h2⟩
  | fix' _ h1 _ h3 _ => exact ⟨⟨_, h1⟩, _, h3⟩
  | construct _ _ h1 _ h3 => exact ⟨⟨_, h1⟩, _, h3⟩
  | appCong h1 _ h3 => exact ⟨⟨_, h1⟩, _, h3⟩
  | atom h => simp [lbAtom] at h

theorem letIn_congr {na : BinderName} {b b' c r : LBTerm}
    (hb : ∀ v, LBEval fl lenv b v → LBEval fl lenv b' v) (h : LBEval fl lenv (.letIn na b c) r) :
    LBEval fl lenv (.letIn na b' c) r := by
  cases h with
  | zeta h1 h2 => exact .zeta (hb _ h1) h2
  | atom h => simp [lbAtom] at h

theorem letIn_inv {na : BinderName} {b c r : LBTerm} (h : LBEval fl lenv (.letIn na b c) r) :
    ∃ v, LBEval fl lenv b v := by
  cases h with
  | zeta h1 _ => exact ⟨_, h1⟩
  | atom h => simp [lbAtom] at h

theorem case_congr {ip : InductiveId × Nat} {d d' r : LBTerm} {brs : List (List BinderName × LBTerm)}
    (hd : ∀ v, LBEval fl lenv d v → LBEval fl lenv d' v) (h : LBEval fl lenv (.case ip d brs) r) :
    LBEval fl lenv (.case ip d' brs) r := by
  cases h with
  | iota e h1 h2 h3 h4 h5 h6 => exact .iota e (hd _ h1) h2 h3 h4 h5 h6
  | iotaBlock e h1 h2 h3 h4 h5 h6 => exact .iotaBlock e (hd _ h1) h2 h3 h4 h5 h6
  | iotaSing e h1 h2 h3 h4 => exact .iotaSing e (hd _ h1) h2 h3 h4
  | atom h => simp [lbAtom] at h

theorem case_inv {ip : InductiveId × Nat} {d r : LBTerm} {brs : List (List BinderName × LBTerm)}
    (h : LBEval fl lenv (.case ip d brs) r) : ∃ v, LBEval fl lenv d v := by
  cases h with
  | iota _ h1 _ _ _ _ _ => exact ⟨_, h1⟩
  | iotaBlock _ h1 _ _ _ _ _ => exact ⟨_, h1⟩
  | iotaSing _ h1 _ _ _ => exact ⟨_, h1⟩
  | atom h => simp [lbAtom] at h

theorem proj_congr {p : ProjectionInfo} {d d' r : LBTerm}
    (hd : ∀ v, LBEval fl lenv d v → LBEval fl lenv d' v) (h : LBEval fl lenv (.proj p d) r) :
    LBEval fl lenv (.proj p d') r := by
  cases h with
  | proj e h1 h2 h3 h4 h5 => exact .proj e (hd _ h1) h2 h3 h4 h5
  | projBlock e h1 h2 h3 h4 h5 => exact .projBlock e (hd _ h1) h2 h3 h4 h5
  | projProp e h1 h2 => exact .projProp e (hd _ h1) h2
  | atom h => simp [lbAtom] at h

theorem proj_inv {p : ProjectionInfo} {d r : LBTerm} (h : LBEval fl lenv (.proj p d) r) :
    ∃ v, LBEval fl lenv d v := by
  cases h with
  | proj _ h1 _ _ _ _ => exact ⟨_, h1⟩
  | projBlock _ h1 _ _ _ _ => exact ⟨_, h1⟩
  | projProp _ h1 _ => exact ⟨_, h1⟩
  | atom h => simp [lbAtom] at h

/-! ## Strict positions -/

/-- `x` occurs exactly once in `t`, at a position that evaluation always evaluates. -/
inductive StrictAt (x : FVarId) : LBTerm → Prop
  | here : StrictAt x (.fvar x)
  | appL {f a : LBTerm} : StrictAt x f → hasFVar x a = false → StrictAt x (.app f a)
  | appR {f a : LBTerm} : hasFVar x f = false → StrictAt x a → StrictAt x (.app f a)
  | letIn {na : BinderName} {b c : LBTerm} : StrictAt x b → hasFVar x c = false →
      StrictAt x (.letIn na b c)
  | case {ip : InductiveId × Nat} {d : LBTerm} {brs : List (List BinderName × LBTerm)} :
      StrictAt x d → hasFVarB x brs = false → StrictAt x (.case ip d brs)
  | proj {p : ProjectionInfo} {d : LBTerm} : StrictAt x d → StrictAt x (.proj p d)

/-- The function of `fsub`. -/
def fsubF (θ : List (FVarId × LBTerm)) (y : FVarId) : LBTerm := (tfind θ y).getD (.fvar y)

theorem fsub_eq (θ : List (FVarId × LBTerm)) : fsub θ = fmap (fsubF θ) := rfl

theorem fsubF_cons (x : FVarId) (S : LBTerm) (θ : List (FVarId × LBTerm)) (y : FVarId) :
    fsubF ((x, S) :: θ) y = if (x == y) = true then S else fsubF θ y := by
  unfold fsubF tfind
  by_cases h : (x == y) = true <;> simp [List.find?, h]

/-- Outside the free variables of `t`, the binding of `x` does not matter. -/
theorem fsub_cons_of_not {x : FVarId} {t : LBTerm} (h : hasFVar x t = false) (S S' : LBTerm)
    (θ : List (FVarId × LBTerm)) : fsub ((x, S) :: θ) t = fsub ((x, S') :: θ) t := by
  rw [fsub_eq, fsub_eq]
  refine fmap_congr t fun y hy => ?_
  rw [fsubF_cons, fsubF_cons]
  have : (x == y) = false := by
    cases hxy : (x == y)
    · rfl
    · rw [(fv_beq_iff x y).mp hxy, hy] at h; cases h
  simp [this]

theorem fsubB_cons_of_not {x : FVarId} {brs : List (List BinderName × LBTerm)}
    (h : hasFVarB x brs = false) (S S' : LBTerm) (θ : List (FVarId × LBTerm)) :
    fmapB (fsubF ((x, S) :: θ)) brs = fmapB (fsubF ((x, S') :: θ)) brs := by
  refine fmapB_congr brs fun y hy => ?_
  rw [fsubF_cons, fsubF_cons]
  have : (x == y) = false := by
    cases hxy : (x == y)
    · rfl
    · rw [(fv_beq_iff x y).mp hxy, hy] at h; cases h
  simp [this]

theorem fsub_here (x : FVarId) (S : LBTerm) (θ : List (FVarId × LBTerm)) :
    fsub ((x, S) :: θ) (.fvar x) = S := by
  rw [fsub_eq]; simp [fmap, fsubF_cons, (fv_beq_iff x x).mpr rfl]

theorem fsub_app (θ : List (FVarId × LBTerm)) (f a : LBTerm) :
    fsub θ (.app f a) = .app (fsub θ f) (fsub θ a) := rfl
theorem fsub_letIn (θ : List (FVarId × LBTerm)) (na : BinderName) (b c : LBTerm) :
    fsub θ (.letIn na b c) = .letIn na (fsub θ b) (fsub θ c) := rfl
theorem fsub_case (θ : List (FVarId × LBTerm)) (ip : InductiveId × Nat) (d : LBTerm)
    (brs : List (List BinderName × LBTerm)) :
    fsub θ (.case ip d brs) = .case ip (fsub θ d) (fmapB (fsubF θ) brs) := rfl
theorem fsub_proj (θ : List (FVarId × LBTerm)) (p : ProjectionInfo) (d : LBTerm) :
    fsub θ (.proj p d) = .proj p (fsub θ d) := rfl

theorem strict_congr {x : FVarId} {t : LBTerm} (hs : StrictAt x t) {S S' : LBTerm}
    (θ : List (FVarId × LBTerm)) (hS : ∀ v, LBEval fl lenv S v → LBEval fl lenv S' v) :
    ∀ r, LBEval fl lenv (fsub ((x, S) :: θ) t) r → LBEval fl lenv (fsub ((x, S') :: θ) t) r := by
  induction hs with
  | here => rw [fsub_here, fsub_here]; exact hS
  | appL _ ha ih =>
    intro r h; rw [fsub_app] at h ⊢; rw [fsub_cons_of_not ha S' S]
    exact app_congr ih (fun _ h => h) h
  | appR hf _ ih =>
    intro r h; rw [fsub_app] at h ⊢; rw [fsub_cons_of_not hf S' S]
    exact app_congr (fun _ h => h) ih h
  | letIn _ hc ih =>
    intro r h; rw [fsub_letIn] at h ⊢; rw [fsub_cons_of_not hc S' S]
    exact letIn_congr ih h
  | case _ hb ih =>
    intro r h; rw [fsub_case] at h ⊢; rw [fsubB_cons_of_not hb S' S]
    exact case_congr ih h
  | proj _ ih =>
    intro r h; rw [fsub_proj] at h ⊢
    exact proj_congr ih h

theorem strict_exists {x : FVarId} {t : LBTerm} (hs : StrictAt x t) {S : LBTerm}
    (θ : List (FVarId × LBTerm)) :
    ∀ r, LBEval fl lenv (fsub ((x, S) :: θ) t) r → ∃ v, LBEval fl lenv S v := by
  induction hs with
  | here => intro r h; rw [fsub_here] at h; exact ⟨r, h⟩
  | appL _ _ ih =>
    intro r h; rw [fsub_app] at h
    obtain ⟨⟨f', hf⟩, -⟩ := app_inv h; exact ih f' hf
  | appR _ _ ih =>
    intro r h; rw [fsub_app] at h
    obtain ⟨-, a', ha⟩ := app_inv h; exact ih a' ha
  | letIn _ _ ih =>
    intro r h; rw [fsub_letIn] at h
    obtain ⟨v, hv⟩ := letIn_inv h; exact ih v hv
  | case _ _ ih =>
    intro r h; rw [fsub_case] at h
    obtain ⟨v, hv⟩ := case_inv h; exact ih v hv
  | proj _ ih =>
    intro r h; rw [fsub_proj] at h
    obtain ⟨v, hv⟩ := proj_inv h; exact ih v hv

/-- **Evaluation at a strict position.** If the term with `S` at the strict position of `x`
evaluates to `r`, then `S` evaluates to some `sv`, and the term with `sv` in its place evaluates
to `r`. -/
theorem strict_eval {x : FVarId} {t : LBTerm} (hs : StrictAt x t) {S r : LBTerm}
    (θ : List (FVarId × LBTerm)) (h : LBEval fl lenv (fsub ((x, S) :: θ) t) r) :
    ∃ sv, LBEval fl lenv S sv ∧ LBEval fl lenv (fsub ((x, sv) :: θ) t) r := by
  obtain ⟨sv, hsv⟩ := strict_exists hs θ r h
  refine ⟨sv, hsv, strict_congr hs θ (fun v hv => ?_) r h⟩
  rw [Test.LBEval.deterministic hv hsv]
  exact LBEval.idem hsv

end LcnfProof.KlSim
