import Middle.E2E.RealRelRec

/-!
# Rules in the form that `#real_fun` uses

The program that applies them is `RealRelGen.lean`. Premises on declarations are equations with a literal, which hold by evaluation.
-/

set_option autoImplicit false

namespace KleeneReal
open Lean Erasure EraseProof EraseProof.Nest LcnfProof.Keq
open LcnfProof.Init.HOpInv (lbvB)

universe u v w

variable {P : List ConstantInfo}

/-- The type of a `casesOn`, the position of its major premise, and its arity. -/
def casesD (P : List ConstantInfo) (c : Name) : Option (Name × ℕ × ℕ) := ((srcEnv P).casesOn? c).map fun iv => (iv.name, casesMajor iv, casesArity iv)

theorem Runs.casesG {c : Name} {us : List Level} {as fs : List Lean.Expr} {m mv alt v : Lean.Expr} {T : Name} {maj ar i : ℕ}
    (hc : casesD P c = some (T, maj, ar)) (hl : as.length = ar) (hm : as[maj]? = some m) (hv : ctorView (srcEnv P) T mv = some (i, fs))
    (ha : as[maj + 1 + i]? = some alt) (h : Runs P m mv) (hr : Runs P (mkAppN alt fs.toArray) v) : Runs P (mkAppN (.const c us) as.toArray) v := by
  unfold casesD at hc
  obtain ⟨iv, h1, h2⟩ := Option.map_eq_some_iff.1 hc
  cases h2
  exact .casesAt h1 hl hm h hv ha hr

theorem tyEv_run {ρ : List Lean.Expr} (hρ : EnvOK P ρ) {e : Lean.Expr} (h : (tyEv P ρ e).isSome = true) : ∃ v, Runs P (sub ρ 0 e) v ∧ Val P v := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  exact ⟨v, tyEv_ok hρ hv⟩

/-- One more argument of a constant without a rule. -/
theorem Runs.atomApp {f f' a w : Lean.Expr} (hf : Free P f) (h : Runs P f f') (hv : Val P f') (hc : congHeadB (srcEnv P) f' = true) (hf' : Free P f')
    (ha : Runs P a w) (hw : Val P w) : Runs P (.app f a) (.app f' w) ∧ Val P (.app f' w) :=
  ⟨fun C => .appCong (not_short_of (hf a)) (h C) (not_blocksCong_of_congHeadB hc) (ha C), ⟨hv.lbv, hw.lbv⟩,
    fun C => .appCong (not_short_of (hf' w)) (hv.run C) (not_blocksCong_of_congHeadB hc) (hw.run C)⟩

/-- **A recursor without arguments** has its η-expansion `e` as its value. -/
theorem Runs.etaAt {c : Name} {us : List Level} {e : Lean.Expr} (h : (srcEnv P).etaSpine? c us .nil = some e) (hl : lbvB 0 e = true) :
    Runs P (.const c us) (sub .nil 0 e) := by
  rw [sub_closed (LcnfProof.Init.HOpInv.lbv_of_B hl)]
  exact fun _ => .eta (as := .nil) h

def lamHead (e : Lean.Expr) : Bool := match e.getAppFn with
  | .lam .. => true
  | _ => false

theorem Free.of_lam {f : Lean.Expr} (h : lamHead f = true) : Free P f := fun a => by
  unfold lamHead at h
  unfold shortB
  rw [show (Lean.Expr.app f a).getAppFn = f.getAppFn from rfl]
  cases hf : f.getAppFn <;> simp_all

theorem Rep.arr_lam {α : Sort u} {β : α → Sort v} {A : Rep P α} {B : ∀ x, Rep P (β x)} {w : Lean.Expr} {f : ∀ x, β x} (h : (Rep.arr A B).R w f) : lamHead w = true := by
  obtain ⟨-, n, T, b, bi, rfl, -⟩ := h; rfl

theorem MotOK.clo {ρ : List Lean.Expr} (hρ : EnvOK P ρ) {R : Lean.Expr → Prop} (hR : ∀ w, R w → Val P w) {n : Name} {T b : Lean.Expr} {bi : BinderInfo}
    (hl : lbvB ρ.length (.lam n T b bi) = true) (h : ∀ w, (tyEv P (w :: ρ) b).isSome = true) : MotOK P R (sub ρ 0 (.lam n T b bi)) :=
  ⟨⟨_, _, _, _, rfl⟩, .clo hρ hl, fun w hw => by
    obtain ⟨v, h1, h2⟩ := tyEv_run (hρ.cons (hR w hw)) (h w)
    exact ⟨v, h2, fun a ha => .appClo hρ Free.lam (.lam _ _ _ _) ha (hR w hw) h1⟩⟩

theorem FunOK.clo {ι : Sort u} {C : ι → Sort v} {D : ι → Sort w} {I : Lean.Expr → ι → Prop} (hI : ∀ w t, I w t → Val P w) {B : ∀ t, Rep P (D t)}
    {A : ∀ t, Rep P (C t)} {ρ : List Lean.Expr} (hρ : EnvOK P ρ) {n n' : Name} {T T' b : Lean.Expr} {bi bi' : BinderInfo}
    (hl : lbvB ρ.length (.lam n T (.lam n' T' b bi') bi) = true) {G : ∀ t, D t → C t}
    (h : ∀ w t, I w t → ∀ x d, (B t).R x d → Ev (sub (x :: w :: ρ) 0 b) (A t) (G t d)) :
    FunOK I B A (sub ρ 0 (.lam n T (.lam n' T' b bi') bi)) G :=
  ⟨⟨_, _, _, _, _, _, _, rfl⟩, .clo hρ hl, fun w t hw x d hx a a' ha ha' => by
    obtain ⟨v, h1, h2⟩ := h w t hw x d hx
    exact ⟨v, .appClo (hρ.cons (hI w t hw)) (fun _ => rfl) (.appClo hρ Free.lam (.lam _ _ _ _) ha (hI w t hw) (.lam _ _ _ _)) ha' ((B t).val hx) h1, h2⟩⟩

/-- **The recursor of `Nat`** with four arguments, at representations of the case of `0` and of the step. -/
theorem Ev.natRec (hP : natCtorsOK P = true) (h : natRecB P = true) {C : ℕ → Sort v} (A : ∀ t, Rep P (C t)) (us : List Level) {M z s m vz vs w : Lean.Expr}
    {t : ℕ} {x : C 0} {f : ∀ n, C n → C (n + 1)} (hz : Runs P z vz) (hx : (A 0).R vz x) (hs : Runs P s vs)
    (hf : (Rep.arr (Rep.nat hP) fun n => Rep.arr (A n) fun _ => A (n + 1)).R vs f) (hm : Runs P m w) (hw : IsNum w t) :
    Ev (.app (.app (.app (.app (.const ``Nat.rec us) M) z) s) m) (A t) (Nat.rec (motive := C) x f t) :=
  Runs.natRecR h us M hz hs ((A 0).val hx).run (Rep.val _ hf).run (fun n v => (A n).R v (Nat.rec (motive := C) x f n)) ⟨_, ((A 0).val hx).run, hx⟩
    (fun k u r hu hr => by
      obtain ⟨g, hg, hg'⟩ := Rep.arr_app (.of_lam (Rep.arr_lam hf)) (Rep.val _ hf).run hf (hu.val hP).run hu
      have := Rep.arr_app (.of_lam (f := .app vs u) (show lamHead vs = true from Rep.arr_lam hf)) hg hg' ((A k).val hr).run hr
      exact this) hw hm

/-- **The recursor of `List`** with five arguments. -/
theorem Ev.listRec (h : ListDecls P) {α : Type u} (E : Rep P α) {C : List α → Sort v} (A : ∀ t, Rep P (C t)) (us : List Level)
    {T M z s m vz vs w : Lean.Expr} {t : List α} {x : C .nil} {f : ∀ a l, C l → C (a :: l)} (hz : Runs P z vz) (hx : (A .nil).R vz x) (hs : Runs P s vs)
    (hf : (Rep.arr E fun a => Rep.arr (Rep.list h.nil h.cons E) fun l => Rep.arr (A l) fun _ => A (a :: l)).R vs f) (hm : Runs P m w)
    (hw : ListR P E.R w t) :
    Ev (.app (.app (.app (.app (.app (.const ``List.rec us) T) M) z) s) m) (A t) (List.rec (motive := C) x f t) :=
  Runs.listRecR h us T M E ((A .nil).val hx).run (Rep.val _ hf).run (fun l v => (A l).R v (List.rec (motive := C) x f l)) ⟨_, ((A .nil).val hx).run, hx⟩
    (fun a l u ul r hu hl hr => by
      have hv : lamHead vs = true := Rep.arr_lam hf
      obtain ⟨g, hg, hg'⟩ := Rep.arr_app (.of_lam hv) (Rep.val _ hf).run hf (E.val hu).run hu
      obtain ⟨g', hk, hk'⟩ := Rep.arr_app (.of_lam (f := .app vs u) hv) hg hg' ((Rep.list h.nil h.cons E).val hl).run hl
      have := Rep.arr_app (.of_lam (f := .app (.app vs u) ul) hv) hk hk' ((A l).val hr).run hr
      exact this) hw hz hs hm

/-- **The specification of the end theorems** from a representation at `Nat → Nat`. -/
theorem RunsTo.of_ev {c : Name} {g : ℕ → ℕ} {hP : natCtorsOK P = true} (hc : runsB P c = true) (hs : Free P (.const c .nil))
    (h : Ev (.const c .nil) (.arr (.nat hP) fun _ => .nat hP) g) : RunsTo P c g :=
  ⟨hc, fun k => by obtain ⟨w, hr, hw⟩ := h; exact Rep.arr_app hs hr hw (.lit k) (IsNum.lit k)⟩

end KleeneReal
