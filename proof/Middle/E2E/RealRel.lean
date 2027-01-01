import LcnfProof.Init.HOpInv
import Middle.E2E.RealRunsList
import Middle.E2E.RealRunsStep

/-!
# Representations of Lean values by values of the source

A source term is evaluated in an environment `ρ`, a list of closed values for its loose variables (`sub ρ 0 e`). A `Rep P α` says which values represent
an element of `α`. The rules here follow the constructs of a term, so that a metaprogram can apply them (`RealRelGen.lean`).

* `Val`: a closed term that evaluates to itself. `EnvOK`: an environment of values.
* `Rep.nat`, `Rep.any`, `Rep.arr`: numbers, elements of which nothing is said (types), functions. `Ev e A x`: `e` evaluates to a representation of `x`.
* `Runs.app`, `Runs.unfoldAs`, `Runs.casesAt`, `Runs.projAt`, ...: one rule for each construct of a term.
* `tyEv`: an evaluator of types under an environment.
* `Runs.natRecR`: the recursor of `Nat` at all numerals, for a relation on the results.
-/

set_option autoImplicit false

namespace KleeneReal
open Lean Erasure EraseProof EraseProof.Nest LcnfProof.Keq
open EraseProof.AbsFV (LBV)
open LcnfProof.Init.HOpInv (lbvB lbv_of_B)

universe u v

variable {P : List ConstantInfo}

/-! ## Environments -/

/-- The substitution of all loose variables from `k` on by the closed terms of `ρ`. -/
def sub (ρ : List Lean.Expr) : ℕ → Lean.Expr → Lean.Expr
  | k, .bvar i => if i < k then .bvar i else (ρ[i - k]?).getD (.bvar (i - ρ.length))
  | k, .app f a => .app (sub ρ k f) (sub ρ k a)
  | k, .lam n t b bi => .lam n (sub ρ k t) (sub ρ (k + 1) b) bi
  | k, .forallE n t b bi => .forallE n (sub ρ k t) (sub ρ (k + 1) b) bi
  | k, .letE n t v b nd => .letE n (sub ρ k t) (sub ρ k v) (sub ρ (k + 1) b) nd
  | k, .mdata d e => .mdata d (sub ρ k e)
  | k, .proj S i e => .proj S i (sub ρ k e)
  | _, .sort l => .sort l
  | _, .const c us => .const c us
  | _, .lit l => .lit l
  | _, .mvar m => .mvar m
  | _, .fvar x => .fvar x

/-- A closed term that evaluates to itself. -/
structure Val (P : List ConstantInfo) (w : Lean.Expr) : Prop where
  lbv : LBV 0 w
  run : Runs P w w

/-- An environment of values. -/
def EnvOK (P : List ConstantInfo) (ρ : List Lean.Expr) : Prop := ∀ w ∈ ρ, Val P w

theorem EnvOK.nil : EnvOK P .nil := fun _ h => nomatch h
theorem EnvOK.cons {w : Lean.Expr} {ρ : List Lean.Expr} (hw : Val P w) (h : EnvOK P ρ) : EnvOK P (w :: ρ) := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hw
  · exact h x hx

theorem sub_closed {ρ : List Lean.Expr} : ∀ {e : Lean.Expr} {k : ℕ}, LBV k e → sub ρ k e = e
  | .bvar i, k, h => by simp only [LBV] at h; simp [sub, h]
  | .app f a, k, h => by rw [sub, sub_closed h.1, sub_closed h.2]
  | .lam _ t b _, k, h | .forallE _ t b _, k, h => by rw [sub, sub_closed h.1, sub_closed h.2]
  | .letE _ t v b _, k, h => by rw [sub, sub_closed h.1, sub_closed h.2.1, sub_closed h.2.2]
  | .mdata _ e, k, h | .proj _ _ e, k, h => by rw [sub, sub_closed (e := e) h]
  | .sort _, _, _ | .const .., _, _ | .lit _, _, _ | .mvar _, _, _ | .fvar _, _, _ => rfl

/-- A substitution of values gives a closed term. -/
theorem sub_lbv {ρ : List Lean.Expr} (hρ : EnvOK P ρ) : ∀ {e : Lean.Expr} {k : ℕ}, LBV (k + ρ.length) e → LBV k (sub ρ k e)
  | .bvar i, k, h => by
    simp only [LBV] at h
    unfold sub
    split
    · assumption
    · rename_i hi
      have hl : i - k < ρ.length := by omega
      rw [List.getElem?_eq_getElem hl]
      exact (hρ _ (List.getElem_mem hl)).lbv.mono (Nat.zero_le k)
  | .app f a, k, h => ⟨sub_lbv hρ h.1, sub_lbv hρ h.2⟩
  | .lam _ t b _, k, h | .forallE _ t b _, k, h => ⟨sub_lbv hρ h.1, sub_lbv hρ (by rw [Nat.add_right_comm]; exact h.2)⟩
  | .letE _ t v b _, k, h => ⟨sub_lbv hρ h.1, sub_lbv hρ h.2.1, sub_lbv hρ (by rw [Nat.add_right_comm]; exact h.2.2)⟩
  | .mdata _ e, k, h | .proj _ _ e, k, h => sub_lbv (e := e) hρ h
  | .sort _, _, _ | .const .., _, _ | .lit _, _, _ | .mvar _, _, _ | .fvar _, _, _ => trivial

/-- One more value. -/
theorem sub_inst {ρ : List Lean.Expr} (hρ : EnvOK P ρ) {w : Lean.Expr} (hw : Val P w) : ∀ (e : Lean.Expr) (k : ℕ),
    (sub ρ (k + 1) e).instantiate1' w k = sub (w :: ρ) k e
  | .bvar i, k => by
    have hcl := Closed.of_lbv hw.lbv
    unfold sub
    rcases Nat.lt_trichotomy i k with h | rfl | h
    · simp [h, Nat.lt_succ_of_lt h, Lean.Expr.instantiate1']
    · simp [Lean.Expr.instantiate1', hcl.lift]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), show i - k = (i - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
      cases hx : ρ[i - (k + 1)]? with
      | some x => exact (Closed.of_lbv (hρ x (List.mem_of_getElem? hx)).lbv).inst _ _
      | none =>
        have hl := List.getElem?_eq_none_iff.1 hx
        simp only [Option.getD_none, Lean.Expr.instantiate1', List.length_cons]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        congr 1
  | .app f a, k => by simp only [sub, Lean.Expr.instantiate1', sub_inst hρ hw f k, sub_inst hρ hw a k]
  | .lam _ t b _, k | .forallE _ t b _, k => by simp only [sub, Lean.Expr.instantiate1', sub_inst hρ hw t k, sub_inst hρ hw b (k + 1)]
  | .letE _ t v b _, k => by simp only [sub, Lean.Expr.instantiate1', sub_inst hρ hw t k, sub_inst hρ hw v k, sub_inst hρ hw b (k + 1)]
  | .mdata _ e, k | .proj _ _ e, k => by simp only [sub, Lean.Expr.instantiate1', sub_inst hρ hw e k]
  | .sort _, _ | .const .., _ | .lit _, _ | .mvar _, _ | .fvar _, _ => rfl

/-- An abstraction with its environment is a value. -/
theorem Val.clo {ρ : List Lean.Expr} (hρ : EnvOK P ρ) {n : Name} {T b : Lean.Expr} {bi : BinderInfo} (h : lbvB ρ.length (.lam n T b bi) = true) :
    Val P (sub ρ 0 (.lam n T b bi)) :=
  ⟨sub_lbv hρ (by rw [Nat.zero_add]; exact lbv_of_B h), .lam _ _ _ _⟩

theorem Val.lit (k : ℕ) : Val P (.lit (.natVal k)) := ⟨trivial, .lit k⟩

/-! ## The rules for terms -/

/-- No application of `f` to one argument is a spine that is evaluated as a whole. -/
def Free (P : List ConstantInfo) (f : Lean.Expr) : Prop := ∀ a, shortB (srcEnv P) (.app f a) = false

/-- **Application** of a closure. -/
theorem Runs.appClo {ρ : List Lean.Expr} (hρ : EnvOK P ρ) {n : Name} {T b f a w v : Lean.Expr} {bi : BinderInfo} (hf : Free P f)
    (h : Runs P f (sub ρ 0 (.lam n T b bi))) (ha : Runs P a w) (hw : Val P w) (hb : Runs P (sub (w :: ρ) 0 b) v) : Runs P (.app f a) v :=
  .step (hf a) h ha (by rw [sub_inst hρ hw]; exact hb)

/-- **A definition**, with the body `body` at the levels. -/
theorem Runs.unfoldAs {c : Name} {us : List Level} {body v : Lean.Expr}
    (h : ((srcEnv P).unfold? c).map (fun p => Pure.instLevels p.1.levelParams us p.2) = some body) (hl : lbvB 0 body = true)
    (hv : Runs P (sub .nil 0 body) v) : Runs P (.const c us) v := by
  rw [sub_closed (lbv_of_B hl)] at hv
  cases hu : (srcEnv P).unfold? c with
  | none => rw [hu] at h; cases h
  | some p =>
    rw [hu] at h
    cases h
    exact fun C => .delta hu (hv C)

/-- **A `let`.** -/
theorem Runs.letAt {ρ : List Lean.Expr} (hρ : EnvOK P ρ) {n : Name} {T a b w v : Lean.Expr} {nd : Bool} (ha : Runs P (sub ρ 0 a) w) (hw : Val P w)
    (hb : Runs P (sub (w :: ρ) 0 b) v) : Runs P (sub ρ 0 (.letE n T a b nd)) v :=
  fun C => .zeta (ha C) (by rw [sub_inst hρ hw]; exact hb C)

theorem Runs.mdataAt {d : MData} {e v : Lean.Expr} (h : Runs P e v) : Runs P (.mdata d e) v := fun C => .mdata (h C)

/-- **A match on a constructor**: the major premise `m` evaluates to the constructor `i` with the fields `fs`. -/
theorem Runs.casesAt {c : Name} {us : List Level} {as fs : List Lean.Expr} {m mv alt v : Lean.Expr} {iv : InductiveVal} {i : ℕ}
    (hc : (srcEnv P).casesOn? c = some iv) (hl : as.length = casesArity iv) (hm : as[casesMajor iv]? = some m) (h : Runs P m mv)
    (hv : ctorView (srcEnv P) iv.name mv = some (i, fs)) (ha : as[casesMajor iv + 1 + i]? = some alt) (hr : Runs P (mkAppN alt fs.toArray) v) :
    Runs P (mkAppN (.const c us) as.toArray) v := fun C => .casesIota hc hl hm (h C) (ctorView_sound hv) ha (hr C)

/-- **A match on a number.** -/
theorem Runs.natCases {us : List Level} {M m z s : Lean.Expr} (hc : ((srcEnv P).casesOn? ``Nat.casesOn).map (fun iv => (iv.name, casesMajor iv,
      casesArity iv)) = some (``Nat, 1, 4)) (hP : natCtorsOK P = true) {w : Lean.Expr} {x : ℕ} (hw : IsNum w x) (h : Runs P m w)
    {Q : ℕ → Lean.Expr → Prop} (h0 : ∃ v, Runs P z v ∧ Q 0 v) (h1 : ∀ k u, IsNum u k → ∃ v, Runs P (.app s u) v ∧ Q (k + 1) v) :
    ∃ v, Runs P (.app (.app (.app (.app (.const ``Nat.casesOn us) M) m) z) s) v ∧ Q x v := by
  cases hc' : (srcEnv P).casesOn? ``Nat.casesOn with
  | none => rw [hc'] at hc; cases hc
  | some iv =>
    rw [hc'] at hc
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨e1, e2, e3⟩ := hc
    obtain ⟨⟨cz, z0, z1, z2, z3, z4⟩, cs, s0, s1, s2, s3, s4⟩ := natCtorsOK_ok hP
    cases hw with
    | lit =>
      cases x with
      | zero =>
        obtain ⟨v, hv, hq⟩ := h0
        exact ⟨v, fun C => .casesLitZero (as := M :: m :: z :: s :: .nil) hc' e1 (by rw [e3]; rfl) (by rw [e2]; rfl) (h C) (by rw [e2]; rfl) (hv C), hq⟩
      | succ k =>
        obtain ⟨v, hv, hq⟩ := h1 k _ (.lit k)
        exact ⟨v, fun C => .casesLitSucc (as := M :: m :: z :: s :: .nil) hc' e1 (by rw [e3]; rfl) (by rw [e2]; rfl) (h C) (by rw [e2]; rfl) (hv C), hq⟩
    | zero =>
      obtain ⟨v, hv, hq⟩ := h0
      exact ⟨v, fun C => .casesIota (as := M :: m :: z :: s :: .nil) (fs := .nil) (i := 0) hc' (by rw [e3]; rfl) (by rw [e2]; rfl) (h C)
        ⟨``Nat.zero, .nil, cz, .nil, z0, by rw [z1, e1], z2, z3.symm, z4.symm, rfl⟩ (by rw [e2]; rfl) (hv C), hq⟩
    | @succ u k hu =>
      obtain ⟨v, hv, hq⟩ := h1 k u hu
      exact ⟨v, fun C => .casesIota (as := M :: m :: z :: s :: .nil) (fs := u :: .nil) (i := 1) hc' (by rw [e3]; rfl) (by rw [e2]; rfl) (h C)
        ⟨``Nat.succ, .nil, cs, .nil, s0, by rw [s1, e1], s2, s3.symm, s4.symm, rfl⟩ (by rw [e2]; rfl) (hv C), hq⟩

/-- The arguments of a constructor evaluate to `vs`. -/
inductive RunsL (P : List ConstantInfo) : List Lean.Expr → List Lean.Expr → Prop
  | nil : RunsL P .nil .nil
  | cons {a w : Lean.Expr} {as ws : List Lean.Expr} : Runs P a w → RunsL P as ws → RunsL P (a :: as) (w :: ws)

theorem RunsL.get {as ws : List Lean.Expr} (h : RunsL P as ws) : as.length = ws.length ∧
    ∀ (i : ℕ) a w, as[i]? = some a → ws[i]? = some w → Runs P a w := by
  induction h with
  | nil => exact ⟨rfl, fun _ _ _ h => nomatch h⟩
  | cons h _ ih =>
    refine ⟨congrArg (· + 1) ih.1, fun i a w h1 h2 => ?_⟩
    cases i with
    | zero => cases h1; cases h2; exact h
    | succ i => exact ih.2 i a w h1 h2

/-- The number of arguments of the constructor `c`. -/
def ctorAr (P : List ConstantInfo) (c : Name) : Option ℕ := match findDecl P c with
  | some (.ctorInfo cv) => some (cv.numParams + cv.numFields)
  | _ => none

/-- **A constructor.** -/
theorem Runs.ctorAt {c : Name} {us : List Level} {as ws : List Lean.Expr} (hc : ctorAr P c = some as.length) (h : RunsL P as ws) :
    Runs P (mkAppN (.const c us) as.toArray) (mkAppN (.const c us) ws.toArray) := fun C => by
  unfold ctorAr at hc
  split at hc
  · rename_i cv hcv
    exact .ctor hcv (Option.some.inj hc).symm h.get.1 fun i a w h1 h2 => h.get.2 i a w h1 h2 C
  · cases hc

theorem lbv_mkAppN {k : ℕ} : ∀ {ws : List Lean.Expr} {f : Lean.Expr}, LBV k f → (∀ w ∈ ws, LBV k w) → LBV k (mkAppN f ws.toArray) := by
  intro ws f hf h
  rw [show mkAppN f ws.toArray = ws.foldl .app f by simp [mkAppN]; rfl]
  exact (EraseProof.AbsFV.LBV_foldl f ws).2 ⟨hf, h⟩

theorem EnvOK.runsL : ∀ {ws : List Lean.Expr}, EnvOK P ws → RunsL P ws ws
  | .nil, _ => .nil
  | .cons _ _, h => .cons (h _ List.mem_cons_self).run (EnvOK.runsL fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- A constructor of values is a value. -/
theorem Val.ctor {c : Name} {us : List Level} {ws : List Lean.Expr} (hc : ctorAr P c = some ws.length) (h : EnvOK P ws) :
    Val P (mkAppN (.const c us) ws.toArray) := ⟨lbv_mkAppN trivial fun w hw => (h w hw).lbv, .ctorAt hc h.runsL⟩

/-- **A constant without a rule**, as a theorem or a type, applied to arguments. -/
theorem Runs.atomAt {c : Name} {us : List Level} (hc : congHeadB (srcEnv P) (.const c us) = true) (hs : specialArity (srcEnv P) c = none)
    {as ws : List Lean.Expr} (h : RunsL P as ws) (hw : EnvOK P ws) :
    Runs P (as.foldl .app (.const c us)) (ws.foldl .app (.const c us)) ∧ Val P (ws.foldl .app (.const c us)) := by
  have hat : (srcEnv P).isAtom c = true := by
    unfold congHeadB at hc
    simp only [Lean.Expr.getAppFn, Bool.and_eq_true] at hc
    exact hc.1.1
  have key : ∀ {as ws : List Lean.Expr}, RunsL P as ws → ∀ {f f' : Lean.Expr}, f.getAppFn = .const c us → f'.getAppFn = .const c us → Runs P f f' →
      Runs P (as.foldl .app f) (ws.foldl .app f') := by
    intro as ws h
    induction h with
    | nil => exact fun _ _ h => h
    | @cons a w _ _ ha _ ih =>
      intro f f' hf hf' h
      refine ih (f := .app f a) (f' := .app f' w) hf hf' fun C => .appCong (not_short_of ?_) (h C) (not_blocksCong_of_congHeadB ?_) (ha C)
      · unfold shortB
        rw [show (Lean.Expr.app f a).getAppFn = f.getAppFn from rfl, hf]
        simp only [hs]
      · unfold congHeadB at hc ⊢
        rw [hf']
        exact hc
  exact ⟨key h rfl rfl fun _ => .constAtom hat, (EraseProof.AbsFV.LBV_foldl _ ws).2 ⟨trivial, fun w h => (hw w h).lbv⟩,
    key hw.runsL rfl rfl fun _ => .constAtom hat⟩

/-! ## Types -/

/-- The normal form of a type under an environment: a constant without a value, applied to normal forms. -/
def tyEv (P : List ConstantInfo) (ρ : List Lean.Expr) : Lean.Expr → Option Lean.Expr
  | .bvar i => ρ[i]?
  | e@(.sort _) => some (sub ρ 0 e)
  | e@(.forallE ..) | e@(.lam ..) => if lbvB ρ.length e then some (sub ρ 0 e) else none
  | .const c us => if (srcEnv P).isAtom c then some (.const c us) else none
  | .app f a => match tyEv P ρ f, tyEv P ρ a with
    | some f', some a' => if congHeadB (srcEnv P) f' && !shortB (srcEnv P) (.app (sub ρ 0 f) (sub ρ 0 a)) && !shortB (srcEnv P) (.app f' a') then
        some (.app f' a') else none
    | _, _ => none
  | _ => none

theorem tyEv_ok {ρ : List Lean.Expr} (hρ : EnvOK P ρ) : ∀ {e v : Lean.Expr}, tyEv P ρ e = some v → Runs P (sub ρ 0 e) v ∧ Val P v
  | .bvar i, v, h => by
    have h : ρ[i]? = some v := h
    have hv := hρ v (List.mem_of_getElem? h)
    simp only [sub, Nat.not_lt_zero, ite_false, Nat.sub_zero, h, Option.getD_some]
    exact ⟨hv.run, hv⟩
  | .sort _, v, h => by cases h; exact ⟨fun _ => .atom trivial, trivial, fun _ => .atom trivial⟩
  | .forallE .., v, h => by
    unfold tyEv at h
    split at h
    · rename_i hl; cases h
      exact ⟨fun _ => .atom trivial, sub_lbv hρ (by rw [Nat.zero_add]; exact lbv_of_B hl), fun _ => .atom trivial⟩
    · cases h
  | .lam .., v, h => by
    unfold tyEv at h
    split at h
    · rename_i hl; cases h; exact ⟨fun _ => .atom trivial, .clo hρ hl⟩
    · cases h
  | .const c us, v, h => by
    unfold tyEv at h
    split at h
    · rename_i hc; cases h; exact ⟨fun _ => .constAtom hc, trivial, fun _ => .constAtom hc⟩
    · cases h
  | .app f a, v, h => by
    unfold tyEv at h
    split at h
    · rename_i f' a' hf ha
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨h1, h2⟩ := tyEv_ok hρ hf
        obtain ⟨h3, h4⟩ := tyEv_ok hρ ha
        exact ⟨fun C => .appCong (not_short_of hc.1.2) (h1 C) (not_blocksCong_of_congHeadB hc.1.1) (h3 C), ⟨h2.lbv, h4.lbv⟩,
          fun C => .appCong (not_short_of hc.2) (h2.run C) (not_blocksCong_of_congHeadB hc.1.1) (h4.run C)⟩
      · cases h
    · cases h
  | .letE .., _, h | .lit _, _, h | .mdata .., _, h | .proj .., _, h | .mvar _, _, h | .fvar _, _, h => by cases h

/-! ## Representations -/

/-- **Which values represent an element of `α`**, a type or a proposition. Each is a closed term that evaluates to itself. -/
structure Rep (P : List ConstantInfo) (α : Sort u) where
  R : Lean.Expr → α → Prop
  val : ∀ {w x}, R w x → Val P w

/-- `e` evaluates to a representation of `x`. -/
def Ev {α : Sort u} (e : Lean.Expr) (A : Rep P α) (x : α) : Prop := ∃ v, Runs P e v ∧ A.R v x

theorem IsNum.val (hP : natCtorsOK P = true) {w : Lean.Expr} {x : ℕ} (h : IsNum w x) : Val P w :=
  ⟨by induction h with
    | lit => trivial
    | zero => trivial
    | succ _ ih => exact ⟨trivial, ih⟩, h.runs hP⟩

/-- Numbers. -/
def Rep.nat (hP : natCtorsOK P = true) : Rep P ℕ := ⟨IsNum, fun h => h.val hP⟩

/-- Any value: for arguments that the result does not depend on, as types and proofs. -/
def Rep.any (α : Sort u) : Rep P α := ⟨fun w _ => Val P w, id⟩

section
variable {α : Sort u} {β : α → Sort v} {A : Rep P α} {B : ∀ x, Rep P (β x)}

/-- **Functions**: an abstraction that takes representations of `x` to representations of `f x`. -/
def Rep.arr (A : Rep P α) (B : ∀ x, Rep P (β x)) : Rep P (∀ x, β x) where
  R w f := LBV 0 w ∧ ∃ n T b bi, w = .lam n T b bi ∧ ∀ a x, A.R a x → Ev (b.instantiate1' a) (B x) (f x)
  val h := ⟨h.1, by obtain ⟨-, n, T, b, bi, rfl, -⟩ := h; exact .lam _ _ _ _⟩

/-- An abstraction represents a function. -/
theorem Rep.arr_clo {ρ : List Lean.Expr} (hρ : EnvOK P ρ) {n : Name} {T b : Lean.Expr} {bi : BinderInfo}
    (hl : lbvB ρ.length (.lam n T b bi) = true) {f : ∀ x, β x} (h : ∀ a x, A.R a x → Ev (sub (a :: ρ) 0 b) (B x) (f x)) :
    (Rep.arr A B).R (sub ρ 0 (.lam n T b bi)) f :=
  ⟨(Val.clo hρ hl).lbv, n, _, _, bi, rfl, fun a x hx => by rw [sub_inst hρ (A.val hx)]; exact h a x hx⟩

/-- Application of a term that represents a function. -/
theorem Rep.arr_app {f a wf w : Lean.Expr} {g : ∀ x, β x} {x : α} (hf : Free P f)
    (h : Runs P f wf) (hg : (Rep.arr A B).R wf g) (ha : Runs P a w) (hx : A.R w x) : Ev (.app f a) (B x) (g x) := by
  obtain ⟨-, n, T, b, bi, rfl, hb⟩ := hg
  obtain ⟨v, hv, hv'⟩ := hb w x hx
  exact ⟨v, .step (hf a) h ha hv, hv'⟩
end

/-! ## The recursor of `Nat` -/

/-- **Recursion on a number, for a relation `Q` on the results**, at every numeral. -/
theorem Runs.natRecR (hP : natRecB P = true) (us : List Level) (M : Lean.Expr) {z s vz vs : Lean.Expr} (hz : Runs P z vz) (hs : Runs P s vs)
    (hz' : Runs P vz vz) (hs' : Runs P vs vs) (Q : ℕ → Lean.Expr → Prop) (h0 : ∃ v, Runs P vz v ∧ Q 0 v)
    (h1 : ∀ k u w, IsNum u k → Q k w → ∃ v, Runs P (.app (.app vs u) w) v ∧ Q (k + 1) v) {w : Lean.Expr} {x : ℕ} (hw : IsNum w x)
    {m : Lean.Expr} (hm : Runs P m w) : ∃ v, Runs P (.app (.app (.app (.app (.const ``Nat.rec us) M) z) s) m) v ∧ Q x v := by
  unfold natRecB at hP
  rw [Bool.and_eq_true] at hP
  obtain ⟨hc, hP⟩ := hP
  obtain ⟨⟨cz, z0, z1, z2, z3, z4⟩, cs, s0, s1, s2, s3, s4⟩ := natCtorsOK_ok hc
  split at hP
  case h_2 => cases hP
  rename_i rv hrv
  rw [Bool.and_eq_true] at hP
  obtain ⟨hr, hP⟩ := hP
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨⟨⟨ha, hi⟩, hp⟩, hm'⟩, hn⟩ := hr
  split at hP
  case h_2 => cases hP
  rename_i iv cvs hblk
  split at hP
  case h_2 => cases hP
  rename_i mots m₀ m₁ hshape
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hP
  obtain ⟨⟨⟨t0, i0⟩, t1⟩, i1⟩ := hP
  have hshp : ∀ mi ∈ m₀ :: m₁ :: .nil, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, .nil) := by
    intro mi hmi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmi
    rcases hmi with rfl | rfl
    · exact trailingB_ok t0
    · exact trailingB_ok t1
  have two : ∀ {a b a' b' : Lean.Expr}, Runs P a a' → Runs P b b' → ∀ C (i : ℕ) m mv, (a :: b :: .nil)[i]? = some m →
      (a' :: b' :: .nil)[i]? = some mv → SrcEval (srcEnv P) C m mv := by
    intro a b a' b' h h' C i m mv e e'
    rcases i with _ | _ | i <;> simp at e e' <;> subst e e'
    · exact h C
    · exact h' C
  have hz0 : CtorValue (srcEnv P) ``Nat (.const ``Nat.zero .nil) 0 .nil := ⟨``Nat.zero, .nil, cz, .nil, z0, z1, z2, z3.symm, z4.symm, rfl⟩
  have hs0 : ∀ u, CtorValue (srcEnv P) ``Nat (.app (.const ``Nat.succ .nil) u) 1 (u :: .nil) := fun u =>
    ⟨``Nat.succ, .nil, cs, .nil, s0, s1, s2, s3.symm, s4.symm, rfl⟩
  have step0 : ∀ {z s m w : Lean.Expr}, Runs P z vz → Runs P s vs → Runs P m w → natLitCtor w = .const ``Nat.zero .nil →
      ∃ v, Runs P (.app (.app (.app (.app (.const ``Nat.rec us) M) z) s) m) v ∧ Q 0 v := by
    intro z s m w hz hs hm hw
    obtain ⟨v, hv, hq⟩ := h0
    exact ⟨v, fun C => SrcEval.recIota (ps := .nil) (ms := M :: .nil) (mins := z :: s :: .nil) (mvs := vz :: vs :: .nil) (fs := .nil) (rfs := .nil)
      (ihvs := .nil) (T := ``Nat) hrv ha rfl hblk hi hshape (SrcEval.binders_of_trailing hshp) hp.symm hm'.symm hn.symm rfl (two hz hs C)
      (SrcEval.atom_of_trailing hshp) (hm C) (by rw [hw]; exact hz0) rfl rfl (by rw [i0]; rfl) rfl (fun _ _ _ h => nomatch h) (hv C), hq⟩
  have stepS : ∀ {k : ℕ} {u : Lean.Expr}, IsNum u k → (∃ v, Runs P (.app (.app (.app (.app (.const ``Nat.rec us) M) vz) vs) u) v ∧ Q k v) →
      ∀ {z s m w : Lean.Expr}, Runs P z vz → Runs P s vs → Runs P m w → natLitCtor w = .app (.const ``Nat.succ .nil) u →
        ∃ v, Runs P (.app (.app (.app (.app (.const ``Nat.rec us) M) z) s) m) v ∧ Q (k + 1) v := by
    intro k u hu ih z s m w hz hs hm hw
    obtain ⟨r, hr, hq⟩ := ih
    obtain ⟨v, hv, hq'⟩ := h1 k u r hu hq
    refine ⟨v, fun C => SrcEval.recIota (ps := .nil) (ms := M :: .nil) (mins := z :: s :: .nil) (mvs := vz :: vs :: .nil)
      (fs := u :: .nil) (rfs := u :: .nil) (ihvs := r :: .nil) (T := ``Nat) hrv ha rfl hblk hi hshape
      (SrcEval.binders_of_trailing hshp) hp.symm hm'.symm hn.symm rfl (two hz hs C) (SrcEval.atom_of_trailing hshp) (hm C)
      (by rw [hw]; exact hs0 u) rfl rfl ?_ rfl ?_ (hv C), hq'⟩
    · rcases hh : m₁.ihs with _ | ⟨h, _ | ⟨h', hs⟩⟩ <;> simp [hh] at i1
      simp [i1]
    · intro i f w e e'
      rcases i with _ | i <;> simp at e e'
      subst e e'
      exact hr C
  have lits : ∀ k, ∃ v, Runs P (.app (.app (.app (.app (.const ``Nat.rec us) M) vz) vs) (.lit (.natVal k))) v ∧ Q k v := fun k => by
    induction k with
    | zero => exact step0 hz' hs' (.lit 0) rfl
    | succ k ih => exact stepS (.lit k) ih hz' hs' (.lit _) rfl
  have all : ∀ {w x}, IsNum w x → ∃ v, Runs P (.app (.app (.app (.app (.const ``Nat.rec us) M) vz) vs) w) v ∧ Q x v := fun h => by
    induction h with
    | lit k => exact lits k
    | zero => exact step0 hz' hs' (.zero hc) rfl
    | succ h ih => exact stepS h ih hz' hs' ((IsNum.succ h).runs hc) rfl
  cases hw with
  | lit => cases x with
    | zero => exact step0 hz hs hm rfl
    | succ k => exact stepS (.lit k) (lits k) hz hs hm rfl
  | zero => exact step0 hz hs hm rfl
  | succ h => exact stepS h (all h) hz hs hm rfl

end KleeneReal
