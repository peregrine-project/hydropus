import LcnfProof.LBEnv.Correct
import LcnfProof.LBEnv.Det

/-!
# λ□env and guarded fixpoints: the representation `ReprG`

In `LBEval defaultFlags` a fixpoint unfolds only when it is applied to its principal argument (rule
`fix`), and a fixpoint applied to fewer arguments is a value (rule `fixValue`). λ□env unfolds a
fixpoint on every application (`ApplyV.cfix`). For the two to agree, the body of a fixpoint
definition with principal argument `r > 0` must begin with at least `r + 1` λs (`lamsAtLeast`): then
applying a fixpoint closure to `k ≤ r` arguments yields a closure, the body after `k + 1` λs in the
environment of the arguments and the fixpoints (`LamPrefix`). For `r = 0` both unfold at the first
argument, and the body need not be a λ; the eraser emits `r = 0` for compiled pre-definitions, whose
erased bodies may be `□`. `wfix t` checks this condition on every fixpoint of `t`.

`ReprG v t`: the λ□env value `v` denotes the closed λ□ term `t`. A closure denotes its λ with the
terms its environment denotes substituted (`substlAt`), a constructor value denotes the constructor
applied to the terms its arguments denote, and closure bodies and fixpoint definitions satisfy `wfix`.
The closure obtained by applying a fixpoint closure to the values `ws` (`0 < ws.length ≤ r`) denotes
the value `mkApps (fix …) as`, where `ws` denote `as` (`ReprG.fixApp`).

Lemmas: denoted terms are closed (`ReprG.closed`), and the shape of the term determines the shape of
the value (`ReprG.inv_box`, `ReprG.inv_lambda`, `ReprG.inv_ctor`, `ReprG.inv_fixApp`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.LBEvalFuel

namespace LcnfProof.LBEnv.G0

/-! ## Fixpoint bodies with enough λs -/

/-- `b` begins with at least `k + 1` λs. -/
def lamsAtLeast : Nat → LBTerm → Bool
  | 0, .lambda _ _ => true
  | k + 1, .lambda _ b => lamsAtLeast k b
  | _, _ => false

mutual
/-- Every fixpoint definition in the term has `principalArgIdx = 0` or begins with at least
`principalArgIdx + 1` λs. -/
def wfix : LBTerm → Bool
  | .box | .bvar _ | .fvar _ | .const _ | .prim _ => true
  | .lambda _ b => wfix b
  | .letIn _ b b' => wfix b && wfix b'
  | .app u v => wfix u && wfix v
  | .construct _ _ args => wfixL args
  | .case _ c brs => wfix c && wfixB brs
  | .proj _ c => wfix c
  | .fix defs _ => wfixD defs
/-- `wfix` on argument lists. -/
def wfixL : List LBTerm → Bool
  | [] => true
  | a :: as => wfix a && wfixL as
/-- `wfix` on case branches. -/
def wfixB : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => wfix b && wfixB bs
/-- `wfix` on fixpoint definitions, with the condition on each body. -/
def wfixD : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, r⟩ :: ds => (r == 0 || lamsAtLeast r b) && wfix b && wfixD ds
end

/-- Every constant body of `lenv` satisfies `wfix`. -/
def LenvWfix (lenv : GlobalDeclarations) : Prop :=
  ∀ kn decl body, lookupConst lenv kn = some decl → decl.cst_body = some body → wfix body = true

theorem wfixB_get : ∀ {brs : List (List BinderName × LBTerm)} {i : Nat}
    {br : List BinderName × LBTerm}, wfixB brs = true → brs[i]? = some br → wfix br.2 = true
  | [], _, _, _, h => by cases h
  | (ns, b) :: brs, 0, br, hc, h => by
    simp only [wfixB, Bool.and_eq_true] at hc
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact hc.1
  | (ns, b) :: brs, i + 1, br, hc, h => by
    simp only [wfixB, Bool.and_eq_true] at hc
    simp only [List.getElem?_cons_succ] at h
    exact wfixB_get hc.2 h

theorem wfixD_get : ∀ {ds : List (@FixDef LBTerm)} {i : Nat} {d : @FixDef LBTerm},
    wfixD ds = true → ds[i]? = some d →
      (d.principalArgIdx = 0 ∨ lamsAtLeast d.principalArgIdx d.body = true) ∧
        wfix d.body = true
  | [], _, _, _, h => by cases h
  | ⟨nm, b, r⟩ :: ds, 0, d, hc, h => by
    simp only [wfixD, Bool.and_eq_true] at hc
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨by simpa [Bool.or_eq_true, beq_iff_eq] using hc.1.1, hc.1.2⟩
  | ⟨nm, b, r⟩ :: ds, i + 1, d, hc, h => by
    simp only [wfixD, Bool.and_eq_true] at hc
    simp only [List.getElem?_cons_succ] at h
    exact wfixD_get hc.2 h

/-! ## λ prefixes -/

/-- `LamPrefix k b na B`: `b` is `λ x₀. … λ x_{k-1}. λ na. B` (`k + 1` λs). -/
inductive LamPrefix : Nat → LBTerm → BinderName → LBTerm → Prop
  | zero {na : BinderName} {B : LBTerm} : LamPrefix 0 (.lambda na B) na B
  | succ {k : Nat} {x na : BinderName} {b B : LBTerm} :
      LamPrefix k b na B → LamPrefix (k + 1) (.lambda x b) na B

theorem lamsAtLeast_mono : ∀ {k j : Nat} {b : LBTerm}, lamsAtLeast k b = true → j ≤ k →
    lamsAtLeast j b = true
  | 0, 0, .lambda _ _, _, _ => rfl
  | k + 1, 0, .lambda _ _, _, _ => rfl
  | k + 1, j + 1, .lambda _ b, h, hj => lamsAtLeast_mono (k := k) (b := b) h (by omega)
  | 0, j + 1, _, _, hj => by omega
  | 0, _, .box, h, _ | 0, _, .bvar _, h, _ | 0, _, .fvar _, h, _ | 0, _, .letIn .., h, _
  | 0, _, .app .., h, _ | 0, _, .const _, h, _ | 0, _, .construct .., h, _ | 0, _, .case .., h, _
  | 0, _, .proj .., h, _ | 0, _, .fix .., h, _ | 0, _, .prim _, h, _ => by simp [lamsAtLeast] at h
  | _ + 1, _, .box, h, _ | _ + 1, _, .bvar _, h, _ | _ + 1, _, .fvar _, h, _
  | _ + 1, _, .letIn .., h, _ | _ + 1, _, .app .., h, _ | _ + 1, _, .const _, h, _
  | _ + 1, _, .construct .., h, _ | _ + 1, _, .case .., h, _ | _ + 1, _, .proj .., h, _
  | _ + 1, _, .fix .., h, _ | _ + 1, _, .prim _, h, _ => by simp [lamsAtLeast] at h

theorem lamPrefix_of : ∀ {k : Nat} {b : LBTerm}, lamsAtLeast k b = true →
    ∃ na B, LamPrefix k b na B
  | 0, .lambda na B, _ => ⟨na, B, .zero⟩
  | k + 1, .lambda _ b, h => by
    obtain ⟨na, B, hp⟩ := lamPrefix_of (k := k) (b := b) h
    exact ⟨na, B, .succ hp⟩
  | 0, .box, h | 0, .bvar _, h | 0, .fvar _, h | 0, .letIn .., h
  | 0, .app .., h | 0, .const _, h | 0, .construct .., h | 0, .case .., h
  | 0, .proj .., h | 0, .fix .., h | 0, .prim _, h => by simp [lamsAtLeast] at h
  | _ + 1, .box, h | _ + 1, .bvar _, h | _ + 1, .fvar _, h
  | _ + 1, .letIn .., h | _ + 1, .app .., h | _ + 1, .const _, h
  | _ + 1, .construct .., h | _ + 1, .case .., h | _ + 1, .proj .., h
  | _ + 1, .fix .., h | _ + 1, .prim _, h => by simp [lamsAtLeast] at h

theorem LamPrefix.wfix {k : Nat} {b B : LBTerm} {na : BinderName} (h : LamPrefix k b na B)
    (hw : wfix b = true) : wfix B = true := by
  induction h with
  | zero => simpa [LcnfProof.LBEnv.G0.wfix] using hw
  | succ _ ih => exact ih (by simpa [LcnfProof.LBEnv.G0.wfix] using hw)

theorem LamPrefix.closed {k : Nat} {b B : LBTerm} {na : BinderName} (h : LamPrefix k b na B) :
    ∀ {n : Nat}, closedn n b = true → closedn (n + k + 1) B = true := by
  induction h with
  | zero => intro n hc; simpa [closedn] using hc
  | succ _ ih =>
    intro n hc
    have := ih (n := n + 1) (by simpa [closedn] using hc)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem LamPrefix.succ_inv {k : Nat} {b B B' : LBTerm} {na na' : BinderName}
    (h : LamPrefix k b na B) (h' : LamPrefix (k + 1) b na' B') : B = .lambda na' B' := by
  induction h with
  | zero => cases h' with
    | succ h'' => cases h''; rfl
  | succ _ ih => cases h' with
    | succ h'' => exact ih h''

/-! ## Application of a value to a list of values -/

/-- `vf` applied to `ws` in order is `v`. -/
inductive ApplyChain (lenv : GlobalDeclarations) : EVal → List EVal → EVal → Prop
  | nil {v : EVal} : ApplyChain lenv v [] v
  | cons {vf w r v : EVal} {ws : List EVal} :
      ApplyV lenv vf w r → ApplyChain lenv r ws v → ApplyChain lenv vf (w :: ws) v

theorem ApplyChain.snoc {lenv : GlobalDeclarations} {vf r v w : EVal} :
    ∀ {ws : List EVal}, ApplyChain lenv vf ws r → ApplyV lenv r w v →
      ApplyChain lenv vf (ws ++ [w]) v
  | [], .nil, h => .cons h .nil
  | _ :: _, .cons h1 h2, h => .cons h1 (ApplyChain.snoc h2 h)

theorem ApplyChain.split {lenv : GlobalDeclarations} {w : EVal} :
    ∀ {vf v : EVal} {ws : List EVal}, ApplyChain lenv vf (ws ++ [w]) v →
      ∃ r, ApplyChain lenv vf ws r ∧ ApplyV lenv r w v
  | _, _, [], .cons h .nil => ⟨_, .nil, h⟩
  | _, _, _ :: _, .cons h1 h2 => by
    obtain ⟨r, hc, ha⟩ := ApplyChain.split h2
    exact ⟨r, .cons h1 hc, ha⟩

theorem evalEnv_inv_lambda {lenv : GlobalDeclarations} {ρ : List EVal} {na : BinderName}
    {b : LBTerm} {v : EVal} (h : EvalEnv lenv ρ (.lambda na b) v) : v = .clos ρ na b := by
  cases h; rfl

/-- A closure whose body begins with `ws.length` more λs, applied to `ws`: the closure of the body
after them, in the environment extended by `ws` (the last at index 0). -/
theorem chainLam {lenv : GlobalDeclarations} {na : BinderName} {B : LBTerm} :
    ∀ (ws E : List EVal) (x : BinderName) (b : LBTerm) (r : EVal), ws ≠ [] →
      LamPrefix ws.length (.lambda x b) na B → ApplyChain lenv (.clos E x b) ws r →
      r = .clos (ws.reverse ++ E) na B
  | [], _, _, _, _, hne, _, _ => absurd rfl hne
  | [w], E, x, b, r, _, hp, hc => by
    cases hp with
    | succ hp' =>
      cases hp'
      cases hc with
      | cons h1 h2 =>
        cases h2
        cases h1 with
        | clos d => rw [evalEnv_inv_lambda d]; rfl
  | w :: w2 :: rest, E, x, b, r, _, hp, hc => by
    cases hp with
    | succ hp' =>
      cases hp' with
      | succ hp'' =>
        rename_i x' b''
        cases hc with
        | cons h1 h2 =>
          cases h1 with
          | clos d =>
            rw [evalEnv_inv_lambda d] at h2
            have := chainLam (w2 :: rest) (w :: E) x' b'' r (by simp) (.succ hp'') h2
            rw [this]
            simp

/-! ## The representation -/

/-- The value `v` denotes the closed term `t`, a value of `LBEval defaultFlags`. -/
inductive ReprG : EVal → LBTerm → Prop
  | box : ReprG .box .box
  | prim (p : PrimVal) : ReprG (.prim p) (.prim p)
  | clos {ρ : List EVal} {ts : List LBTerm} {na : BinderName} {b : LBTerm} :
      List.Forall₂ ReprG ρ ts → closedn (ρ.length + 1) b = true → wfix b = true →
      ReprG (.clos ρ na b) (.lambda na (substlAt 1 ts b))
  | cfix {ρ : List EVal} {ts : List LBTerm} {mfix : List (@FixDef LBTerm)} {idx : Nat} :
      List.Forall₂ ReprG ρ ts → closednD (ρ.length + mfix.length) mfix = true →
      wfixD mfix = true →
      ReprG (.cfix ρ mfix idx) (.fix (substlAtD mfix.length ts mfix) idx)
  /-- A fixpoint applied to `0 < ws.length ≤ principalArgIdx` arguments: the closure of the body
  of its definition after `ws.length + 1` λs. -/
  | fixApp {ρ : List EVal} {ts : List LBTerm} {mfix : List (@FixDef LBTerm)} {idx : Nat}
      {d : @FixDef LBTerm} {ws : List EVal} {as : List LBTerm} {na : BinderName} {B : LBTerm} :
      List.Forall₂ ReprG ρ ts → closednD (ρ.length + mfix.length) mfix = true →
      wfixD mfix = true → mfix[idx]? = some d → LamPrefix ws.length d.body na B →
      0 < ws.length → ws.length ≤ d.principalArgIdx → List.Forall₂ ReprG ws as →
      ReprG (.clos (ws.reverse ++ fixEnv mfix ρ) na B)
        (mkApps (.fix (substlAtD mfix.length ts mfix) idx) as)
  | con {ind : InductiveId} {c : Nat} {vs : List EVal} {ts : List LBTerm} :
      List.Forall₂ ReprG vs ts → ReprG (.con ind c vs) (mkApps (.construct ind c []) ts)

/-- Induction on `ReprG` with the motive on the nested `List.Forall₂` premises. -/
theorem ReprG.ind {motive : (v : EVal) → (t : LBTerm) → ReprG v t → Prop}
    (box : motive .box .box .box)
    (prim : ∀ p, motive (.prim p) (.prim p) (.prim p))
    (clos : ∀ {ρ : List EVal} {ts : List LBTerm} {na : BinderName} {b : LBTerm}
      (h₁ : List.Forall₂ ReprG ρ ts) (h₂ : closedn (ρ.length + 1) b = true)
      (h₃ : wfix b = true),
      List.Forall₂ (fun v t => ∃ h : ReprG v t, motive v t h) ρ ts →
      motive (.clos ρ na b) (.lambda na (substlAt 1 ts b)) (.clos h₁ h₂ h₃))
    (cfix : ∀ {ρ : List EVal} {ts : List LBTerm} {mfix : List (@FixDef LBTerm)} {idx : Nat}
      (h₁ : List.Forall₂ ReprG ρ ts) (h₂ : closednD (ρ.length + mfix.length) mfix = true)
      (h₃ : wfixD mfix = true),
      List.Forall₂ (fun v t => ∃ h : ReprG v t, motive v t h) ρ ts →
      motive (.cfix ρ mfix idx) (.fix (substlAtD mfix.length ts mfix) idx) (.cfix h₁ h₂ h₃))
    (fixApp : ∀ {ρ : List EVal} {ts : List LBTerm} {mfix : List (@FixDef LBTerm)} {idx : Nat}
      {d : @FixDef LBTerm} {ws : List EVal} {as : List LBTerm} {na : BinderName} {B : LBTerm}
      (h₁ : List.Forall₂ ReprG ρ ts) (h₂ : closednD (ρ.length + mfix.length) mfix = true)
      (h₃ : wfixD mfix = true) (h₄ : mfix[idx]? = some d) (h₅ : LamPrefix ws.length d.body na B)
      (h₆ : 0 < ws.length) (h₇ : ws.length ≤ d.principalArgIdx) (h₈ : List.Forall₂ ReprG ws as),
      List.Forall₂ (fun v t => ∃ h : ReprG v t, motive v t h) ρ ts →
      List.Forall₂ (fun v t => ∃ h : ReprG v t, motive v t h) ws as →
      motive (.clos (ws.reverse ++ fixEnv mfix ρ) na B)
        (mkApps (.fix (substlAtD mfix.length ts mfix) idx) as)
        (.fixApp h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈))
    (con : ∀ {ind : InductiveId} {c : Nat} {vs : List EVal} {ts : List LBTerm}
      (h₁ : List.Forall₂ ReprG vs ts),
      List.Forall₂ (fun v t => ∃ h : ReprG v t, motive v t h) vs ts →
      motive (.con ind c vs) (mkApps (.construct ind c []) ts) (.con h₁))
    {v : EVal} {t : LBTerm} (h : ReprG v t) : motive v t h :=
  ReprG.rec (motive_1 := motive)
    (motive_2 := fun vs ts _ => List.Forall₂ (fun v t => ∃ h : ReprG v t, motive v t h) vs ts)
    box prim (fun h₁ h₂ h₃ ih => clos h₁ h₂ h₃ ih) (fun h₁ h₂ h₃ ih => cfix h₁ h₂ h₃ ih)
    (fun h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ ih₁ ih₈ => fixApp h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ ih₁ ih₈)
    (fun h₁ ih => con h₁ ih)
    .nil (fun h _ ih ihs => .cons ⟨h, ih⟩ ihs) h

/-! ## Closedness -/

theorem ReprG.closed {v : EVal} {t : LBTerm} (h : ReprG v t) : closedn 0 t = true := by
  induction h using ReprG.ind with
  | box => rfl
  | prim => rfl
  | clos h₁ hb _ ih =>
    rename_i ρ ts na b
    have hts := allClosed_of_forall₂ ih
    rw [← substl_lambda']
    apply closedn_substl _ _ 0 hts
    simpa [← forall₂_length ih, closedn, Nat.add_comm] using hb
  | cfix h₁ hd _ ih =>
    rename_i ρ ts mfix idx
    have hts := allClosed_of_forall₂ ih
    rw [← substl_fix']
    apply closedn_substl _ _ 0 hts
    simpa [← forall₂_length ih, closedn] using hd
  | fixApp h₁ hd _ _ _ _ _ _ ih ih₈ =>
    rename_i ρ ts mfix idx d ws as na B
    have hts := allClosed_of_forall₂ ih
    have has := allClosed_of_forall₂ ih₈
    refine closedn_mkApps'.mpr ⟨?_, fun a ha => has a ha⟩
    rw [← substl_fix']
    apply closedn_substl _ _ 0 hts
    simpa [← forall₂_length ih, closedn] using hd
  | con h₁ ih =>
    have hts := allClosed_of_forall₂ ih
    exact closedn_mkApps'.mpr ⟨rfl, fun a ha => hts a ha⟩

theorem allClosed_of_reprG {ρ : List EVal} {ts : List LBTerm} (h : List.Forall₂ ReprG ρ ts) :
    AllClosed ts :=
  allClosed_of_forall₂ (P := ReprG) (forall₂_imp (fun _ _ h => ⟨h, h.closed⟩) h)

/-! ## The head of an applied fixpoint -/

/-- `t` evaluates (guarded) only to itself. -/
def FinalG (lenv : GlobalDeclarations) (t : LBTerm) : Prop :=
  ∀ t', LBEval defaultFlags lenv t t' → t' = t

theorem headOf_mkApps_fix {mfix : List (@FixDef LBTerm)} {idx : Nat} {as : List LBTerm} :
    headOf (mkApps (.fix mfix idx) as) = .fix mfix idx := by
  rw [headOf_mkApps]; rfl

theorem mkApps_fix_ne {mfix : List (@FixDef LBTerm)} {idx : Nat} {as : List LBTerm} {t : LBTerm}
    (ht : headOf t ≠ .fix mfix idx) : mkApps (.fix mfix idx) as ≠ t := by
  intro e
  have := congrArg headOf e
  rw [headOf_mkApps_fix] at this
  exact ht this.symm

theorem finalG_app_ctor {lenv : GlobalDeclarations} {h a : LBTerm}
    (hh : isConstructApp h = true) (fh : FinalG lenv h) (fa : FinalG lenv a) :
    FinalG lenv (.app h a) := by
  intro t' hev
  cases hev with
  | box h1 _ => cases fh _ h1; simp [isConstructApp, headOf] at hh
  | beta h1 _ _ => cases fh _ h1; simp [isConstructApp, headOf] at hh
  | fix _ h1 =>
    have := fh _ h1
    rw [← this] at hh
    simp [isConstructApp, headOf_mkApps_fix] at hh
  | fixValue _ h1 =>
    have := fh _ h1
    rw [← this] at hh
    simp [isConstructApp, headOf_mkApps_fix] at hh
  | fix' h0 => simp [defaultFlags] at h0
  | construct _ _ h3 _ h5 => rw [fh _ h3, fa _ h5]
  | appCong h1 h2 h3 =>
    cases fh _ h1
    simp [hh] at h2
  | atom h0 => simp [lbAtom] at h0

theorem finalG_mkApps_ctor {lenv : GlobalDeclarations} :
    ∀ {h : LBTerm} {ts : List LBTerm}, isConstructApp h = true → FinalG lenv h →
      (∀ t ∈ ts, FinalG lenv t) → FinalG lenv (mkApps h ts)
  | _, [], _, fh, _ => fh
  | _, a :: as, hh, fh, fa =>
    finalG_mkApps_ctor (h := .app _ a) (ts := as) hh
      (finalG_app_ctor hh fh (fa a List.mem_cons_self))
      (fun t ht => fa t (List.mem_cons_of_mem _ ht))

theorem finalG_mkApps_fix {lenv : GlobalDeclarations} {mfix : List (@FixDef LBTerm)} {idx narg : Nat}
    {fn : LBTerm} (hcu : cunfoldFix mfix idx = some (narg, fn)) :
    ∀ (as : List LBTerm), as.length ≤ narg → (∀ t ∈ as, FinalG lenv t) →
      FinalG lenv (mkApps (.fix mfix idx) as) := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro _ _ t' hev
    cases hev with
    | atom => rfl
  | append_singleton as a ih =>
    intro hlen hfa t' hev
    have fh := ih (by simp at hlen; omega) (fun t ht => hfa t (List.mem_append_left _ ht))
    have fa := hfa a (by simp)
    rw [mkApps_append_single] at hev ⊢
    cases hev with
    | box h1 _ => exact absurd (fh _ h1) (mkApps_fix_ne (by simp [headOf])).symm
    | beta h1 _ _ => exact absurd (fh _ h1) (mkApps_fix_ne (by simp [headOf])).symm
    | fix _ h1 _ h4 =>
      have e := fh _ h1
      obtain ⟨rfl, rfl, rfl⟩ := EraseProof.Test.LBEval.mkApps_fix_inj e
      rw [hcu] at h4
      simp only [Option.some.injEq, Prod.mk.injEq] at h4
      simp at hlen
      omega
    | fixValue _ h1 h2 =>
      rw [fh _ h1, fa _ h2]
    | fix' h0 => simp [defaultFlags] at h0
    | construct _ _ h3 =>
      exact absurd (fh _ h3) (mkApps_ctor_ne (by rw [headOf_mkApps_fix]; simp))
    | appCong h1 h2 =>
      cases fh _ h1
      simp [defaultFlags, isFixApp, headOf_mkApps_fix, isFixT] at h2
    | atom h0 => simp [lbAtom] at h0

theorem cunfoldFix_substlAtD_of {k : Nat} {ts : List LBTerm} {mfix : List (@FixDef LBTerm)}
    {idx : Nat} {d : @FixDef LBTerm} (hd : mfix[idx]? = some d) :
    ∃ fn, cunfoldFix (substlAtD k ts mfix) idx = some (d.principalArgIdx, fn) := by
  unfold cunfoldFix substlAtD
  rw [List.getElem?_map, hd]
  exact ⟨_, rfl⟩

/-- A represented term evaluates (guarded) only to itself. -/
theorem ReprG.final {lenv : GlobalDeclarations} {v : EVal} {t : LBTerm} (h : ReprG v t) :
    FinalG lenv t := by
  induction h using ReprG.ind with
  | box => intro t' hev; cases hev with
    | atom => rfl
  | prim => intro t' hev; cases hev with
    | prim => rfl
    | atom => rfl
  | clos => intro t' hev; cases hev with
    | atom => rfl
  | cfix => intro t' hev; cases hev with
    | atom => rfl
  | fixApp _ _ _ h₄ _ _ h₇ _ _ ih₈ =>
    obtain ⟨fn, hcu⟩ := cunfoldFix_substlAtD_of (k := _) (ts := _) h₄
    refine finalG_mkApps_fix hcu _ (by rw [← forall₂_length ih₈]; exact h₇) ?_
    intro t ht
    obtain ⟨_, _, _, h1⟩ := forall₂_mem_right ih₈ t ht
    exact h1
  | con h₁ ih =>
    refine finalG_mkApps_ctor (by simp [isConstructApp, headOf]) ?_ ?_
    · intro t' hev
      cases hev with
      | constructBlock h0 => simp [defaultFlags] at h0
      | atom => rfl
    · intro t ht
      obtain ⟨_, _, _, h1⟩ := forall₂_mem_right ih t ht
      exact h1

/-! ## Inversions -/

theorem ReprG.inv_box {v : EVal} (h : ReprG v .box) : v = .box := by
  generalize e : LBTerm.box = t at h
  cases h with
  | box => rfl
  | prim => cases e
  | clos => cases e
  | cfix => cases e
  | fixApp => exact absurd e.symm (mkApps_fix_ne (by simp [headOf]))
  | con => exact absurd e.symm (mkApps_ctor_ne (by simp [headOf]))

theorem ReprG.inv_lambda {v : EVal} {na : BinderName} {b : LBTerm} (h : ReprG v (.lambda na b)) :
    ∃ ρ ts b0, v = .clos ρ na b0 ∧ List.Forall₂ ReprG ρ ts ∧
      closedn (ρ.length + 1) b0 = true ∧ wfix b0 = true ∧ b = substlAt 1 ts b0 := by
  generalize e : LBTerm.lambda na b = t at h
  cases h with
  | box => cases e
  | prim => cases e
  | clos hr hb hw => cases e; exact ⟨_, _, _, rfl, hr, hb, hw, rfl⟩
  | cfix => cases e
  | fixApp => exact absurd e.symm (mkApps_fix_ne (by simp [headOf]))
  | con => exact absurd e.symm (mkApps_ctor_ne (by simp [headOf]))

theorem ReprG.inv_ctor {v : EVal} {ind : InductiveId} {c : Nat} {ts : List LBTerm}
    (h : ReprG v (mkApps (.construct ind c []) ts)) :
    ∃ vs, v = .con ind c vs ∧ List.Forall₂ ReprG vs ts := by
  generalize e : mkApps (.construct ind c []) ts = t at h
  cases h with
  | box => exact absurd e (mkApps_ctor_ne (by simp [headOf]))
  | prim => exact absurd e (mkApps_ctor_ne (by simp [headOf]))
  | clos => exact absurd e (mkApps_ctor_ne (by simp [headOf]))
  | cfix => exact absurd e (mkApps_ctor_ne (by simp [headOf]))
  | fixApp => exact absurd e (mkApps_ctor_ne (by rw [headOf_mkApps_fix]; simp))
  | con hr =>
    obtain ⟨rfl, rfl, rfl⟩ := mkApps_ctor_inj e
    exact ⟨_, rfl, hr⟩

/-- A represented fixpoint spine: the fixpoint closure (no argument) or a partial application
(`fixApp`). -/
theorem ReprG.inv_fixApp {v : EVal} {mfix : List (@FixDef LBTerm)} {idx : Nat}
    {argsv : List LBTerm} (h : ReprG v (mkApps (.fix mfix idx) argsv)) :
    ∃ ρ ts mfix0, List.Forall₂ ReprG ρ ts ∧ closednD (ρ.length + mfix0.length) mfix0 = true ∧
      wfixD mfix0 = true ∧ mfix = substlAtD mfix0.length ts mfix0 ∧
      ((argsv = [] ∧ v = .cfix ρ mfix0 idx) ∨
       (∃ d ws na B, mfix0[idx]? = some d ∧ LamPrefix ws.length d.body na B ∧ 0 < ws.length ∧
          ws.length ≤ d.principalArgIdx ∧ List.Forall₂ ReprG ws argsv ∧
          v = .clos (ws.reverse ++ fixEnv mfix0 ρ) na B)) := by
  generalize e : mkApps (.fix mfix idx) argsv = t at h
  cases h with
  | box => exact absurd e (mkApps_fix_ne (by simp [headOf]))
  | prim => exact absurd e (mkApps_fix_ne (by simp [headOf]))
  | clos => exact absurd e (mkApps_fix_ne (by simp [headOf]))
  | cfix hr hd hw =>
    have := EraseProof.Test.LBEval.mkApps_fix_inj (args' := []) e
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact ⟨_, _, _, hr, hd, hw, rfl, .inl ⟨rfl, rfl⟩⟩
  | fixApp hr hd hw h4 h5 h6 h7 h8 =>
    obtain ⟨rfl, rfl, rfl⟩ := EraseProof.Test.LBEval.mkApps_fix_inj e
    exact ⟨_, _, _, hr, hd, hw, rfl, .inr ⟨_, _, _, _, h4, h5, h6, h7, h8, rfl⟩⟩
  | con => exact absurd e (mkApps_fix_ne (by rw [headOf_mkApps]; simp [headOf]))

/-- The side condition of `appCong` fails on represented terms. -/
theorem ReprG.not_appCong {v : EVal} {t : LBTerm} (h : ReprG v t) :
    (isLambdaT t || (if defaultFlags.with_guarded_fix then isFixApp t else isFixT t) ||
      isBoxT t || isConstructApp t || isPrimApp t) = true := by
  cases h with
  | box => rfl
  | prim => simp [isPrimApp, headOf]
  | clos => rfl
  | cfix => simp [defaultFlags, isFixApp, headOf, isFixT]
  | fixApp =>
    rename_i ρ ts mfix idx d ws as na B _ _ _ _ _ _ _ _
    have : isFixApp (mkApps (.fix (substlAtD mfix.length ts mfix) idx) as) = true := by
      simp [isFixApp, headOf_mkApps_fix, isFixT]
    simp [defaultFlags, this]
  | con =>
    rename_i ind c vs ts _
    have : isConstructApp (mkApps (.construct ind c []) ts) = true := by
      simp [isConstructApp, headOf_mkApps, headOf]
    simp [this]

end LcnfProof.LBEnv.G0
