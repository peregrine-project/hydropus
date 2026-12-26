import EraseProof.Partial.TrMSubst7
import EraseProof.Partial.EvalClosed6

/-!
# The motive of the fundamental lemma over `EnvTypedD6`

`FundCD7` is the motive of the simulation by a logical relation: a source run of cost `c ≤ k`,
under related substitutions, is matched by a λ□ run, with values related at `k - c`. The typed
static substitutions are taken up to definitional equality (`EnvTypedD6`, `SubstE6.lean`): the
static term of a `let` local is the static instance of its value, whose translation is
definitionally equal, not equal, to the value's translation under the closed substitution
(`trM_substLD7`). So the substitution extends under a `let` (`envTypedD6_pushLet7`).

The cases use the typed static substitutions only through their length, their bound-local
condition and the extensions: `fundCD7_fvar`, `fundCD7_bvar`, `fundCD7_mdata`, `fundCD7_lam`,
`fundCD7_box`, `fundCD7_litZero`, `fundCD7_letE`, `fundCD7_lit`, `fundCD7_fixVar`,
`fundCD7_litN`, `fundCD7_boxC`, `fundCD7_letE'`, `fundCD7_letEC`, `fundCD7_app`. The extensions
are discharged by the substitution lemma: `fundCD7_lamT` (`hext` by `envTypedD6_pushLam7`),
`fundCD7_boxT` (`hsubE'` by `erasableS_instD7`), `fundCD7_letET` (by `envTypedD6_pushLet7`).

Counterparts: CertiRocq `preord_exp` and its per-construct compatibility lemmas
(`theories/L6/logical_relations.v`); MetaRocq's `subslet` (`MR P/PCUICSubstitution.v`) for the
typed substitutions.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
variable (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop) (σ : EvalEnv)
  (C : Lean.Expr → Lean.Expr → Prop) (L : GlobalDeclarations)

/-- **The motive of the fundamental lemma over `EnvTypedD6`**: the typed static
substitutions are taken up to definitional equality (CertiRocq's `preord_exp`). -/
def FundCD7 {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n)
    (e : Lean.Expr) (tb : LBTerm) : Prop :=
  ∀ (k : Nat) (γs γ : List Lean.Expr) (γb : List LBTerm), EnvTypedD6 E B lps Γ Δ γs →
    EnvRelC6 E B lps Rule σ C L k γs γ γb →
    ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0), TrM E B lps .nil [] (instL γs e) t₀ →
      E[.nil] ⊢ t₀ : T₀ → ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (instL γ e) v →
        ∃ vb, LBEval defaultFlags L (substl γb tb) vb ∧
          ValRelC6 E B lps Rule σ C L (k - c) T₀ v vb

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop} {σ : EvalEnv}
  {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations}

/-! ## The cases of the fundamental lemma, over `EnvTypedD6` -/

/-- **The `fvar` case**: a free variable has no closed translation. -/
theorem fundCD7_fvar {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : FVarId} : FundCD7 E B lps Rule σ C L Γ Δ (.fvar x) (.fvar x) := by
  intro k γs γ γb _ _ t₀ T₀ ht
  rw [instL_fvar] at ht
  generalize hx : Lean.Expr.fvar x = e' at ht
  cases ht with
  | fvar h => cases hx; simp [MLCtx.findF] at h
  | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | _ => cases hx

/-- **The `bvar` case** (CertiRocq's `preord_exp_var_compat`): the value instance is a related
value, whose runs are fixed points (`hval`); the relation moves down to `k - c`
and, by its invariance under conversion, to the static instance's type. -/
theorem fundCD7_bvar (hE : EnvWF E)
    (hval : ∀ x₀ x w, SrcEvalD Rule σ C x₀ x → SrcEvalD Rule σ C x w → w = x)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {i : Nat} :
    FundCD7 E B lps Rule σ C L Γ Δ (.bvar i) (.bvar i) := by
  intro k γs γ γb _ hR t₀ T₀ ht hty v c _ hv
  by_cases hi : i < γs.length
  · obtain ⟨hl1, hl2, hR⟩ := hR
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, γs[i]? = some x₀ := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨x, hx⟩ : ∃ x, γ[i]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨xb, hxb⟩ : ∃ xb, γb[i]? = some xb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have mem_of {α : Type} {l : List α} {Q : α → Prop} (h : ∀ j y, l[j]? = some y → Q y) :
        ∀ y ∈ l, Q y := fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact h j _ (List.getElem?_eq_getElem hj)
    have hcl : ∀ y ∈ γ, ClosedE6 y := mem_of fun j y hy => by
      have hj := (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hR j y₀ y yb hy₀ hy hyb).2.2.1
    have hcl₀ : ∀ y ∈ γs, ClosedE6 y := mem_of fun j y hy => by
      have hj := (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hR j y y₁ yb hy hy₁ hyb).2.1
    have hclb : ∀ y ∈ γb, closedn 0 y = true := mem_of fun j y hy => by
      have hj := (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hR j y₀ y₁ y hy₀ hy₁ hy).2.2.2.1
    obtain ⟨hrun, -, -, -, hself, x₀', X, htr, htyX, hrel⟩ := hR i x₀ x xb hx₀ hx hxb
    rw [instL_bvar hcl₀ hx₀] at ht
    rw [instL_bvar hcl hx] at hv
    rw [substl_bvar hclb hxb]
    obtain rfl : v = x := by
      cases hrun with
      | mk hrun' _ _ => exact hval _ x v hrun' hv.toD
    have hd := SimCases.trM_defeq hE htr ht htyX hty
    have hXT : E[.nil] ⊢ X ≡ T₀ typ := Metalean.Defeq.uniqTy hE .nil hd.right hty
    exact ⟨xb, hself, valRelC6_mono (Nat.sub_le k c) (valRelC6_conv hE hXT hrel)⟩
  · rw [instL_bvar_ge (by omega)] at ht
    generalize hx : Lean.Expr.bvar (i - γs.length) = e' at ht
    cases ht with
    | bvar h => cases hx; simp [MLCtx.findB] at h
    | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | _ => cases hx

/-- **The `mdata` case**: the translation and the runs pass through the metadata, the run of the
term costing one less. -/
theorem fundCD7_mdata (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {d : MData}
    {e : Lean.Expr} {tb : LBTerm} (ih : FundCD7 E B lps Rule σ C L Γ Δ e tb) :
    FundCD7 E B lps Rule σ C L Γ Δ (.mdata d e) tb := by
  intro k γs γ γb hT hR t₀ T₀ ht hty v c hc hv
  rw [instL_mdata] at ht hv
  obtain ⟨c', rfl, hv'⟩ := srcEvalDC_mdata_inv hhc hv
  obtain ⟨vb, h1, h2⟩ := ih k γs γ γb hT hR t₀ T₀ (Steps.trM_mdata_inv ht) hty v c' (by omega) hv'
  exact ⟨vb, h1, valRelC6_mono (by omega) h2⟩

/-- **The `lam` case** (CertiRocq's `preord_exp_fun_compat`), relative to `hext` (typed static
substitutions extend under the binder). The value is the λ itself, the λ□
value the λ□ λ; the function clause: the body's run at the argument value is the body's motive at
the extended substitutions (the instance of the body under the binder is the instance at the
extended substitution) and the index `j` of the argument, the static body is typed by `TrM.inst`,
the λ□ β-step by composing the closing substitution with the argument's, and the codomain moves by
Π-injectivity.
No fixed-point hypothesis on values is used: the clause gives the body's run
at the argument value directly. -/
theorem fundCD7_lam (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {A' : Metalean.Expr ζ lps.length n}
    {b' : LBTerm}
    (hext : ∀ (γs : List Lean.Expr) (a₀ : Lean.Expr) (a₀' tA : Metalean.Expr ζ lps.length 0),
      EnvTypedD6 E B lps Γ Δ γs → TrM E B lps .nil [] (instL γs A) tA →
      TrM E B lps .nil [] a₀ a₀' → E[.nil] ⊢ a₀' : tA →
      EnvTypedD6 E B lps (Γ.snoc A') (Δ.pushLam none) (a₀ :: γs))
    (ihb : FundCD7 E B lps Rule σ C L (Γ.snoc A') (Δ.pushLam none) b b') :
    FundCD7 E B lps Rule σ C L Γ Δ (.lam x A b bi) (.lambda (binderNameOf x) b') := by
  intro k γs γ γb hT hR t₀ T₀ ht hty v c hck hv
  obtain ⟨hl1, hl2, hRe⟩ := hR
  have mem_of {α : Type} {l : List α} {Q : α → Prop} (h : ∀ j y, l[j]? = some y → Q y) :
      ∀ y ∈ l, Q y := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact h j _ (List.getElem?_eq_getElem hj)
  have hclγ : ∀ y ∈ γ, ClosedE6 y := mem_of fun j y hy => by
    have hj := (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact (hRe j y₀ y yb hy₀ hy hyb).2.2.1
  have hclγs : ∀ y ∈ γs, ClosedE6 y := mem_of fun j y hy => by
    have hj := (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact (hRe j y y₁ yb hy hy₁ hyb).2.1
  have hclγb : ∀ y ∈ γb, closedn 0 y = true := mem_of fun j y hy => by
    have hj := (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact (hRe j y₀ y₁ y hy₀ hy₁ hy).2.2.2.1
  rw [instL_eq_instLd, instLd_lam] at ht hv
  obtain rfl := srcEvalD_atom_inv hhc
    (show SrcAtom (.lam x (instLd 0 γ A) (instLd 1 γ b) bi) from trivial) hv.toD
  obtain ⟨tA, tb, rfl, htA, htb⟩ := Steps.trM_lam_inv ht
  obtain ⟨TB, -, htbT, hT0⟩ := Metalean.Defeq.lam_inv hty
  refine ⟨.lambda (binderNameOf x) (substlD 1 γb b'), by rw [substl_lambda]; exact .atom rfl, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = k - c := ⟨_, rfl⟩
  rw [← hm]
  cases m with
  | zero => exact valRelC6_zero
  | succ k' =>
    rw [ValRelC6]
    intro _
    refine ⟨fun A₁ Bd hc j hj a₀ a₀' a ab htra htya hst hcl₀ hcl hclb hab hrel x' A'' b'' bi' heq
      w c' hc' hbody fb ab' hfb hab' => ?_,
      fun ι η s ls ps is hc =>
        absurd (hT0.symm.trans hc) (EraseProof.TypeEq.forallE_ne_ind hE .nil)⟩
    have hpiEq : E[.nil] ⊢ Metalean.Expr.forallE tA TB ≡ .forallE A₁ Bd typ := by
      rcases hc with h | h
      · exact h ▸ hT0.symm
      · exact hT0.symm.trans h
    obtain ⟨hAA, hBB, -⟩ := Metalean.TypeEq.forallE_inj hE .nil hpiEq
    have ha₀ : E[.nil] ⊢ a₀' : tA := hAA.symm.conv htya
    simp only [Lean.Expr.lam.injEq] at heq
    obtain ⟨-, -, rfl, -⟩ := heq
    rw [inst_instLd hcl γ hclγ b] at hbody
    obtain ⟨tbi, htbi, hdi⟩ := TrM.inst hE .nil henv.metaOrderOK htb htra ha₀ htbT
    rw [inst_instLd hcl₀ γs hclγs b] at htbi
    have hT' := hext γs a₀ a₀' tA hT htA htra ha₀
    have hR' : EnvRelC6 E B lps Rule σ C L j (a₀ :: γs) (a :: γ) (ab :: γb) := by
      refine ⟨by simp [hl1], by simp [hl2], fun i y₀ y yb h₀ h₁ h₂ => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h₀ h₁ h₂
        subst h₀ h₁ h₂
        exact ⟨hst, hcl₀, hcl, hclb, hab, a₀', A₁, htra, htya, hrel⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at h₀ h₁ h₂
        obtain ⟨r1, r2, r3, r4, r5, y₀', Y, r6, r7, r8⟩ := hRe i y₀ y yb h₀ h₁ h₂
        exact ⟨r1, r2, r3, r4, r5, y₀', Y, r6, r7, valRelC6_mono (by omega) r8⟩
    obtain ⟨wb, hwb, hrw⟩ := ihb j (a₀ :: γs) (a :: γ) (ab :: γb) hT' hR' tbi (TB.inst a₀') htbi
      hdi.left w c' hc' hbody
    refine ⟨wb, .beta hfb hab' (by rw [csubst_substlD hclb γb hclγb]; exact hwb), ?_⟩
    exact valRelC6_conv hE (Metalean.TypeEq.instCongr .nil ha₀ hBB) hrw

/-- **The `box` case**, relative to `hsubE`: the static instance of an erasable term under typed
static substitutions has an erased type (`IsErasable` is stable under the substitution lemma of
`TrM`). The λ□ value is `□`, related at an erased type. Counterpart: the
`isErasable` case of MetaRocq's `erases_correct` (`MR E/ErasureCorrectness.v`). -/
theorem fundCD7_box
    (hsubE : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      (e : Lean.Expr) (γs : List Lean.Expr) (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      ErasableS E B lps Γ Δ e → EnvTypedD6 E B lps Γ Δ γs →
      TrM E B lps .nil [] (instL γs e) t₀ → E[.nil] ⊢ t₀ : T₀ → ErasedTy E lps T₀)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    (her : ErasableS E B lps Γ Δ e) : FundCD7 E B lps Rule σ C L Γ Δ e .box := by
  intro k γs γ γb hT _ t₀ T₀ ht hty v c _ _
  refine ⟨.box, ?_, valRelC6_erased (hsubE e γs t₀ T₀ her hT ht hty)⟩
  rw [substl_closed0 (t := .box) rfl γb]
  exact .atom rfl

/-- **The `litZero` case**: the literal runs to itself, its erasure `Nat.zero`'s λ□ constructor
runs to itself when the λ□ environment holds it (`hL0`); the function clause is vacuous (the value
is no λ), the inductive clause holds by the literal disjunct with the erasure of the literal. Counterpart:
`eval_construct` with no arguments in MetaRocq's `erases_correct`. -/
theorem fundCD7_litZero (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {iid : InductiveId} (hiid : IndIdOf σ ``Nat = some iid)
    (hL0 : lbAtom defaultFlags L (.construct iid 0 []) = true) :
    FundCD7 E B lps Rule σ C L Γ Δ (.lit (.natVal 0)) (.construct iid 0 []) := by
  intro k γs γ γb _ _ t₀ T₀ _ _ v c _ hv
  rw [instL_lit] at hv
  obtain rfl := srcEvalDC_lit_inv hhc hv
  have hev : LBEval defaultFlags L (substl γb (.construct iid 0 [])) (.construct iid 0 []) := by
    rw [substl_closed0 (t := .construct iid 0 []) rfl γb]
    exact .atom hL0
  refine ⟨.construct iid 0 [], hev, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = k - c := ⟨_, rfl⟩
  rw [← hm]
  cases m with
  | zero => exact valRelC6_zero
  | succ m =>
    rw [ValRelC6]
    intro _
    refine ⟨fun A₁ Bd hc j hj a₀ a₀' a ab htra htya hst hcl₀ hcl hclb hab hrel x' A'' b'' bi' heq =>
      ?_, fun ι η s ls ps is hc => .inl ⟨.inr ⟨0, rfl⟩, .litZero hiid⟩⟩
    cases heq

/-- **The `letE` case** (CertiRocq's `preord_exp_letapp_compat` for a value binding), relative to
`hextL` (typed static substitutions extend by the static instance of the value at the `let`
local: the `let` form of `hext`) and to the closedness of the values of the value's closed
instances and of its λ□ values (`hclvL`, `hlbcL`; its static instances are closed by
`trM_closed`). The value's run gives a related value at `k - c₁`
(`ihv`), which extends the substitutions at `k - c₁ - 1`; the body's run is the body's motive at
the extended substitutions, its static instance typed by `TrM.inst_let` and
Metalean's `letE_inv`, the λ□ ζ-step by composing the closing substitution with the value's. -/
theorem fundCD7_letE (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {T v b : Lean.Expr} {nd : Bool} {v₀ : Metalean.Expr ζ lps.length n}
    {v' b' : LBTerm}
    (hextL : ∀ γs : List Lean.Expr, EnvTypedD6 E B lps Γ Δ γs →
      EnvTypedD6 E B lps Γ ((none, .vlet v₀) :: Δ) (instL γs v :: γs))
    (hclvL : ∀ (γ : List Lean.Expr) (y : Lean.Expr), LBnd 0 (instL γ v) →
      SrcEvalD Rule σ C (instL γ v) y → ClosedE6 y)
    (hlbcL : ∀ (γb : List LBTerm) (yb : LBTerm), γb.length = Δ.length →
      (∀ u ∈ γb, closedn 0 u = true) → LBEval defaultFlags L (substl γb v') yb →
      closedn 0 yb = true)
    (ihv : FundCD7 E B lps Rule σ C L Γ Δ v v')
    (ihb : FundCD7 E B lps Rule σ C L Γ ((none, .vlet v₀) :: Δ) b b') :
    FundCD7 E B lps Rule σ C L Γ Δ (.letE x T v b nd) (.letIn (binderNameOf x) v' b') := by
  intro k γs γ γb hT hR t₀ T₀ ht hty w c hck hw
  obtain ⟨hl1, hl2, hRe⟩ := hR
  have mem_of {α : Type} {l : List α} {Q : α → Prop} (h : ∀ j y, l[j]? = some y → Q y) :
      ∀ y ∈ l, Q y := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact h j _ (List.getElem?_eq_getElem hj)
  have hclγ : ∀ y ∈ γ, ClosedE6 y := mem_of fun j y hy => by
    have hj := (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact (hRe j y₀ y yb hy₀ hy hyb).2.2.1
  have hclγs : ∀ y ∈ γs, ClosedE6 y := mem_of fun j y hy => by
    have hj := (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact (hRe j y y₁ yb hy hy₁ hyb).2.1
  have hclγb : ∀ y ∈ γb, closedn 0 y = true := mem_of fun j y hy => by
    have hj := (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact (hRe j y₀ y₁ y hy₀ hy₁ hy).2.2.2.1
  rw [instL_eq_instLd, instLd_letE] at ht hw
  obtain ⟨c1, c2, val', rfl, h1, h2⟩ := srcEvalDC_letE_inv hhc hw
  obtain ⟨T', v'', b'', rfl, -, hv'', hb''⟩ := Steps.trM_letE_inv ht
  obtain ⟨r, -, hvty, hbty, hTr⟩ := Metalean.Defeq.letE_inv hty
  rw [Metalean.Expr.inst_wk] at hbty
  obtain ⟨vvb, hvev, hvrel⟩ :=
    ihv k γs γ γb hT ⟨hl1, hl2, hRe⟩ v'' T' hv'' hvty val' c1 (by omega) h1
  have hcla₀ : ClosedE6 (instL γs v) := trM_closed (e := instL γs v) hv''
  have hγv : LBnd 0 (instL γ v) := by
    have h0 := lbnd_of_instL γs v (closed_lbnd hcla₀)
    rw [hl1] at h0
    exact lbnd_instL γ v (fun y hy => closed_lbnd (hclγ y hy)) h0
  have hclval : ClosedE6 val' := hclvL γ val' hγv h1.toD
  have hclvvb : closedn 0 vvb = true := hlbcL γb vvb (by have := hT.1; omega) hclγb hvev
  rw [inst_instLd hclval γ hclγ b] at h2
  obtain ⟨tbi, htbi, hdi⟩ := TrM.inst_let hE .nil henv.metaOrderOK hb'' hv'' hbty
  rw [← instL_eq_instLd, inst_instLd hcla₀ γs hclγs b] at htbi
  have hT' := hextL γs hT
  have hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
      StaticOf6 Rule σ C x₀ x := fun i x₀ x hx₀ hx => by
    have hi := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨xb, hxb⟩ : ∃ xb, γb[i]? = some xb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact (hRe i x₀ x xb hx₀ hx hxb).1
  have hR' : EnvRelC6 E B lps Rule σ C L (k - c1 - 1) (instL γs v :: γs) (val' :: γ)
      (vvb :: γb) := by
    refine ⟨by simp [hl1], by simp [hl2], fun i y₀ y yb h₀ h₁ h₂ => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h₀ h₁ h₂
      subst h₀ h₁ h₂
      exact ⟨StaticOf6.mk (e := v) h1.toD hl1 hlink, hcla₀, hclval, hclvvb,
        RecEval.LBEval.self hvev, v'', T', hv'', hvty, valRelC6_mono (by omega) hvrel⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at h₀ h₁ h₂
      obtain ⟨r1, r2, r3, r4, r5, y₀', Y, r6, r7, r8⟩ := hRe i y₀ y yb h₀ h₁ h₂
      exact ⟨r1, r2, r3, r4, r5, y₀', Y, r6, r7, valRelC6_mono (by omega) r8⟩
  obtain ⟨wb, hwb, hrw⟩ := ihb (k - c1 - 1) (instL γs v :: γs) (val' :: γ) (vvb :: γb) hT' hR'
    tbi r htbi hdi.left w c2 (by omega) h2
  rw [substl_letIn]
  refine ⟨wb, .zeta hvev (by rw [csubst_substlD hclvvb γb hclγb]; exact hwb), ?_⟩
  have hidx : k - c1 - 1 - c2 = k - (c1 + c2 + 1) := by omega
  rw [hidx] at hrw
  exact valRelC6_conv hE hTr.symm hrw

/-- **The literal cases** (the zero and successor literals at once): relative to `hnb` (a `Nat` literal is
not erasable: its type is `Nat`, neither an arity nor a proposition) and to the λ□ environment
holding `Nat`'s constructors (`hL0`, `hL1`, `hpos`, decidable). The erasure is the numeral
of the literal, which runs to itself; the function clause is vacuous at a literal, the inductive
clause holds by the literal disjunct, the numeral erasing the literal in the empty context. -/
theorem fundCD7_lit (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {iid : InductiveId} (hiid : IndIdOf σ ``Nat = some iid)
    (hnb : ∀ k, ¬ ErasableS E B lps Γ Δ (.lit (.natVal k)))
    (hL0 : lbAtom defaultFlags L (.construct iid 0 []) = true)
    {m : MutualInductiveBody} {i : OneInductiveBody} {cd : ConstructorBody}
    (hL1 : lookupCtor L iid 1 = some (m, i, cd)) (hpos : 0 < m.npars + cd.nargs)
    {k : Nat} {t : LBTerm} (her : Erases E B lps σ Γ Δ (.lit (.natVal k)) t) :
    FundCD7 E B lps Rule σ C L Γ Δ (.lit (.natVal k)) t := by
  obtain rfl := erases_lit_num hiid hnb k her
  intro k' γs γ γb _ _ t₀ T₀ _ _ v c _ hv
  rw [instL_lit] at hv
  obtain rfl := srcEvalDC_lit_inv hhc hv
  have hev : LBEval defaultFlags L (substl γb (lbNum iid k)) (lbNum iid k) := by
    rw [substl_closed0 (lbNum_closed iid k) γb]
    exact lbEval_num hL0 hL1 hpos k
  refine ⟨_, hev, ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, j = k' - c := ⟨_, rfl⟩
  rw [← hj]
  cases j with
  | zero => exact valRelC6_zero
  | succ j =>
    rw [ValRelC6]
    intro _
    refine ⟨fun A₁ Bd hc j' hj' a₀ a₀' a ab htra htya hst hcl₀ hcl hclb hab hrel x' A'' b'' bi'
      heq => ?_, fun ι η s ls ps is hc => .inl ⟨.inr ⟨k, rfl⟩, erases_num_nil hiid k⟩⟩
    cases heq

theorem fundCD7_fixVar {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {c : Name} {us : List Level} {x : FVarId} {t : Metalean.Expr ζ lps.length n}
    (hfix : Δ.findFix x = some t) : FundCD7 E B lps Rule σ C L Γ Δ (.const c us) (.fvar x) := by
  intro k γs γ γb hT
  rw [findFix_of_none hT.2.1] at hfix
  cases hfix

/-- **The literal cases with `hnb` discharged** (`fundCD7_lit` with `lit_not_erasable`). -/
theorem fundCD7_litN (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hlev : ∀ ηNat : Metalean.Head ζ (.inductive natSig), B ``Nat = some (.ind ηNat 0) →
      (E.get ηNat).block.level{(![] : Fin natSig.nlevels → Metalean.Level lps.length)} ≠
        Metalean.Level.zero)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    {iid : InductiveId} (hiid : IndIdOf σ ``Nat = some iid)
    (hL0 : lbAtom defaultFlags L (.construct iid 0 []) = true)
    {m : MutualInductiveBody} {i : OneInductiveBody} {cd : ConstructorBody}
    (hL1 : lookupCtor L iid 1 = some (m, i, cd)) (hpos : 0 < m.npars + cd.nargs)
    {k : Nat} {t : LBTerm} (her : Erases E B lps σ Γ Δ (.lit (.natVal k)) t) :
    FundCD7 E B lps Rule σ C L Γ Δ (.lit (.natVal k)) t :=
  fundCD7_lit hhc hiid (lit_not_erasable hE hΓ hlev) hL0 hL1 hpos her

/-- **The `box` case relative to the erasability of the closed instance** (`fundCD7_box` with
`hsubE` reduced to `hsubE'`: the static instance of an erasable term under typed static
substitutions is erasable, a consequence of the substitution lemma of `TrM`). -/
theorem fundCD7_boxC (hE : EnvWF E)
    (hsubE' : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      (e : Lean.Expr) (γs : List Lean.Expr), ErasableS E B lps Γ Δ e →
      EnvTypedD6 E B lps Γ Δ γs → ErasableS E B lps .nil [] (instL γs e))
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    (her : ErasableS E B lps Γ Δ e) : FundCD7 E B lps Rule σ C L Γ Δ e .box :=
  fundCD7_box (fun e γs _ _ her hT ht hty => erasedTy_of_erasableS hE (hsubE' e γs her hT) ht hty)
    her

/-- **The `letE` case with the λ□ closedness from the environment and the erasure's scope**:
`fundCD7_letE` with `hlbcL` discharged by `LBEval.closed0` from `LenvClosed L` and the bound
`closedn Δ.length v'` (decidable). -/
theorem fundCD7_letE' (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hL : LenvClosed L)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {T v b : Lean.Expr} {nd : Bool} {v₀ : Metalean.Expr ζ lps.length n}
    {v' b' : LBTerm}
    (hextL : ∀ γs : List Lean.Expr, EnvTypedD6 E B lps Γ Δ γs →
      EnvTypedD6 E B lps Γ ((none, .vlet v₀) :: Δ) (instL γs v :: γs))
    (hclvL : ∀ (γ : List Lean.Expr) (y : Lean.Expr), LBnd 0 (instL γ v) →
      SrcEvalD Rule σ C (instL γ v) y → ClosedE6 y)
    (hv'c : closedn Δ.length v' = true)
    (ihv : FundCD7 E B lps Rule σ C L Γ Δ v v')
    (ihb : FundCD7 E B lps Rule σ C L Γ ((none, .vlet v₀) :: Δ) b b') :
    FundCD7 E B lps Rule σ C L Γ Δ (.letE x T v b nd) (.letIn (binderNameOf x) v' b') :=
  fundCD7_letE henv hE hhc hextL hclvL
    (fun γb _ hlen hγb hev => LBEval.closed0 hL hev (closedn_substl γb v' hγb (hlen ▸ hv'c)))
    ihv ihb

/-- **The `letE` case with every closedness hypothesis discharged** (`fundCD7_letE'` with
`hclvL` from the closedness of the results of `SrcEvalD`): relative to `hextL` and the closedness of the declarations the
semantics unfolds, of the η-expansions and of the rule instances. -/
theorem fundCD7_letEC (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hL : LenvClosed L)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {T v b : Lean.Expr} {nd : Bool} {v₀ : Metalean.Expr ζ lps.length n}
    {v' b' : LBTerm}
    (hextL : ∀ γs : List Lean.Expr, EnvTypedD6 E B lps Γ Δ γs →
      EnvTypedD6 E B lps Γ ((none, .vlet v₀) :: Δ) (instL γs v :: γs))
    (hv'c : closedn Δ.length v' = true)
    (ihv : FundCD7 E B lps Rule σ C L Γ Δ v v')
    (ihb : FundCD7 E B lps Rule σ C L Γ ((none, .vlet v₀) :: Δ) b b') :
    FundCD7 E B lps Rule σ C L Γ Δ (.letE x T v b nd) (.letIn (binderNameOf x) v' b') :=
  fundCD7_letE' henv hE hL hhc hextL
    (fun _ _ h0 hy => lbnd_closed (srcEvalD_lbnd hrule hunf hpre heta hy h0)) hv'c ihv ihb

/-- **The application case in the form of the motive** (CertiRocq's `preord_exp_app_compat`):
from the motive for the function and the argument, the motive for the application, its β runs by
the β case; relative to `hother`, the motive's conclusion for the runs that are not β runs
(`appCong`, the spine rules and the head rule), and to the β case's hypotheses for every typed
static substitution (`hns`, `hne`), with the λ□ argument's scope bound (`hab`). -/
theorem fundCD7_app (hE : EnvWF E) (hL : LenvClosed L)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {f a : Lean.Expr} {fb ab : LBTerm}
    (hf : FundCD7 E B lps Rule σ C L Γ Δ f fb) (ha : FundCD7 E B lps Rule σ C L Γ Δ a ab)
    (hns : ∀ γs, EnvTypedD6 E B lps Γ Δ γs → ¬ SpecialHead B (instL γs f))
    (hne : ∀ (γs : List Lean.Expr) (h' A : Metalean.Expr ζ lps.length 0)
      (Bd : Metalean.Expr ζ lps.length 1), EnvTypedD6 E B lps Γ Δ γs →
      TrM E B lps .nil [] (instL γs f) h' → E[.nil] ⊢ h' : .forallE A Bd →
      ¬ ErasedTy E lps (.forallE A Bd))
    (hab : closedn Δ.length ab = true)
    (hother : ∀ (k : Nat) (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC6 E B lps Rule σ C L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (.app (instL γs f) (instL γs a)) t₀ → E[.nil] ⊢ t₀ : T₀ →
      ∀ v c, c ≤ k → SrcEvalDC Rule σ C c (.app (instL γ f) (instL γ a)) v →
      (¬ ∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
        c = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi) ∧
        SrcEvalDC Rule σ C c2 (instL γ a) a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v) →
      ∃ vb, LBEval defaultFlags L (.app (substl γb fb) (substl γb ab)) vb ∧
        ValRelC6 E B lps Rule σ C L (k - c) T₀ v vb) :
    FundCD7 E B lps Rule σ C L Γ Δ (.app f a) (.app fb ab) := by
  intro k γs γ γb hT hR t₀ T₀ ht hty v c hc hv
  rw [instL_app] at ht hv
  rw [substl_app]
  by_cases hβ : ∃ (c1 c2 c3 : Nat) (x : Name) (A' b a' : Lean.Expr) (bi : BinderInfo),
      c = c1 + c2 + c3 + 1 ∧ SrcEvalDC Rule σ C c1 (instL γ f) (.lam x A' b bi) ∧
      SrcEvalDC Rule σ C c2 (instL γ a) a' ∧ SrcEvalDC Rule σ C c3 (b.instantiate1' a') v
  · obtain ⟨c1, c2, c3, x, A', b, a', bi, rfl, h1, h2, h3⟩ := hβ
    obtain ⟨hl1, hl2, hRe⟩ := hR
    have mem_of {α : Type} {l : List α} {Q : α → Prop} (h : ∀ j y, l[j]? = some y → Q y) :
        ∀ y ∈ l, Q y := fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact h j _ (List.getElem?_eq_getElem hj)
    have hγc : ∀ y ∈ γ, ClosedE6 y := mem_of fun j y hy => by
      have hj := (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨yb, hyb⟩ : ∃ yb, γb[j]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hRe j y₀ y yb hy₀ hy hyb).2.2.1
    have hγb : ∀ y ∈ γb, closedn 0 y = true := mem_of fun j y hy => by
      have hj := (List.getElem?_eq_some_iff.mp hy).1
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, γs[j]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨y₁, hy₁⟩ : ∃ y₁, γ[j]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hRe j y₀ y₁ y hy₀ hy₁ hy).2.2.2.1
    have hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
        StaticOf6 Rule σ C x₀ x := fun i x₀ x hx₀ hx => by
      have hi := (List.getElem?_eq_some_iff.mp hx).1
      obtain ⟨xb, hxb⟩ : ∃ xb, γb[i]? = some xb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hRe i x₀ x xb hx₀ hx hxb).1
    have hab' : closedn γb.length ab = true := by
      have : γb.length = Δ.length := by have := hT.1; omega
      rw [this]; exact hab
    exact fundC6_betaC hE hL hrule hunf hpre heta
      (fun t₀ T₀ ht' hty' v' c' hc' hv' =>
        hf k γs γ γb hT ⟨hl1, hl2, hRe⟩ t₀ T₀ ht' hty' v' c' hc' hv')
      (fun t₀ T₀ ht' hty' v' c' hc' hv' =>
        ha k γs γ γb hT ⟨hl1, hl2, hRe⟩ t₀ T₀ ht' hty' v' c' hc' hv')
      (hns γs hT) (fun h' A Bd => hne γs h' A Bd hT) hl1 hlink hγc hγb hab' ht hty h1 h2 h3 hc
  · exact hother k γs γ γb hT hR t₀ T₀ ht hty v c hc hv hβ

/-! ## The extensions discharged by the substitution lemma of `TrM` -/

/-- **The `lam` case** (CertiRocq's `preord_exp_fun_compat`) with `hext` discharged
(`envTypedD6_pushLam7`); `hA`, `hAty` say that the binder type translates to a type, as the erasure rule for λ asks. -/
theorem fundCD7_lamT (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {A' : Metalean.Expr ζ lps.length n}
    {b' : LBTerm} (hA : TrM E B lps Γ Δ A A') (hAty : E[Γ] ⊢ A' typ)
    (ihb : FundCD7 E B lps Rule σ C L (Γ.snoc A') (Δ.pushLam none) b b') :
    FundCD7 E B lps Rule σ C L Γ Δ (.lam x A b bi) (.lambda (binderNameOf x) b') :=
  fundCD7_lam henv hE hhc (envTypedD6_pushLam7 henv hE hA hAty) ihb

/-- **The `box` case** (the `isErasable` case of MetaRocq's `erases_correct`) with `hsubE'`
discharged (`erasableS_instD7`). -/
theorem fundCD7_boxT (henv : ProgEnv P ζ E B) (hE : EnvWF E) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    (her : ErasableS E B lps Γ Δ e) : FundCD7 E B lps Rule σ C L Γ Δ e .box :=
  fundCD7_boxC hE (fun e γs her hT => erasableS_instD7 henv hE e γs her hT) her

/-- **The `letE` case** (CertiRocq's `preord_exp_letapp_compat` for a value binding) with `hextL`
discharged (`envTypedD6_pushLet7`; `hv`, `hvT` are the value's translation and its typing) and the
closedness hypotheses as in `fundCD7_letEC`. -/
theorem fundCD7_letET (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hL : LenvClosed L)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hrule : ∀ e v prems, Rule e v prems → LBnd 0 e →
      (∀ p ∈ prems, LBnd 0 p.1) ∧ ((∀ p ∈ prems, LBnd 0 p.2) → LBnd 0 v))
    (hunf : ∀ c ci body, σ.unfold? c = some (ci, body) → LBnd 0 body)
    (hpre : ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → LBnd 0 pre)
    (heta : ∀ c us as e', σ.etaSpine? c us as = some e' → (∀ a ∈ as, LBnd 0 a) → LBnd 0 e')
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {T v b : Lean.Expr} {nd : Bool} {v₀ Tv : Metalean.Expr ζ lps.length n}
    {v' b' : LBTerm} (hv : TrM E B lps Γ Δ v v₀) (hvT : E[Γ] ⊢ v₀ : Tv)
    (hv'c : closedn Δ.length v' = true)
    (ihv : FundCD7 E B lps Rule σ C L Γ Δ v v')
    (ihb : FundCD7 E B lps Rule σ C L Γ ((none, .vlet v₀) :: Δ) b b') :
    FundCD7 E B lps Rule σ C L Γ Δ (.letE x T v b nd) (.letIn (binderNameOf x) v' b') :=
  fundCD7_letEC henv hE hL hhc hrule hunf hpre heta
    (fun γs hT => envTypedD6_pushLet7 henv hE hv hvT γs hT) hv'c ihv ihb

end

end EraseProof.Partial
