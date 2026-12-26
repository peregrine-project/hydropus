import EraseProof.Partial.SubstE6

/-!
# The substitution lemma of `TrM` for typed closed simultaneous substitutions

`trM_substL7` and `trM_substLD7` (the entries translated up to definitional equality): a term
translated in an erasure context `Γ`, `Δ` and instantiated by closed static terms `γs` whose
translations are the denotations of `Δ`'s entries under a closed substitution `s` typed at `Γ`
(exactly, or up to definitional equality) translates in the empty context to a term definitionally
equal to the substituted translation `t.subst s`.

Proof. The pre-translation of the term (`InstPre.PreTr`, `TrM` without its projection premises) is
carried by `PreTr.subst` into the closed context `closeCtx7 s Δ`, whose entries are the closed
`let` locals (the substituted denotations of the entries); then the closed static terms are instantiated one by one,
innermost first (`instL`), by `PreTr.instA` at depth `0` with the identity substitution
(`preTr_instL_iter7`). Each step gives a pre-translation congruent (`InstPre.Cg`, `DCong` without
projection nodes) to the previous one, hence definitionally equal to it at its type
(`DCong.defeq`); at the end the typed pre-translation is a translation (`PreTr.recover`). An entry
translated up to definitional equality enters the congruence as a leaf (`DCong.leaf`).

Corollaries: the extension of typed substitutions under a binder (`envTyped6_pushLam7`), the
stability of erasability (`erasableS_inst7`), the extensions of `EnvTypedD6` by a `let` local
(`envTypedD6_pushLet7`) and under a binder (`envTypedD6_pushLam7`), and erasability under
`EnvTypedD6` (`erasableS_instD7`).

Counterpart: MetaRocq's `subst_typing` with MetaRocq's `subslet` (`MR P/PCUICSubstitution.v`); lean4lean's
`TrExprS.instN` (`L4 Typing/Inst.lean`).
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

open EraseProof.InstPre

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo}

/-- The closed `let` context of the locals `Δ` under the closed substitution `s`: every entry
denotes the closed term obtained by applying `s` to the entry's denotation. -/
def closeCtx7 {ℓ n : Nat} (s : Metalean.Subst ζ ℓ n 0) (Δ : MLCtx ζ ℓ n) : MLCtx ζ ℓ 0 :=
  Δ.map fun d => (d.1, .vlet (d.2.denote.subst s))

theorem closeCtx7_findB {ℓ n : Nat} (s : Metalean.Subst ζ ℓ n 0) :
    ∀ (Δ : MLCtx ζ ℓ n) (i : Nat) (t : Metalean.Expr ζ ℓ n), Δ.findB i = some t →
      (closeCtx7 s Δ).findB i = some (t.subst s) := by
  intro Δ
  induction Δ with
  | nil => intro i t h; simp [MLCtx.findB] at h
  | cons d Δ ih =>
    obtain ⟨x, d⟩ := d
    intro i t h
    cases x with
    | none =>
      cases i with
      | zero =>
        simp only [MLCtx.findB, Option.some.injEq] at h
        subst h
        simp [closeCtx7, MLCtx.findB, MLDecl.denote]
      | succ i =>
        simp only [MLCtx.findB] at h
        simpa [closeCtx7, MLCtx.findB] using ih i t h
    | some x =>
      simp only [MLCtx.findB] at h
      simpa [closeCtx7, MLCtx.findB] using ih i t h

theorem closeCtx7_findF {ℓ n : Nat} (s : Metalean.Subst ζ ℓ n 0) :
    ∀ (Δ : MLCtx ζ ℓ n) (x : FVarId) (t : Metalean.Expr ζ ℓ n), Δ.findF x = some t →
      (closeCtx7 s Δ).findF x = some (t.subst s) := by
  intro Δ
  induction Δ with
  | nil => intro x t h; simp [MLCtx.findF] at h
  | cons d Δ ih =>
    obtain ⟨y, d⟩ := d
    intro x t h
    cases y with
    | none =>
      simp only [MLCtx.findF] at h
      simpa [closeCtx7, MLCtx.findF] using ih x t h
    | some y =>
      simp only [MLCtx.findF] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        simp_all [closeCtx7, MLCtx.findF, MLDecl.denote]
      · have := ih x t h
        simp_all [closeCtx7, MLCtx.findF]

theorem subs_closeCtx7 {ℓ n : Nat} (s : Metalean.Subst ζ ℓ n 0) (Δ : MLCtx ζ ℓ n) :
    MLCtx.Subs 0 0 s Δ (closeCtx7 s Δ) := by
  refine ⟨fun i t h => ?_, fun x t h => closeCtx7_findF s Δ x t h⟩
  simpa using closeCtx7_findB s Δ i t h

/-- **Instantiating the closed locals one by one**: a pre-translation in a closed context of
bound locals, whose static terms have pre-translations congruent to the locals' denotations,
instantiates to a pre-translation in the empty context, definitionally equal at its type. -/
theorem preTr_instL_iter7 (hE : EnvWF E) :
    ∀ (γs : List Lean.Expr) (Δ : MLCtx ζ lps.length 0) (e : Lean.Expr)
      (t T : Metalean.Expr ζ lps.length 0), (∀ d ∈ Δ, d.1 = none) → γs.length = Δ.length →
      (∀ (i : Nat) d x₀, Δ[i]? = some d → γs[i]? = some x₀ →
        ∃ u, PreTr E B lps [] x₀ u ∧ Cg E d.2.denote u) →
      PreTr E B lps Δ e t → E[.nil] ⊢ t : T →
      ∃ t', PreTr E B lps [] (instL γs e) t' ∧ E[.nil] ⊢ t ≡ t' : T := by
  intro γs
  induction γs with
  | nil =>
    intro Δ e t T _ hlen _ h hty
    obtain rfl : Δ = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    exact ⟨t, h, hty⟩
  | cons γ₀ γs ih =>
    intro Δ e t T hnone hlen hent h hty
    obtain ⟨d₀, Δ', rfl⟩ : ∃ d₀ Δ', Δ = d₀ :: Δ' := by
      cases Δ with
      | nil => simp at hlen
      | cons d₀ Δ' => exact ⟨d₀, Δ', rfl⟩
    obtain ⟨x₀, d₀⟩ := d₀
    obtain rfl : x₀ = none := hnone _ (List.mem_cons_self ..)
    obtain ⟨u, hu, hcu⟩ := hent 0 _ γ₀ rfl rfl
    have W : MLCtx.InstA E B lps γ₀ 0 Metalean.Subst.id ((none, d₀) :: Δ') Δ' := by
      constructor
      · intro i t' ht'
        cases i with
        | zero =>
          simp only [MLCtx.findB, Option.some.injEq] at ht'
          subst ht'
          refine ⟨by omega, fun _ => ⟨u, ?_, ?_⟩, by omega⟩
          · have := hu.subst (Δ' := Δ') (σ := Metalean.Subst.id) (dk := 0) (d := 0)
              ⟨fun _ _ h => by simp [MLCtx.findB] at h, fun _ _ h => by simp [MLCtx.findF] at h⟩
            rwa [Metalean.Expr.subst_id] at this
          · rw [Metalean.Expr.subst_id]; exact hcu
        | succ i =>
          simp only [MLCtx.findB] at ht'
          refine ⟨by omega, by omega, fun _ => ⟨t', by simpa using ht', ?_⟩⟩
          rw [Metalean.Expr.subst_id]
          exact fun {_ _} => .refl
      · intro x t' ht'
        refine ⟨t', by simpa [MLCtx.findF] using ht', ?_⟩
        rw [Metalean.Expr.subst_id]
        exact fun {_ _} => .refl
    obtain ⟨t₁, ht₁, hc⟩ := h.instA W
    rw [Metalean.Expr.subst_id] at hc
    have hd := DCong.defeq hE not_false (hc (Γ₁ := .nil) (Γ₂ := .nil)) .nil
      (DCong.CtxConv.refl .nil) hty
    obtain ⟨t', ht', hd'⟩ := ih Δ' (e.instantiate1' γ₀) t₁ T
      (fun d hd => hnone d (List.mem_cons_of_mem _ hd)) (by simpa using hlen)
      (fun i d x hd hx => hent (i + 1) d x (by simpa using hd) (by simpa using hx)) ht₁ hd.right
    exact ⟨t', ht', hd.trans hd'⟩

/-- **The substitution lemma of `TrM`, entries up to congruence**: the common form of
`trM_substL7` and `trM_substLD7`. -/
theorem trM_substCg7 (henv : ProgEnv P ζ E B) (hE : EnvWF E) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {t T : Metalean.Expr ζ lps.length n} (ht : TrM E B lps Γ Δ e t) (hty : E[Γ] ⊢ t : T)
    {γs : List Lean.Expr} {s : Metalean.Subst ζ lps.length n 0} (hs : E[.nil] ⊢ s ≡ s ⊣ Γ)
    (hγ : γs.length = Δ.length ∧ (∀ d ∈ Δ, d.1 = none) ∧
      ∀ (i : Nat) d x₀, Δ[i]? = some d → γs[i]? = some x₀ →
        ∃ u, TrM E B lps .nil [] x₀ u ∧ Cg E (d.2.denote.subst s) u) :
    ∃ t', TrM E B lps .nil [] (instL γs e) t' ∧ E[.nil] ⊢ t' ≡ t.subst s : T.subst s := by
  obtain ⟨hlen, hnone, hent⟩ := hγ
  have h1 := (PreTr.ofTrM ht).subst (subs_closeCtx7 s Δ)
  rw [liftLooseBVars'_zero] at h1
  have htys : E[.nil] ⊢ t.subst s : T.subst s := Defeq.substitution hs.left hty
  obtain ⟨t', hp, hd⟩ := preTr_instL_iter7 hE γs (closeCtx7 s Δ) e (t.subst s) (T.subst s)
    (fun d hd => by
      simp only [closeCtx7, List.mem_map] at hd
      obtain ⟨d', hd', rfl⟩ := hd
      exact hnone d' hd')
    (by simp [closeCtx7, hlen])
    (fun i d x₀ hd hx => by
      simp only [closeCtx7, List.getElem?_map, Option.map_eq_some_iff] at hd
      obtain ⟨d', hd', rfl⟩ := hd
      obtain ⟨u, hu, hcu⟩ := hent i d' x₀ hd' hx
      exact ⟨u, PreTr.ofTrM hu, fun {_ _} => hcu⟩)
    h1 htys
  exact ⟨t', PreTr.recover henv.metaOrderOK hp (Thin.id .nil) .nil
    ⟨_, by rw [Metalean.Expr.rename_id]; exact hd.right⟩, hd.symm⟩

/-- **The substitution lemma of the translation.** -/
theorem trM_substL7 (henv : ProgEnv P ζ E B) (hE : EnvWF E) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {t T : Metalean.Expr ζ lps.length n} (ht : TrM E B lps Γ Δ e t) (hty : E[Γ] ⊢ t : T)
    {γs : List Lean.Expr} {s : Metalean.Subst ζ lps.length n 0} (hs : E[.nil] ⊢ s ≡ s ⊣ Γ)
    (hγ : γs.length = Δ.length ∧ (∀ d ∈ Δ, d.1 = none) ∧
      ∀ (i : Nat) d x₀, Δ[i]? = some d → γs[i]? = some x₀ →
        TrM E B lps .nil [] x₀ (d.2.denote.subst s)) :
    ∃ t', TrM E B lps .nil [] (instL γs e) t' ∧ E[.nil] ⊢ t' ≡ t.subst s : T.subst s :=
  trM_substCg7 henv hE ht hty hs ⟨hγ.1, hγ.2.1, fun i d x₀ hd hx =>
    ⟨_, hγ.2.2 i d x₀ hd hx, fun {_ _} => .refl⟩⟩

/-- **The substitution lemma of the translation up to definitional equality**, at the substitution
of `EnvTypedD6`. -/
theorem trM_substLD7 (henv : ProgEnv P ζ E B) (hE : EnvWF E) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {t T : Metalean.Expr ζ lps.length n} (ht : TrM E B lps Γ Δ e t) (hty : E[Γ] ⊢ t : T)
    {γs : List Lean.Expr} {s : Metalean.Subst ζ lps.length n 0} (hs : E[.nil] ⊢ s ≡ s ⊣ Γ)
    (hγ : γs.length = Δ.length ∧ (∀ d ∈ Δ, d.1 = none) ∧
      ∀ (i : Nat) d x₀, Δ[i]? = some d → γs[i]? = some x₀ →
        ∃ x₀' T', TrM E B lps .nil [] x₀ x₀' ∧ E[.nil] ⊢ x₀' ≡ d.2.denote.subst s : T') :
    ∃ t', TrM E B lps .nil [] (instL γs e) t' ∧ E[.nil] ⊢ t' ≡ t.subst s : T.subst s := by
  refine trM_substCg7 henv hE ht hty hs ⟨hγ.1, hγ.2.1, fun i d x₀ hd hx => ?_⟩
  obtain ⟨x₀', T', hx₀, hxd⟩ := hγ.2.2 i d x₀ hd hx
  refine ⟨x₀', hx₀, fun {Γ₁ Γ₂} => ?_⟩
  cases Γ₁
  exact .leaf hxd.symm

end

/-! ## The extensions of typed static substitutions and erasability -/

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo} {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop}
  {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations}

/-- **The extension under a binder**: typed static substitutions extend under a binder by a static
argument typed at the static instance of the binder type (`envTyped6_pushLam_of_substL` with
`trM_substL7`). -/
theorem envTyped6_pushLam7 (henv : ProgEnv P ζ E B) (hE : EnvWF E) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {A : Lean.Expr}
    {A' : Metalean.Expr ζ lps.length n} (hA : TrM E B lps Γ Δ A A') (hAty : E[Γ] ⊢ A' typ) :
    ∀ (γs : List Lean.Expr) (a₀ : Lean.Expr) (a₀' tA : Metalean.Expr ζ lps.length 0),
      EnvTyped6 E B lps Γ Δ γs → TrM E B lps .nil [] (instL γs A) tA →
      TrM E B lps .nil [] a₀ a₀' → E[.nil] ⊢ a₀' : tA →
      EnvTyped6 E B lps (Γ.snoc A') (Δ.pushLam none) (a₀ :: γs) :=
  envTyped6_pushLam_of_substL hE (trM_substL7 henv hE) hA hAty

/-- **Stability of erasability**: the static instance of an erasable term under typed static
substitutions is erasable (`erasableS_inst_of_substL` with `trM_substL7`). -/
theorem erasableS_inst7 (henv : ProgEnv P ζ E B) (hE : EnvWF E) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (e : Lean.Expr)
    (γs : List Lean.Expr) (her : ErasableS E B lps Γ Δ e) (hT : EnvTyped6 E B lps Γ Δ γs) :
    ErasableS E B lps .nil [] (instL γs e) :=
  erasableS_inst_of_substL (trM_substL7 henv hE) e γs her hT

/-- **The extension of `EnvTypedD6` by a `let` local**: a `let` local extends the typed static substitutions by the
static instance of its value (`envTypedD6_pushLet` with `trM_substLD7`). -/
theorem envTypedD6_pushLet7 (henv : ProgEnv P ζ E B) (hE : EnvWF E) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {v : Lean.Expr}
    {v₀ T : Metalean.Expr ζ lps.length n} (hv : TrM E B lps Γ Δ v v₀) (hvT : E[Γ] ⊢ v₀ : T)
    (γs : List Lean.Expr) (hT : EnvTypedD6 E B lps Γ Δ γs) :
    EnvTypedD6 E B lps Γ ((none, .vlet v₀) :: Δ) (instL γs v :: γs) :=
  envTypedD6_pushLet (trM_substLD7 henv hE) hv hvT γs hT

/-- **The extension of `EnvTypedD6` under a binder** (`envTypedD6_pushLam` with `trM_substLD7`). -/
theorem envTypedD6_pushLam7 (henv : ProgEnv P ζ E B) (hE : EnvWF E) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {A : Lean.Expr}
    {A' : Metalean.Expr ζ lps.length n} (hA : TrM E B lps Γ Δ A A') (hAty : E[Γ] ⊢ A' typ) :
    ∀ (γs : List Lean.Expr) (a₀ : Lean.Expr) (a₀' tA : Metalean.Expr ζ lps.length 0),
      EnvTypedD6 E B lps Γ Δ γs → TrM E B lps .nil [] (instL γs A) tA →
      TrM E B lps .nil [] a₀ a₀' → E[.nil] ⊢ a₀' : tA →
      EnvTypedD6 E B lps (Γ.snoc A') (Δ.pushLam none) (a₀ :: γs) :=
  envTypedD6_pushLam hE (trM_substLD7 henv hE) hA hAty

/-- **Erasability under `EnvTypedD6`** (as `erasableS_inst_of_substL`, with `trM_substLD7`): an
arity stays an arity (`TypeEq.substitution`, `Ctx.pi_subst`), a proposition a proposition
(`Defeq.substitution`). Counterpart: MetaRocq's `isErasable` under `subst_typing`
(`MR E/ErasureProperties.v`). -/
theorem erasableS_instD7 (henv : ProgEnv P ζ E B) (hE : EnvWF E) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (e : Lean.Expr)
    (γs : List Lean.Expr) (her : ErasableS E B lps Γ Δ e) (hT : EnvTypedD6 E B lps Γ Δ γs) :
    ErasableS E B lps .nil [] (instL γs e) := by
  obtain ⟨t, ht, T, htT, hT'⟩ := her
  obtain ⟨hlen, hnone, s, hs, hden⟩ := hT
  obtain ⟨t', ht', hd⟩ := trM_substLD7 henv hE ht htT hs ⟨hlen, hnone, hden⟩
  refine ⟨t', ht', T.subst s, hd.left, ?_⟩
  rcases hT' with ⟨k, Δ', u, hA⟩ | hP
  · left
    have h := TypeEq.substitution hs.left hA
    rw [Ctx.pi_subst] at h
    exact ⟨k, Ctx.substN s k Δ', u, by simpa using h⟩
  · right
    simpa using Defeq.substitution hs.left hP

/-- **The `lam` case of `FundC6` with `hext` discharged** (`fundC6_lamS` with `trM_substL7`). -/
theorem fundC6_lamT7 (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {A' : Metalean.Expr ζ lps.length n}
    {b' : LBTerm} (hA : TrM E B lps Γ Δ A A') (hAty : E[Γ] ⊢ A' typ)
    (ihb : FundC6 E B lps Rule σ C L (Γ.snoc A') (Δ.pushLam none) b b') :
    FundC6 E B lps Rule σ C L Γ Δ (.lam x A b bi) (.lambda (binderNameOf x) b') :=
  fundC6_lamS henv hE hhc (trM_substL7 henv hE) hA hAty ihb

/-- **The `box` case of `FundC6` with the stability of erasability discharged** (`fundC6_boxS`
with `trM_substL7`). -/
theorem fundC6_boxT7 (henv : ProgEnv P ζ E B) (hE : EnvWF E) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    (her : ErasableS E B lps Γ Δ e) : FundC6 E B lps Rule σ C L Γ Δ e .box :=
  fundC6_boxS hE (trM_substL7 henv hE) her

end

end EraseProof.Partial
