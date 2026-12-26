import EraseProof.Partial.LitNE6

/-!
# Stability of erasability, relative to the substitution lemma of `TrM`

`erasableS_inst_of_substL`: if a term translated in an erasure context instantiates, under typed
static substitutions, to a translation definitionally equal to the substituted translation (the
substitution lemma of `TrM`, taken here as the hypothesis `hsubst`), then erasability is stable
under the instantiation: an arity stays an arity (`TypeEq.substitution`, `Ctx.pi_subst`) and a
proposition a proposition (`Defeq.substitution`). This gives the `box` case of the fundamental
lemma relative to `hsubst` (`fundC6_boxS`), and likewise the binder case
(`envTyped6_pushLam_of_substL`, `fundC6_lamS`). The extension by a `let` local needs the typed
static substitutions up to definitional equality (`EnvTypedD6`, `envTypedD6_pushLet`,
`envTypedD6_pushLam`).

Counterpart: MetaRocq's `isErasable` under MetaRocq's `subst_typing`
(`MR E/ErasureProperties.v`).
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)

/-- **Typed static substitutions up to definitional equality** (as needed for the extension by a
`let` local): the static term of each local translates to a term definitionally equal, at some
type, to the local's denotation under the closed substitution `s`. -/
def EnvTypedD6 {n : Nat} (Γ : Metalean.Ctx ζ lps.length 0 n) (Δ : MLCtx ζ lps.length n)
    (γs : List Lean.Expr) : Prop :=
  γs.length = Δ.length ∧ (∀ d ∈ Δ, d.1 = none) ∧
  ∃ s : Metalean.Subst ζ lps.length n 0, E[.nil] ⊢ s ≡ s ⊣ Γ ∧
    ∀ (i : Nat) d x₀, Δ[i]? = some d → γs[i]? = some x₀ →
      ∃ x₀' T, TrM E B lps .nil [] x₀ x₀' ∧ E[.nil] ⊢ x₀' ≡ d.2.denote.subst s : T

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
  {P : List ConstantInfo} {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop}
  {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop} {L : GlobalDeclarations}

/-- **Erasability is stable under typed static instantiation**, relative to the substitution
lemma of `TrM` (`hsubst`). -/
theorem erasableS_inst_of_substL
    (hsubst : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      {e : Lean.Expr} {t T : Metalean.Expr ζ lps.length n}, TrM E B lps Γ Δ e t →
      E[Γ] ⊢ t : T → ∀ {γs : List Lean.Expr} {s : Metalean.Subst ζ lps.length n 0},
      E[.nil] ⊢ s ≡ s ⊣ Γ →
      (γs.length = Δ.length ∧ (∀ d ∈ Δ, d.1 = none) ∧
        ∀ (i : Nat) d x₀, Δ[i]? = some d → γs[i]? = some x₀ →
          TrM E B lps .nil [] x₀ (d.2.denote.subst s)) →
      ∃ t', TrM E B lps .nil [] (instL γs e) t' ∧ E[.nil] ⊢ t' ≡ t.subst s : T.subst s)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (e : Lean.Expr)
    (γs : List Lean.Expr) (her : ErasableS E B lps Γ Δ e) (hT : EnvTyped6 E B lps Γ Δ γs) :
    ErasableS E B lps .nil [] (instL γs e) := by
  obtain ⟨t, ht, T, htT, hT'⟩ := her
  obtain ⟨hlen, hnone, s, hs, hden⟩ := hT
  obtain ⟨t', ht', hd⟩ := hsubst ht htT hs ⟨hlen, hnone, hden⟩
  refine ⟨t', ht', T.subst s, hd.left, ?_⟩
  rcases hT' with ⟨k, Δ', u, hA⟩ | hP
  · left
    have h := TypeEq.substitution hs.left hA
    rw [Ctx.pi_subst] at h
    exact ⟨k, Ctx.substN s k Δ', u, by simpa using h⟩
  · right
    simpa using Defeq.substitution hs.left hP

/-- **The `box` case relative to the substitution lemma of `TrM`** (the stability of erasability
taken from `erasableS_inst_of_substL`). -/
theorem fundC6_boxS (hE : EnvWF E)
    (hsubst : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      {e : Lean.Expr} {t T : Metalean.Expr ζ lps.length n}, TrM E B lps Γ Δ e t →
      E[Γ] ⊢ t : T → ∀ {γs : List Lean.Expr} {s : Metalean.Subst ζ lps.length n 0},
      E[.nil] ⊢ s ≡ s ⊣ Γ →
      (γs.length = Δ.length ∧ (∀ d ∈ Δ, d.1 = none) ∧
        ∀ (i : Nat) d x₀, Δ[i]? = some d → γs[i]? = some x₀ →
          TrM E B lps .nil [] x₀ (d.2.denote.subst s)) →
      ∃ t', TrM E B lps .nil [] (instL γs e) t' ∧ E[.nil] ⊢ t' ≡ t.subst s : T.subst s)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    (her : ErasableS E B lps Γ Δ e) : FundC6 E B lps Rule σ C L Γ Δ e .box :=
  fundC6_boxC hE (fun e γs her hT => erasableS_inst_of_substL hsubst e γs her hT) her

/-- **`hext` of the `lam` case from the substitution lemma of `TrM`** (`hsubst`): the static
substitution extends by the static argument (`SubstEq.extend`), typed at the substituted binder
type, since the static instance of the binder type is definitionally equal to it (`hsubst`,
`SimCases.trM_defeq`, the validity `regular`); the weakened entries denote under the extension
what they denoted (`Expr.wk_subst_extend`). -/
theorem envTyped6_pushLam_of_substL (hE : EnvWF E)
    (hsubst : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      {e : Lean.Expr} {t T : Metalean.Expr ζ lps.length n}, TrM E B lps Γ Δ e t →
      E[Γ] ⊢ t : T → ∀ {γs : List Lean.Expr} {s : Metalean.Subst ζ lps.length n 0},
      E[.nil] ⊢ s ≡ s ⊣ Γ →
      (γs.length = Δ.length ∧ (∀ d ∈ Δ, d.1 = none) ∧
        ∀ (i : Nat) d x₀, Δ[i]? = some d → γs[i]? = some x₀ →
          TrM E B lps .nil [] x₀ (d.2.denote.subst s)) →
      ∃ t', TrM E B lps .nil [] (instL γs e) t' ∧ E[.nil] ⊢ t' ≡ t.subst s : T.subst s)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {A : Lean.Expr}
    {A' : Metalean.Expr ζ lps.length n} (hA : TrM E B lps Γ Δ A A') (hAty : E[Γ] ⊢ A' typ) :
    ∀ (γs : List Lean.Expr) (a₀ : Lean.Expr) (a₀' tA : Metalean.Expr ζ lps.length 0),
      EnvTyped6 E B lps Γ Δ γs → TrM E B lps .nil [] (instL γs A) tA →
      TrM E B lps .nil [] a₀ a₀' → E[.nil] ⊢ a₀' : tA →
      EnvTyped6 E B lps (Γ.snoc A') (Δ.pushLam none) (a₀ :: γs) := by
  intro γs a₀ a₀' tA hT htA ha ha₀
  obtain ⟨hlen, hnone, s, hs, hden⟩ := hT
  obtain ⟨u, hu⟩ := hAty
  obtain ⟨t', ht', hd⟩ := hsubst hA hu hs ⟨hlen, hnone, hden⟩
  obtain ⟨u₁, hu₁⟩ := ha₀.regular
  have h1 := SimCases.trM_defeq hE htA ht' hu₁ hd.left
  have hd' : E[.nil] ⊢ t' ≡ A'.subst s : .sort u := by simpa using hd
  have hconv : E[.nil] ⊢ tA ≡ A'.subst s typ := (TypeEq.ofDefEq h1).trans (TypeEq.ofDefEq hd')
  have ha₀' : E[.nil] ⊢ a₀' : A'.subst s := hconv.conv ha₀
  refine ⟨by simp [MLCtx.pushLam, hlen], ?_, s.extend a₀', SubstEq.extend ha₀' hs, ?_⟩
  · intro d hd₁
    simp only [MLCtx.pushLam, List.mem_cons, List.mem_map] at hd₁
    rcases hd₁ with rfl | ⟨⟨y, d₀⟩, hmem, rfl⟩
    · rfl
    · exact hnone _ hmem
  · intro i d x₀ hd₁ hx
    cases i with
    | zero =>
      simp only [MLCtx.pushLam, List.getElem?_cons_zero, Option.some.injEq] at hd₁ hx
      subst hd₁ hx
      simpa [MLDecl.denote] using ha
    | succ i =>
      simp only [MLCtx.pushLam, List.getElem?_cons_succ, List.getElem?_map,
        Option.map_eq_some_iff] at hd₁ hx
      obtain ⟨⟨y, d₀⟩, hd₀, rfl⟩ := hd₁
      have := hden i _ x₀ hd₀ hx
      cases d₀ with
      | vlam v => simpa [MLDecl.wk, MLDecl.denote] using this
      | vlet e => simpa [MLDecl.wk, MLDecl.denote, Expr.wk_subst_extend] using this
      | vfix e => simpa [MLDecl.wk, MLDecl.denote, Expr.wk_subst_extend] using this

/-- **The `lam` case relative to the substitution lemma of `TrM`** (the extension of the
substitution from `envTyped6_pushLam_of_substL`; `hA`, `hAty` translate and type the binder
type). -/
theorem fundC6_lamS (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hsubst : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      {e : Lean.Expr} {t T : Metalean.Expr ζ lps.length n}, TrM E B lps Γ Δ e t →
      E[Γ] ⊢ t : T → ∀ {γs : List Lean.Expr} {s : Metalean.Subst ζ lps.length n 0},
      E[.nil] ⊢ s ≡ s ⊣ Γ →
      (γs.length = Δ.length ∧ (∀ d ∈ Δ, d.1 = none) ∧
        ∀ (i : Nat) d x₀, Δ[i]? = some d → γs[i]? = some x₀ →
          TrM E B lps .nil [] x₀ (d.2.denote.subst s)) →
      ∃ t', TrM E B lps .nil [] (instL γs e) t' ∧ E[.nil] ⊢ t' ≡ t.subst s : T.subst s)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {A' : Metalean.Expr ζ lps.length n}
    {b' : LBTerm} (hA : TrM E B lps Γ Δ A A') (hAty : E[Γ] ⊢ A' typ)
    (ihb : FundC6 E B lps Rule σ C L (Γ.snoc A') (Δ.pushLam none) b b') :
    FundC6 E B lps Rule σ C L Γ Δ (.lam x A b bi) (.lambda (binderNameOf x) b') :=
  fundC6_lam henv hE hhc (envTyped6_pushLam_of_substL hE hsubst hA hAty) ihb

/-- **The extension of `EnvTypedD6` by a `let` local**, relative to the substitution lemma of
`TrM` up to definitional equality at the substitution of `EnvTypedD6` (`hsubstD`): a `let` local
extends the typed static substitutions by the static instance of its value, with the same closed
substitution (a `let` local does not extend `Γ`). -/
theorem envTypedD6_pushLet
    (hsubstD : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      {e : Lean.Expr} {t T : Metalean.Expr ζ lps.length n}, TrM E B lps Γ Δ e t →
      E[Γ] ⊢ t : T → ∀ {γs : List Lean.Expr} {s : Metalean.Subst ζ lps.length n 0},
      E[.nil] ⊢ s ≡ s ⊣ Γ →
      (γs.length = Δ.length ∧ (∀ d ∈ Δ, d.1 = none) ∧
        ∀ (i : Nat) d x₀, Δ[i]? = some d → γs[i]? = some x₀ →
          ∃ x₀' T', TrM E B lps .nil [] x₀ x₀' ∧ E[.nil] ⊢ x₀' ≡ d.2.denote.subst s : T') →
      ∃ t', TrM E B lps .nil [] (instL γs e) t' ∧ E[.nil] ⊢ t' ≡ t.subst s : T.subst s)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {v : Lean.Expr}
    {v₀ T : Metalean.Expr ζ lps.length n} (hv : TrM E B lps Γ Δ v v₀) (hvT : E[Γ] ⊢ v₀ : T)
    (γs : List Lean.Expr) (hT : EnvTypedD6 E B lps Γ Δ γs) :
    EnvTypedD6 E B lps Γ ((none, .vlet v₀) :: Δ) (instL γs v :: γs) := by
  obtain ⟨hlen, hnone, s, hs, hden⟩ := hT
  obtain ⟨t', ht', hd⟩ := hsubstD hv hvT hs ⟨hlen, hnone, hden⟩
  refine ⟨by simp [hlen], ?_, s, hs, ?_⟩
  · intro d hd₁
    rcases List.mem_cons.1 hd₁ with rfl | hd₁
    · rfl
    · exact hnone d hd₁
  · intro i d x₀ hd₁ hx
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hd₁ hx
      subst hd₁ hx
      exact ⟨t', _, ht', by simpa [MLDecl.denote] using hd⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hd₁ hx
      exact hden i d x₀ hd₁ hx

/-- **`hext` for the corrected statement `EnvTypedD6`**, relative to `hsubstD` (as
`envTyped6_pushLam_of_substL`; the new entry's translation is the static argument itself). -/
theorem envTypedD6_pushLam (hE : EnvWF E)
    (hsubstD : ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      {e : Lean.Expr} {t T : Metalean.Expr ζ lps.length n}, TrM E B lps Γ Δ e t →
      E[Γ] ⊢ t : T → ∀ {γs : List Lean.Expr} {s : Metalean.Subst ζ lps.length n 0},
      E[.nil] ⊢ s ≡ s ⊣ Γ →
      (γs.length = Δ.length ∧ (∀ d ∈ Δ, d.1 = none) ∧
        ∀ (i : Nat) d x₀, Δ[i]? = some d → γs[i]? = some x₀ →
          ∃ x₀' T', TrM E B lps .nil [] x₀ x₀' ∧ E[.nil] ⊢ x₀' ≡ d.2.denote.subst s : T') →
      ∃ t', TrM E B lps .nil [] (instL γs e) t' ∧ E[.nil] ⊢ t' ≡ t.subst s : T.subst s)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {A : Lean.Expr}
    {A' : Metalean.Expr ζ lps.length n} (hA : TrM E B lps Γ Δ A A') (hAty : E[Γ] ⊢ A' typ) :
    ∀ (γs : List Lean.Expr) (a₀ : Lean.Expr) (a₀' tA : Metalean.Expr ζ lps.length 0),
      EnvTypedD6 E B lps Γ Δ γs → TrM E B lps .nil [] (instL γs A) tA →
      TrM E B lps .nil [] a₀ a₀' → E[.nil] ⊢ a₀' : tA →
      EnvTypedD6 E B lps (Γ.snoc A') (Δ.pushLam none) (a₀ :: γs) := by
  intro γs a₀ a₀' tA hT htA ha ha₀
  obtain ⟨hlen, hnone, s, hs, hden⟩ := hT
  obtain ⟨u, hu⟩ := hAty
  obtain ⟨t', ht', hd⟩ := hsubstD hA hu hs ⟨hlen, hnone, hden⟩
  obtain ⟨u₁, hu₁⟩ := ha₀.regular
  have h1 := SimCases.trM_defeq hE htA ht' hu₁ hd.left
  have hd' : E[.nil] ⊢ t' ≡ A'.subst s : .sort u := by simpa using hd
  have hconv : E[.nil] ⊢ tA ≡ A'.subst s typ := (TypeEq.ofDefEq h1).trans (TypeEq.ofDefEq hd')
  have ha₀' : E[.nil] ⊢ a₀' : A'.subst s := hconv.conv ha₀
  refine ⟨by simp [MLCtx.pushLam, hlen], ?_, s.extend a₀', SubstEq.extend ha₀' hs, ?_⟩
  · intro d hd₁
    simp only [MLCtx.pushLam, List.mem_cons, List.mem_map] at hd₁
    rcases hd₁ with rfl | ⟨⟨y, d₀⟩, hmem, rfl⟩
    · rfl
    · exact hnone _ hmem
  · intro i d x₀ hd₁ hx
    cases i with
    | zero =>
      simp only [MLCtx.pushLam, List.getElem?_cons_zero, Option.some.injEq] at hd₁ hx
      subst hd₁ hx
      exact ⟨a₀', _, ha, by simpa [MLDecl.denote] using ha₀'⟩
    | succ i =>
      simp only [MLCtx.pushLam, List.getElem?_cons_succ, List.getElem?_map,
        Option.map_eq_some_iff] at hd₁ hx
      obtain ⟨⟨y, d₀⟩, hd₀, rfl⟩ := hd₁
      obtain ⟨x₀', T', hx₀, hxd⟩ := hden i _ x₀ hd₀ hx
      refine ⟨x₀', T', hx₀, ?_⟩
      cases d₀ with
      | vlam v => simpa [MLDecl.wk, MLDecl.denote] using hxd
      | vlet e => simpa [MLDecl.wk, MLDecl.denote, Expr.wk_subst_extend] using hxd
      | vfix e => simpa [MLDecl.wk, MLDecl.denote, Expr.wk_subst_extend] using hxd

end

end EraseProof.Partial
