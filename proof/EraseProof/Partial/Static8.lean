import EraseProof.Partial.SubRed8
import EraseProof.Partial.LogRel6

/-!
# The static term of a value is convertible to it

The open cases of `FundC7Open` (`proj` at a structure not in `Prop`, `cases`, `casesReduced`, and
`quotLift` at a quotient of a proposition) need the static type of a component of a value: the
static term of the major premise (`instL γs e`) and the static spine of the value relation's
constructor clause must be convertible, so that the projection's (or the alternative's binder's)
static type and the field's type agree. The value relation ties a value `x` to a static term `x₀`
by the static-term relation on `x₀` and `x`: `x₀`
is `instL γs e` and `x` a run of `instL γ e`, with `γs` and `γ` again related. Subject reduction
(`srcEvalDC_sound8`) turns the run into a conversion; the substitution of convertible closed terms
(`SoundSubst8`, PCUIC's `subst_conv`) turns the related substitutions into one.

That relation asks no closedness of the inner substitutions, and `SoundSubst8` is false for open
entries (`instL [bvar 0, c] (bvar 0) = c`, `instL [d, c] (bvar 0) = d`, and `Sound (bvar 0) d`
holds vacuously). `StaticOfC8` is that relation with closed entries; `staticOfC8_sound8`: a static
term related by `StaticOfC8` is convertible to the value, relative to `SoundSubst8`.
`staticOfC8_staticOf6`: `StaticOfC8` embeds into the relation without closedness.

Counterpart: PCUIC's `subst_conv` (`MR P/PCUICConversion.v`) and `subject_reduction_eval`; the
relation of a static term to a value has no MetaRocq counterpart (MetaRocq's `erases_correct` runs
the typed term itself).
-/

open Lean Erasure
open Metalean (Defeq EnvWF WHRed WHRedS TypeEq)

namespace EraseProof.Partial

open SrcDefeq

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop}

/-- **Substitution of convertible closed terms** (PCUIC's `subst_conv`): instantiating a term by
two lists of closed terms that are pairwise convertible (`Sound`) gives convertible terms. An open
step of the bridge (named hypothesis). -/
def SoundSubst8 (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) : Prop :=
  ∀ (e : Lean.Expr) (as bs : List Lean.Expr), as.length = bs.length →
    (∀ (i : Nat) (a b : Lean.Expr), as[i]? = some a → bs[i]? = some b →
      ClosedE6 a ∧ ClosedE6 b ∧ Sound E B lps a b) →
    Sound E B lps (instL as e) (instL bs e)

/-- **The static term of a value, with closed substitutions** (the static-term relation with every entry of the
substitutions closed). Counterpart: none. -/
inductive StaticOfC8 (Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop)
    (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) : Lean.Expr → Lean.Expr → Prop
  | mk {e a : Lean.Expr} {γs γ : List Lean.Expr} : SrcEvalD Rule σ C (instL γ e) a →
      γs.length = γ.length →
      (∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
        ClosedE6 x₀ ∧ ClosedE6 x) →
      (∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
        StaticOfC8 Rule σ C x₀ x) →
      StaticOfC8 Rule σ C (instL γs e) a

/-- The constructor of `StaticOfC8` with the closedness and the links of the entries in one
hypothesis. -/
theorem StaticOfC8.mk' {C : Lean.Expr → Lean.Expr → Prop} {e a : Lean.Expr}
    {γs γ : List Lean.Expr} (hrun : SrcEvalD Rule σ C (instL γ e) a) (hlen : γs.length = γ.length)
    (hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
      StaticOfC8 Rule σ C x₀ x ∧ ClosedE6 x₀ ∧ ClosedE6 x) :
    StaticOfC8 Rule σ C (instL γs e) a :=
  .mk hrun hlen (fun i x₀ x h1 h2 => (hlink i x₀ x h1 h2).2) fun i x₀ x h1 h2 =>
    (hlink i x₀ x h1 h2).1

/-- `StaticOfC8` embeds into the static-term relation without closedness. -/
theorem staticOfC8_staticOf6 {C : Lean.Expr → Lean.Expr → Prop} {x₀ x : Lean.Expr}
    (h : StaticOfC8 Rule σ C x₀ x) : StaticOf6 Rule σ C x₀ x := by
  induction h with
  | mk hrun hlen _ _ ih => exact .mk hrun hlen fun i x₀ x h1 h2 => ih i x₀ x h1 h2

/-- **The static term is convertible to the value** (relative to `SoundSubst8`): subject reduction
of the run (`srcEvalDC_sound8`) after the substitution of the related entries. -/
theorem staticOfC8_sound8 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hR : RuleNS8 B Rule) (hH : HeadSound8 E B lps Rule) (hS : SoundSubst8 E B lps)
    {x₀ x : Lean.Expr} (h : StaticOfC8 Rule σ (SrcConv E B lps) x₀ x) : Sound E B lps x₀ x := by
  induction h with
  | @mk e a γs γ hrun hlen hcl _ ih =>
    have h1 : Sound E B lps (instL γs e) (instL γ e) :=
      hS e γs γ hlen fun i a b ha hb => ⟨(hcl i a b ha hb).1, (hcl i a b ha hb).2, ih i a b ha hb⟩
    obtain ⟨n, hrunC⟩ := SrcEvalD.toC hrun
    exact fun {_ _} => sound_trans hE h1 (srcEvalDC_sound8 henv hE hsub hhc hR hH hrunC).1

/-- **Typed static terms give typed values**: a static term typed at `X` related by `StaticOfC8`
to a value gives the value a translation typed at `X`, convertible to the static term's. -/
theorem staticOfC8_typed8 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hR : RuleNS8 B Rule) (hH : HeadSound8 E B lps Rule) (hS : SoundSubst8 E B lps)
    {x₀ x : Lean.Expr} (h : StaticOfC8 Rule σ (SrcConv E B lps) x₀ x)
    {x₀' X : Metalean.Expr ζ lps.length 0} (hx : TrM E B lps .nil [] x₀ x₀')
    (hX : E[.nil] ⊢ x₀' : X) :
    ∃ x', TrM E B lps .nil [] x x' ∧ E[.nil] ⊢ x' : X ∧ E[.nil] ⊢ x₀' ≡ x' : X := by
  obtain ⟨x', h1, h2⟩ := staticOfC8_sound8 henv hE hsub hhc hR hH hS h hx hX
  exact ⟨x', h1, h2.right, h2⟩

/-- **Witness**: the rule set without instances satisfies the premises on the rule
(`RuleNS8`, `HeadSound8`, the constant-spine condition). -/
theorem ruleNS8_empty : RuleNS8 B (fun _ _ _ => False) := fun _ _ _ h => h.elim

theorem headSound8_empty : HeadSound8 E B lps (fun _ _ _ => False) := fun _ _ _ h => h.elim

end EraseProof.Partial
