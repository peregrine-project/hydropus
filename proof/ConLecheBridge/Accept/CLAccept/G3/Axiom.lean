import CLAccept.G3.Opaque
import CLAccept.G3.AxiomC
import CLAccept.Carve.G3.Axiom

/-!
# Axioms: the Lean side

The con-leche constant and declaration of a Lean axiom (`cvOfA`, `convAxiom`), the preservation of
the name correspondence by it (`nameCorr_axiom`), and the hypothesis on the translations of its
type (`AdequateA`). The imported `CLAccept.Carve.G3.AxiomC` proves the step for an accepted axiom.

MetaRocq: `check_wf_env`'s `ConstantDecl` without a body (an axiom).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType)
open ConLeche.RulesG

variable {ζ : Sigs}

/-! ## The Lean side -/

/-- The con-leche constant of a Lean axiom. -/
def cvOfA (v : Lean.AxiomVal) : ConLeche.ConstantVal :=
  ⟨ConLeche.Name.ofLeanName v.name, v.levelParams.map ConLeche.Name.ofLeanName, CLB.conv v.type⟩

/-- con-leche's reading of a Lean axiom. -/
def convAxiom (v : Lean.AxiomVal) : ConLeche.Declaration := .axiomDecl (cvOfA v)

theorem nameCorr_axiom {P : List Lean.ConstantInfo} {env : ConLeche.Env} (h : NameCorr P env)
    (v : Lean.AxiomVal) :
    NameCorr (.axiomInfo v :: P) ⟨.axiomInfo (cvOfA v) :: env.consts, env.tables⟩ := by
  intro c ci hc
  rw [find?_cons]
  by_cases hn : v.name = c
  · subst hn; exact ⟨_, ite_eq_left rfl⟩
  · have hn' : ¬ (ConLeche.ConstantInfo.axiomInfo (cvOfA v)).name =
        ConLeche.Name.ofLeanName c := fun h => hn (ofLeanName_injective h)
    rw [ite_eq_right hn']
    simp only [EraseProof.findDecl, List.find?_cons] at hc
    have hb : ((Lean.ConstantInfo.axiomInfo v).name == c) = false := by
      have : (Lean.ConstantInfo.axiomInfo v).name = v.name := rfl
      rw [this]; simpa using hn
    rw [hb] at hc
    exact h c ci hc

/-- The adequacy of an axiom's type. -/
def AdequateA {ζ : Sigs} (E : Env ζ) (B : EraseProof.Binds ζ) (B' : CBinds ζ)
    (v : Lean.AxiomVal) : Prop :=
  ∃ t t' : Expr ζ v.levelParams.length 0,
    EraseProof.TrM E B v.levelParams Ctx.nil List.nil v.type t ∧
    TrX B' (leanLv v.levelParams) 0 0 (CLB.conv v.type) t' ∧
    (∀ u, E[.nil] ⊢ t' : .sort u → E[.nil] ⊢ t ≡ t' : .sort u) ∧
    WPT E B' (leanLv v.levelParams) .nil (CLB.conv v.type) t'

end CLAccept
