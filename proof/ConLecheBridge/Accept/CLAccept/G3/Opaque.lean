import CLAccept.G3.ThmLean
import CLAccept.G3.OpaqueC
import CLAccept.Carve.G3.Opaque

/-!
# Opaque constants: the Lean side

The con-leche constant and declaration of a Lean `opaque` (`cvOfO`, `convOpaque`), the
preservation of the name correspondence by it (`nameCorr_opaque`), and the hypothesis on the
translations of its type and value (`AdequateO`). The imported `CLAccept.Carve.G3.OpaqueC` proves
the step for an accepted opaque constant.

MetaRocq: `check_wf_env`'s `ConstantDecl` with a body, read as opaque (`cst_body = None`), as
Lean 4's `add_opaque`.
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType)
open ConLeche.RulesG

variable {ζ : Sigs}

/-! ## The Lean side -/

/-- The con-leche constant of a Lean opaque constant. -/
def cvOfO (v : Lean.OpaqueVal) : ConLeche.ConstantVal :=
  ⟨ConLeche.Name.ofLeanName v.name, v.levelParams.map ConLeche.Name.ofLeanName, CLB.conv v.type⟩

/-- con-leche's reading of a Lean opaque constant. -/
def convOpaque (v : Lean.OpaqueVal) : ConLeche.Declaration :=
  .opaqueDecl (cvOfO v) (CLB.conv v.value)

theorem nameCorr_opaque {P : List Lean.ConstantInfo} {env : ConLeche.Env} (h : NameCorr P env)
    (v : Lean.OpaqueVal) :
    NameCorr (.opaqueInfo v :: P) ⟨.axiomInfo (cvOfO v) :: env.consts, env.tables⟩ := by
  intro c ci hc
  rw [find?_cons]
  by_cases hn : v.name = c
  · subst hn; exact ⟨_, ite_eq_left rfl⟩
  · have hn' : ¬ (ConLeche.ConstantInfo.axiomInfo (cvOfO v)).name =
        ConLeche.Name.ofLeanName c := fun h => hn (ofLeanName_injective h)
    rw [ite_eq_right hn']
    simp only [EraseProof.findDecl, List.find?_cons] at hc
    have hb : ((Lean.ConstantInfo.opaqueInfo v).name == c) = false := by
      have : (Lean.ConstantInfo.opaqueInfo v).name = v.name := rfl
      rw [this]; simpa using hn
    rw [hb] at hc
    exact h c ci hc

/-- The adequacy of an opaque constant's translations (as `Adequate` for definitions). -/
def AdequateO {ζ : Sigs} (E : Env ζ) (B : EraseProof.Binds ζ) (B' : CBinds ζ)
    (v : Lean.OpaqueVal) : Prop :=
  ∃ t e t' e' : Expr ζ v.levelParams.length 0,
    EraseProof.TrM E B v.levelParams Ctx.nil List.nil v.type t ∧
    EraseProof.TrM E B v.levelParams Ctx.nil List.nil v.value e ∧
    TrX B' (leanLv v.levelParams) 0 0 (CLB.conv v.type) t' ∧
    TrX B' (leanLv v.levelParams) 0 0 (CLB.conv v.value) e' ∧
    (∀ u, E[.nil] ⊢ t' : .sort u → E[.nil] ⊢ t ≡ t' : .sort u) ∧
    (∀ T, E[.nil] ⊢ e' : T → E[.nil] ⊢ e ≡ e' : T) ∧
    WPT E B' (leanLv v.levelParams) .nil (CLB.conv v.type) t' ∧
    WPT E B' (leanLv v.levelParams) .nil (CLB.conv v.value) e'

end CLAccept
