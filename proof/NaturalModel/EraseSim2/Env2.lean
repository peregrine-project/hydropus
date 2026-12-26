import NaturalModel.EraseSim2.TermsMain
import NaturalModel.EraseSim.Env
import NaturalModel.AsmEnv

/-!
# The environment in the step-indexed relation

`deps_good2`: `deps_good` with the term lemma over `let`-contexts: every λ□ constant
reachable in the erasure's dependency relation satisfies `GoodK2` (it is `CR`-related at every index to the erasure
parameter of its Metalean constant), for emitted bodies in `coreL` (so with `let`).
-/

namespace NaturalModel.EraseSim2

open Lean EraseProof NaturalModel.EraseSim NaturalModel.Asm NaturalModel.SetModel.Real
open Metalean (Defeq)

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lenv : GlobalDeclarations} {Ep : ErParams ζ} {fl : WcbvFlags}

theorem cr_delta {j : Nat} {kn : Kername} {cb : ConstantBody} {b r : LBTerm}
    (hl : lookupConst lenv kn = some cb) (hb : cb.cst_body = some b) (h : CR fl lenv j b r) :
    CR fl lenv j (.const kn) r := by
  intro i hi w hw
  obtain ⟨v, hv, hr⟩ := h i hi w hw
  exact ⟨v, .delta hl hb hv, hr⟩

theorem sd_nil {ℓ : Nat} (j : Nat) : SD fl lenv Ep (ζ := ζ) (ℓ := ℓ) (n := 0) List.nil j List.nil List.nil :=
  ⟨rfl, by simp, rfl, by simp, fun i d hi _ => by simp at hi⟩

/-- The per-run hypotheses on the emitted environment, with bodies in `coreL`. -/
structure EnvHyps2 (P : List ConstantInfo) (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv)
    (lenv : GlobalDeclarations) (Ep : ErParams ζ) : Prop where
  henv : ProgEnv P ζ E B
  hsub : SubEnv σ.decls P
  hinjB : ∀ c₁ c₂, B c₁ ≠ none → B c₂ ≠ none → toKername c₁ = toKername c₂ → c₁ = c₂
  hbody : ∀ kn cb, lookupConst lenv kn = some cb → cb.cst_body.isSome = true
  hcore : ∀ kn cb b, lookupConst lenv kn = some cb → cb.cst_body = some b → coreL b = true
  hdefs : ∀ c ci, findDecl σ.decls c = some ci → (lookupConst lenv (toKername c)).isSome = true →
    ∃ v, ci = .defnInfo v
  hEp : ∀ {nl : Nat} (η : Metalean.Head ζ (.const .def nl)), Ep.cst η = erG Ep (E.get η).defValue
  hpb : ∀ kn cb b, lookupConst lenv kn = some cb → cb.cst_body = some b → PBL lenv true b

/-- Termination of erased closed well-typed terms at level `0` gives it at every number of
universe parameters (erasure does not depend on levels). -/
theorem htop_levels
    (h0 : ∀ (v T : Metalean.Expr ζ 0 0), E[.nil] ⊢ v : T → ∃ w, LBEval fl lenv (erG Ep v) w)
    {ℓ : Nat} (v T : Metalean.Expr ζ ℓ 0) (hT : E[.nil] ⊢ v : T) : ∃ w, LBEval fl lenv (erG Ep v) w := by
  have hT' : E[.nil] ⊢ v{fun _ => (Metalean.Level.zero : Metalean.Level 0)} :
      T{fun _ => (Metalean.Level.zero : Metalean.Level 0)} := Metalean.Defeq.instLevel _ hT
  obtain ⟨w, hw⟩ := h0 _ _ hT'
  refine ⟨w, ?_⟩
  rw [erG_zero, er_instL] at hw
  exact hw

/-- The erasure parameters of the constants evaluate: they are the erasures of closed well-typed
terms (`EntryWF.constType`, `Defeq.constDF`, at level `0`). -/
theorem cst_term (hwf : Metalean.EnvWF E)
    (h0 : ∀ (v T : Metalean.Expr ζ 0 0), E[.nil] ⊢ v : T → ∃ w, LBEval fl lenv (erG Ep v) w)
    {kind : Metalean.ConstKind} {nl : Nat} (η : Metalean.Head ζ (.const kind nl)) :
    ∃ w, LBEval fl lenv (Ep.cst η) w := by
  obtain ⟨_, hT⟩ := Metalean.EntryWF.constType (Γ := .nil) (Metalean.EnvWF.entryWF η hwf)
    (fun _ => (Metalean.Level.zero : Metalean.Level 0))
  exact h0 _ _ (Metalean.Defeq.constDF hT)

theorem deps_good2 (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) (hc : Ep.Closed) (hE : EpLift Ep)
    (H : EnvHyps2 P E B σ lenv Ep) (O : ∀ lps, ErasesSim2Open E B lps σ lenv Ep fl)
    (hwf : Metalean.EnvWF E)
    (h0 : ∀ (v T : Metalean.Expr ζ 0 0), E[.nil] ⊢ v : T → ∃ w, LBEval fl lenv (erG Ep v) w)
    {tb : LBTerm} (hd : ErasesDeps E B σ lenv tb) : ∀ k, HasConst k tb → GoodK2 fl B lenv Ep k := by
  induction hd with
  | box | bvar | fvar => intro k hk; exact hk.elim
  | lambda _ ih => intro k hk; exact ih k hk
  | letIn _ _ ihv ihb => intro k hk; rcases hk with hk | hk; exacts [ihv k hk, ihb k hk]
  | app _ _ ihf iha => intro k hk; rcases hk with hk | hk; exacts [ihf k hk, iha k hk]
  | construct | case | proj | fix => intro k hk; exact hk.elim
  | @const c ci cb hci hlk hdecl hbd ih =>
    intro k hk
    simp only [HasConst] at hk
    subst hk
    intro c' kind nl η hkc hB j
    obtain ⟨v, rfl⟩ := H.hdefs c ci hci (by rw [hlk]; rfl)
    obtain ⟨η', hB', htr⟩ := H.henv.lookup_def (Extend.findDecl_sub H.hsub hci)
    have hc' : c' = c := H.hinjB c' c (by rw [hB]; simp) (by rw [hB']; simp) hkc
    subst hc'
    rw [hB'] at hB
    cases hB
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (H.hbody _ _ hlk)
    have hcb := H.hcore _ _ _ hlk hb
    unfold ErasesDecl at hdecl
    simp only [ConstantInfo.value?] at hdecl
    rcases hdecl with ⟨-, hnone⟩ | ⟨-, -, b', hb', her⟩ | ⟨-, pre, x, b₀, t, -, hfix, -⟩
    · rw [hb] at hnone; cases hnone
    · rw [hb] at hb'
      cases hb'
      have hrel := erases_orelD (fl := fl) hcl hfl hc hE H.henv H.hsub H.hinjB H.hdefs
        (O v.levelParams) true (fun _ => htop_levels h0) (cst_term hwf h0) (n := 0) (Γ := .nil) (Δ := List.nil) her
        (ih b hb) (hbd b hb) (H.hpb _ _ _ hlk hb) hcb List.nil (fun _ h => by cases h) rfl .nil _ htr
        (fun _ => ⟨rfl, _, ((Metalean.EnvWF.entryWF η' hwf).value)⟩)
      have := hrel.2 j List.nil List.nil (STop_true.mpr fun k' => sd_nil k')
      simp only [substl, List.foldl_nil] at this
      rw [← H.hEp] at this
      exact cr_delta hlk hb this
    · rw [hb] at hfix
      cases hfix
      simp [coreL] at hcb

end NaturalModel.EraseSim2
