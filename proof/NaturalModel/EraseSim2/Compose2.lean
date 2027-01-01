import NaturalModel.EraseSim2.Env2
import NaturalModel.EraseSim.Compose

open Metalean.OldSet

/-!
# Recomposition with the step-indexed relation

`erase_sim_general2`: `erase_sim_general` with the term lemma over `let`-contexts
(`erases_orelD`) at the main term: the emitted main term may contain `let` with a λ, `□` or
variable as bound value (`coreL`). The conclusion is the step-indexed relation `CR` at every
index between the emitted term and `er Ep t`, and a left value `VRel`-related to a realizer of
`⟦t⟧ ∈ ⟦A⟧`. The bodies of the emitted constants are handled as in the erasure simulation (`deps_good`,
through `ErRel`, which implies the step-indexed relation: `errel_orel`).

`erase_sim_firstorder2`: at first-order types the left value refines `foErase σ' v []` in the
sense of `ErRel` (`vrel_errel`, `noLam_foErase`).
-/

namespace NaturalModel.EraseSim2

open Lean Erasure EraseProof Metalean NaturalModel.Asm NaturalModel.SetModel.Real NaturalModel.ZSem
  NaturalModel.EraseSim

variable {ζ : Sigs} {E : Env ζ}

/-- The per-run conditions on the emitted program: `EmitOK` with the main term in
`coreL` (and no `PB` condition on it). -/
structure EmitOK2 (σ : EvalEnv) (lenv : GlobalDeclarations) (tb : LBTerm) : Prop where
  core : coreL tb = true
  hbody : ∀ kn cb, lookupConst lenv kn = some cb → cb.cst_body.isSome = true
  hcore : ∀ kn cb b, lookupConst lenv kn = some cb → cb.cst_body = some b → coreL b = true
  hdefs : ∀ c ci, findDecl σ.decls c = some ci → (lookupConst lenv (toKername c)).isSome = true →
    ∃ v, ci = .defnInfo v
  hpb : ∀ kn cb b, lookupConst lenv kn = some cb → cb.cst_body = some b → PBL lenv true b
  pbl : PBL lenv true tb

theorem EmitOK.toEmitOK2 {σ : EvalEnv} {lenv : GlobalDeclarations} {tb : LBTerm}
    (h : EmitOK σ lenv tb) : EmitOK2 σ lenv tb :=
  ⟨coreL_of_coreOK h.core, h.hbody, fun kn cb b h₁ h₂ => coreL_of_coreOK (h.hcore kn cb b h₁ h₂),
    h.hdefs, fun kn cb b h₁ h₂ => PB.toPBL (h.hpb kn cb b h₁ h₂) true, PB.toPBL h.pb true⟩

/-- **The composed theorem with the step-indexed relation.** -/
theorem erase_sim_general2 {P decls : List ConstantInfo} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {e : Lean.Expr} {t A : Metalean.Expr ζ 0 0} {p : Program}
    {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsB E B view cfg P)
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : A)
    (hfrag : collectDeps view cfg e = .ok decls) (hrun : eraseEntry view cfg e = pure (p, inl))
    (hinjB : ∀ c₁ c₂, B c₁ ≠ none → B c₂ ≠ none → toKername c₁ = toKername c₂ → c₁ = c₂)
    (hemit : ∀ lenv tb, p = .untyped lenv (some tb) → EmitOK2 (evalEnvOf view cfg decls) lenv tb) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ∀ (ρ : RParams) (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ),
        ρ.lenv = lenv → NaturalModel.SetModel.Real.Plain ρ → ρ.fl.with_constructor_as_block = false →
        ZRules (asmZ ρ) E ε ![] → Ep.Closed → EpLift Ep → AOpen ρ ε Ep E →
        (∀ {nl : Nat} (η : Head ζ (.const .def nl)), Ep.cst η = erG Ep (E.get η).defValue) →
        (∀ lps, ErasesSim2Open E B lps (evalEnvOf view cfg decls) lenv Ep ρ.fl) →
        (∀ k, CR ρ.fl lenv k tb (er Ep t)) ∧
        ∃ v w, LBEval ρ.fl lenv tb v ∧ VRel ρ.fl lenv 0 v w ∧ Ev ρ (er Ep t) w ∧
          Final ρ w ∧ closedn 0 w = true ∧ RelZ (aden ρ ε ![] A) (aden ρ ε ![] t) w := by
  obtain ⟨lenv, tb, rfl, her, hdeps, hlc⟩ :=
    erasePure_erases henv hwf hview hpre he ⟨A, hty⟩ hfrag (eraseEntry_pure hfrag hrun)
  have hsub := collectDeps_sub henv hview hpre he hfrag
  have hok := hemit lenv tb rfl
  refine ⟨lenv, tb, rfl, fun ρ ε Ep hρ hpl hfl hrule hc hE AO hEp O => ?_⟩
  have H : EnvHyps2 P E B (evalEnvOf view cfg decls) lenv Ep :=
    ⟨henv, hsub, hinjB, hok.hbody, hok.hcore, hok.hdefs, hEp, hok.hpb⟩
  have htop : true = true → ∀ (v T : Metalean.Expr ζ 0 0), E[.nil] ⊢ v : T →
      ∃ w, LBEval ρ.fl lenv (erG Ep v) w := by
    intro _ v T hT
    obtain ⟨⟨w, hw⟩, -⟩ := asm_closed hrule hwf hc AO hT
    exact ⟨w, by rw [erG_zero]; exact hρ ▸ hpl.ev ▸ hw⟩
  have hG := deps_good2 hlc hfl hc hE H O hwf (htop rfl) hdeps
  have hrel := erases_orelD (fl := ρ.fl) hlc hfl hc hE henv hsub hinjB hok.hdefs (O []) true htop (cst_term hwf (htop rfl))
    (n := 0) (Γ := .nil) (Δ := List.nil) her hG hdeps hok.pbl hok.core List.nil (fun _ h => by cases h)
    rfl .nil t he (fun _ => ⟨rfl, A, hty⟩)
  have hCR : ∀ k, CR ρ.fl lenv k tb (er Ep t) := by
    intro k
    have := hrel.2 k List.nil List.nil (STop_true.mpr fun k' => sd_nil k')
    rw [erG_zero] at this
    simpa [substl] using this
  obtain ⟨⟨w, hw⟩, hfin⟩ := asm_closed hrule hwf hc AO hty
  have hw' : LBEval ρ.fl lenv (er Ep t) w := hρ ▸ hpl.ev ▸ hw
  obtain ⟨i, hi⟩ := lbevalN_of_lbeval hfl hw'
  obtain ⟨v, hv, hvw⟩ := hCR i i (Nat.le_refl _) w hi
  rw [Nat.sub_self] at hvw
  exact ⟨hCR, v, w, hv, hvw, hw, hfin w hw⟩

theorem noLam_mkApps : ∀ {f : LBTerm} {as : List LBTerm}, noLam f = true →
    (∀ a ∈ as, noLam a = true) → noLam (mkApps f as) = true
  | _, [], hf, _ => hf
  | f, a :: as, hf, has => by
    apply noLam_mkApps (f := .app f a)
    · simp only [noLam, Bool.and_eq_true]; exact ⟨hf, has a List.mem_cons_self⟩
    · exact fun x hx => has x (List.mem_cons_of_mem _ hx)

theorem noLam_foErase (σ' : EvalEnv) :
    ∀ (e : Lean.Expr) (acc : List LBTerm), (∀ a ∈ acc, noLam a = true) →
      noLam (foErase σ' e acc) = true := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro acc hacc
    simp only [foErase]
    apply ihf
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact iha List.nil (by simp)
    · exact hacc x hx
  | const c us =>
    intro acc hacc
    simp only [foErase]
    split
    · split
      · rfl
      · split
        · exact noLam_mkApps rfl hacc
        · rfl
    · rfl
  | _ => intro acc _; simp [foErase, noLam]

/-- **The first-order corollary with the step-indexed relation.** -/
theorem erase_sim_firstorder2 {P decls : List ConstantInfo} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {e : Lean.Expr} {t A : Metalean.Expr ζ 0 0} {p : Program}
    {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsB E B view cfg P)
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : A)
    (hfrag : collectDeps view cfg e = .ok decls) (hrun : eraseEntry view cfg e = pure (p, inl))
    (hinjB : ∀ c₁ c₂, B c₁ ≠ none → B c₂ ≠ none → toKername c₁ = toKername c₂ → c₁ = c₂)
    (hemit : ∀ lenv tb, p = .untyped lenv (some tb) → EmitOK2 (evalEnvOf view cfg decls) lenv tb)
    (σ' : EvalEnv) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ∀ (ρ : RParams) (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ),
        ρ.lenv = lenv → NaturalModel.SetModel.Real.Plain ρ → ρ.fl.with_constructor_as_block = false →
        ZRules (asmZ ρ) E ε ![] → Ep.Closed → EpLift Ep → AOpen ρ ε Ep E →
        (∀ {nl : Nat} (η : Head ζ (.const .def nl)), Ep.cst η = erG Ep (E.get η).defValue) →
        (∀ lps, ErasesSim2Open E B lps (evalEnvOf view cfg decls) lenv Ep ρ.fl) →
        (∀ z w, RelZ (aden ρ ε ![] A) z w → AFoValRel ρ σ' E B ε z w) →
        ∃ (vb : LBTerm) (v : Lean.Expr) (tv : Metalean.Expr ζ 0 0), LBEval ρ.fl lenv tb vb ∧
          ErRelP lenv vb (foErase σ' v List.nil) ∧ FirstOrderValue σ' v ∧ TrM0 E B v tv ∧
          aden ρ ε ![] tv = aden ρ ε ![] t := by
  obtain ⟨lenv, tb, hp, hall⟩ :=
    erase_sim_general2.{u} henv hwf hview hpre he hty hfrag hrun hinjB hemit
  refine ⟨lenv, tb, hp, fun ρ ε Ep hρ hpl hfl hrule hc hE AO hEp O hrelA => ?_⟩
  obtain ⟨-, vb, w, hvb, hvw, -, -, -, hR⟩ := hall ρ ε Ep hρ hpl hfl hrule hc hE AO hEp O
  obtain ⟨v, tv, hfo, htv, hden, rfl⟩ := hrelA _ _ hR
  exact ⟨vb, v, tv, hvb, vrel_errel hvw (noLam_foErase σ' v List.nil (by simp)), hfo, htv, hden⟩

end NaturalModel.EraseSim2
