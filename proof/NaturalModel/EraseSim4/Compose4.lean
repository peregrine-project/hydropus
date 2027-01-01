import NaturalModel.EraseSim4.TermsT
import NaturalModel.AsmClosed
import NaturalModel.EraseSim2.Compose2

open Metalean.OldSet

/-!
# Recomposition with the typed relation

`erase_sim_general4`: `erase_sim_general2` with the typed term lemma
`erases_orelT` at the main term. The main term's erasure derivation is typed (`hmainT`: a typed
erasure derivation `ErasesT` at the skeleton `Ask` of the main term's type), and the recursor
encoding is `recEnc Ep₀ Fr`. The conclusion: the emitted main term and `er` of the translation are
`CRT`-related at `Ask` at every index, and the left value is `VRT`-related at `Ask` to a realizer of
`⟦t⟧ ∈ ⟦A⟧`.

`erase_sim_firstorder4`: at a first-order skeleton the left value refines `foErase σ' v []`
(through `vrt_vrel` and `vrel_errel`).
-/

namespace NaturalModel.EraseSim4

open Lean Erasure EraseProof Metalean NaturalModel.Asm NaturalModel.SetModel.Real NaturalModel.ZSem
  NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3

universe u

variable {ζ : Sigs} {E : Env ζ}

/-- **The composed theorem with the typed relation.** -/
theorem erase_sim_general4 {P decls : List ConstantInfo} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {e : Lean.Expr} {t A : Metalean.Expr ζ 0 0} {p : Program}
    {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsB E B view cfg P)
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : A)
    (hfrag : collectDeps view cfg e = .ok decls) (hrun : eraseEntry view cfg e = pure (p, inl))
    (T : TEnv) (Kty : Name → List Level → TyC)
    (RecOK : Name → List TyC → InductiveId → List TyC → TyC → Prop)
    (ProjOK : Name → Nat → List TyC → TyC → Prop)
    (CtorOK : Name → List TyC → List TyC → Prop)
    (CasesOK : Name → List TyC → TyC → List (List TyC) → Prop)
    (RedOK : Name → Lean.Expr → TyC → Prop) (CstOK : Name → Prop) (Ask : TyC)
    (hmainT : ∀ lenv tb, p = .untyped lenv (some tb) →
      ErasesT E B List.nil (evalEnvOf view cfg decls) Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK .nil List.nil List.nil e tb Ask) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ∀ (ρ : RParams) (ε : Atom ζ 0 → ZFSet.{u}) (Ep₀ : ErParams ζ)
        (Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm),
        ρ.lenv = lenv → NaturalModel.SetModel.Real.Plain ρ → ρ.fl.with_constructor_as_block = false →
        ZRules (asmZ ρ) E ε ![] → Ep₀.Closed → AClosed ρ ε (recEnc Ep₀ Fr) E →
        ErasesSim4Hyp ρ.fl lenv T E B List.nil (evalEnvOf view cfg decls) Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Ep₀ Fr →
        (∀ k, CRT ρ.fl lenv T k Ask tb (er (recEnc Ep₀ Fr) t)) ∧
        ∃ v w, LBEval ρ.fl lenv tb v ∧ VRT ρ.fl lenv T 0 Ask v w ∧ Ev ρ (er (recEnc Ep₀ Fr) t) w ∧
          Final ρ w ∧ closedn 0 w = true ∧ RelZ (aden ρ ε ![] A) (aden ρ ε ![] t) w := by
  obtain ⟨lenv, tb, rfl, -, -, hlc⟩ :=
    erasePure_erases henv hwf hview hpre he ⟨A, hty⟩ hfrag (eraseEntry_pure hfrag hrun)
  have hT := hmainT lenv tb rfl
  refine ⟨lenv, tb, rfl, fun ρ ε Ep₀ Fr hρ hpl hfl hrule hc₀ AO H => ?_⟩
  have hc := recEnc_closed hc₀ Fr
  have hrel := erases_orelT (fl := ρ.fl) hlc hfl hc₀ H hT lamCtx_nil rfl .nil t he
  have hCR : ∀ k, CRT ρ.fl lenv T k Ask tb (er (recEnc Ep₀ Fr) t) := by
    intro k
    have := hrel.2.2 k List.nil List.nil ⟨rfl, rfl, fun i A l r hA _ _ => by simp at hA⟩
    rw [erG_zero] at this
    simpa [substl] using this
  obtain ⟨⟨w, hw⟩, hfin⟩ := AO hty
  have hw' : LBEval ρ.fl lenv (er (recEnc Ep₀ Fr) t) w := hρ ▸ hpl.ev ▸ hw
  obtain ⟨i, hi⟩ := lbevalN_of_lbeval hfl hw'
  obtain ⟨v, hv, hvw⟩ := hCR i i (Nat.le_refl _) w hi
  rw [Nat.sub_self] at hvw
  exact ⟨hCR, v, w, hv, hvw, hw, hfin w hw⟩

/-- **The first-order corollary with the typed relation**: at a first-order skeleton the left
value of the emitted main term refines `foErase σ' v []` of a first-order Lean value `v` with
the denotation of `t`. -/
theorem erase_sim_firstorder4 {P decls : List ConstantInfo} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {e : Lean.Expr} {t A : Metalean.Expr ζ 0 0} {p : Program}
    {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsB E B view cfg P)
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : A)
    (hfrag : collectDeps view cfg e = .ok decls) (hrun : eraseEntry view cfg e = pure (p, inl))
    (T : TEnv) (Kty : Name → List Level → TyC)
    (RecOK : Name → List TyC → InductiveId → List TyC → TyC → Prop)
    (ProjOK : Name → Nat → List TyC → TyC → Prop)
    (CtorOK : Name → List TyC → List TyC → Prop)
    (CasesOK : Name → List TyC → TyC → List (List TyC) → Prop)
    (RedOK : Name → Lean.Expr → TyC → Prop) (CstOK : Name → Prop) (Ask : TyC)
    (hmainT : ∀ lenv tb, p = .untyped lenv (some tb) →
      ErasesT E B List.nil (evalEnvOf view cfg decls) Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK .nil List.nil List.nil e tb Ask)
    {S : TyC → Prop} (hS : FOSet T S) (hA : S Ask) (σ' : EvalEnv) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ∀ (ρ : RParams) (ε : Atom ζ 0 → ZFSet.{u}) (Ep₀ : ErParams ζ)
        (Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm),
        ρ.lenv = lenv → NaturalModel.SetModel.Real.Plain ρ → ρ.fl.with_constructor_as_block = false →
        ZRules (asmZ ρ) E ε ![] → Ep₀.Closed → AClosed ρ ε (recEnc Ep₀ Fr) E →
        ErasesSim4Hyp ρ.fl lenv T E B List.nil (evalEnvOf view cfg decls) Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Ep₀ Fr →
        (∀ z w, RelZ (aden ρ ε ![] A) z w → AFoValRel ρ σ' E B ε z w) →
        ∃ (vb : LBTerm) (v : Lean.Expr) (tv : Metalean.Expr ζ 0 0), LBEval ρ.fl lenv tb vb ∧
          ErRelP lenv vb (foErase σ' v List.nil) ∧ FirstOrderValue σ' v ∧ TrM0 E B v tv ∧
          aden ρ ε ![] tv = aden ρ ε ![] t := by
  obtain ⟨lenv, tb, hp, hall⟩ :=
    erase_sim_general4.{u} henv hwf hview hpre he hty hfrag hrun T Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Ask hmainT
  refine ⟨lenv, tb, hp, fun ρ ε Ep₀ Fr hρ hpl hfl hrule hc₀ AO H hrelA => ?_⟩
  obtain ⟨-, vb, w, hvb, hvw, -, -, -, hR⟩ := hall ρ ε Ep₀ Fr hρ hpl hfl hrule hc₀ AO H
  obtain ⟨v, tv, hfo, htv, hden, rfl⟩ := hrelA _ _ hR
  exact ⟨vb, v, tv, hvb, vrel_errel (vrt_vrel hS hA hvw) (noLam_foErase σ' v List.nil (by simp)),
    hfo, htv, hden⟩

/-- **The typed environment relation at a defined constant** (typed `GoodK2`): a λ□ constant whose
stored body is the pipeline's erasure of a closed definition value with a typed erasure derivation
at the skeleton `A`, against `er` of the constant (`Ep.cst η = erG Ep value`), is related at `A` at
every index. For a definition by a recursor (`double`, `len`) the body's derivation uses
`ErasesT.recLet`; no condition on arguments is needed. -/
theorem goodKT_of_def {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv} {E : Metalean.Env ζ}
    {B : Binds ζ} {σ : EvalEnv} {Kty : Name → List Level → TyC}
    {RecOK : Name → List TyC → InductiveId → List TyC → TyC → Prop}
    {ProjOK : Name → Nat → List TyC → TyC → Prop} {CtorOK : Name → List TyC → List TyC → Prop}
    {CasesOK : Name → List TyC → TyC → List (List TyC) → Prop} {RedOK : Name → Lean.Expr → TyC → Prop} {CstOK : Name → Prop}
    {Ep₀ : ErParams ζ} {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) (hc₀ : Ep₀.Closed)
    (H : ErasesSim4Hyp fl lenv T E B List.nil σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK Ep₀ Fr)
    {kn : Kername} {cb : ConstantBody} {body : LBTerm} (hl : lookupConst lenv kn = some cb)
    (hb : cb.cst_body = some body) {e : Lean.Expr} {A : TyC}
    (hT : ErasesT E B List.nil σ Kty RecOK ProjOK CtorOK CasesOK RedOK CstOK .nil List.nil List.nil e body A)
    {t : Metalean.Expr ζ 0 0} (he : TrM0 E B e t) {r : LBTerm} (hr : r = erG (recEnc Ep₀ Fr) t) :
    ∀ j, CRT fl lenv T j A (.const kn) r := by
  intro j
  have hrel := erases_orelT (fl := fl) hcl hfl hc₀ H hT lamCtx_nil rfl .nil t he
  have := hrel.2.2 j List.nil List.nil ⟨rfl, rfl, fun i A l r hA _ _ => by simp at hA⟩
  simp only [substl] at this
  rw [hr]
  exact crt_antired_left (fun v hv => .delta hl hb hv) this

end NaturalModel.EraseSim4
