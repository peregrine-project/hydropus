import NaturalModel.EraseSim4.TermsTD
import NaturalModel.EraseSim4.Compose4

open Metalean.OldSet

/-!
# Recomposition over contexts with `let`-bound locals

`erase_sim_general4D`: `erase_sim_general4` with the typed term lemma over `SDT`
(`erases_orelTD`), so that the main term's derivation may contain `let` with bound values whose
erasure is a λ, `□` or a variable, at any depth.

`erase_sim_general4L`: the main term is a `let` whose bound value computes (a top-level
`let`, `or_letL_top`): the right instance of the bound value terminates by `AClosed`
(its translation is closed and typed), and the left one then terminates by the relation at that
step count (`ortD_letE_top`). Under a λ this argument is not available.
-/

namespace NaturalModel.EraseSim4

open Lean Erasure EraseProof Metalean NaturalModel.Asm NaturalModel.SetModel.Real NaturalModel.ZSem
  NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3

universe u

variable {ζ : Sigs} {E : Env ζ}

theorem sdt_nil {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv} {Ep : ErParams ζ} {ℓ k : Nat} :
    SDT fl lenv T Ep (ℓ := ℓ) (n := 0) List.nil List.nil k List.nil List.nil :=
  ⟨rfl, by simp, rfl, by simp, fun i d A l hd => by simp [MLCtx.findB] at hd⟩

/-- A top-level `let` whose right bound value terminates. -/
theorem ortD_letE_top {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv} {Ep : ErParams ζ}
    (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) {ℓ : Nat}
    {A C : TyC} {na : BinderName} {v b : LBTerm} {T' v' b' : Metalean.Expr ζ ℓ 0}
    (hv : ORTD fl lenv T Ep List.nil List.nil A v v')
    (hb : ORTD fl lenv T Ep ((none, .vlet v') :: List.nil) (A :: List.nil) C b b')
    (hrt : ∃ w, LBEval fl lenv (erG Ep v') w) :
    ORTD fl lenv T Ep List.nil List.nil C (.letIn na v b) (.letE T' v' b'.wk) := by
  refine ortD_letE hcl hfl hv hb (fun {k σl σr} hσ => ?_)
  have hl : σl = List.nil := List.eq_nil_of_length_eq_zero hσ.1
  subst hl
  obtain ⟨w, hw⟩ := hrt
  obtain ⟨j, hj⟩ := lbevalN_of_lbeval hfl hw
  obtain ⟨va, hva, -⟩ := hv.2.2 j List.nil List.nil sdt_nil j (Nat.le_refl _) w (by simpa [substl] using hj)
  exact ⟨va, hva⟩

/-- The conclusion of the composed theorems from the relation at the main term. -/
theorem final_of_ortD (hwf : EnvWF E)
    {t A : Metalean.Expr ζ 0 0} (hty : E[.nil] ⊢ t : A) {lenv : GlobalDeclarations} {tb : LBTerm}
    {T : TEnv} {Ask : TyC} (ρ : RParams) (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ)
    (hρ : ρ.lenv = lenv) (hpl : NaturalModel.SetModel.Real.Plain ρ) (hfl : ρ.fl.with_constructor_as_block = false)
    (hrule : ZRules (asmZ ρ) E ε ![]) (hc : Ep.Closed) (AO : AClosed ρ ε Ep E)
    (hrel : ORTD ρ.fl lenv T Ep List.nil List.nil Ask tb t) :
    (∀ k, CRT ρ.fl lenv T k Ask tb (er Ep t)) ∧
      ∃ v w, LBEval ρ.fl lenv tb v ∧ VRT ρ.fl lenv T 0 Ask v w ∧ Ev ρ (er Ep t) w ∧
        Final ρ w ∧ closedn 0 w = true ∧ RelZ (aden ρ ε ![] A) (aden ρ ε ![] t) w := by
  have hCR : ∀ k, CRT ρ.fl lenv T k Ask tb (er Ep t) := by
    intro k
    have := hrel.2.2 k List.nil List.nil sdt_nil
    rw [erG_zero] at this
    simpa [substl] using this
  obtain ⟨⟨w, hw⟩, hfin⟩ := AO hty
  have hw' : LBEval ρ.fl lenv (er Ep t) w := hρ ▸ hpl.ev ▸ hw
  obtain ⟨i, hi⟩ := lbevalN_of_lbeval hfl hw'
  obtain ⟨v, hv, hvw⟩ := hCR i i (Nat.le_refl _) w hi
  rw [Nat.sub_self] at hvw
  exact ⟨hCR, v, w, hv, hvw, hw, hfin w hw⟩

/-- **The composed theorem over `let`-contexts.** -/
theorem erase_sim_general4D {P decls : List ConstantInfo} {B : Binds ζ} {view : EnvView}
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
    (RedOK : Name → Lean.Expr → TyC → Prop) (LetOK : Lean.Expr → LBTerm → Prop) (EtaOK : Name → Prop) (CstOK : Name → Prop) (Ask : TyC)
    (hmainT : ∀ lenv tb, p = .untyped lenv (some tb) →
      ErasesTD E B List.nil (evalEnvOf view cfg decls) Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK .nil List.nil List.nil e tb Ask) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ∀ (ρ : RParams) (ε : Atom ζ 0 → ZFSet.{u}) (Ep₀ : ErParams ζ)
        (Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm),
        ρ.lenv = lenv → NaturalModel.SetModel.Real.Plain ρ → ρ.fl.with_constructor_as_block = false →
        ZRules (asmZ ρ) E ε ![] → Ep₀.Closed → AClosed ρ ε (recEnc Ep₀ Fr) E →
        ErasesSim4HypD ρ.fl lenv T E B List.nil (evalEnvOf view cfg decls) Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Ep₀ Fr →
        (∀ k, CRT ρ.fl lenv T k Ask tb (er (recEnc Ep₀ Fr) t)) ∧
        ∃ v w, LBEval ρ.fl lenv tb v ∧ VRT ρ.fl lenv T 0 Ask v w ∧ Ev ρ (er (recEnc Ep₀ Fr) t) w ∧
          Final ρ w ∧ closedn 0 w = true ∧ RelZ (aden ρ ε ![] A) (aden ρ ε ![] t) w := by
  obtain ⟨lenv, tb, rfl, -, -, hlc⟩ :=
    erasePure_erases henv hwf hview hpre he ⟨A, hty⟩ hfrag (eraseEntry_pure hfrag hrun)
  have hT := hmainT lenv tb rfl
  refine ⟨lenv, tb, rfl, fun ρ ε Ep₀ Fr hρ hpl hfl hrule hc₀ AO H => ?_⟩
  have hrel := erases_orelTD (fl := ρ.fl) hlc hfl hc₀ H hT List.nil (fun p hp => by simp at hp) rfl
    .nil t he
  exact final_of_ortD hwf hty ρ ε _ hρ hpl hfl hrule (recEnc_closed hc₀ Fr) AO hrel

/-- **The composed theorem for a main term `let x := v; b` whose bound value computes.** -/
theorem erase_sim_general4L {P decls : List ConstantInfo} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {x : Name} {Ty v b : Lean.Expr} {nd : Bool} {t A : Metalean.Expr ζ 0 0}
    {p : Program} {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsB E B view cfg P)
    (he : TrM0 E B (.letE x Ty v b nd) t) (hty : E[.nil] ⊢ t : A)
    (hfrag : collectDeps view cfg (.letE x Ty v b nd) = .ok decls)
    (hrun : eraseEntry view cfg (.letE x Ty v b nd) = pure (p, inl))
    (T : TEnv) (Kty : Name → List Level → TyC)
    (RecOK : Name → List TyC → InductiveId → List TyC → TyC → Prop)
    (ProjOK : Name → Nat → List TyC → TyC → Prop)
    (CtorOK : Name → List TyC → List TyC → Prop)
    (CasesOK : Name → List TyC → TyC → List (List TyC) → Prop)
    (RedOK : Name → Lean.Expr → TyC → Prop) (LetOK : Lean.Expr → LBTerm → Prop) (EtaOK : Name → Prop) (CstOK : Name → Prop) (D Ask : TyC)
    (hmainL : ∀ lenv tb, p = .untyped lenv (some tb) →
      ∃ (v₀ : Metalean.Expr ζ 0 0) (v' b' : LBTerm), tb = .letIn (binderNameOf x) v' b' ∧
        ErasesTD E B List.nil (evalEnvOf view cfg decls) Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK .nil
          List.nil List.nil v v' D ∧
        ErasesTD E B List.nil (evalEnvOf view cfg decls) Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK .nil
          ((none, .vlet v₀) :: List.nil) (D :: List.nil) b b' Ask) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ∀ (ρ : RParams) (ε : Atom ζ 0 → ZFSet.{u}) (Ep₀ : ErParams ζ)
        (Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm),
        ρ.lenv = lenv → NaturalModel.SetModel.Real.Plain ρ → ρ.fl.with_constructor_as_block = false →
        ZRules (asmZ ρ) E ε ![] → Ep₀.Closed → AClosed ρ ε (recEnc Ep₀ Fr) E →
        ErasesSim4HypD ρ.fl lenv T E B List.nil (evalEnvOf view cfg decls) Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Ep₀ Fr →
        (∀ k, CRT ρ.fl lenv T k Ask tb (er (recEnc Ep₀ Fr) t)) ∧
        ∃ v w, LBEval ρ.fl lenv tb v ∧ VRT ρ.fl lenv T 0 Ask v w ∧ Ev ρ (er (recEnc Ep₀ Fr) t) w ∧
          Final ρ w ∧ closedn 0 w = true ∧ RelZ (aden ρ ε ![] A) (aden ρ ε ![] t) w := by
  obtain ⟨lenv, tb, rfl, -, -, hlc⟩ :=
    erasePure_erases henv hwf hview hpre he ⟨A, hty⟩ hfrag (eraseEntry_pure hfrag hrun)
  obtain ⟨v₀, v', b', rfl, hTv, hTb⟩ := hmainL lenv _ rfl
  refine ⟨lenv, _, rfl, fun ρ ε Ep₀ Fr hρ hpl hfl hrule hc₀ AO H => ?_⟩
  have hc := recEnc_closed hc₀ Fr
  obtain ⟨T', v'', b'', rfl, htv, htb⟩ := trM_letE_inv he
  have hvrel := erases_orelTD (fl := ρ.fl) hlc hfl hc₀ H hTv List.nil (fun p hp => by simp at hp)
    rfl .nil v'' htv
  have hbrel := erases_orelTD (fl := ρ.fl) hlc hfl hc₀ H hTb ((none, .vlet v'') :: List.nil)
    (LetCtx.cons (fun p hp => by simp at hp) _) rfl .nil b'' htb
  obtain ⟨r, -, hv', -, -⟩ := Metalean.Defeq.letE_inv hty
  obtain ⟨⟨w, hw⟩, -⟩ := AO hv'
  have hw' : LBEval ρ.fl lenv (erG (recEnc Ep₀ Fr) v'') w := by rw [erG_zero]; exact hρ ▸ hpl.ev ▸ hw
  exact final_of_ortD hwf hty ρ ε _ hρ hpl hfl hrule hc AO
    (ortD_letE_top (lenv := lenv) hlc hfl hvrel hbrel ⟨w, hw'⟩)

/-- **The first-order corollary over `let`-contexts.** -/
theorem erase_sim_firstorder4D {P decls : List ConstantInfo} {B : Binds ζ} {view : EnvView}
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
    (RedOK : Name → Lean.Expr → TyC → Prop) (LetOK : Lean.Expr → LBTerm → Prop) (EtaOK : Name → Prop) (CstOK : Name → Prop) (Ask : TyC)
    (hmainT : ∀ lenv tb, p = .untyped lenv (some tb) →
      ErasesTD E B List.nil (evalEnvOf view cfg decls) Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK .nil List.nil List.nil e tb Ask)
    {S : TyC → Prop} (hS : FOSet T S) (hA : S Ask) (σ' : EvalEnv) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ∀ (ρ : RParams) (ε : Atom ζ 0 → ZFSet.{u}) (Ep₀ : ErParams ζ)
        (Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm),
        ρ.lenv = lenv → NaturalModel.SetModel.Real.Plain ρ → ρ.fl.with_constructor_as_block = false →
        ZRules (asmZ ρ) E ε ![] → Ep₀.Closed → AClosed ρ ε (recEnc Ep₀ Fr) E →
        ErasesSim4HypD ρ.fl lenv T E B List.nil (evalEnvOf view cfg decls) Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Ep₀ Fr →
        (∀ z w, RelZ (aden ρ ε ![] A) z w → AFoValRel ρ σ' E B ε z w) →
        ∃ (vb : LBTerm) (v : Lean.Expr) (tv : Metalean.Expr ζ 0 0), LBEval ρ.fl lenv tb vb ∧
          ErRelP lenv vb (foErase σ' v List.nil) ∧ FirstOrderValue σ' v ∧ TrM0 E B v tv ∧
          aden ρ ε ![] tv = aden ρ ε ![] t := by
  obtain ⟨lenv, tb, hp, hall⟩ :=
    erase_sim_general4D.{u} henv hwf hview hpre he hty hfrag hrun T Kty RecOK ProjOK CtorOK CasesOK
      RedOK LetOK EtaOK CstOK Ask hmainT
  refine ⟨lenv, tb, hp, fun ρ ε Ep₀ Fr hρ hpl hfl hrule hc₀ AO H hrelA => ?_⟩
  obtain ⟨-, vb, w, hvb, hvw, -, -, -, hR⟩ := hall ρ ε Ep₀ Fr hρ hpl hfl hrule hc₀ AO H
  obtain ⟨v, tv, hfo, htv, hden, rfl⟩ := hrelA _ _ hR
  exact ⟨vb, v, tv, hvb, vrel_errel (vrt_vrel hS hA hvw) (noLam_foErase σ' v List.nil (by simp)),
    hfo, htv, hden⟩

/-- **The typed environment relation at a defined constant over `let`-contexts** (`goodKT_of_def`
for `ErasesTD` derivations of the body). -/
theorem goodKT_of_defD {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv} {E : Metalean.Env ζ}
    {B : Binds ζ} {σ : EvalEnv} {Kty : Name → List Level → TyC}
    {RecOK : Name → List TyC → InductiveId → List TyC → TyC → Prop}
    {ProjOK : Name → Nat → List TyC → TyC → Prop} {CtorOK : Name → List TyC → List TyC → Prop}
    {CasesOK : Name → List TyC → TyC → List (List TyC) → Prop} {RedOK : Name → Lean.Expr → TyC → Prop}
    {LetOK : Lean.Expr → LBTerm → Prop} {EtaOK : Name → Prop} {CstOK : Name → Prop}
    {Ep₀ : ErParams ζ} {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) (hc₀ : Ep₀.Closed)
    (H : ErasesSim4HypD fl lenv T E B List.nil σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Ep₀ Fr)
    {kn : Kername} {cb : ConstantBody} {body : LBTerm} (hl : lookupConst lenv kn = some cb)
    (hb : cb.cst_body = some body) {e : Lean.Expr} {A : TyC}
    (hT : ErasesTD E B List.nil σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK .nil List.nil List.nil e body A)
    {t : Metalean.Expr ζ 0 0} (he : TrM0 E B e t) {r : LBTerm} (hr : r = erG (recEnc Ep₀ Fr) t) :
    ∀ j, CRT fl lenv T j A (.const kn) r := by
  intro j
  have hrel := erases_orelTD (fl := fl) hcl hfl hc₀ H hT List.nil (fun p hp => by simp at hp) rfl
    .nil t he
  have := hrel.2.2 j List.nil List.nil sdt_nil
  simp only [substl] at this
  rw [hr]
  exact crt_antired_left (fun v hv => .delta hl hb hv) this

/-- The field `quot` of `ErasesSim4Hyp`/`ErasesSim4HypD` from the pipeline facts (`ProgEnv` and
`SubEnv`, which the dependency collection gives for `evalEnvOf view cfg decls`). -/
theorem quot_of_progEnv {P decls : List ConstantInfo} {B : Binds ζ} (henv : ProgEnv P ζ E B)
    (hsub : SubEnv decls P) {c : Name} {qv : QuotVal} (h : findDecl decls c = some (.quotInfo qv)) :
    ∃ η, B c = some (.quot η (quotKindOf qv.kind)) :=
  henv.lookup_quot (Extend.findDecl_sub hsub h)

/-- The field `fixedEval` of `ErasesSim4Hyp`/`ErasesSim4HypD` at the default flags. -/
theorem fixedEval_default {lenv : GlobalDeclarations} :
    ∀ w, LBFixed w → ∀ y, LBEval defaultFlags lenv w y → y = w :=
  fun _ hw y hy => hw lenv y hy

/-- The type environment with a total realizability overlay: `VRT` at it is the relation without
the realizer condition. The composed theorems take the realizer conclusion (`RelZ`) from
the hypothesis `AClosed` (`asm_closed`), not from the field `rz` of `TEnv`, so they may be used at
it. -/
def TEnv.total (sig : InductiveId → List TyC → Nat → Option (List TyC)) : TEnv := ⟨sig, fun _ _ => True⟩

/-- The field `rz` of `ErasesSim4HypD` at `TEnv.total`. -/
theorem rzD_total {fl : WcbvFlags} {lenv : GlobalDeclarations} {sig : InductiveId → List TyC → Nat → Option (List TyC)}
    {Ep : ErParams ζ} {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) (Γs : List TyC) (A : TyC) (b : LBTerm) :
    RzD fl lenv (TEnv.total sig) Ep Δ Γs A b :=
  fun _ _ _ _ _ _ _ => trivial

/-- The field `rz` of `ErasesSim4Hyp` at `TEnv.total`. -/
theorem rzO_total {fl : WcbvFlags} {lenv : GlobalDeclarations} {sig : InductiveId → List TyC → Nat → Option (List TyC)}
    (Γs : List TyC) (A : TyC) (b : LBTerm) : RzO fl lenv (TEnv.total sig) Γs A b :=
  fun _ _ _ _ _ _ _ => trivial

/-- The field `etaRz` of `ErasesSim4HypD` at `TEnv.total`. -/
theorem etaRz_total {sig : InductiveId → List TyC → Nat → Option (List TyC)} {EtaOK : Name → Prop} {CstOK : Name → Prop} :
    ∀ c, EtaOK c → ∀ (A : TyC) (w : LBTerm), (TEnv.total sig).rz A w :=
  fun _ _ _ _ => trivial

end NaturalModel.EraseSim4
