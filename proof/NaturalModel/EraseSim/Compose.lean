import NaturalModel.EraseSim.Env
import NaturalModel.AsmDefs
import EraseProof.Final

open Metalean.OldSet

/-!
# The erasure simulation composed with the assembly model

For an environment of definitions (`DefsOnly`, the scope of `defs_closed'`), every field
of `ErasesSimOpen` is vacuous: the signature has no inductive or quotient heads, so no binding is
special, and the program has only definitions, so no constant is a constructor, recursor,
`casesOn` or quotient constant (`open_of_defsOnly`). The composition (`erase_sim_defs`):
the program that `#erase`'s entry point emits for a closed `e` translating to a typed term `t : A`
evaluates in λ□ (no hypothesis of source evaluation), to a value related by `ErRel` to a
realizer of the denotation of `t` at `A` in the assembly model.
-/

namespace NaturalModel.EraseSim

open Lean Erasure EraseProof Metalean NaturalModel.Asm NaturalModel.SetModel.Real NaturalModel.ZSem

variable {ζ : Sigs} {E : Env ζ}

theorem defsOnly_no_ind (hD : DefsOnly E) : ∀ {ι : IndSig} (_ : Head ζ (.inductive ι)), False := by
  induction hD with
  | nil => intro ι η; cases η
  | snoc _ ih => intro ι η; cases η with | there η' => exact ih η'

theorem defsOnly_no_quot (hD : DefsOnly E) : ∀ (_ : Head ζ .quot), False := by
  induction hD with
  | nil => intro η; cases η
  | snoc _ ih => intro η; cases η with | there η' => exact ih η'

theorem defsOnly_not_special (hD : DefsOnly E) {b : MBinding ζ} (h : b.isSpecial = true) : False := by
  cases b with
  | const => simp [MBinding.isSpecial] at h
  | ind η => exact defsOnly_no_ind hD η
  | ctor η => exact defsOnly_no_ind hD η
  | recr η => exact defsOnly_no_ind hD η
  | quot η => exact defsOnly_no_quot hD η

/-- A program whose Metalean form is an environment of definitions has only definitions. -/
theorem progEnv_defs {P : List ConstantInfo} {B : Binds ζ} (henv : ProgEnv P ζ E B) (hD : DefsOnly E) :
    ∀ ci ∈ P, ∃ v, ci = .defnInfo v := by
  induction henv with
  | nil => intro ci h; cases h
  | «axiom» => cases hD
  | thm => cases hD
  | «opaque» => cases hD
  | induct => cases hD
  | quot => cases hD
  | defn _ _ _ _ _ _ _ ih =>
    cases hD with
    | snoc hD' =>
      intro ci h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, rfl⟩
      · exact ih hD' ci h

/-- Every declaration of `σ` is a definition. -/
def AllDefs (σ : EvalEnv) : Prop := ∀ c ci, findDecl σ.decls c = some ci → ∃ v, ci = .defnInfo v

theorem casesOn_none {σ : EvalEnv} (hall : AllDefs σ) (c : Name) : σ.casesOn? c = none := by
  unfold EvalEnv.casesOn?
  split
  · split
    · rename_i hf
      obtain ⟨v, hv⟩ := hall _ _ hf
      cases hv
    · rfl
  · rfl

theorem specialArity_none {σ : EvalEnv} (hall : AllDefs σ) (c : Name) : specialArity σ c = none := by
  unfold specialArity
  split
  · rename_i cv hf; obtain ⟨v, hv⟩ := hall _ _ hf; cases hv
  · rename_i qv hf; obtain ⟨v, hv⟩ := hall _ _ hf; cases hv
  · rename_i rv hf; obtain ⟨v, hv⟩ := hall _ _ hf; cases hv
  · rw [casesOn_none hall]; rfl

theorem trM_lit_inv {B : Binds ζ} {lps : List Name} {n : Nat} {Γ : Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {k : Nat} {t : Metalean.Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ (.lit (.natVal k)) t) :
    ∃ ηNat : Head ζ (.inductive natSig), B ``Nat = some (.ind ηNat 0) := by
  generalize he : Lean.Expr.lit (.natVal k) = e at h
  cases h with
  | lit hB _ _ => exact ⟨_, hB⟩
  | special =>
    exfalso
    have hfn := congrArg Lean.Expr.getAppFn he
    rw [mkAppN_const_getAppFn] at hfn
    simp [Lean.Expr.getAppFn] at hfn
  | _ => cases he

/-- **The open cases for environments of definitions.** -/
theorem open_of_defsOnly {B : Binds ζ} {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}
    {Ep : ErParams ζ} (hD : DefsOnly E) (hall : AllDefs σ) : ErasesSimOpen E B lps σ lenv Ep where
  constSpecial := fun _ _ _ _ hsp _ _ => (defsOnly_not_special hD hsp).elim
  special := fun _ _ _ ⟨_, _, _, _, _, hsp⟩ _ _ _ => (defsOnly_not_special hD hsp).elim
  ctor := fun h₁ _ _ _ _ _ _ _ _ _ _ => by obtain ⟨v, hv⟩ := hall _ _ h₁; cases hv
  casesReduced := fun _ ⟨c, _, _, _, hc⟩ _ _ => by rw [casesOn_none hall] at hc; cases hc
  spine := fun _ h ht _ => by
    rcases h with ⟨c, _, _, hs⟩ | ⟨k, rfl⟩
    · rw [specialArity_none hall] at hs; cases hs
    · obtain ⟨η, -⟩ := trM_lit_inv ht
      exact (defsOnly_no_ind hD η).elim

/-- The per-run conditions on the emitted program (decidable on it). -/
structure EmitOK (σ : EvalEnv) (lenv : GlobalDeclarations) (tb : LBTerm) : Prop where
  core : coreOK tb = true
  hbody : ∀ kn cb, lookupConst lenv kn = some cb → cb.cst_body.isSome = true
  hcore : ∀ kn cb b, lookupConst lenv kn = some cb → cb.cst_body = some b → coreOK b = true
  hdefs : ∀ c ci, findDecl σ.decls c = some ci → (lookupConst lenv (toKername c)).isSome = true →
    ∃ v, ci = .defnInfo v
  pb : PB lenv tb
  hpb : ∀ kn cb b, lookupConst lenv kn = some cb → cb.cst_body = some b → PB lenv b

/-- **The composed theorem** (environments of definitions). The program that
`#erase`'s entry point emits evaluates, and its value is related by `ErRel` to a realizer, in the assembly
model over λ□ evaluation in the emitted environment, of the denotation of the input's translation
at its type. The source evaluation hypotheses of `erase_correct` (`hev`) are not needed. -/
theorem erase_sim_defs {P decls : List ConstantInfo} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {e : Lean.Expr} {t A : Metalean.Expr ζ 0 0} {p : Program}
    {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsB E B view cfg P) (hD : DefsOnly E)
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : A)
    (hfrag : collectDeps view cfg e = .ok decls) (hrun : eraseEntry view cfg e = pure (p, inl))
    (hinjB : ∀ c₁ c₂, B c₁ ≠ none → B c₂ ≠ none → toKername c₁ = toKername c₂ → c₁ = c₂)
    (hemit : ∀ lenv tb, p = .untyped lenv (some tb) → EmitOK (evalEnvOf view cfg decls) lenv tb) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ∀ ρ : RParams, ρ.lenv = lenv → NaturalModel.SetModel.Real.Plain ρ → ρ.fl.with_constructor_as_block = false →
        ∃ (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ), ADefModel ρ E ε Ep ∧
          ErRel lenv tb (er Ep t) ∧
          ∃ v w, LBEval ρ.fl lenv tb v ∧ ErRel lenv v w ∧ Ev ρ (er Ep t) w ∧
            Final ρ w ∧ closedn 0 w = true ∧ RelZ (aden ρ ε ![] A) (aden ρ ε ![] t) w := by
  obtain ⟨lenv, tb, rfl, her, hdeps, hlc⟩ :=
    erasePure_erases henv hwf hview hpre he ⟨A, hty⟩ hfrag (eraseEntry_pure hfrag hrun)
  have hsub := collectDeps_sub henv hview hpre he hfrag
  have hok := hemit lenv tb rfl
  have hall : AllDefs (evalEnvOf view cfg decls) := fun c ci hc =>
    progEnv_defs henv hD ci (findDecl_eq_some (Extend.findDecl_sub hsub hc)).1
  refine ⟨lenv, tb, rfl, fun ρ hρ hpl hfl => ?_⟩
  obtain ⟨ε, Ep, hM, hreal⟩ := defs_closed' (ρ := ρ) hD hwf
  have hEp : ∀ {nl : Nat} (η : Head ζ (.const .def nl)), Ep.cst η = erG Ep (E.get η).defValue := by
    intro nl η
    rw [hM.erases η (fun _ => .zero), er_instL]
    rfl
  have H : EnvHyps P E B (evalEnvOf view cfg decls) lenv Ep :=
    ⟨henv, hsub, hinjB, hok.hbody, hok.hcore, hok.hdefs, hEp, hok.hpb⟩
  have hG := deps_good H (fun _ => open_of_defsOnly hD hall) hdeps
  have hrel : ErRel lenv tb (erG Ep t) :=
    erases_errel (open_of_defsOnly hD hall) (n := 0) (Γ := .nil) her hG hdeps hok.pb .nil t he hok.core
  rw [erG_zero] at hrel
  obtain ⟨⟨w, hw⟩, hfin⟩ := hreal hty
  have hw' : LBEval ρ.fl lenv (er Ep t) w := hρ ▸ hpl.ev ▸ hw
  obtain ⟨v, hv, hvw⟩ := errel_sim hlc hfl hw' tb hrel
  exact ⟨ε, Ep, hM, hrel, v, w, hv, hvw, hw, hfin w hw⟩

/-- **The composed theorem, general form.** For an environment with inductive declarations, under
the hypotheses of `asm_closed` (`ZRules`, `AOpen`, `Ep.Closed`), the erasure parameters for
definitions (`hEp`) and the open cases of the term lemma (`ErasesSimOpen`). -/
theorem erase_sim_general {P decls : List ConstantInfo} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {e : Lean.Expr} {t A : Metalean.Expr ζ 0 0} {p : Program}
    {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsB E B view cfg P)
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : A)
    (hfrag : collectDeps view cfg e = .ok decls) (hrun : eraseEntry view cfg e = pure (p, inl))
    (hinjB : ∀ c₁ c₂, B c₁ ≠ none → B c₂ ≠ none → toKername c₁ = toKername c₂ → c₁ = c₂)
    (hemit : ∀ lenv tb, p = .untyped lenv (some tb) → EmitOK (evalEnvOf view cfg decls) lenv tb) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ∀ (ρ : RParams) (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ),
        ρ.lenv = lenv → NaturalModel.SetModel.Real.Plain ρ → ρ.fl.with_constructor_as_block = false →
        ZRules (asmZ ρ) E ε ![] → Ep.Closed → AOpen ρ ε Ep E →
        (∀ {nl : Nat} (η : Head ζ (.const .def nl)), Ep.cst η = erG Ep (E.get η).defValue) →
        (∀ lps, ErasesSimOpen E B lps (evalEnvOf view cfg decls) lenv Ep) →
        ErRel lenv tb (er Ep t) ∧
        ∃ v w, LBEval ρ.fl lenv tb v ∧ ErRel lenv v w ∧ Ev ρ (er Ep t) w ∧
          Final ρ w ∧ closedn 0 w = true ∧ RelZ (aden ρ ε ![] A) (aden ρ ε ![] t) w := by
  obtain ⟨lenv, tb, rfl, her, hdeps, hlc⟩ :=
    erasePure_erases henv hwf hview hpre he ⟨A, hty⟩ hfrag (eraseEntry_pure hfrag hrun)
  have hsub := collectDeps_sub henv hview hpre he hfrag
  have hok := hemit lenv tb rfl
  refine ⟨lenv, tb, rfl, fun ρ ε Ep hρ hpl hfl hrule hc AO hEp O => ?_⟩
  have H : EnvHyps P E B (evalEnvOf view cfg decls) lenv Ep :=
    ⟨henv, hsub, hinjB, hok.hbody, hok.hcore, hok.hdefs, hEp, hok.hpb⟩
  have hG := deps_good H O hdeps
  have hrel : ErRel lenv tb (erG Ep t) :=
    erases_errel (O []) (n := 0) (Γ := .nil) her hG hdeps hok.pb .nil t he hok.core
  rw [erG_zero] at hrel
  obtain ⟨⟨w, hw⟩, hfin⟩ := asm_closed hrule hwf hc AO hty
  have hw' : LBEval ρ.fl lenv (er Ep t) w := hρ ▸ hpl.ev ▸ hw
  obtain ⟨v, hv, hvw⟩ := errel_sim hlc hfl hw' tb hrel
  exact ⟨hrel, v, w, hv, hvw, hw, hfin w hw⟩

/-- **The first-order corollary** (alternative to `berase_correct_defeq`'s conclusion): if the
realizers of `A` are the structural erasures of first-order source values (`AFoValRel`, as in
`asm_closed_foErase`), the emitted program evaluates to a refinement (`ErRel`: equal up
to `□` on the pipeline's side) of `foErase σ v []` for a first-order source value `v` whose
translation has the denotation of `t`. No source evaluation is assumed. -/
theorem erase_sim_firstorder {P decls : List ConstantInfo} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {e : Lean.Expr} {t A : Metalean.Expr ζ 0 0} {p : Program}
    {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsB E B view cfg P)
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : A)
    (hfrag : collectDeps view cfg e = .ok decls) (hrun : eraseEntry view cfg e = pure (p, inl))
    (hinjB : ∀ c₁ c₂, B c₁ ≠ none → B c₂ ≠ none → toKername c₁ = toKername c₂ → c₁ = c₂)
    (hemit : ∀ lenv tb, p = .untyped lenv (some tb) → EmitOK (evalEnvOf view cfg decls) lenv tb)
    (σ' : EvalEnv) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ∀ (ρ : RParams) (ε : Atom ζ 0 → ZFSet.{u}) (Ep : ErParams ζ),
        ρ.lenv = lenv → NaturalModel.SetModel.Real.Plain ρ → ρ.fl.with_constructor_as_block = false →
        ZRules (asmZ ρ) E ε ![] → Ep.Closed → AOpen ρ ε Ep E →
        (∀ {nl : Nat} (η : Head ζ (.const .def nl)), Ep.cst η = erG Ep (E.get η).defValue) →
        (∀ lps, ErasesSimOpen E B lps (evalEnvOf view cfg decls) lenv Ep) →
        (∀ z w, RelZ (aden ρ ε ![] A) z w → AFoValRel ρ σ' E B ε z w) →
        ∃ (vb : LBTerm) (v : Lean.Expr) (tv : Metalean.Expr ζ 0 0), LBEval ρ.fl lenv tb vb ∧
          ErRel lenv vb (foErase σ' v List.nil) ∧ FirstOrderValue σ' v ∧ TrM0 E B v tv ∧
          aden ρ ε ![] tv = aden ρ ε ![] t := by
  obtain ⟨lenv, tb, hp, hall⟩ :=
    erase_sim_general.{u} henv hwf hview hpre he hty hfrag hrun hinjB hemit
  refine ⟨lenv, tb, hp, fun ρ ε Ep hρ hpl hfl hrule hc AO hEp O hrelA => ?_⟩
  obtain ⟨-, vb, w, hvb, hvw, -, -, -, hR⟩ := hall ρ ε Ep hρ hpl hfl hrule hc AO hEp O
  obtain ⟨v, tv, hfo, htv, hden, rfl⟩ := hrelA _ _ hR
  exact ⟨vb, v, tv, hvb, hvw, hfo, htv, hden⟩

end NaturalModel.EraseSim
