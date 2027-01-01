import Front.Lcnf.RecCasesF

/-!
# A recursor spine applied to one more argument

A sparse matcher (`_sparseCasesOn`) is a recursor `T.rec` with a motive of functions
applied to one argument more than its arity, the `else` continuation. An application whose head is a
saturated recursor spine evaluates through a value of the spine (`beta` or `appCong`; every other
rule of the source evaluation needs a constant spine of another arity or another kind of constant):
`srcEval_app_rec_split`. So the conversion of a recursor spine extends to the spine applied to one
more argument, and `recCasesStepF` to `recCasesStepX`: the `casesOn` spine with
the alternatives `etaAlts`, applied to the same argument (`recCasesStepX_sound`).
-/

open Lean Erasure EraseProof EraseProof.Nest

namespace Middle.LcnfInit.RootRecX

open LcnfProof LcnfProof.Keq Middle.LcnfInit.RootRecF

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

theorem mkAppN_snoc' (f : Expr) (as : List Expr) (x : Expr) :
    Expr.app (mkAppN f as.toArray) x = mkAppN f (as ++ [x]).toArray := by
  rw [EraseProof.mkAppN_toArray, EraseProof.mkAppN_toArray, List.foldl_append]; rfl

/-- **An application of a saturated recursor spine evaluates through a value of the spine.** -/
theorem srcEval_app_rec_split {c : Name} {us : List Level} {rv : RecursorVal} {as : List Expr}
    {x v : Expr} (hrec : findDecl σ.decls c = some (.recInfo rv)) (hco : σ.casesOn? c = none)
    (hlen : as.length = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1)
    (h : SrcEval σ C (.app (mkAppN (.const c us) as.toArray) x) v) :
    ∃ g, SrcEval σ C (mkAppN (.const c us) as.toArray) g ∧
      ∀ F', SrcEval σ C F' g → ¬ ShortSpine σ (.app F' x) → SrcEval σ C (.app F' x) v := by
  have hsnoc := mkAppN_snoc' (.const c us) as x
  generalize hE : Expr.app (mkAppN (.const c us) as.toArray) x = E at h
  cases h with
  | beta _ hf hx hb =>
    cases hE
    exact ⟨_, hf, fun F' hF' hs' => .beta hs' hF' hx hb⟩
  | appCong _ hf hnb hx =>
    cases hE
    exact ⟨_, hf, fun F' hF' hs' => .appCong hs' hF' hnb hx⟩
  | atom ha => rw [← hE] at ha; exact ha.elim
  | zeta => cases hE
  | mdata => cases hE
  | proj => cases hE
  | projProp => cases hE
  | lit => cases hE
  | delta => cases hE
  | constAtom => cases hE
  | deltaRec hf hdef =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hrec] at hf; cases hf
    simp [ConstantInfo.isDefinition] at hdef
  | eta he =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    simp [EvalEnv.etaSpine?, specialArity, hrec, hlen] at he <;> exact absurd he.1 (by omega)
  | ctor hf =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hrec] at hf; cases hf
  | casesIota hcs' =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hco] at hcs'; cases hcs'
  | casesLitZero hcs' =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hco] at hcs'; cases hcs'
  | casesLitSucc hcs' =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hco] at hcs'; cases hcs'
  | casesProof hcs' =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hco] at hcs'; cases hcs'
  | quotMk hf =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hrec] at hf; cases hf
  | quotLift hf =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hrec] at hf; cases hf
  | recIota hf _ _ _ hidx _ _ hps hms hmins =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, hargs⟩ := SimIota.mkAppN_inj hE
    rw [hrec] at hf; cases hf
    have := congrArg List.length hargs
    simp only [List.length_append, List.length_singleton] at this
    omega
  | recIotaMut hf _ _ _ hidx _ _ _ _ _ _ _ hps hms hmins =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, hargs⟩ := SimIota.mkAppN_inj hE
    rw [hrec] at hf; cases hf
    have := congrArg List.length hargs
    simp only [List.length_append, List.length_singleton] at this
    omega
  | recIotaNested hf =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, hargs⟩ := SimIota.mkAppN_inj hE
    rw [hrec] at hf; cases hf
    rename_i hps hms hmins _ _ _ _ _ _ _ _ hidx _
    have := congrArg List.length hargs
    simp only [List.length_append, List.length_singleton] at this
    omega

/-- The facts behind a step of `recCasesStepF`. -/
theorem recCasesStepF_spec {e e' : Expr} (h : recCasesStepF σ e = some e') :
    ∃ (c : Name) (us : List Level) (rv : RecursorVal) (T : Name) (iv : InductiveVal)
      (dv : DefinitionVal) (as' : List Expr),
      e = mkAppN (.const c us) (argsOf e).toArray ∧ findDecl σ.decls c = some (.recInfo rv) ∧
      σ.casesOn? c = none ∧
      (argsOf e).length = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ∧
      findDecl σ.decls (Lean.mkCasesOnName T) = some (.defnInfo dv) ∧
      σ.casesOn? (Lean.mkCasesOnName T) = some iv ∧ as'.length = casesArity iv ∧
      e' = mkAppN (.const (Lean.mkCasesOnName T) us) as'.toArray := by
  unfold recCasesStepF at h
  split at h
  · rename_i c us hfn
    split at h
    · rename_i rv hrec
      split at h
      · rename_i T hT
        split at h
        · rename_i dv iv hdef hks
          split at h
          · rename_i rs hrs
            split at h
            · rename_i hc
              cases h
              obtain ⟨hco, hidx, hm1, hnn, hiv, hmaj, har, hok, hmo, hn, hlen⟩ := hc
              have he := mkAppN_argsOf e
              rw [hfn] at he
              refine ⟨c, us, rv, T, iv, dv, _, he.symm, hrec, by simpa using hco, by omega, hdef, hks,
                ?_, rfl⟩
              simp [etaAlts_length, har]
              omega
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- **The step under one more argument** (the `else` continuation of a sparse matcher):
`T.rec ps motive minors major x` to `T.casesOn ps motive major alts x`. -/
def recCasesStepX (σ : EvalEnv) : Expr → Option Expr
  | .app F x => (recCasesStepF σ F).map fun F' => .app F' x
  | _ => none

/-- **Soundness of `recCasesStepX`** under every substitution of results. -/
theorem recCasesStepX_sound {e e' : Expr} (h : recCasesStepX σ e = some e') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  match e, h with
  | .app F x, h =>
    simp only [recCasesStepX, Option.map_eq_some_iff] at h
    obtain ⟨F', hF', rfl⟩ := h
    intro θ hθ v hv
    obtain ⟨c, us, rv, T, iv, dv, as', heF, hrec, hco, hlen, hdef, hks, hal, heF'⟩ :=
      recCasesStepF_spec hF'
    simp only [substF] at hv ⊢
    have hsF : substF θ 0 F = mkAppN (.const c us) ((argsOf F).map (substF θ 0)).toArray := by
      conv => lhs; rw [heF]
      rw [substF_mkAppN, substF_const]
    rw [hsF] at hv
    obtain ⟨g, hg, hcont⟩ := srcEval_app_rec_split hrec hco (by simpa using hlen) hv
    have hg' : SrcEval σ C (substF θ 0 F') g :=
      recCasesStepF_sound hF' θ hθ g (by rw [hsF]; exact hg)
    refine hcont _ hg' ?_
    rintro ⟨c', us', ar, h1, h2, h3⟩
    rw [heF', substF_mkAppN, substF_const, mkAppN_snoc', SrcDefeq.getAppFn_mkAppN_const] at h1
    cases h1
    simp only [specialArity, hdef, hks, Option.map_some] at h2
    cases h2
    rw [heF', substF_mkAppN, substF_const, mkAppN_snoc', SrcDefeq.getAppNumArgs_mkAppN_const] at h3
    simp [hal] at h3 <;> omega

end Middle.LcnfInit.RootRecX
