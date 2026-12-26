import EraseProof.Machine.Zeta

/-!
# Erasures of λ-abstractions at `nat := .machine`

`lam_erasesM_atom`: a λ□ term that `ErasesM` relates to a λ-abstraction is a λ or `□`, hence a λ□
value.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **An atom constant** (`SrcEvalM.constAtom`). -/
theorem simM_constAtom {c : Name} {us : List Level} (ha : σ.isAtom c = true) :
    SimM E B lps σ lenv (.const c us) (.const c us) := by
  intro t tb _ _ her _
  refine ⟨tb, her, ?_, fun x hx => by cases hx⟩
  have hns : ¬ ((∃ cv, findDecl σ.decls c = some (.ctorInfo cv)) ∨
      (∃ iv, σ.casesOn? c = some iv) ∨
      ∃ qv, findDecl σ.decls c = some (.quotInfo qv) ∧ (quotEvalArity qv.kind).isSome) := by
    unfold EvalEnv.isAtom at ha
    rintro (⟨cv, hc⟩ | ⟨iv, hiv⟩ | ⟨qv, hc, hqa⟩)
    · rw [hc] at ha
      simp [OwnRules] at ha
    · split at ha
      · rw [hiv] at ha
        simp at ha
      · cases ha
    · rw [hc] at ha
      cases hk : qv.kind <;> simp [OwnRules, quotEvalArity, hk] at ha hqa
  have hrec : ∀ rv, findDecl σ.decls c ≠ some (.recInfo rv) := by
    intro rv hc
    unfold EvalEnv.isAtom at ha
    rw [hc] at ha
    simp [OwnRules] at ha
  generalize hx : Lean.Expr.const c us = x at her
  cases her with
  | box => exact .atom rfl
  | const hna | fixVar hna | constFix _ _ _ hna => cases hx; rw [ha] at hna; cases hna
  | ctor hc =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    exact absurd (.inl ⟨_, hc⟩) hns
  | cases hc | casesReduced hc | casesNat hc =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    exact absurd (.inr (.inl ⟨_, hc⟩)) hns
  | quotMk hc hk | quotLift hc hk =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    exact absurd (.inr (.inr ⟨_, hc, by rw [hk]; rfl⟩)) hns
  | recLet hc | recFix hc | natRec hc =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    exact absurd hc (hrec _)
  | eta heta =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx.symm
    obtain ⟨ar, har, -⟩ := SimCases.etaSpine?_lt heta
    rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, -⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, hqa⟩ |
      ⟨rv, hrv, -⟩
    · exact absurd (.inl ⟨_, hcv⟩) hns
    · exact absurd (.inr (.inl ⟨_, hiv⟩)) hns
    · exact absurd (.inr (.inr ⟨_, hqv, by rw [hqa]; rfl⟩)) hns
    · exact absurd hrv (hrec _)
  | natZero => exact .prim
  | bvar | fvar | lam | letE | app | proj | litSmall | litBig | litVal | natSucc | mdata => cases hx

/-- An erasure of a λ is a λ□ value. -/
theorem lam_erasesM_atom {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {tb : LBTerm}
    (h : ErasesM E B lps σ Γ Δ (.lam x A b bi) tb) : lbAtom defaultFlags lenv tb = true := by
  generalize hx : Lean.Expr.lam x A b bi = y at h
  cases h with
  | lam | box => rfl
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | letE | app | const | fixVar | constFix | proj | litSmall | litBig | litVal
    | natZero | natSucc | mdata => cases hx

/-- **An erasure of a short spine** whose head is not the recursor of `Nat` is `□` or an erasure
of its η-expansion (`eta_inv`). -/
theorem ErasesM.eta_inv (H : MachineEnv E B lps σ lenv) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {c : Name} {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr} {tb : LBTerm}
    (hΔ : ∀ y, Δ.findFix y = none) (heta : σ.etaSpine? c us as = some e')
    (hnr : ∀ rv, findDecl σ.decls c = some (.recInfo rv) → rv.all ≠ [``Nat])
    (h : ErasesM E B lps σ Γ Δ (mkAppN (.const c us) as.toArray) tb) :
    (tb = .box ∧ ErasableS E B lps Γ Δ (mkAppN (.const c us) as.toArray)) ∨
      ErasesM E B lps σ Γ Δ e' tb := by
  obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt heta
  have inj : ∀ {c' : Name} {us' : List Level} {as' : List Lean.Expr},
      mkAppN (.const c us) as.toArray = mkAppN (.const c' us') as'.toArray →
        c = c' ∧ us = us' ∧ as = as' := fun hx => by
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    exact foldl_app_const_inj hx
  generalize hx : mkAppN (Lean.Expr.const c us) as.toArray = x at h
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | eta heta' h' =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    rw [heta] at heta'
    cases heta'
    exact .inr h'
  | ctor hc' _ _ _ hle =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    unfold specialArity at har
    rw [hc'] at har
    cases har
    omega
  | cases hco _ _ _ _ hpre halts =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    rw [SimCases.specialArity_casesOn hco] at har
    cases har
    simp only [List.length_append, List.length_singleton, hpre, halts, casesArity] at hlt
    omega
  | casesReduced hco _ hcs _ _ hpre =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    rw [SimCases.specialArity_casesOn hco] at har
    cases har
    simp only [List.length_append, hpre, casesArity, hcs, List.length_cons,
      List.length_nil] at hlt
    omega
  | casesNat hco hnat =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    have hiv := H.natCases _ _ hco hnat
    rw [SimCases.specialArity_casesOn hco] at har
    cases har
    simp only [List.length_append, List.length_cons, List.length_nil, casesArity, casesMajor,
      hiv.params, hiv.indices, hiv.ctors] at hlt
    omega
  | natRec hcr hall =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    exact absurd hall (hnr _ hcr)
  | quotMk hcq hk _ _ | quotLift hcq hk _ _ _ =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    simp [specialArity, hcq, hk, quotEvalArity] at har
    subst har
    simp at hlt
    omega
  | recLet hcr _ _ hps hms hmins his | recFix hcr _ _ hps hms hmins his =>
    obtain ⟨rfl, rfl, rfl⟩ := inj hx
    simp only [specialArity, hcr, Option.some.injEq] at har
    subst har
    simp only [List.length_append, List.length_singleton, hps, hms, hmins, his] at hlt
    omega
  | app hns =>
    obtain ⟨bs, -, rfl⟩ := SrcDefeq.spine_app hx
    refine absurd ⟨c, us, SrcDefeq.getAppFn_mkAppN_const _ _ _, ?_⟩ hns
    rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, -⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, hq⟩ |
      ⟨rv, hrv, -⟩
    · exact .inl ⟨cv, hcv⟩
    · exact .inr (.inl (by rw [hiv]; rfl))
    · exact .inr (.inr (.inl ⟨qv, hqv, by rw [hq]; rfl⟩))
    · exact .inr (.inr (.inr ⟨rv, hrv⟩))
  | natSucc =>
    obtain ⟨bs, hbs, hf⟩ := SrcDefeq.spine_app hx
    obtain ⟨rfl, rfl, rfl⟩ := SrcDefeq.spine_const hf.symm
    simp at hbs
    subst hbs
    obtain ⟨-, ⟨cv, hcv, -, -, hp, hf1⟩⟩ := H.natDecl
    simp only [specialArity, hcv, Option.some.injEq] at har
    simp at hlt
    omega
  | natZero =>
    obtain ⟨rfl, rfl, rfl⟩ := SrcDefeq.spine_const hx
    obtain ⟨⟨cv, hcv, -, -, hp, hf0⟩, -⟩ := H.natDecl
    simp only [specialArity, hcv, Option.some.injEq] at har
    simp at hlt
    omega
  | const _ hsa =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rw [har] at hsa
    cases hsa
  | fixVar _ _ hF => rw [hΔ] at hF; cases hF
  | constFix hci hdef hco =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, -⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, -⟩ |
      ⟨rv, hrv, -⟩
    · rw [hci] at hcv; cases hcv; cases hdef
    · rw [hco] at hiv; cases hiv
    · rw [hci] at hqv; cases hqv; cases hdef
    · rw [hci] at hrv; cases hrv; cases hdef
  | bvar | fvar | lam | letE | proj | litSmall | litBig | litVal | mdata =>
    exact absurd hx.symm (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)

/-- **A short spine** (`SrcEvalM.eta`) whose head is not the recursor of `Nat`. -/
theorem simM_eta (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ) {c : Name}
    {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr}
    (heta : σ.etaSpine? c us as = some e')
    (hnr : ∀ rv, findDecl σ.decls c = some (.recInfo rv) → rv.all ≠ [``Nat]) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) e' := by
  intro t tb _ _ her _
  obtain ⟨x, A, b, bi, rfl⟩ := SimInd.etaSpine?_lam heta
  rcases ErasesM.eta_inv H (findFix_nil (ζ := ζ) (lps := lps)) heta hnr her with ⟨rfl, hbx⟩ | h
  · exact simM_box H sr (.eta heta) hbx
  · exact ⟨tb, h, .atom (lam_erasesM_atom h), fun _ hx => by cases hx⟩

end EraseProof.Machine
