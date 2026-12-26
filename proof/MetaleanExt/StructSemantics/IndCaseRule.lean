module

public import MetaleanExt.StructSemantics.IndCaseType

/-!
# `CaseRule`: the semantic typing of well-typed minor premises

`caseRule S : CaseRule S`. The minor premise is applied in three stages, along the ordinary fields,
the recursive fields and the induction hypotheses of the case telescope (`mem_appChain_pi`); the
value of the case type is the motive at the target indices and the constructor value.
-/

@[expose] public section

namespace Metalean.StructSemantics

universe w

variable {M : StructModel.{w}} (S : SmallModel M)

/-- **The semantic typing of well-typed minor premises.** -/
theorem caseRule : CaseRule S := by
  intro ζ E H ι ζ₀ E₀ H₀ I₀ pre hX hE hE₀ HS ℓ ν n Γ ls l ps ms mins hΓ hps hms hmins ihps ihms
    ihmins γ hγ
  intro x a rv ihv hrv hih
  obtain ⟨s, iv⟩ := x
  obtain ⟨c, fv, hF, htgt⟩ := a
  dsimp only at hrv hih htgt ⊢
  have hE₀' : EnvWF E₀ := envWF_of_snoc hE₀
  have hI₀ := inductiveWF_of_snoc hE₀
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓ₁ := TeleWF.appendCtxWF ((hB.ctors s c).ordinaryFieldTele (η := Head.here.map pre.sigs) hps) hΓ
  have hΓ₂ := TeleWF.appendCtxWF ((hB.ctors s c).fieldTele rfl hΓ hps) hΓ
  have hΓ₁₂ : E[Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
      (Head.here.map pre.sigs) ls ps ++
      ((E.get (Head.here.map pre.sigs)).block.ctors s c).recursiveFieldTeleAux
        (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (ι.ctors s c).nfields)
        (Expr.boundVars n (ι.ctors s c).nfields 0) _ le_rfl] ⊢ ok := by
    rw [Tele.append_assoc]; exact hΓ₂
  have hΓ₃ := TeleWF.appendCtxWF ((hB.ctors s c).ihTele hΓ hps hms) hΓ₂
  -- the case type
  have hCT := caseType_typed pre hX hE hE₀ hΓ hps hms (s := s) (c := c)
  rw [Inductive.caseTele, ← Tele.append_assoc] at hCT
  have hCTsem : ∀ δ, CtxVal E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
      (Head.here.map pre.sigs) ls ps ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ihTele
        ls ps ms) δ →
      ∃ cc, den E M H ν (Γ ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).fieldTele
        (Head.here.map pre.sigs) ls ps ++ ((E.get (Head.here.map pre.sigs)).block.ctors s c).ihTele
          ls ps ms) ((E.get (Head.here.map pre.sigs)).block.caseType (Head.here.map pre.sigs) ls ps ms s c)
        δ = M.tyVal ⟨l.eval ν, cc⟩ := by
    intro δ hδ
    rw [← Fin.append_castAdd_natAdd (f := δ)] at hδ ⊢
    generalize (fun i => δ (Fin.castAdd _ i)) = δ₂ at hδ ⊢
    generalize (fun i => δ (Fin.natAdd _ i)) = ihv' at hδ ⊢
    rw [← Fin.append_castAdd_natAdd (f := δ₂)] at hδ ⊢
    generalize (fun i => δ₂ (Fin.castAdd _ i)) = δ₁ at hδ ⊢
    generalize (fun i => δ₂ (Fin.natAdd _ i)) = rv' at hδ ⊢
    rw [← Fin.append_castAdd_natAdd (f := δ₁)] at hδ ⊢
    generalize (fun i => δ₁ (Fin.castAdd _ i)) = γ' at hδ ⊢
    generalize (fun i => δ₁ (Fin.natAdd _ i)) = fv' at hδ ⊢
    have hδ₂ := ctxVal_append_left _ _ _ hδ
    obtain ⟨hγ', hF', hrv'⟩ := (ctxVal_fieldCtx pre hX hE hE₀ HS hΓ hps ihps γ' fv' rv').1 hδ₂
    have hd := den_caseType pre hX hE hE₀ hΓ hps hms (S := S) (ν := ν) γ' fv' rv' ihv'
    rw [Inductive.caseTele, ← Tele.append_assoc] at hd
    rw [hd]
    exact motive_app_tyVal pre hX hE hE₀ HS hΓ hps ihps (hms s) (ihms s) hγ'
      (Block.tgt_idxOK hE₀' hI₀ (HS _) hF') (Block.ctorVal_mem hE₀' hI₀ (HS _) hF' hrv')
  -- the three stages
  obtain ⟨u₂, hT₂, hT₂sem⟩ := pi_sem hE _ hΓ₃ (semTele_ihTele pre hX hE hE₀ HS hΓ hps ihps hms ihms)
    hCT hCTsem
  rw [Ctor.fieldTele, ← Tele.append_assoc] at hT₂ hT₂sem
  obtain ⟨u₁, hT₁, hT₁sem⟩ := pi_sem hE _ hΓ₁₂ (semTele_recFieldTele pre hX hE hE₀ HS hΓ hps ihps)
    hT₂ hT₂sem
  have hm := (ihmins s c γ hγ).2
  have hpi : (E.get (Head.here.map pre.sigs)).block.caseFnType (Head.here.map pre.sigs) ls ps ms s c =
      Ctx.pi (Ctx.pi (Ctx.pi ((E.get (Head.here.map pre.sigs)).block.caseType (Head.here.map pre.sigs)
        ls ps ms s c) (((E.get (Head.here.map pre.sigs)).block.ctors s c).ihTele ls ps ms))
        (((E.get (Head.here.map pre.sigs)).block.ctors s c).recursiveFieldTeleAux
          (Head.here.map pre.sigs) ls (fun p => (ps p).wkN (ι.ctors s c).nfields)
          (Expr.boundVars n (ι.ctors s c).nfields 0) _ le_rfl))
        (((E.get (Head.here.map pre.sigs)).block.ctors s c).ordinaryFieldTele
          (Head.here.map pre.sigs) ls ps) := by
    unfold Inductive.caseFnType Inductive.caseTele Ctor.fieldTele
    simp only [Ctx.pi, Tele.foldr_append]
  rw [hpi] at hm
  have hfv := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ fv).2 hF
  have h1 := mem_appChain_pi hE _ hΓ₁ (semTele_ordinaryFieldTele pre hX hE hE₀ HS hΓ hps ihps)
    hT₁ hT₁sem hm fv hfv
  have hrvv := (ctxVal_recFieldTele pre hX hE hE₀ HS hΓ hps ihps hγ hF rv).2 hrv
  have h2 := mem_appChain_pi hE _ hΓ₁₂ (semTele_recFieldTele pre hX hE hE₀ HS hΓ hps ihps)
    hT₂ hT₂sem h1 rv hrvv
  have hγ₂ := (ctxVal_fieldCtx pre hX hE hE₀ HS hΓ hps ihps γ fv rv).2 ⟨hγ, hF, hrv⟩
  have hihv := (ctxVal_ihTele pre hX hE hE₀ HS hΓ hps ihps hms ihms hγ₂ ihv).2 hih
  rw [Tele.append_assoc] at h2
  have h3 := mem_appChain_pi hE _ hΓ₃ (semTele_ihTele pre hX hE hE₀ HS hΓ hps ihps hms ihms)
    hCT hCTsem h2 ihv hihv
  rw [appChain_append, appChain_append]
  have hd := den_caseType pre hX hE hE₀ hΓ hps hms (S := S) (ν := ν) γ fv rv ihv
  rw [Inductive.caseTele, ← Tele.append_assoc] at hd
  obtain ⟨cc, hcc⟩ := hCTsem _ (by
    exact (ctxVal_ihTele pre hX hE hE₀ HS hΓ hps ihps hms ihms hγ₂ ihv).2 hih)
  rw [hcc, M.decode_tyVal] at h3
  rw [hd] at hcc
  unfold motiveFam
  dsimp only
  rw [← htgt, hcc, M.decodeAt_tyVal']
  exact h3

/-- The rules for blocks from the rules `η` and `ι`. -/
theorem blockRules_of_etaIota (hEI : EtaIotaOpen S) : BlockRules S (recrVal S) :=
  blockRules_of S (caseRule S) hEI

/-- **Consistency** (the statement of `Metalean.consistency`) from a strictly increasing sequence of
inaccessibles and the rules `η` for structures and `ι` in its model. -/
theorem consistency_of_inaccessibles_etaIota (κ : ℕ → Cardinal.{w}) (hm : StrictMono κ)
    (hi : ∀ n, (κ n).IsInaccessible) (hEI : EtaIotaOpen (towerSmallI κ hm hi)) : Con :=
  consistency_of_inaccessibles_cases κ hm hi (caseRule _) hEI

end Metalean.StructSemantics
