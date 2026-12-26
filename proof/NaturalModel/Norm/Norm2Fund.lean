import NaturalModel.Norm.Norm2PropStruct
import NaturalModel.Norm.Norm2SelRecr
import NaturalModel.Norm.Norm2IndStruct
import NaturalModel.Norm.Norm3RecSort
import NaturalModel.Norm.Norm3IndDF

/-!
# The fundamental lemma of the binary relation with inductive types

`fundB2`, by induction on Metalean's `Defeq`, for derivations in a prefix of the environment
mapped into it (`Norm2BinFund.lean` has the cases proved one by one and the open steps
`IndRulesValid`). The inductive-type rule splits into blocks of propositions or without ordinary
fields (`indDF_simple_valid`), blocks whose fields are parameters (`indDF_param_valid`),
structures whose fields are parameters (`indDF_paramStruct_valid`) and the other blocks from the
relation of their field types in the prefix (`FieldTyRelAt`, `indDF_fieldTyRel_valid_all`;
proved by recursion on the prefix in `Norm3IndDFRec.lean`). The recursor rule splits by the motive's level (`recrDF_prop_valid` into
`Prop`), sorts without constructors (`recr_empty_valid`), sorts without indices whose
constructors have no fields (`recr_nullary_valid`), structures of propositions
(`recr_propStruct_valid`), sorts without indices of blocks without structure constructor whose
constructors have no recursive field (`recr_flat_valid`), structures (`recr_struct_valid`), blocks
without indices whose recursive fields have arity `0` (`recr_recSort_valid`) and the open fields
`recrDF` and `recrDFProp`. `fundId2` (at the identity substitution) follows, with the
recursion over the prefixes for definitions (`defRelP2`).
-/

namespace NaturalModel.Norm

open Metalean Relation CategoryTheory

variable {ζ₀ ζ : Sigs}

/-- ι in a prefix, mapped into `E` and substituted. -/
theorem red_beta_renX {E : Env ζ} {m k : Nat} (ρ : Ren m k) (X : Expr ζ 0 m)
    (Y : Expr ζ 0 (m + 1)) (a : Expr ζ 0 k) : E ⊢ .app (ren ρ (.lam X Y)) a ⤳ₓ* cod Y ρ a :=
  .single .beta

theorem eta_redX {E : Env ζ} {m k : Nat} (ρ : Ren m k) (X f : Expr ζ 0 m) (a : Expr ζ 0 k) :
    E ⊢ .app (ren ρ (.lam X (.app f.wk (.var (Fin.last m))))) a ⤳ₓ* .app (ren ρ f) a := by
  have h : cod (.app f.wk (.var (Fin.last m))) ρ a = .app (ren ρ f) a := by
    simp [cod, Expr.inst, Expr.wk_subst_extend]
  rw [← h]
  exact .single .beta

theorem iota_red_map {E₀ : Env ζ₀} {E : Env ζ} (p : E₀.as ⟶ E.as) {n m : Nat} {ι : IndSig}
    (η : Head ζ₀ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level 0) (u : Level 0) (ps : Fin ι.nparams → Expr ζ₀ 0 n)
    (ms : Fin ι.nsorts → Expr ζ₀ 0 n) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₀ 0 n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₀ 0 n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₀ 0 n) (σ : Subst ζ 0 n m) :
    E ⊢ (((E₀.get η).block.iotaLhs η ls u ps ms mins s c fds recFds).map p.sigs).subst σ ⤳ₓ
      (((E₀.get η).block.iotaRhs η ls u ps ms mins s c fds recFds).map p.sigs).subst σ := by
  have hblk : (E.get (η.map p.sigs)).block = (E₀.get η).block.map p.sigs := by
    rw [Env.get_map, Entry.block_map]
  rw [Inductive.iotaLhs_map, Inductive.iotaRhs_map, Inductive.iotaRhs_subst, ← hblk]
  simp only [Inductive.iotaLhs, Expr.subst]
  exact .iota

section
variable {E₀ : Env ζ₀} {E : Env ζ} (hE : EnvWF E) (hN : NFASigs ζ) (hR : IndRecrValid E)
  (p : E₀.as ⟶ E.as) (hDP : DefRelP2 E p) (hF : FieldTyRelAt E p)
include hE hN hR hDP hF

/-- **The fundamental lemma** of the binary relation, for derivations in a prefix of `E`, from
the open steps of the recursor rule and the relation of the field types of the prefix's blocks. -/
theorem fundB2 {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {e₁ e₂ t : Expr ζ₀ 0 n} (d : E₀[Γ] ⊢ e₁ ≡ e₂ : t) :
    ∀ {m : Nat} (Δ : Ctx ζ 0 0 m) (σ σ' : Subst ζ 0 n m), SemSubEq2 E Δ (Γ.map p.sigs) σ σ' →
      VOut2 E Δ ((t.map p.sigs).subst σ) ((t.map p.sigs).subst σ') ((e₁.map p.sigs).subst σ)
        ((e₂.map p.sigs).subst σ') := by
  induction d with
  | @var n Γ v l _ =>
    intro m Δ σ σ' hs
    have h := hs.var_out v
    rw [Ctx.get_map] at h
    simpa using h
  | symm _ ih =>
    intro m Δ σ σ' hs
    exact (ih Δ σ' σ (hs.symm hE)).symm hE hs.1
  | trans _ _ ih₁ ih₂ =>
    intro m Δ σ σ' hs
    exact (ih₁ Δ σ σ' hs).trans hE hs.1 (ih₂ Δ σ' σ' (hs.refl' hE))
  | @sortDF n Γ l =>
    intro m Δ σ σ' hs
    simp only [Expr.map, Expr.subst]
    exact ⟨_, _, tyB2_sort (.succ l) (Nat.lt_succ_self _), tyB2_sort (.succ l) (Nat.lt_succ_self _),
      .sortDF, univB2_sort l, neCompat2_whnf (.sort l) (.sort l) (fun h => by cases h)
        (fun h => by cases h)⟩
  | @constDF n nlevels kind Γ η ls l htype ih =>
    intro m Δ σ σ' hs
    have hT := ih Δ σ σ' hs
    rw [map_constType] at hT ⊢
    simp only [Expr.map, Expr.subst, Expr.wkClosed_subst] at hT ⊢
    obtain ⟨hTT, hU, _⟩ := VOut2.sort_inv hE hs.1 hT
    obtain ⟨P, hP, _⟩ := hU.at_id hs.1
    have hc : E[Δ] ⊢ .const (η.map p.sigs) ls : (E.get (η.map p.sigs)).constType{ls}.wkClosed :=
      .constDF hTT.left
    cases kind with
    | «axiom» => exact (hN.not_axiom (η.map p.sigs)).elim
    | «opaque» =>
      exact ⟨_, P, hP, hP, TyB2.reflect hE hP hs.1 hc ⟨_, _, .refl, .refl, .opaque _ _⟩⟩
    | «def» =>
      have hv := hDP η ls Δ hs.1
      exact VOut2.head2 hE hs.1 hv (.single .delta) hc (.single .delta) hc
  | @indDF _ _ ι η s ls _ _ _ _ _ _ ihps ihis =>
    by_cases hsimple : (E₀.get η).block.level{ls} = .zero ∨ ∀ s c, (ι.ctors s c).nfields = 0
    · exact indDF_simple_valid hE p hsimple ihps ihis
    · by_cases hpf : ParamFields (E₀.get η).block ls
      · exact indDF_param_valid hE p (fun h => hsimple (.inl h)) hpf ihps ihis
      · by_cases hpst : ParamStruct (E₀.get η).block ls s
        · exact indDF_paramStruct_valid hE p (fun h => hsimple (.inl h)) hpst ihps ihis
        · exact indDF_fieldTyRel_valid_all hE p (fun h => hsimple (.inl h))
            (hF hsimple hpf hpst) ihps ihis
  | ctorDF hps hfds hrec hfe hre hind ihps ihfds ihrec ihfe ihre ihind =>
    exact ctorDF_valid hE hN.arity0 p ihps ihfds ihrec ihfe ihre ihind
  | @recrDF _ _ ι η s ls l _ _ _ _ mins₁ mins₂ _ _ _ _ hal hps hms hmins his hmaj hres ihps ihms ihmins
      ihis ihmaj ihres =>
    by_cases hl : l = .zero
    · subst hl
      exact recrDF_prop_valid hE p hal ihps ihms ihmins ihis ihmaj ihres
    · by_cases h0 : ι.nctors s = 0
      · exact recr_empty_valid hE p h0 hal ihps ihms ihmins ihis ihmaj ihres
      have hc : 0 < ι.nctors s := Nat.pos_of_ne_zero h0
      by_cases hlev : (E₀.get η).block.level{ls} = .zero
      · by_cases hnl : ∀ c, (E₀.get η).block.IsStructure s c
        · exact recr_propStruct_valid hE p hc hnl hlev hl hal ihps ihms ihmins ihis ihmaj ihres
        · exact hR.recrDFProp p hDP hal hl hlev hc hnl (.recrDF hal hps hms hmins his hmaj hres)
            ihps ihms ihmins ihis ihmaj ihres
      · by_cases hnl : NullarySort ι s
        · exact recr_nullary_valid hE p hnl.1 hnl.2 hc (fun h => (hlev h).elim) hal ihps ihms
            ihmins ihis ihmaj ihres
        · by_cases hfl : FlatSort (E₀.get η).block s
          · exact recr_flat_valid hE p hfl.1 hfl.2.1 hfl.2.2 hlev hal ihps ihms ihmins ihis ihmaj
              ihres
          · by_cases hsn : ∀ c, (E₀.get η).block.IsStructure s c
            · exact recr_struct_valid hE p hc hsn hlev hal ihps ihms ihmins ihis ihmaj ihres
            · by_cases hrs : RecSort (E₀.get η).block
              · exact recr_recSort_valid hE p hrs hlev hal ihps ihms ihmins ihis ihmaj ihres
              · exact hR.recrDF p hDP hal hl hlev hc hnl hfl hsn hrs
                  (.recrDF hal hps hms hmins his hmaj hres) ihps ihms ihmins ihis ihmaj ihres
  | etaStruct h hps hmaj hreb ihps ihmaj ihreb =>
    exact etaStruct_valid hE p h (.etaStruct h hps hmaj hreb) ihmaj
  | iota hal hps hms hmins hfds hrec htype hlhs hrhs _ _ _ _ _ _ _ ihrhs =>
    intro m Δ σ σ' hs
    have D := ((Defeq.iota hal hps hms hmins hfds hrec htype hlhs hrhs).map p).substitution
      hs.substWF
    exact VOut2.head_left hE hs.1 (ihrhs Δ σ σ' hs) (.single (iota_red_map p _ _ _ _ _ _ _ _ _ _ σ))
      D.left
  | quotDF => exact (hN.not_quot (‹Head ζ₀ .quot›.map p.sigs)).elim
  | quotMkDF => exact (hN.not_quot (‹Head ζ₀ .quot›.map p.sigs)).elim
  | quotLiftDF => exact (hN.not_quot (‹Head ζ₀ .quot›.map p.sigs)).elim
  | quotIndDF => exact (hN.not_quot (‹Head ζ₀ .quot›.map p.sigs)).elim
  | quotIota => exact (hN.not_quot (‹Head ζ₀ .quot›.map p.sigs)).elim
  | appDF ht ht' hf ha hres iht iht' ihf iha ihres =>
    intro m Δ σ σ' hs
    have hf' := ihf Δ σ σ' hs
    have ha' := iha Δ σ σ' hs
    have hr := VOut2.left_refl hE hs.1 (ihres Δ σ σ' hs) (ihres Δ σ' σ' (hs.refl' hE))
    simp only [Expr.map, Expr.subst, Expr.map_inst, Expr.inst_subst] at hf' ha' hr ⊢
    obtain ⟨_, hU, _⟩ := VOut2.sort_inv hE hs.1 hr
    obtain ⟨R, hR, hR'⟩ := hU.at_id hs.1
    obtain ⟨K, P, hP, _, hfP⟩ := hf'
    obtain ⟨K', Q, hQ, _, haQ⟩ := ha'
    exact ⟨_, R, hR, hR', TyB2.app_rel hE hs.1 hP hfP hQ haQ hR⟩
  | @lamDF n Γ l₁ l₂ t₁ t₂ e₁' e₂' t' ht ht'₁ ht'₂ he₁ he₂ iht iht'₁ _ ihe₁ _ =>
    intro m Δ σ σ' hs
    have hd := iht Δ σ σ' hs
    have hdd := VOut2.left_refl hE hs.1 hd (iht Δ σ' σ' (hs.refl' hE))
    simp only [Expr.map, Expr.subst] at hd hdd
    obtain ⟨hd1, _, _⟩ := VOut2.sort_inv hE hs.1 hd
    obtain ⟨hdd1, hddU, _⟩ := VOut2.sort_inv hE hs.1 hdd
    have hsl := hs.lift hE hdd1 hddU
    have hB := iht'₁ _ _ _ hsl
    simp only [Expr.map, Expr.subst] at hB
    obtain ⟨hB1, _, _⟩ := VOut2.sort_inv hE hsl.1 hB
    have he := ihe₁ _ _ _ hsl
    -- the extension of the renamed substitutions by related arguments
    have hext : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren m k) (a a' : Expr ζ 0 k),
        TRen E Θ Δ ρ → VOut2 E Θ (ren ρ ((t₁.map p.sigs).subst σ))
          (ren ρ ((t₁.map p.sigs).subst σ')) a a' →
        SemSubEq2 E Θ ((Γ.map p.sigs).snoc (t₁.map p.sigs)) ((σ.comp (renS ρ)).extend a)
          ((σ'.comp (renS ρ)).extend a') := by
      intro k Θ ρ a a' hρ ha
      have hA := hρ.defeq hdd1
      have hU := hddU.mono hρ
      rw [ren_subst, ren_subst] at hA hU ha
      simp only [ren_sort] at hA
      exact (hs.mono hE hρ).extend hA hU ha
    have hcod : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (ρ : Ren m k) (a a' : Expr ζ 0 k),
        TRen E Θ Δ ρ → VOut2 E Θ (ren ρ ((t₁.map p.sigs).subst σ))
          (ren ρ ((t₁.map p.sigs).subst σ')) a a' →
        E[Θ] ⊢ cod ((t'.map p.sigs).subst σ.lift) ρ a ≡
          cod ((t'.map p.sigs).subst σ'.lift) ρ a' : .sort l₂ ∧
        UnivB2 E l₂ Θ (cod ((t'.map p.sigs).subst σ.lift) ρ a)
          (cod ((t'.map p.sigs).subst σ'.lift) ρ a') := by
      intro k Θ ρ a a' hρ ha
      have h := iht'₁ _ _ _ (hext Θ ρ a a' hρ ha)
      simp only [Expr.map, Expr.subst] at h
      rw [cod_subst, cod_subst]
      obtain ⟨h1, h2, _⟩ := VOut2.sort_inv hE hρ.wf h
      exact ⟨h1, h2⟩
    obtain ⟨P, hP1, hP2, hPiff⟩ := pi_pair2 hE hdd1 hddU hB1 hcod
    have D := ((Defeq.lamDF ht ht'₁ ht'₂ he₁ he₂).map p).substitution hs.substWF
    have D' := ((Defeq.lamDF ht ht'₁ ht'₂ he₁ he₂).map p).substitution hs.substWF'
    simp only [Expr.map, Expr.subst] at D D' ⊢
    refine ⟨_, P, hP1, hP2, (hPiff _ _).2 ⟨?_, fun _ _ Θ ρ a a' hρ ha => ?_⟩⟩
    · have he1 := he.typed_left
      exact Defeq.lamDF hd1 hB1.left (Defeq.snocConv hd1 hB1.left) he1 (Defeq.snocConv hd1 he1)
    · have hee := ihe₁ _ _ _ (hext Θ ρ a a' hρ ha)
      simp only [← cod_subst] at hee
      refine VOut2.head2 hE hρ.wf hee (red_beta_renX ρ _ _ a) ?_
        (red_beta_renX ρ _ _ a') ?_
      · exact app_congr (hρ.defeq D.left) ha.typed_left.left
      · exact app_congr (hρ.defeq D'.right) ha.typed_right.right
  | @forallEDF n Γ l₁ l₂ t₁ t₂ t₁' t₂' ht ht'₁ ht'₂ iht iht'₁ _ =>
    intro m Δ σ σ' hs
    -- a pair of Π-types at every pair of related substitutions
    have piAt : ∀ {k : Nat} (Θ : Ctx ζ 0 0 k) (τ τ' : Subst ζ 0 n k),
        SemSubEq2 E Θ (Γ.map p.sigs) τ τ' →
        E[Θ] ⊢ .forallE ((t₁.map p.sigs).subst τ) ((t₁'.map p.sigs).subst τ.lift) ≡
          .forallE ((t₂.map p.sigs).subst τ') ((t₂'.map p.sigs).subst τ'.lift) :
            .sort (.imax l₁ l₂) ∧
        ∃ P, TyB2 E (lev (.imax l₁ l₂)) Θ
            (.forallE ((t₁.map p.sigs).subst τ) ((t₁'.map p.sigs).subst τ.lift)) P ∧
          TyB2 E (lev (.imax l₁ l₂)) Θ
            (.forallE ((t₂.map p.sigs).subst τ') ((t₂'.map p.sigs).subst τ'.lift)) P := by
      intro k Θ τ τ' ht
      have hd := iht Θ τ τ' ht
      have hdd := VOut2.left_refl hE ht.1 hd (iht Θ τ' τ' (ht.refl' hE))
      simp only [Expr.map, Expr.subst] at hd hdd
      obtain ⟨hd1, hdU, _⟩ := VOut2.sort_inv hE ht.1 hd
      obtain ⟨hdd1, hddU, _⟩ := VOut2.sort_inv hE ht.1 hdd
      have hsl := ht.lift hE hdd1 hddU
      have hB := iht'₁ _ _ _ hsl
      simp only [Expr.map, Expr.subst] at hB
      obtain ⟨hB1, _, _⟩ := VOut2.sort_inv hE hsl.1 hB
      have hcod : ∀ {j : Nat} (Ξ : Ctx ζ 0 0 j) (ρ : Ren k j) (a a' : Expr ζ 0 j),
          TRen E Ξ Θ ρ → VOut2 E Ξ (ren ρ ((t₁.map p.sigs).subst τ))
            (ren ρ ((t₂.map p.sigs).subst τ')) a a' →
          E[Ξ] ⊢ cod ((t₁'.map p.sigs).subst τ.lift) ρ a ≡
            cod ((t₂'.map p.sigs).subst τ'.lift) ρ a' : .sort l₂ ∧
          UnivB2 E l₂ Ξ (cod ((t₁'.map p.sigs).subst τ.lift) ρ a)
            (cod ((t₂'.map p.sigs).subst τ'.lift) ρ a') := by
        intro j Ξ ρ a a' hρ ha
        obtain ⟨K, Q, q1, _, q3⟩ := ha
        have ha' := VOut2.of_univ hE hρ.wf (hddU.mono hρ) q1 q3
        have hA := hρ.defeq hdd1
        have hU := hddU.mono hρ
        rw [ren_subst, ren_subst] at hA hU ha'
        simp only [ren_sort] at hA
        have h := iht'₁ _ _ _ ((ht.mono hE hρ).extend hA hU ha')
        simp only [Expr.map, Expr.subst] at h
        rw [cod_subst, cod_subst]
        obtain ⟨h1, h2, _⟩ := VOut2.sort_inv hE hρ.wf h
        exact ⟨h1, h2⟩
      obtain ⟨P, hP1, hP2, _⟩ := pi_pair2 hE hd1 hdU hB1 hcod
      exact ⟨.forallEDF hd1 hB1 (Defeq.snocConv hd1 hB1), P, hP1, hP2⟩
    simp only [Expr.map, Expr.subst]
    refine ⟨_, _, tyB2_sort (.imax l₁ l₂) (Nat.lt_succ_self _),
      tyB2_sort (.imax l₁ l₂) (Nat.lt_succ_self _), (piAt Δ σ σ' hs).1, fun k Θ ρ hρ => ?_,
      neCompat2_whnf (.forallE _ _) (.forallE _ _) (fun h => by cases h) (fun h => by cases h)⟩
    rw [ren_forallE_subst, ren_forallE_subst]
    exact (piAt Θ _ _ (hs.mono hE hρ)).2
  | defeqDF ht _ iht ihe =>
    intro m Δ σ σ' hs
    have h1 := iht Δ σ σ' hs
    have h2 := iht Δ σ σ (hs.refl hE)
    have he := ihe Δ σ σ' hs
    simp only [Expr.map, Expr.subst] at h1 h2
    obtain ⟨_, hU1, _⟩ := VOut2.sort_inv hE hs.1 h1
    obtain ⟨_, hU2, _⟩ := VOut2.sort_inv hE hs.1 h2
    obtain ⟨R, g1, g2⟩ := hU1.at_id hs.1
    obtain ⟨R', f1, f2⟩ := hU2.at_id hs.1
    obtain ⟨K, Q, q1, _, q3⟩ := he
    have e1 := TyB2.det_eq hE f1 g1 hs.1
    have e2 := TyB2.det_eq hE q1 g1 hs.1
    subst e1 e2
    exact ⟨_, Q, f2, g2, q3⟩
  | beta ht ht' he' he htype hbody _ _ _ _ _ ihbody =>
    intro m Δ σ σ' hs
    have hb := ihbody Δ σ σ' hs
    have D := ((Defeq.beta ht ht' he' he htype hbody).map p).substitution hs.substWF
    refine VOut2.head_left hE hs.1 hb ?_ D.left
    simp only [Expr.map, Expr.subst, Expr.map_inst, Expr.inst_subst]
    exact .single .beta
  | zeta ht hv hr hbody _ _ _ ihbody =>
    intro m Δ σ σ' hs
    have hb := ihbody Δ σ σ' hs
    have D := ((Defeq.zeta ht hv hr hbody).map p).substitution hs.substWF
    refine VOut2.head_left hE hs.1 hb ?_ D.left
    simp only [Expr.map, Expr.subst, Expr.map_inst, Expr.inst_subst]
    exact .single .zeta
  | eta ht ht' htw hew he _ _ _ _ ihe =>
    intro m Δ σ σ' hs
    have h := ihe Δ σ σ' hs
    have D := ((Defeq.eta ht ht' htw hew he).map p).substitution hs.substWF
    simp only [Expr.map, Expr.subst, Expr.map_wk, Expr.wk_subst_lift, Subst.lift_last] at h D ⊢
    obtain ⟨K, P, h1, h2, h3⟩ := h
    exact ⟨K, P, h1, h2, TyB2.ext hE h1 D (fun Θ ρ a _ => eta_redX ρ _ _ a) h3⟩
  | proofIrrel hp h₁ h₂ ihp _ _ =>
    intro m Δ σ σ' hs
    have hpp := ihp Δ σ σ' hs
    simp only [Expr.map, Expr.subst] at hpp
    obtain ⟨hpd, hU, _⟩ := VOut2.sort_inv hE hs.1 hpp
    obtain ⟨R, g1, g2⟩ := hU.at_id hs.1
    have k1 := (h₁.map p).substitution hs.substWF
    have k2 := (h₂.map p).substitution hs.substWF'
    have k2' := (TypeEq.ofDefEq hpd).symm.conv k2
    refine ⟨_, R, g1, g2, (TyB2.prop_inv hE g1 hs.1 hpd.left _ _).2 ?_⟩
    exact .proofIrrel hpd.left k1 k2'
  | delta htype hval _ _ =>
    intro m Δ σ σ' hs
    have D := ((Defeq.delta htype hval).map p).substitution hs.substWF
    rw [map_constType, map_defValue] at D ⊢
    simp only [Expr.map, Expr.subst, Expr.wkClosed_subst] at D ⊢
    exact VOut2.head_left hE hs.1 (hDP _ _ Δ hs.1) (.single .delta) D.left

end

/-! ## Definitions, the identity substitution -/

section
variable {E : Env ζ}

/-- Every definition of every prefix, mapped into `E`, is related to itself at its type: by
strong induction on the length of the prefix (`EnvWF.def_spec` types the value in a shorter
prefix). -/
theorem defRelP2 (hE : EnvWF E) (hN : NFASigs ζ) (hR : IndRulesValid E) (N : Nat) :
    ∀ {ζ₀ : Sigs} (E₀ : Env ζ₀) (pre : E₀.as ⟶ E.as), ζ₀.length ≤ N → DefRelP2 E pre := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro ζ₀ E₀ pre hlenN k η ls n Δ hΔ
    obtain ⟨ζ₂, E₂, pre₂, t, e, hlen, he, hget⟩ := EnvWF.def_spec (hE.comap pre) pre η
    have ih' : DefRelP2 E (pre₂ ≫ pre) := ih ζ₂.length (by omega) E₂ (pre₂ ≫ pre) le_rfl
    have h := fundB2 hE hN hR.toIndRecrValid (pre₂ ≫ pre) ih' (hR.fieldTyRel _ ih')
      (he.instLevel ls) Δ (fun v => v.elim0)
      (fun v => v.elim0) ⟨hΔ, fun v => v.elim0⟩
    rw [hget]
    simp only [closed_subst, Expr.map_instL] at h
    exact h

theorem defRel2 (hE : EnvWF E) (hN : NFASigs ζ) (hR : IndRulesValid E) :
    DefRelP2 E (𝟙 E.as) :=
  defRelP2 hE hN hR ζ.length E (𝟙 E.as) le_rfl

/-- The fundamental lemma over `E`. -/
theorem fundE2 (hE : EnvWF E) (hN : NFASigs ζ) (hR : IndRulesValid E) {n : Nat}
    {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n} (d : E[Γ] ⊢ e₁ ≡ e₂ : t) {m : Nat} (Δ : Ctx ζ 0 0 m)
    (σ σ' : Subst ζ 0 n m) (hs : SemSubEq2 E Δ Γ σ σ') :
    VOut2 E Δ (t.subst σ) (t.subst σ') (e₁.subst σ) (e₂.subst σ') := by
  have hid : (𝟙 E.as : E.as ⟶ E.as).sigs = 𝟙 ζ := rfl
  have h := fundB2 hE hN hR.toIndRecrValid (𝟙 E.as) (defRel2 hE hN hR)
    (hR.fieldTyRel _ (defRel2 hE hN hR)) d Δ σ σ'
    (by rw [hid, ctx_map_refl]; exact hs)
  simpa only [hid, expr_map_refl] using h

/-- The identity substitution of a well-formed context is related to itself. -/
theorem SemSubEq2.id (hE : EnvWF E) (hN : NFASigs ζ) (hR : IndRulesValid E) {n : Nat}
    {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) : SemSubEq2 E Γ Γ Subst.id Subst.id := by
  induction hΓ with
  | nil => exact ⟨.nil, fun v => v.elim0⟩
  | @snoc n Γ A hΓ' hA ih =>
    obtain ⟨u, hu⟩ := hA
    have hT := fundE2 hE hN hR hu Γ _ _ ih
    simp only [Expr.subst] at hT
    obtain ⟨hd, hU, _⟩ := VOut2.sort_inv hE ih.1 hT
    have hl := ih.lift hE hd hU
    simpa using hl

/-- At the identity substitution: `≡` terms of a well-formed context are related. -/
theorem fundId2 (hE : EnvWF E) (hN : NFASigs ζ) (hR : IndRulesValid E) {n : Nat}
    {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {e₁ e₂ t : Expr ζ 0 n} (d : E[Γ] ⊢ e₁ ≡ e₂ : t) : VOut2 E Γ t t e₁ e₂ := by
  simpa using fundE2 hE hN hR d Γ _ _ (SemSubEq2.id hE hN hR hΓ)

end

end NaturalModel.Norm
