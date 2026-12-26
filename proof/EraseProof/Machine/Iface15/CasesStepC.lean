import EraseProof.Machine.Iface15.OracleR
import EraseProof.Machine.Iface11.CasesNatV
import EraseProof.Machine.Iface6.CasesNR

/-!
# The `Nat.casesOn` step under a premise on the erasability oracle

* `CasesOnOK`: what the step at `Nat.casesOn` asks of the fragment and the oracle: a property `G` of the
  context and the spine that every spine of the fragment has, that the η-expansion of a short spine
  keeps, and at which the oracle answers `false` on the three terms that the eraser builds
  (`Nat.beq x 0`, `Nat.sub x 1` and the successor branch);
* `CasesOnOK.of_R`: `CasesNatOracleMR` implies it when the spines of the fragment
  pass `SpineOK` in every context;
* `casesSatSpecI_nat`: the saturated `Nat.casesOn` spines; `stepsNR_cases_of_satC`: the recognized
  `casesOn` step under `FvClC` (the closure under application to a variable not asked at `Nat.casesOn`)
  and `CasesOnOK`.

Counterpart: the `tCase` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`); none for the
`.machine` encoding of `Nat.casesOn`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface15

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Iface11
  EraseProof.Machine.Iface14 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame StepsCases StepsCasesCase Machine

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- **The premise of the `Nat.casesOn` step on the fragment and the oracle.** Counterpart: none. -/
structure CasesOnOK (E : Metalean.Env ζ) (B : Binds ζ) (cfg : ErasureConfig)
    (decls : List ConstantInfo) (Q : Lean.Expr → Prop) : Prop where
  ex : ∃ G : (ℓ n : Nat) → MLCtx ζ ℓ n → List Level → List Lean.Expr → Prop,
    (∀ {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) us as, Q (mkAppN (.const ``Nat.casesOn us) as.toArray) →
      G ℓ n Δ us as) ∧
    (∀ {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {us : List Level} {as : List Lean.Expr} {x : FVarId},
      Δ.findF x = none → G ℓ n Δ us as →
      G ℓ (n + 1) (Δ.pushLam (some x)) us (as ++ [.fvar x])) ∧
    ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {ps : PureState},
      Steps.CtxOK E B lps Γ Δ cfg tc ps →
      ∀ (x : FVarId), Δ.findF x = none → Pure.findLocal tc.locals x = none →
      ∀ (us : List Level) (as : List Lean.Expr), G lps.length n Δ us as →
      (∀ s, as[3]? = some s → (∃ nm A b bi, s = .lam nm A b bi) ∨ ∃ y, s = .fvar y) →
      ∀ t, TrM E B lps Γ Δ (mkAppN (.const ``Nat.casesOn us) as.toArray) t → (∃ T, E[Γ] ⊢ t : T) →
      ∀ T ∈ [mkAppN (.const ``Nat.beq List.nil) (List.toArray [.fvar x, .lit (.natVal 0)]),
          mkAppN (.const ``Nat.sub List.nil) (List.toArray [.fvar x, .lit (.natVal 1)])] ++
          (as[3]?.toList.map fun s => Lean.Expr.app s
            (mkAppN (.const ``Nat.sub List.nil) (List.toArray [.fvar x, .lit (.natVal 1)]))),
        ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel
          (⟨x, `n, .const ``Nat List.nil, none⟩ :: tc.locals) T = .ok b → b = false

/-- **The member with the old closure implies `CasesOnOK`** (`G` is "the spine is in the
fragment"). Counterpart: none. -/
theorem CasesOnOK.of_W (hcl : FvCl Q) (hO : CasesNatOracleMW E B cfg decls Q) :
    CasesOnOK E B cfg decls Q where
  ex := ⟨fun _ _ _ us as => Q (mkAppN (.const ``Nat.casesOn us) as.toArray), fun _ _ _ h => h,
    fun {_ _ _ us as x} hx h => fvapp_toI (c := ``Nat.casesOn)
      (fun f x hf hq => hcl.head f x _ us hf (by decide) hq) hx h,
    fun hctx x _ hx us as hq _ _ _ _ T hT b hb => hO.oracle hctx x hx us as hq T hT b hb⟩

/-- **The restricted member implies `CasesOnOK`** at a fragment whose `Nat.casesOn` spines pass the
check in every context. Counterpart: none. -/
theorem CasesOnOK.of_R
    (hQ : ∀ {ℓ n : Nat} (Δ : MLCtx ζ ℓ n) us as, Q (mkAppN (.const ``Nat.casesOn us) as.toArray) →
      SpineOK decls Δ us as)
    (hO : CasesNatOracleMR E B cfg decls) : CasesOnOK E B cfg decls Q where
  ex := ⟨fun _ _ Δ us as => SpineOK decls Δ us as, hQ, fun hx h => h.eta hx,
    fun hctx x hx _ us as hq hs t he ht T hT b hb => hO.oracle hctx x hx us as hq hs t he ht T hT b hb⟩

/-- The invariant of the η-expansion of a `Nat.casesOn` spine: `G`, the arguments in the fragment, the
successor alternative a λ or a free variable without `Int.casesOn`. Counterpart: none. -/
def NatInv (cfg : ErasureConfig) (Q : Lean.Expr → Prop)
    (G : (ℓ n : Nat) → MLCtx ζ ℓ n → List Level → List Lean.Expr → Prop) (ℓ n : Nat)
    (Δ : MLCtx ζ ℓ n) (us : List Level) (as : List Lean.Expr) : Prop :=
  G ℓ n Δ us as ∧ (∀ a ∈ as, Q a) ∧ ∀ s, as[3]? = some s →
    ((∃ nm A b bi, s = .lam nm A b bi) ∨ ∃ y, s = .fvar y) ∧ FrameM.MachineFreeM cfg s

/-- The invariant is kept by the η-expansion. Counterpart: none. -/
theorem NatInv.eta {G : (ℓ n : Nat) → MLCtx ζ ℓ n → List Level → List Lean.Expr → Prop}
    (hQfv : ∀ x, Q (.fvar x))
    (hG : ∀ {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {us : List Level} {as : List Lean.Expr} {x : FVarId},
      Δ.findF x = none → G ℓ n Δ us as →
      G ℓ (n + 1) (Δ.pushLam (some x)) us (as ++ [.fvar x]))
    {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {us : List Level} {as : List Lean.Expr} {x : FVarId}
    (hx : Δ.findF x = none) (h : NatInv cfg Q G ℓ n Δ us as) :
    NatInv cfg Q G ℓ (n + 1) (Δ.pushLam (some x)) us (as ++ [.fvar x]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hG hx h1, fun a ha => ?_, fun s hs => ?_⟩
  · rcases List.mem_append.1 ha with ha | ha
    · exact h2 a ha
    · rw [List.mem_singleton.1 ha]; exact hQfv x
  · rcases Nat.lt_or_ge 3 as.length with hl | hl
    · rw [List.getElem?_append_left hl] at hs
      exact h3 s hs
    · rw [List.getElem?_append_right hl] at hs
      have hm := List.mem_of_getElem? hs
      rw [List.mem_singleton.1 hm]
      exact ⟨.inr ⟨x, rfl⟩, trivial⟩

variable {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- **The saturated `Nat.casesOn` spines at the invariant** (`casesSatSpecNR_ofNV` at `Nat.casesOn`, the
fragment asked at the arguments only). Counterpart: the `tCase` case of MetaRocq's `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem casesSatSpecI_nat (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRN : ∀ st fv, R st fv → NatR st fv)
    (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B) (hinj : KernameInj decls)
    (hmach : cfg.nat = .machine) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
    {G : (ℓ n : Nat) → MLCtx ζ ℓ n → List Level → List Lean.Expr → Prop}
    (hO : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {ps : PureState},
      Steps.CtxOK E B lps Γ Δ cfg tc ps →
      ∀ (x : FVarId), Δ.findF x = none → Pure.findLocal tc.locals x = none →
      ∀ (us : List Level) (as : List Lean.Expr), G lps.length n Δ us as →
      (∀ s, as[3]? = some s → (∃ nm A b bi, s = .lam nm A b bi) ∨ ∃ y, s = .fvar y) →
      ∀ t, TrM E B lps Γ Δ (mkAppN (.const ``Nat.casesOn us) as.toArray) t → (∃ T, E[Γ] ⊢ t : T) →
      ∀ T ∈ [mkAppN (.const ``Nat.beq List.nil) (List.toArray [.fvar x, .lit (.natVal 0)]),
          mkAppN (.const ``Nat.sub List.nil) (List.toArray [.fvar x, .lit (.natVal 1)])] ++
          (as[3]?.toList.map fun s => Lean.Expr.app s
            (mkAppN (.const ``Nat.sub List.nil) (List.toArray [.fvar x, .lit (.natVal 1)]))),
        ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel
          (⟨x, `n, .const ``Nat List.nil, none⟩ :: tc.locals) T = .ok b → b = false)
    {j : Nat} (ih : ∀ m ≤ j, ∀ e, ExprSpecNR E B view cfg decls R Q m e)
    {ci : CasesInfo} (hci : casesInfo? decls ``Nat.casesOn = some ci) :
    CasesSatSpecI E B view cfg decls (NatInv cfg Q G) R j ``Nat.casesOn ci := by
  intro lps n Γ Δ us as t st tc ps r st' ps' hctx hq hfu hok hR he ht hsat hrun
  obtain ⟨hI, hXb, hXs⟩ := hRN _ _ hR
  obtain ⟨iv, cd, hiv, hd, hdn, -, har, hdp⟩ := casesInfo?_eval (view := view) (cfg := cfg) hci
  by_cases hlp : cd.levelParams.length = iv.levelParams.length
  · exact casesSatN_box hG hci hd hiv hlp hctx hok he ht hsat hrun
  have hmlt : casesMajor iv < as.length := by simp only [casesArity] at har; omega
  cases hTL : Pure.typeLevel ⟨decls⟩ oracleFuel tc.locals (as[casesMajor iv]'hmlt) with
  | error err =>
    exfalso
    have hdisc : as.toArray[ci.discrPos]? = some (as[casesMajor iv]'hmlt) := by
      rw [hdp]; simp
    cases j with
    | zero => rw [visitCases] at hrun; cases hrun
    | succ j =>
    rw [visitCases, TravFrame.runPure_bind, StepsCases.getOrFail_run hdisc, Steps.ok_bind'] at hrun
    dsimp only at hrun
    rw [TravFrame.runPure_bind,
      StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hiv),
      Steps.ok_bind'] at hrun
    dsimp only at hrun
    rw [TravFrame.runPure_bind, hdn,
      StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hd),
      Steps.ok_bind'] at hrun
    dsimp only at hrun
    simp only [show (cd.levelParams.length == iv.levelParams.length) = false by simpa using hlp,
      Bool.false_eq_true, ↓reduceIte] at hrun
    rw [TravFrame.runPure_read_bind, TravFrame.runPure_read_bind, TravFrame.runPure_bind,
      TravFrame.runPure_liftM, TravFrame.typeLevel_run, hTL] at hrun
    obtain ⟨_, h, -⟩ := OracleWhnf.ok_of_bind hrun
    cases h
  | «ok» u =>
    have hu : ∀ m, as[casesMajor iv]? = some m →
        Pure.typeLevel ⟨decls⟩ oracleFuel tc.locals m = .ok u := fun m hm => by
      rw [List.getElem?_eq_getElem hmlt] at hm
      cases hm
      exact hTL
    obtain ⟨⟨T₀, hc₀, hT₀⟩, -⟩ := casesInfo?_spec hci
    have hname : iv.name = ci.indName := (findDecl_eq_some hiv).2
    have hN : iv.name = ``Nat := by
      rw [hname, hT₀]
      exact ((Name.str.inj hc₀).1).symm
    have hivN : findDecl decls ``Nat = some (.inductInfo iv) := by rw [← hN, hname]; exact hiv
    obtain ⟨hg, hqA, hs3⟩ := hq
    have hor := fun x hx hxl => hO hctx x hx hxl us as hg (fun s hs => (hs3 s hs).1) t he ht
    exact casesSatNR_caseNatV hG hRk ih hci hd hiv hlp hu hctx hqA hfu hok hR
      hI hinj he ht hsat
      hmach hN (hNE.natInd iv hivN) (fun s hs => (hs3 s hs).1) (fun s hs => (hs3 s hs).2) hD hbd hXb hXs
      hNE.ops (fun x hxΔ hx T hT b hb => by
        rcases List.mem_append.1 hT with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl
          · exact hor x hxΔ hx _ (by simp) b hb
          · exact hor x hxΔ hx _ (by simp) b hb
          · exact isErasable_fvar_natCase hG hD hNv x tc.locals b hb
          · exact isErasable_lit_natCase hG hD hNv hctx _ 0 b hb
          · exact isErasable_lit_natCase hG hD hNv hctx _ 1 b hb
        · exact hor x hxΔ hx _ (List.mem_append_right _ h) b hb) hrun

/-- **The recognized `casesOn` step under `FvClC` and `CasesOnOK`**. At `Nat.casesOn`
the fragment is asked at the spine at hand and at its arguments,
not at the η-extended spines. Counterpart: the `tCase` case of MetaRocq's `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem stepsNR_cases_of_satC (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRN : ∀ st fv, R st fv → NatR st fv) (hF : FragLAM Q) (hQfv : ∀ x, Q (.fvar x))
    (hcl : FvClC Q) (hC : FragCasesNV cfg Q) (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B)
    (hO : CasesOnOK E B cfg decls Q) (hinj : KernameInj decls)
    (hmach : cfg.nat = .machine) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {ci : CasesInfo}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hc : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = some ci) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  by_cases hN : c = ``Nat.casesOn
  · subst hN
    obtain ⟨G, hstart, heta, hor⟩ := hO.ex
    exact casesNPR_step_of_satI (I := NatInv cfg Q G) hG (NatInv.eta hQfv heta) hc hci
      (fun Δ hq => ⟨hstart Δ us _ hq, args_of_fragLAM hF hq, fun s hs =>
        ⟨hC.natLamV us _ hq s hs, hC.natMF us _ hq s hs⟩⟩)
      (fun j hj => casesSatSpecI_nat hG hRk hRN hNE hNv hinj hmach hD hbd hor
        (fun m hm => ih.expr m (by omega)) hci)
  · refine casesNPR_step_of_sat hG (fun f x hf hq => hcl.head f x c us hf ?_ hN hq) hc hci
      (fun j hj => hsat_of_ofNV hG hRk hRN hF hcl hC hNE hNv (fun h => absurd h hN) hinj hmach hD hbd
        ih hci j hj)
    obtain ⟨⟨T₀, hc₀, -⟩, -⟩ := casesInfo?_spec hci
    rw [hc₀]
    exact fun h => absurd (Name.str.inj h).2 (by decide)

end

end EraseProof.Machine.Iface15
