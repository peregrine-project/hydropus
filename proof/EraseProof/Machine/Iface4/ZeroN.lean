import EraseProof.Machine.Iface4.StateXReg
import EraseProof.Machine.Trav.M.NatZero

/-!
# The `Nat.zero` constructor step over `StateOKMX`

`visitConstructor_run` describes a run of `visitConstructor` from a state with the invariant
`StateOKMX`: it registers the block of the inductive type (`register_inductive_okX`) and then
builds the term. `visitConstructorN_zero`: at `Nat.zero` under `nat := .machine`, the run keeps
`StateOKMX` and returns the literal `primN 0` (`ErasesMR.natZero`).

Counterpart: none (the machine encoding of `Nat`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **`visitConstructor` at `Nat.zero` over `StateOKMX`**: under
`nat := .machine` it registers `Nat`'s block, keeps `StateOKMX`, and returns `primN 0`.
Counterpart: none. -/
theorem visitConstructorN_zero (hG : CoreEnvM E B P decls view cfg) {j : Nat}
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {us : List Level} {cv : ConstructorVal}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hm : cfg.nat = .machine)
    (hc0 : findDecl decls ``Nat.zero = some (.ctorInfo cv))
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (hrun : (visitConstructor (m := PureM) (j + 1) ``Nat.zero (List.nil : List Lean.Expr).toArray).runPure
      st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ
        (mkAppN (.const ``Nat.zero us) (List.nil : List Lean.Expr).toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next ∧ closedn 0 r = true := by
  rw [visitConstructor, runPure_bind] at hrun
  obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, hc0i, hrun⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨hfc, h1, h2⟩ := getConst_run hc0i
  subst st₁ ps₁
  rw [show findConst decls ``Nat.zero = findDecl decls ``Nat.zero from rfl, hc0] at hfc
  cases hfc
  dsimp only at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, hc0i, hrun⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨hfi, h1, h2⟩ := getConst_run hc0i
  subst st₁ ps₁
  cases ci with
  | inductInfo iv =>
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨rr, st₁⟩, ps₁⟩, hreg, hrun⟩ := OracleWhnf.ok_of_bind hrun
    have h1 : ps₁ = ps := KeepsPS.register_inductive iv _ _ _ _ _ _ hreg
    subst ps₁
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨mask, st₂⟩, ps₂⟩, hmask, hrun⟩ := OracleWhnf.ok_of_bind hrun
    obtain ⟨hmk, h1, h2⟩ := getOrFail_run hmask
    subst st₂ ps₂
    dsimp only at hrun
    rw [runPure_bind, isExtern_runPure, ok_bind'] at hrun
    dsimp only at hrun
    rw [runPure_read_bind] at hrun
    have hmem : ConstantInfo.ctorInfo cv ∈ decls := (findDecl_eq_some hc0).1
    have hcn : cv.name = ``Nat.zero := (findDecl_eq_some hc0).2
    have hph := hG.phase _ hmem
    have hne : (view.isExtern ``Nat.zero && tc.config.1 == .preferAxiom) = false := by
      rw [hctx.config]
      cases hcfg : cfg.1 with
      | preferAxiom =>
        have := hph.2 hcfg
        rw [hcn] at this
        simp [this]
      | _ => cases view.isExtern ``Nat.zero <;> rfl
    rw [hne, ite_eq_right Bool.false_ne_true, runPure_read_bind, hctx.config] at hrun
    have hiv : findDecl (evalEnvOf view cfg decls).decls cv.induct = some (.inductInfo iv) := hfi
    have hname : iv.name = cv.induct := (findDecl_eq_some hiv).2
    have hirr : tc.config.remove_irrel_constr_args = false := by
      rw [hctx.config]; exact hG.irr iv ⟨_, (findDecl_eq_some hiv).1, rfl⟩
    have hph' : ∀ ci ∈ (evalEnvOf view cfg decls).decls,
        PhaseIDecl (⟨decls, view⟩ : PureCtx).view tc.config (evalEnvOf view cfg decls).decls ci := by
      rw [hctx.config]; exact hG.phase
    have hiv' : findDecl (evalEnvOf view cfg decls).decls iv.name = some (.inductInfo iv) := by
      rw [hname]; exact hiv
    obtain ⟨hok₁, hext₁, hcst₁, hiid, hkm⟩ :=
      register_inductive_okX hG.prog hG.wf hG.sub hok rfl hirr hph' hG.bn hiv' hreg
    have hreg₁ := register_inductive_mem hG.prog hG.sub rfl hirr hph' hiv' hreg
    rw [hname] at hiid hreg₁
    obtain ⟨hcpos, -⟩ := SimInd.ctor_block hG.prog hG.sub hc0 hiv
    have hmask' : mask = Array.replicate cv.numFields .keep := by
      have := hkm.2 cv.cidx _ cv hcpos hc0
      rw [hmk] at this
      cases this; rfl
    split at hrun
    · simp only [List.size_toArray, List.length_nil, beq_self_eq_true, ↓reduceIte] at hrun
      cases j with
      | zero => rw [visitLiteral] at hrun; cases hrun
      | succ g =>
        obtain ⟨rfl, rfl, rfl⟩ := visitLiteral_small_run (hctx.config ▸ hm) (by decide) hrun
        exact ⟨.natZero, .prim, hok₁, hext₁, Nat.le_refl _, rfl⟩
    all_goals first
      | exact absurd ‹(``Nat.zero : Name) = ``Nat.succ› (by decide)
      | exact absurd rfl ‹_ = _ → False›
      | (rw [hm] at *; cases ‹Config.Nat.machine = _›)
  | _ => dsimp only at hrun; cases hrun

end

end EraseProof.Machine.Iface4
