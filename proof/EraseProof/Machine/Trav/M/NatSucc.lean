import EraseProof.Machine.Trav.M.NatZero
import EraseProof.Machine.Trav.M.Reg
import Pipeline.Spec.RiskInv

/-!
# The `Nat.succ` constructor run at `.machine`, `Nat.add` registered (toward T7)

`visitConstructorM_succ`: `visitConstructor` at `Nat.succ a` under `nat := .machine`, from a
state in which `Nat.add` is registered (as after `declareNatMachineDeps`): `Nat`'s block is
registered, `visitConst` returns the λ□ constant `Nat.add` (`visitConstM_reg`), and
`visitAppArgs` erases `a` (induction hypothesis) and the literal `1`, which is not erasable and
erases to `primN 1` (`ErasesM.lit_inv`); the result erases `Nat.succ a` (`ErasesM.natSucc`). The
registration premise is an invariant of the traversal; the `.machine` induction
does not carry it yet.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {I : ErasureState → Prop}
  {X : Name → Prop}

/-- **`visitConstructor` at `Nat.succ a`, `Nat.add` registered.** -/
theorem visitConstructorM_succI (hG : CoreEnvM E B P decls view cfg) {j : Nat}
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : StepIHMI E B view cfg decls I X Q j)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {us : List Level} {cv : ConstructorVal} {a : Lean.Expr} {kn : Kername}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S) (hm : cfg.nat = .machine)
    (hc0 : findDecl decls ``Nat.succ = some (.ctorInfo cv))
    (ha : (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧
      ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hl : Q (.lit (.natVal 1)) ∧
      ∃ l', TrM E B lps Γ Δ (.lit (.natVal 1)) l' ∧ ∃ A, E[Γ] ⊢ l' : A)
    (hnE : ¬ ErasableS E B lps Γ Δ (.lit (.natVal 1)))
    (hregA : st.constants[``Nat.add]? = some kn)
    (hfx : (tc.fixvars.bind fun m => m[``Nat.add]?) = none)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hI : I st) (hfX : FixFree X tc)
    (hrun : (visitConstructor (m := PureM) (j + 1) ``Nat.succ (List.cons a List.nil).toArray).runPure
      st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ
        (mkAppN (.const ``Nat.succ us) (List.cons a List.nil).toArray) r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' ∧ closedn 0 r = true := by
  rw [visitConstructor, runPure_bind] at hrun
  obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, hc0i, hrun⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨hfc, h1, h2⟩ := getConst_run hc0i
  subst st₁ ps₁
  rw [show findConst decls ``Nat.succ = findDecl decls ``Nat.succ from rfl, hc0] at hfc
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
    have hcn : cv.name = ``Nat.succ := (findDecl_eq_some hc0).2
    have hph := hG.phase _ hmem
    have hne : (view.isExtern ``Nat.succ && tc.config.1 == .preferAxiom) = false := by
      rw [hctx.config]
      cases hcfg : cfg.1 with
      | preferAxiom =>
        have := hph.2 hcfg
        rw [hcn] at this
        simp [this]
      | _ => cases view.isExtern ``Nat.succ <;> rfl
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
      register_inductive_okM hG.prog hG.wf hG.sub hok rfl hirr hph' hG.bn hiv' hreg
    have hreg₁ := register_inductive_mem hG.prog hG.sub rfl hirr hph' hiv' hreg
    rw [hname] at hiid hreg₁
    obtain ⟨hcpos, -⟩ := SimInd.ctor_block hG.prog hG.sub hc0 hiv
    have hmask' : mask = Array.replicate cv.numFields .keep := by
      have := hkm.2 cv.cidx _ cv hcpos hc0
      rw [hmk] at this
      cases this; rfl
    split at hrun
    · exact absurd ‹(``Nat.succ : Name) = ``Nat.zero› (by decide)
    · simp only [List.size_toArray, List.length_singleton, beq_self_eq_true, ↓reduceIte] at hrun
      cases j with
      | zero =>
        rw [runPure_bind] at hrun
        obtain ⟨⟨⟨r1, st₂⟩, ps₂⟩, hc1, -⟩ := OracleWhnf.ok_of_bind hrun
        rw [visitConst] at hc1; cases hc1
      | succ i =>
      rw [runPure_bind] at hrun
      obtain ⟨⟨⟨r1, st₂⟩, ps₂⟩, hc1, hrA⟩ := OracleWhnf.ok_of_bind hrun
      dsimp only at hrA
      have hreg₁ : st₁.constants[``Nat.add]? = some kn := by rw [hcst₁]; exact hregA
      obtain ⟨rfl, rfl, rfl, hd1⟩ := visitConstM_reg hok₁ hfx hreg₁ hc1
      have hA : #[(List.cons a List.nil).toArray[0]!, Lean.Expr.lit (.natVal 1)] =
          (List.cons a (List.cons (Lean.Expr.lit (.natVal 1)) List.nil)).toArray := rfl
      rw [hA] at hrA
      obtain ⟨as', rfl, hlen, hers, hdeps, hgr⟩ := visitAppArgsM_listI hK
        (fun e => ih.expr i (by omega) e) hctx hsc (fun b hb => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact ha
          · exact ⟨fun d ls h => h.elim, hl⟩) hok₁ (hK.congr hcst₁ hI) hfX hrA
      match as', hlen, hers, hdeps with
      | List.cons a' (List.cons l' List.nil), _, hers, hdeps =>
        have hera : ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ a a' := hers 0 a a' rfl rfl
        have herl := hers 1 _ l' rfl rfl
        have hl' : l' = primN 1 := by
          rcases ErasesM.lit_inv herl with ⟨-, hb⟩ | ⟨-, h⟩ | ⟨hk, -⟩ | h
          · exact absurd hb hnE
          · exact h
          · exact absurd hk (by decide)
          · rw [h]; rfl
        subst hl'
        refine ⟨.natSucc hera, ?_, GrowsM.trans ⟨hok₁, hext₁, Nat.le_refl _, ?_⟩ hgr, ?_⟩
        · exact depsM_mkApps_intro (ErasesDepsM.ext hgr.ext hd1) hdeps
        · intro c' kn' h1 h2
          rw [hcst₁, h1] at h2
          cases h2
        · obtain ⟨-, -, a₀, hta, -⟩ := ha
          have := ErasesM.closed hta hera
          rw [countP_none hctx.nobv] at this
          simp [mkApps, closedn, this, AsmNat.primN]
    all_goals first
      | exact absurd rfl ‹``Nat.succ = ``Nat.succ → False›
      | (rw [hm] at *; cases ‹Config.Nat.machine = _›)
  | _ => dsimp only at hrun; cases hrun

theorem visitConstructorM_succ (hG : CoreEnvM E B P decls view cfg) {j : Nat}
    (ih : StepIHM E B view cfg decls Q j)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {us : List Level} {cv : ConstructorVal} {a : Lean.Expr} {kn : Kername}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S) (hm : cfg.nat = .machine)
    (hc0 : findDecl decls ``Nat.succ = some (.ctorInfo cv))
    (ha : (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧
      ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hl : Q (.lit (.natVal 1)) ∧
      ∃ l', TrM E B lps Γ Δ (.lit (.natVal 1)) l' ∧ ∃ A, E[Γ] ⊢ l' : A)
    (hnE : ¬ ErasableS E B lps Γ Δ (.lit (.natVal 1)))
    (hregA : st.constants[``Nat.add]? = some kn)
    (hfx : (tc.fixvars.bind fun m => m[``Nat.add]?) = none)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (hrun : (visitConstructor (m := PureM) (j + 1) ``Nat.succ (List.cons a List.nil).toArray).runPure
      st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ
        (mkAppN (.const ``Nat.succ us) (List.cons a List.nil).toArray) r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' ∧ closedn 0 r = true :=
  visitConstructorM_succI (I := fun _ => True) (X := fun _ => False) hG keepI_true ih.toI hctx (ScopeOK.toX hsc) hm hc0
    ha hl hnE hregA hfx hok trivial (fixFree_false _) hrun

end

end EraseProof.Machine.Trav.M
