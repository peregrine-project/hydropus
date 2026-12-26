import EraseProof.Machine.Iface4.AppN
import EraseProof.Machine.Trav.M.NatSucc

/-!
# `visitConst` on a registered constant

`visitConst_regN`: from a state with the invariant `StateOKMX`, `visitConst` on a constant that is
already registered returns the λ□ constant and does not change the state. The `Nat.succ` step uses
it at `Nat.add`, since `Nat.succ a` erases to an application of `Nat.add` under `nat := .machine`.

Counterpart: the `tConst` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- **`visitConst` on a registered constant over `StateOKMX`**: it returns the registered λ□
constant without changing the state.
Counterpart: the `tConst` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem visitConst_regN {j : Nat} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState}
    {r : LBTerm} {c : Name} {us : List Level} {kn : Kername}
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (hfx : (tc.fixvars.bind fun m => m[c]?) = none) (hreg : st.constants[c]? = some kn)
    (hkn : c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec)
    (hrun : (visitConst (m := PureM) j (.const c us)).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    r = .const (toKername c) ∧ st' = st ∧ ps' = ps ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st.gdecls r := by
  cases j with
  | zero => rw [visitConst] at hrun; cases hrun
  | succ i =>
  rw [visitConst] at hrun
  rw [runPure_read_bind] at hrun
  rw [hfx] at hrun
  dsimp only at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨kn₁, st₁⟩, ps₁⟩, hk, hrun⟩ := OracleWhnf.ok_of_bind hrun
  cases hrun
  cases i with
  | zero => rw [get_constant_kername] at hk; cases hk
  | succ h =>
  obtain ⟨hcase, -⟩ := get_constant_kername_ok hk
  rcases hcase with ⟨hreg', rfl, rfl⟩ | ⟨hnew, -⟩
  · obtain ⟨rfl, hdeps⟩ := StateOKMX.kername hok hreg' hkn
    exact ⟨rfl, rfl, rfl, hdeps⟩
  · rw [hreg] at hnew
    cases hnew

/-- **`visitConstructor` at `Nat.succ a` over `StateOKMX`, `Nat.add` registered**
(`visitConstructorM_succI` at the corrected relation, without the scope): from the specification
at the fuels up to `j` of the terms of `Q`, on an argument of `Q` with a typed translation and
the literal `1` of `Q` that is not erasable, the run erases `Nat.succ a` to
`Nat.add a' (primN 1)`, keeps `StateOKMX`, extends the λ□ environment and does not decrease the
counter. Counterpart: none. -/
theorem visitConstructorN_succ (hG : CoreEnvM E B P decls view cfg) {j : Nat}
    (ih : ∀ m ≤ j, ∀ e, Q e → ExprSpecN E B view cfg decls m e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {us : List Level} {cv : ConstructorVal} {a : Lean.Expr} {kn : Kername}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hm : cfg.nat = .machine)
    (hc0 : findDecl decls ``Nat.succ = some (.ctorInfo cv))
    (ha : Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hl : Q (.lit (.natVal 1)) ∧
      ∃ l', TrM E B lps Γ Δ (.lit (.natVal 1)) l' ∧ ∃ A, E[Γ] ⊢ l' : A)
    (hnE : ¬ ErasableS E B lps Γ Δ (.lit (.natVal 1)))
    (hregA : st.constants[``Nat.add]? = some kn)
    (hfx : (tc.fixvars.bind fun m => m[``Nat.add]?) = none)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (hrun : (visitConstructor (m := PureM) (j + 1) ``Nat.succ (List.cons a List.nil).toArray).runPure
      st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ
        (mkAppN (.const ``Nat.succ us) (List.cons a List.nil).toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next ∧ closedn 0 r = true := by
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
      register_inductive_okX hG.prog hG.wf hG.sub hok rfl hirr hph' hG.bn hiv' hreg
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
      obtain ⟨rfl, rfl, rfl, hd1⟩ := visitConst_regN hok₁ hfx hreg₁ (by decide) hc1
      have hA : #[(List.cons a List.nil).toArray[0]!, Lean.Expr.lit (.natVal 1)] =
          (List.cons a (List.cons (Lean.Expr.lit (.natVal 1)) List.nil)).toArray := rfl
      rw [hA, visitAppArgs, ← Array.foldlM_toList, List.toList_toArray] at hrA
      obtain ⟨hqa, a₀, hta, A₀, hA₀⟩ := ha
      obtain ⟨hql, l₀, htl, L₀, hL₀⟩ := hl
      obtain ⟨as', hF, rfl, hdeps, hok', hx', hn'⟩ := visitAppArgs_loopNN
        (List.cons a (List.cons (Lean.Expr.lit (.natVal 1)) List.nil))
        (fun b hb => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact ih i (by omega) _ hqa (lps := lps) (Γ := Γ) (Δ := Δ) (tc := tc)
          · exact ih i (by omega) _ hql (lps := lps) (Γ := Γ) (Δ := Δ) (tc := tc))
        (fun b hb => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact ⟨a₀, hta, A₀, hA₀⟩
          · exact ⟨l₀, htl, L₀, hL₀⟩) hctx hok₁ hd1 hrA
      match as', hF, hdeps with
      | List.cons a' (List.cons l' List.nil), .cons hera (.cons herl .nil), hdeps =>
        have hl' : l' = primN 1 := by
          rcases ErasesM.lit_inv herl.toM with ⟨-, hb⟩ | ⟨-, h⟩ | ⟨hk, -⟩ | h
          · exact absurd hb hnE
          · exact h
          · exact absurd hk (by decide)
          · rw [h]; rfl
        subst hl'
        refine ⟨.natSucc hera, hdeps, hok', LenvExt.trans hext₁ hx', hn', ?_⟩
        have := ErasesM.closed hta hera.toM
        rw [countP_none hctx.nobv] at this
        simp [mkApps, closedn, this, AsmNat.primN]
    all_goals first
      | exact absurd rfl ‹``Nat.succ = ``Nat.succ → False›
      | (rw [hm] at *; cases ‹Config.Nat.machine = _›)
  | _ => dsimp only at hrun; cases hrun

end

end EraseProof.Machine.Iface4
