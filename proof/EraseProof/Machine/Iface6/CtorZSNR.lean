import EraseProof.Machine.Iface6.NatRA
import EraseProof.Machine.Iface4.ZeroSpineN
import EraseProof.Machine.Iface4.SuccSpineN

/-!
# The constructor steps at `Nat.zero`, at `Nat.succ` and at the other constructors

Under `nat := .machine` the constructors of `Nat` erase to machine terms and not to λ□
constructors, so they have their own steps. The induction hypothesis is `ExprSpecNR`.

* `exprSpecNR_natZero`: `visitExpr` on a spine with head `Nat.zero`. It uses no induction
  hypothesis.
* `visitConstructorNR_succ`: `visitConstructor` at `Nat.succ a`. It assumes that `Nat.add` is
  registered and is no fix variable.
* `exprSpecNR_ctorH`: `visitExpr` on a spine whose head is a constructor other than these two.

Counterpart: none for the machine encoding of `Nat`; for the other constructors the `tConstruct`
case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps StateLemmas TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- **The `Nat.zero` step at the restricted hypothesis**, from `visitAppN_natZero`, which uses
no induction hypothesis. Counterpart: none. -/
theorem exprSpecNR_natZero (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) (hm : cfg.nat = .machine)
    (hz0 : ∀ cv, findDecl decls ``Nat.zero = some (.ctorInfo cv) → cv.numParams + cv.numFields = 0)
    {fuel : Nat} {e : Lean.Expr} {us : List Level} {k : Nat}
    (hfn : e.getAppFn = .const ``Nat.zero us) (hci : casesInfo? decls ``Nat.zero = none)
    (hca : ctorArity? decls ``Nat.zero = some k) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  intro lps n Γ Δ tc t hq _ he ht st ps r st' ps' hctx hok _ hrun
  cases e with
  | app f a =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    exact visitAppN_natZero hG hQfv hQapp hm hz0 rfl hfn hci hca hctx hq hok he ht hor hrun
  | const c' us' =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    exact visitAppN_natZero hG hQfv hQapp hm hz0 rfl hfn hci hca hctx hq hok he ht hor hrun
  | _ => simp [Lean.Expr.getAppFn] at hfn

/-- **`visitConstructor` at `Nat.succ` at the restricted hypothesis**: the
argument and the literal `1` are visited from the state after `register_inductive`, whose predicate
`hRk` keeps; the literal has no constant occurrence. Counterpart: none. -/
theorem visitConstructorNR_succ (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv) {j : Nat}
    (ih : ∀ m ≤ j, ∀ e, ExprSpecNR E B view cfg decls R Q m e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {us : List Level} {cv : ConstructorVal} {a : Lean.Expr} {kn : Kername}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hm : cfg.nat = .machine)
    (hc0 : findDecl decls ``Nat.succ = some (.ctorInfo cv))
    (ha : Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A) (hfa : FixUs tc lps a)
    (hl : Q (.lit (.natVal 1)) ∧
      ∃ l', TrM E B lps Γ Δ (.lit (.natVal 1)) l' ∧ ∃ A, E[Γ] ⊢ l' : A)
    (hnE : ¬ ErasableS E B lps Γ Δ (.lit (.natVal 1)))
    (hregA : st.constants[``Nat.add]? = some kn)
    (hfx : (tc.fixvars.bind fun m => m[``Nat.add]?) = none)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars)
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
      obtain ⟨as', hF, rfl, hdeps, hok', hx', hn'⟩ := visitAppArgs_loopNR hRk
        (List.cons a (List.cons (Lean.Expr.lit (.natVal 1)) List.nil))
        (fun b _ => ih i (by omega) b)
        (fun b hb => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact ⟨hqa, hfa⟩
          · exact ⟨hql, fun _ _ _ ho _ => by simp [OccursAt] at ho⟩)
        (fun b hb => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact ⟨a₀, hta, A₀, hA₀⟩
          · exact ⟨l₀, htl, L₀, hL₀⟩) hctx hok₁
        (hRk _ _ _ hok hok₁ hext₁ hR) hd1 hrA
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

/-- **`visitApp` on a saturated `Nat.succ` spine at the restricted hypothesis**
(`visitAppN_natSucc`). Counterpart: none. -/
theorem visitAppNR_natSucc (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hm : cfg.nat = .machine)
    (hs1 : ∀ cv, findDecl decls ``Nat.succ = some (.ctorInfo cv) → cv.numParams + cv.numFields = 1)
    {fuel : Nat} (ih : ∀ m ≤ fuel, ∀ e, ExprSpecNR E B view cfg decls R Q m e)
    {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (hcz : c = ``Nat.succ) (hsat1 : (Steps.spineArgs e).length = 1) (hfn : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hq : Q e) (hfu : FixUs tc lps e)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hl : Q (.lit (.natVal 1)) ∧
      ∃ l', TrM E B lps Γ Δ (.lit (.natVal 1)) l' ∧ ∃ A, E[Γ] ⊢ l' : A)
    (hnE : ¬ ErasableS E B lps Γ Δ (.lit (.natVal 1))) {kn : Kername}
    (hregA : st.constants[``Nat.add]? = some kn)
    (hfx : (tc.fixvars.bind fun m => m[``Nat.add]?) = none)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  obtain ⟨cv, hc, rfl⟩ : ∃ cv, findDecl decls c = some (.ctorInfo cv) ∧
      k = cv.numParams + cv.numFields := by
    unfold ctorArity? at hca
    split at hca
    · rename_i cv hcv
      cases hca
      exact ⟨cv, hcv, rfl⟩
    · cases hca
  -- the spine
  have hA : (e.withApp fun _ as => as) = (Steps.spineArgs e).toArray := by
    rw [← withApp_toList e, Array.toArray_toList]
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by rw [← hfn]; exact mkAppN_spine e
  have hQ : ∀ {Q : Lean.Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ Steps.spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, mkAppN_spine]; exact h)
  obtain ⟨-, hqA⟩ := hQ (Q := Q) hQapp hq
  obtain ⟨-, hfA⟩ := hQ (Q := FixUs tc lps) (fun _ _ h => FixUs.app h) hfu
  -- the constructor's block
  have hcP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hc
  obtain ⟨ι, η, s, k', o, hB, -, -, -, hord, -⟩ := hG.prog.lookup_ctor hcP
  have he' := he
  rw [← hsp] at he'
  obtain ⟨bs', hlenb, htr, hsat⟩ := TrM.special_inv hB rfl he'
  have htyped := ctor_args_typed hord hsat ht
  have hargs : ∀ a ∈ Steps.spineArgs e,
      Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A := by
    intro a ha
    refine ⟨hqA a ha, ?_⟩
    obtain ⟨i, hai⟩ := List.mem_iff_getElem?.1 ha
    have hi : i < bs'.length := by rw [← hlenb]; exact (List.getElem?_eq_some_iff.1 hai).1
    have hbi : bs'[i]? = some bs'[i] := List.getElem?_eq_getElem hi
    exact ⟨_, htr i a _ hai hbi, htyped _ (List.mem_of_getElem? hbi)⟩
  have hca' : ctorArity? decls c = some (cv.numParams + cv.numFields) := by
    unfold ctorArity?
    rw [show findConst decls c = findDecl decls c from rfl, hc]
  cases fuel with
  | zero => rw [visitApp] at hrun; cases hrun
  | succ f1 =>
  rw [visitApp] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne c us)
  cases f1 with
  | zero => rw [visitConstApp] at hrun; cases hrun
  | succ f2 =>
  rw [visitConstApp, withApp_eq] at hrun
  split at hrun
  swap
  · rename_i hne; exact absurd hfn (hne c us)
  rename_i c' us' hc'
  rw [hfn] at hc'
  cases hc'
  rw [runPure_bind, show (liftM (Backend.casesInfo? (m := PureM) c) :
      EraseT PureM (Option CasesInfo)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((casesInfo? decls c, st), ps) = _; rw [hci], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.ctorArity? (m := PureM) c) :
      EraseT PureM (Option Nat)).runPure st tc ⟨decls, view⟩ ps =
        .ok ((some (cv.numParams + cv.numFields), st), ps) by
    show Except.ok ((ctorArity? decls c, st), ps) = _; rw [hca'], ok_bind'] at hrun
  dsimp only at hrun
  subst hcz
  have hk := withAppEta_sat_run (ar := cv.numParams + cv.numFields) hfn
    (by rw [hsat1, hs1 cv hc]) hrun
  beta_reduce at hk
  obtain ⟨a, ha1⟩ : ∃ a, Steps.spineArgs e = [a] := by
    cases h : Steps.spineArgs e with
    | nil => rw [h] at hsat1; cases hsat1
    | cons a l =>
      cases l with
      | nil => exact ⟨a, rfl⟩
      | cons b l => rw [h] at hsat1; simp at hsat1
  rw [ha1] at hk hsp
  cases f2 with
  | zero => rw [visitConstructor] at hk; cases hk
  | succ g =>
  obtain ⟨her, hdeps, hok', hx', hn', -⟩ := visitConstructorNR_succ (us := us) hG hRk
    (j := g) (fun m hm => ih m (by omega)) hctx hm hc
    (hargs a (by rw [ha1]; exact List.mem_singleton_self a))
    (hfA a (by rw [ha1]; exact List.mem_singleton_self a)) hl hnE hregA hfx hok hR hk
  rw [hsp] at her
  exact ⟨her, hdeps, hok', hx', hn'⟩

/-- **The `Nat.succ` step at the restricted hypothesis**: a saturated `Nat.succ` spine of the
fragment (`hsucc`), with `Nat.add` registered and no fix variable under the state predicate
(`hRadd`). Counterpart: none. -/
theorem exprSpecNR_natSucc (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRadd : ∀ st fv, R st fv → (∃ kn, st.constants[``Nat.add]? = some kn) ∧
      (fv.bind fun m => m[``Nat.add]?) = none)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) (hm : cfg.nat = .machine)
    (hs1 : ∀ cv, findDecl decls ``Nat.succ = some (.ctorInfo cv) → cv.numParams + cv.numFields = 1)
    (hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us →
      (Steps.spineArgs e).length = 1 ∧ ∀ {lps : List Name} {n : Nat}
        {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}, E[Γ] ⊢ ok →
        (Q (.lit (.natVal 1)) ∧
          ∃ l', TrM E B lps Γ Δ (.lit (.natVal 1)) l' ∧ ∃ A, E[Γ] ⊢ l' : A) ∧
        ¬ ErasableS E B lps Γ Δ (.lit (.natVal 1)))
    {fuel : Nat} {e : Lean.Expr} {us : List Level} {k : Nat}
    (ih : StepIHNR E B view cfg decls R Q fuel)
    (hfn : e.getAppFn = .const ``Nat.succ us) (hci : casesInfo? decls ``Nat.succ = none)
    (hca : ctorArity? decls ``Nat.succ = some k) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  obtain ⟨⟨kn, hregA⟩, hfx⟩ := hRadd _ _ hR
  obtain ⟨hsat1, hlit⟩ := hsucc e us hq hfn
  obtain ⟨hl, hnE⟩ := hlit (lps := lps) (Γ := Γ) (Δ := Δ) hctx.wf
  cases e with
  | app f a =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    exact visitAppNR_natSucc hG hRk hQapp hm hs1 (fun m hm => ih.expr m hm) rfl hsat1 hfn hci hca
      hctx hq hfu hok hR he ht hl hnE hregA hfx hrun
  | const c' us' => simp [Steps.spineArgs] at hsat1
  | _ => simp [Lean.Expr.getAppFn] at hfn

/-- **The constructor step at a head other than `Nat.zero` and `Nat.succ`**.
Counterpart: the `tConstruct` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem exprSpecNR_ctorH (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hnatC : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hzs : c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  cases e with
  | app f a =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    exact visitAppNR_ctor hG hRk hQfv hQapp hnatC (fun m hm => ih.expr m hm) hzs hfn hci hca hctx
      hq hfu hok hR he ht hor hrun
  | const c' us' =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    exact visitAppNR_ctor hG hRk hQfv hQapp hnatC (fun m hm => ih.expr m hm) hzs hfn hci hca hctx
      hq hfu hok hR he ht hor hrun
  | _ => simp [Lean.Expr.getAppFn] at hfn

/-- **The field `ctor` at every constructor head**: `Nat.zero` (`exprSpecNR_natZero`), `Nat.succ`
(`exprSpecNR_natSucc`), the others (`exprSpecNR_ctorH`). Counterpart: the `tConstruct` case of
`erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem stepsNR_ctorZS (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRadd : ∀ st fv, R st fv → (∃ kn, st.constants[``Nat.add]? = some kn) ∧
      (fv.bind fun m => m[``Nat.add]?) = none)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) (hm : cfg.nat = .machine)
    (hnatC : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ)
    (hz0 : ∀ cv, findDecl decls ``Nat.zero = some (.ctorInfo cv) → cv.numParams + cv.numFields = 0)
    (hs1 : ∀ cv, findDecl decls ``Nat.succ = some (.ctorInfo cv) → cv.numParams + cv.numFields = 1)
    (hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us →
      (Steps.spineArgs e).length = 1 ∧ ∀ {lps : List Name} {n : Nat}
        {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}, E[Γ] ⊢ ok →
        (Q (.lit (.natVal 1)) ∧
          ∃ l', TrM E B lps Γ Δ (.lit (.natVal 1)) l' ∧ ∃ A, E[Γ] ⊢ l' : A) ∧
        ¬ ErasableS E B lps Γ Δ (.lit (.natVal 1)))
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hfn : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = none) (hca : ctorArity? decls c = some k) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  by_cases hz : c = ``Nat.zero
  · subst hz
    exact exprSpecNR_natZero hG hQfv hQapp hm hz0 hfn hci hca
  by_cases hs : c = ``Nat.succ
  · subst hs
    exact exprSpecNR_natSucc hG hRk hRadd hQapp hm hs1 hsucc ih hfn hci hca
  exact exprSpecNR_ctorH hG hRk hQfv hQapp hnatC ih ⟨hz, hs⟩ hfn hci hca


/-- **The open step's conclusion with `Nat.zero` and `Nat.succ` heads** (`erasePureD_travMR_natRA`
with the constructor field `stepsNR_ctorZS` in place of the fragment condition `hQctor`, which
excluded them): a `Nat.succ` spine of the fragment is saturated and the literal `1` is in the
fragment, typed and not erasable (`hsucc`). Counterpart: `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem erasePureD_travMR_natRZ (hG : CoreEnvM E B P decls view cfg)
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hnx : ∀ c, (c = ``Int.neg ∨ c = ``Nat.succ ∨ c = ``Nat.ble ∨ c = `_inhabitedExprDummy ∨
      c = ``Nat.rec) → ∀ ci, findDecl decls c = some ci →
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind) →
      c ≠ ``Nat.rec ∧
        (ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true))
    (hQm : ∀ {d e}, Q (.mdata d e) → Q e)
    (hQl : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
      Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y)))
    (hQv : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool}, Q (.letE x T v b nd) →
      Q v ∧ FrameM.MachineFreeM cfg v)
    (hQb : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool} {y : FVarId}, Q (.letE x T v b nd) →
      Q (b.instantiate1' (.fvar y)))
    (hQp : ∀ {s i b}, Q (.proj s i b) → Q b)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {k : Nat} {t : Metalean.Expr ζ lps.length n},
      machineMaxLiteral < k → Q (.lit (.natVal k)) →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
        Q (natLimbSplit k) ∧ ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec) ∧ ¬ SpecialHead B (.const c us) ∧
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧
        (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind))
    (hz0 : ∀ cv, findDecl decls ``Nat.zero = some (.ctorInfo cv) → cv.numParams + cv.numFields = 0)
    (hs1 : ∀ cv, findDecl decls ``Nat.succ = some (.ctorInfo cv) → cv.numParams + cv.numFields = 1)
    (hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us →
      (Steps.spineArgs e).length = 1 ∧ ∀ {lps : List Name} {n : Nat}
        {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}, E[Γ] ⊢ ok →
        (Q (.lit (.natVal 1)) ∧
          ∃ l', TrM E B lps Γ Δ (.lit (.natVal 1)) l' ∧ ∃ A, E[Γ] ⊢ l' : A) ∧
        ¬ ErasableS E B lps Γ Δ (.lit (.natVal 1)))
    (hnatC : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ)
    (hcl : ClosedDecls decls) (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.name = ``Nat.rec ∧
      rv.all = [``Nat] ∧ ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true)
    (hrecQ : ∀ e c us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      findDecl decls c = some (.recInfo rv) → Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      c = ``Nat.rec ∧
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ (Steps.spineArgs e).length ∧
      ∀ m, (Steps.spineArgs e)[rv.numParams]? = some m → motiveErasableB decls m = true)
    (htypR : ∀ e c us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      findDecl decls c = some (.recInfo rv) → Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
        {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n},
      TrM E B lps Γ Δ e t → (∃ T, E[Γ] ⊢ t : T) →
      ∀ x ∈ Steps.spineArgs e, ∃ x', TrM E B lps Γ Δ x x' ∧ ∃ A, E[Γ] ⊢ x' : A)
    (hF : FragLAM Q) (hC : FragCasesNM cfg Q)
    (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B) (hO : CasesNatOracleM decls Q)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : AxBranch ⟨decls, view⟩ cfg ``Int.neg)
    (hdum0 : findConst decls `_inhabitedExprDummy = none)
    (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom)
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdd : Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls))
    {lps : List Name} {e : Lean.Expr} {t : Metalean.Expr ζ lps.length 0} (hq : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec)
    {p : Program} {inl : List Kername} (hrun : erasePureD view cfg decls e = .ok (p, inl))
    (hns : ∀ lenv tb, p = .untyped lenv tb → NoShadow lenv) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv ∧
      MachineLenv E B (evalEnvOf view cfg decls) lenv ∧
      EntriesMR E B (evalEnvOf view cfg decls) lenv ∧ LcnfProof.LBEnv.G0.N.AxResOK lenv :=
  erasePureD_travMR_of_stepsNR hG
    { mdataQ := hQm
      lamQ := hQl
      letE := fun ih => stepsNR_letE hG hD hQv hQb (natRA_keep hinj) ih
      lit := fun ih => stepsNR_litR hG hm natRA_ops hsplit ih
      proj := fun ih => stepsNR_proj hG hQp natRA_congr ih
      plain := fun ih hae hpl => exprSpecNR_plain hG (natRA_keep hinj) hQapp hhead ih hae hpl
      ctor := fun ih hfn hci hca =>
        stepsNR_ctorZS hG (natRA_keep hinj)
          (fun st fv h => ⟨⟨_, h.1.1.1 ``Nat.add (by simp [natAxNames])⟩, h.2.1⟩) hQfv hQapp hm
          hnatC hz0 hs1 hsucc ih hfn hci hca
      cases := fun ih hc hci => stepsNR_cases_of_satR hG hQfvapp
        (fun ih hci j hj => hsat_of_ofN hG (natRA_keep hinj) (fun _ _ h => h.1.1) hF hQfvapp hC hNE
          hNv hO hinj hm hD hbd ih hci j hj) ih hc hci
      quot := fun ih hfn hci hca hqv hqs =>
        exprSpecNR_quot hG (natRA_keep hinj) hQfv hQapp ih hfn hci hca hqv hqs
      recr := fun ih hfn hci hca hrv => stepsNR_recr_natRec hG (natRA_keep hinj)
        (fun _ _ h => h.1.2) hinj hax hcl hm hQapp hnb hNR hrecQ htypR ih hfn hci hca hrv
      mutDeclStep := fun ih => mutDeclStepNR_ax hG hM hD natRA_none natRA_fix hinj
        (fun st fv c h hc => natR_reg st fv c h.1.1 hc)
        (natR_ax hnx) hm hirr hrax hall hint hdum0 ih }
    hinj hax hm hpa hirr hbd hnpB hdd hq (natRA_declare hG hinj hax hm hpa hirr) he hty hkd hrun
    hns

end

end EraseProof.Machine.Iface6
