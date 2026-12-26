import EraseProof.Machine.Trav.M.CtorLen

/-!
# The `Nat.zero` step of the `.machine` induction

`visitConstructorM_zero`: `visitConstructor` at `Nat.zero` under `nat := .machine` registers
`Nat`'s block and returns the literal `primN 0` (`ErasesM.natZero`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

theorem visitConstructorM_zero (hG : CoreEnvM E B P decls view cfg) {j : Nat}
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {us : List Level} {cv : ConstructorVal}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hm : cfg.nat = .machine)
    (hc0 : findDecl decls ``Nat.zero = some (.ctorInfo cv))
    (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (hrun : (visitConstructor (m := PureM) (j + 1) ``Nat.zero (List.nil : List Lean.Expr).toArray).runPure
      st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ
        (mkAppN (.const ``Nat.zero us) (List.nil : List Lean.Expr).toArray) r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' ∧ closedn 0 r = true := by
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
      register_inductive_okM hG.prog hG.wf hG.sub hok rfl hirr hph' hG.bn hiv' hreg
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
        refine ⟨.natZero, .prim, ⟨hok₁, hext₁, Nat.le_refl _, ?_⟩, rfl⟩
        intro c' kn h1 h2
        rw [hcst₁, h1] at h2
        cases h2
    all_goals first
      | exact absurd ‹(``Nat.zero : Name) = ``Nat.succ› (by decide)
      | exact absurd rfl ‹_ = _ → False›
      | (rw [hm] at *; cases ‹Config.Nat.machine = _›)
  | _ => dsimp only at hrun; cases hrun

/-- `visitApp` on a `Nat.zero` spine that the oracle keeps at `.machine`: `visitConstApp`'s
constructor branch, η-expanded by `withAppEtaToMinArity` (`withAppEtaM_spec`); a typed spine has
no argument (`ctor_spine_len`, `Nat.zero` has arity 0), and `visitConstructorM_zero` erases it. -/
theorem visitAppM_natZeroG (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hm : cfg.nat = .machine)
    (hz0 : ∀ cv, findDecl decls ``Nat.zero = some (.ctorInfo cv) → cv.numParams + cv.numFields = 0)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (hcz : c = ``Nat.zero) (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {X : Name → Prop} {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hq : Q e)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hfX : FixFree X tc)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (_hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  obtain ⟨cv, hc, rfl⟩ : ∃ cv, findDecl decls c = some (.ctorInfo cv) ∧
      k = cv.numParams + cv.numFields := by
    unfold ctorArity? at hca
    split at hca
    · rename_i cv hcv
      cases hca
      exact ⟨cv, hcv, rfl⟩
    · cases hca
  -- the spine
  have hA : (e.withApp fun _ as => as) = (spineArgs e).toArray := by
    rw [← withApp_toList e, Array.toArray_toList]
  have hsp : mkAppN (.const c us) (spineArgs e).toArray = e := by rw [← hfn]; exact mkAppN_spine e
  have hQ : ∀ {Q : Lean.Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, mkAppN_spine]; exact h)
  obtain ⟨-, hoccA⟩ := hQ (Q := fun x => ∀ d ls, OccursAt d ls x → InScope tc lps S d ls)
    (fun f a h => ⟨fun d ls hd => h d ls (.inl hd), fun d ls hd => h d ls (.inr hd)⟩) hocc
  obtain ⟨-, hqA⟩ := hQ (Q := Q) hQapp hq
  -- the constructor's block
  have hcP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hc
  obtain ⟨ι, η, s, k', o, hB, -, -, -, hord, -⟩ := hG.prog.lookup_ctor hcP
  have he' := he
  rw [← hsp] at he'
  obtain ⟨bs', hlenb, htr, hsat⟩ := TrM.special_inv hB rfl he'
  have htyped := ctor_args_typed hord hsat ht
  have hargs : ∀ a ∈ spineArgs e, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A := by
    intro a ha
    refine ⟨hoccA a ha, hqA a ha, ?_⟩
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
  -- the declared type of the constructor has its arity of leading `Π`s
  obtain ⟨ι₀, ζ₀, E₀, B₀, η₀, lps₀, Is, Cs, Rs, orders, s₀, k₀, hblk, hcv, -⟩ :=
    SrcProof.ctor_mem_block hG.prog (findDecl_eq_some hcP).1
  subst hcv
  obtain ⟨body, -, hpk, -⟩ := hblk.ctorType s₀ k₀
  obtain ⟨-, -, -, -, hnpar, -⟩ := hblk.ctor s₀ k₀
  rw [← hnpar] at hpk
  refine withAppEtaM_specX (I := fun _ => True) (X := X) hG hQfv hc (by simp [specialArity, evalEnvOf, hc]) hpk ?_
    hfn hctx hsc hargs hok trivial hfX he ht hrun
  intro lps' n' Γ' Δ' S' st₁ st₁' tc' ps₁ ps₁' r' as' hctx' hsc' hargs' hlen' hok' _ _ htyp hrun'

  beta_reduce at hrun'
  obtain ⟨t', U', htr', ht'⟩ := htyp
  have hle := ctor_spine_len (σ := evalEnvOf view cfg decls) hG.prog hG.wf hG.sub hc hctx'.wf htr' ht'
  subst hcz
  have h0 : as' = [] := List.eq_nil_of_length_eq_zero (by have := hz0 _ hc; omega)
  subst h0
  cases f2 with
  | zero => rw [visitConstructor] at hrun'; cases hrun'
  | succ g =>
  exact visitConstructorM_zero hG hctx' hm hc hok' hrun'

/-- `visitAppM_natZeroG` with the induction hypothesis of the step lemmas' form (not used). -/
theorem visitAppM_natZero (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hm : cfg.nat = .machine)
    (hz0 : ∀ cv, findDecl decls ``Nat.zero = some (.ctorInfo cv) → cv.numParams + cv.numFields = 0)
    {fuel : Nat}
    (_ih : StepIHM E B view cfg decls Q fuel) {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (hcz : c = ``Nat.zero) (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hq : Q e)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (_hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitAppM_natZeroG hG hQfv hQapp hm hz0 hcz hfn hci hca hctx (ScopeOK.toX hsc) hocc hq hok (fixFree_false _) he ht _hor hrun

end

end EraseProof.Machine.Trav.M
