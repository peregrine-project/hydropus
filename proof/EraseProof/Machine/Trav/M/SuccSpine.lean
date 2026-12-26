import EraseProof.Machine.Trav.M.NatSucc

/-!
# The saturated branch of `withAppEtaToMinArity` (toward T7)

`withAppEta_sat_run`: on a spine with at least the arity of arguments, a run of
`withAppEtaToMinArity` is the run of its continuation on the spine's head and arguments, in the
same state and context (no η-expansion). Used for the `Nat.succ` spine, whose continuation
`visitConstructor` needs the context's fix variables (`visitConstructorM_succ`).
-/

open Lean Erasure EraseProof

namespace EraseProof.Machine.Trav.M

open Steps TravFrame

theorem withAppEta_sat_run {f ar : Nat} {e : Lean.Expr} {c : Name} {us : List Level}
    {kont : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm} {st st' : ErasureState}
    {tc : TravCtx} {pc : PureCtx} {ps ps' : PureState} {r : LBTerm}
    (hfn : e.getAppFn = .const c us) (hge : ar ≤ (spineArgs e).length)
    (hrun : (withAppEtaToMinArity (m := PureM) f e ar kont).runPure st tc pc ps =
      .ok ((r, st'), ps')) :
    (kont (.const c us) (spineArgs e).toArray).runPure st tc pc ps = .ok ((r, st'), ps') := by
  have hA : (e.withApp fun _ as => as) = (spineArgs e).toArray := by
    rw [← withApp_toList e, Array.toArray_toList]
  rw [withAppEtaToMinArity, runPure_read_bind, runPure_read_bind, runPure_bind,
    inferType_runPure] at hrun
  rcases hinf : Pure.inferType ⟨pc.decls⟩ oracleFuel tc.locals List.nil e with err | T
  · rw [hinf] at hrun; cases hrun
  rw [hinf, show Except.map (fun T => ((T, st), ps)) (Except.ok T : Except EraseError Lean.Expr) =
    Except.ok ((T, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  rw [withApp_eq, hfn, hA] at hrun
  cases f with
  | zero => rw [withAppEtaToMinArity.go] at hrun; cases hrun
  | succ g =>
  rw [withAppEtaToMinArity.go, ite_eq_left (show (spineArgs e).toArray.size ≥ ar by simpa using hge)]
    at hrun
  exact hrun

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {I : ErasureState → Prop}
  {X : Name → Prop}

open Pipeline.Spec (ErasesM ErasesDepsM) in
open Metalean (Defeq TypeEq IsType CtxWF EnvWF) in
/-- **`visitApp` on a saturated `Nat.succ` spine at `.machine`**, from a state with `Nat.add`
registered and a context whose fix variables do not name `Nat.add` (the premises T7's invariant
supplies): `visitConstApp`'s constructor branch runs `visitConstructor` on the spine
(`withAppEta_sat_run`), which erases `Nat.succ a` to `Nat.add a' 1` (`visitConstructorM_succ`). -/
theorem visitAppM_natSuccI (hG : CoreEnvM E B P decls view cfg)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hm : cfg.nat = .machine)
    (hs1 : ∀ cv, findDecl decls ``Nat.succ = some (.ctorInfo cv) → cv.numParams + cv.numFields = 1)
    {fuel : Nat} (hK : KeepI E B (evalEnvOf view cfg decls) I)
    (ih : StepIHMI E B view cfg decls I X Q fuel) {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (hcz : c = ``Nat.succ) (hsat1 : (spineArgs e).length = 1) (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hq : Q e)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hI : I st) (hfX : FixFree X tc)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hl : Q (.lit (.natVal 1)) ∧
      ∃ l', TrM E B lps Γ Δ (.lit (.natVal 1)) l' ∧ ∃ A, E[Γ] ⊢ l' : A)
    (hnE : ¬ ErasableS E B lps Γ Δ (.lit (.natVal 1))) {kn : Kername}
    (hregA : st.constants[``Nat.add]? = some kn)
    (hfx : (tc.fixvars.bind fun m => m[``Nat.add]?) = none)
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
  subst hcz
  have hk := withAppEta_sat_run (ar := cv.numParams + cv.numFields) hfn
    (by rw [hsat1, hs1 cv hc]) hrun
  beta_reduce at hk
  obtain ⟨a, ha1⟩ : ∃ a, spineArgs e = [a] := by
    cases h : spineArgs e with
    | nil => rw [h] at hsat1; cases hsat1
    | cons a l =>
      cases l with
      | nil => exact ⟨a, rfl⟩
      | cons b l => rw [h] at hsat1; simp at hsat1
  rw [ha1] at hk hsp
  cases f2 with
  | zero => rw [visitConstructor] at hk; cases hk
  | succ g =>
  obtain ⟨her, hdeps, hgr, -⟩ := visitConstructorM_succI (us := us) hG hK
    ⟨fun m hm => ih.expr m (by omega), fun m hm => ih.mutDecl m (by omega)⟩ hctx hsc hm hc
    (hargs a (by rw [ha1]; exact List.mem_singleton_self a)) hl hnE hregA hfx hok hI hfX hk
  rw [hsp] at her
  exact ⟨her, hdeps, hgr⟩

open Pipeline.Spec (ErasesM ErasesDepsM) in
open Metalean (Defeq TypeEq IsType CtxWF EnvWF) in
theorem visitAppM_natSucc (hG : CoreEnvM E B P decls view cfg)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hm : cfg.nat = .machine)
    (hs1 : ∀ cv, findDecl decls ``Nat.succ = some (.ctorInfo cv) → cv.numParams + cv.numFields = 1)
    {fuel : Nat}
    (ih : StepIHM E B view cfg decls Q fuel) {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (hcz : c = ``Nat.succ) (hsat1 : (spineArgs e).length = 1) (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hq : Q e)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hl : Q (.lit (.natVal 1)) ∧
      ∃ l', TrM E B lps Γ Δ (.lit (.natVal 1)) l' ∧ ∃ A, E[Γ] ⊢ l' : A)
    (hnE : ¬ ErasableS E B lps Γ Δ (.lit (.natVal 1))) {kn : Kername}
    (hregA : st.constants[``Nat.add]? = some kn)
    (hfx : (tc.fixvars.bind fun m => m[``Nat.add]?) = none)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitAppM_natSuccI (I := fun _ => True) (X := fun _ => False) hG hQapp hm hs1 keepI_true ih.toI hcz hsat1
    hfn hci hca hctx (ScopeOK.toX hsc) hocc hq hok trivial (fixFree_false _) he ht hl hnE hregA hfx hrun

end

end EraseProof.Machine.Trav.M
