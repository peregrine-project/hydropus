import EraseProof.Machine.Iface4.SuccN
import EraseProof.Machine.Trav.M.SuccSpine

/-!
# The `Nat.succ` spine step over `StateOKMX`

A step of the `.machine` induction for the invariant with the exception for
`Nat.rec` (`StateOKMX`) and the relations `ErasesMR`:
`visitAppN_natSucc` is `visitAppM_natSuccI` over `StateOKMX`, without the scope:
on a saturated `Nat.succ` spine, `visitConstApp`'s constructor branch runs `visitConstructor`
(`withAppEta_sat_run`), which erases `Nat.succ a` to `Nat.add a' 1`.

Counterpart: none (the `.machine` encoding of `Nat`).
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

/-- **`visitApp` on a saturated `Nat.succ` spine over `StateOKMX`** (`visitAppM_natSuccI` at
`ErasesMR`, without the scope), from a state with `Nat.add` registered and a context whose fix
variables do not name `Nat.add`. Counterpart: none. -/
theorem visitAppN_natSucc (hG : CoreEnvM E B P decls view cfg)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hm : cfg.nat = .machine)
    (hs1 : ∀ cv, findDecl decls ``Nat.succ = some (.ctorInfo cv) → cv.numParams + cv.numFields = 1)
    {fuel : Nat} (ih : ∀ m ≤ fuel, ∀ e, Q e → ExprSpecN E B view cfg decls m e)
    {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (hcz : c = ``Nat.succ) (hsat1 : (Steps.spineArgs e).length = 1) (hfn : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hq : Q e)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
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
  obtain ⟨her, hdeps, hok', hx', hn', -⟩ := visitConstructorN_succ (us := us) hG
    (j := g) (fun m hm => ih m (by omega)) hctx hm hc
    (hargs a (by rw [ha1]; exact List.mem_singleton_self a)) hl hnE hregA hfx hok hk
  rw [hsp] at her
  exact ⟨her, hdeps, hok', hx', hn'⟩

end

end EraseProof.Machine.Iface4
