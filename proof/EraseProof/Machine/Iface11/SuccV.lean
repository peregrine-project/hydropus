import EraseProof.Machine.Iface6.CtorZSNR
import EraseProof.Machine.Iface6.ProgEnvK

/-!
# The `Nat.succ` step at at most one argument

* `succ_args_le_one`: a typed `Nat.succ` spine has at most one argument (the constructor node applied
  to a further argument would have a Π-type).
* `visitAppNR_natSuccV`, `exprSpecNR_natSuccV`: the traversal's step at a `Nat.succ` spine with zero or
  one argument. The constant alone is η-expanded by `withAppEtaToMinArity`.
* `HSuccV`: the premise of the step on the fragment: if it contains a `Nat.succ` spine, it contains
  the literal `1`, which is typed and not erasable. `hsuccV_of` derives it from the membership of the
  literal.
* `stepsNR_ctorZSV`: the constructor step at every constructor head, under `HSuccV`.

Counterpart: the `tConstruct` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`); none
for the `.machine` encoding of `Nat.succ`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface11

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Trav
  EraseProof.Machine.Trav.M Steps StateLemmas TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- **A typed `Nat.succ` spine has at most one argument**: with `Nat.succ` of arity one, the
translation of a longer spine is the constructor node applied to further arguments
(`SatTr.ctorSat` with a nonempty rest), whose head would be typed at a Π-type, while a constructor
node is typed at its inductive type (`Defeq.ctor_inv`, `TypeEq.forallE_ne_ind`). Counterpart:
none. -/
theorem succ_args_le_one (hG : CoreEnvM E B P decls view cfg) {cv : ConstructorVal}
    (hc : findDecl decls ``Nat.succ = some (.ctorInfo cv)) (hs1 : cv.numParams + cv.numFields = 1)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    (hΓ : E[Γ] ⊢ ok) {us : List Level} {as : List Lean.Expr} {t : Metalean.Expr ζ lps.length n}
    (he : TrM E B lps Γ Δ (mkAppN (.const ``Nat.succ us) as.toArray) t)
    (ht : ∃ T, E[Γ] ⊢ t : T) : as.length ≤ 1 := by
  have hcP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hc
  obtain ⟨ι, η, s, k', o, hB, -, hnp, hnf, -, -⟩ := hG.prog.lookup_ctor hcP
  obtain ⟨bs', hlenb, -, hsat⟩ := TrM.special_inv hB rfl he
  obtain ⟨T, hT⟩ := ht
  cases hsat with
  | ctorSat ps fs rest fds recFds hls hfs hord' hperm =>
    cases rest with
    | nil =>
      simp only [List.length_append, List.length_ofFn, List.append_nil] at hlenb
      omega
    | cons r rest' =>
      exfalso
      simp only [Metalean.Expr.appList, List.foldl_cons] at hT
      obtain ⟨⟨F, hF⟩, -⟩ := InstPre.appList_inv hT
      obtain ⟨A, B', hf, -, -⟩ := hF.app_inv
      obtain ⟨_, _, _, -, -, -, -, hT'⟩ := Metalean.Defeq.ctor_inv hf
      exact EraseProof.TypeEq.forallE_ne_ind hG.wf hΓ hT'
  | ctorEta _ hlt _ => omega

/-- **`visitApp` on a `Nat.succ` spine with at most one argument**:
`withAppEtaToMinArity` η-expands the constant and runs `visitConstructor` on the saturated spine
(`visitConstructorNR_succ`). Counterpart: MetaRocq's rule `erases_tConstruct` (`MR E/Extract.v:106`);
none for the `.machine` encoding. -/
theorem visitAppNR_natSuccV (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hRadd : ∀ st fv, R st fv → (∃ kn, st.constants[``Nat.add]? = some kn) ∧
      (fv.bind fun m => m[``Nat.add]?) = none)
    (hm : cfg.nat = .machine)
    (hs1 : ∀ cv, findDecl decls ``Nat.succ = some (.ctorInfo cv) → cv.numParams + cv.numFields = 1)
    (hlit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n}, E[Γ] ⊢ ok →
      (Q (.lit (.natVal 1)) ∧ ∃ l', TrM E B lps Γ Δ (.lit (.natVal 1)) l' ∧ ∃ A, E[Γ] ⊢ l' : A) ∧
      ¬ ErasableS E B lps Γ Δ (.lit (.natVal 1))) {fuel : Nat}
    (ih : ∀ m ≤ fuel, ∀ e, ExprSpecNR E B view cfg decls R Q m e)
    {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (hcz : c = ``Nat.succ)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hq : Q e) (hfu : FixUs tc lps e)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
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
  -- the declared type of the constructor has its arity of leading `Π`s
  obtain ⟨ι₀, ζ₀, E₀, B₀, η₀, lps₀, Is, Cs, Rs, orders, s₀, k₀, hblk, hcv, -⟩ :=
    SrcProof.ctor_mem_block hG.prog (findDecl_eq_some hcP).1
  subst hcv
  obtain ⟨body, -, hpk, -⟩ := hblk.ctorType s₀ k₀
  obtain ⟨-, -, -, -, hnpar, -⟩ := hblk.ctor s₀ k₀
  rw [← hnpar] at hpk
  refine withAppEtaNR_spec hG hQfv hc (by simp [specialArity, evalEnvOf, hc]) hpk ?_
    hfn hctx hargs hfA hok hR he ht hrun
  intro lps' n' Γ' Δ' st₁ st₁' tc' ps₁ ps₁' r' as' hctx' hargs' hfa' hlen' hok' hR' hsp' hrun'
  beta_reduce at hrun'
  subst hcz
  have h1 : as'.length ≤ 1 := by
    obtain ⟨t', U', ht', hU'⟩ := hsp'
    exact succ_args_le_one hG hc (hs1 _ hc) hctx'.wf ht' ⟨U', hU'⟩
  obtain ⟨a, rfl⟩ : ∃ a, as' = [a] := by
    have h2 := hs1 _ hc
    match as', hlen', h1 with
    | [], h, _ => simp at h; omega
    | [a], _, _ => exact ⟨a, rfl⟩
    | _ :: _ :: _, _, h => simp at h
  obtain ⟨⟨kn, hregA⟩, hfx⟩ := hRadd _ _ hR'
  obtain ⟨hl, hnE⟩ := hlit (lps := lps') (Γ := Γ') (Δ := Δ') hctx'.wf
  cases f2 with
  | zero => rw [visitConstructor] at hrun'; cases hrun'
  | succ g =>
  exact visitConstructorNR_succ (us := us) hG hRk (j := g) (fun m hm => ih m (by omega)) hctx' hm hc
    (hargs' a (List.mem_singleton_self a)) (hfa' a (List.mem_singleton_self a)) hl hnE hregA hfx
    hok' hR' hrun'

/-- **The `Nat.succ` premise with at most one argument**: the literal `1` is in the fragment,
typed and not erasable, wherever a `Nat.succ` spine of the fragment is. That the spine has at most
one argument follows from the typing (`succ_args_le_one`). Counterpart: none. -/
def HSuccV (E : Metalean.Env ζ) (B : Binds ζ) (Q : Lean.Expr → Prop) : Prop :=
  ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → ∀ {lps : List Name} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}, E[Γ] ⊢ ok →
    (Q (.lit (.natVal 1)) ∧ ∃ l', TrM E B lps Γ Δ (.lit (.natVal 1)) l' ∧ ∃ A, E[Γ] ⊢ l' : A) ∧
    ¬ ErasableS E B lps Γ Δ (.lit (.natVal 1))

/-- The premise `hsucc` implies `HSuccV`. Counterpart: none. -/
theorem hSuccV_of_hsucc
    (hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us →
      (Steps.spineArgs e).length = 1 ∧ ∀ {lps : List Name} {n : Nat}
        {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}, E[Γ] ⊢ ok →
        (Q (.lit (.natVal 1)) ∧
          ∃ l', TrM E B lps Γ Δ (.lit (.natVal 1)) l' ∧ ∃ A, E[Γ] ⊢ l' : A) ∧
        ¬ ErasableS E B lps Γ Δ (.lit (.natVal 1))) : HSuccV E B Q :=
  fun e us hq hfn => (hsucc e us hq hfn).2

/-- **`HSuccV` from the literal `1`**: the literal's
translation and typing from `NatEnvM`, its non-erasability from `lit_not_erasable`.
Counterpart: none. -/
theorem hsuccV_of (hG : CoreEnvM E B P decls view cfg) (hNv : NatEnvM E B)
    (hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us → Q (.lit (.natVal 1))) :
    HSuccV E B Q := by
  intro e us hq hfn lps n Γ Δ hΓ
  obtain ⟨ηNat, o₀, o₁, hBN, hBz, hBs⟩ := hNv.binds
  exact ⟨⟨hsucc e us hq hfn, _, .lit hBN hBz hBs, _, OracleInfer.natLitM_typed ηNat 1⟩,
    EraseProof.Partial.lit_not_erasable hG.wf hΓ hNv.lev 1⟩

/-- **The `Nat.succ` step with at most one argument**, under
`HSuccV`: the oracle, then `visitAppNR_natSuccV` at an application or at the constant.
Counterpart: none. -/
theorem exprSpecNR_natSuccV (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRadd : ∀ st fv, R st fv → (∃ kn, st.constants[``Nat.add]? = some kn) ∧
      (fv.bind fun m => m[``Nat.add]?) = none)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) (hm : cfg.nat = .machine)
    (hs1 : ∀ cv, findDecl decls ``Nat.succ = some (.ctorInfo cv) → cv.numParams + cv.numFields = 1)
    (hsucc : HSuccV E B Q)
    {fuel : Nat} {e : Lean.Expr} {us : List Level} {k : Nat}
    (ih : StepIHNR E B view cfg decls R Q fuel)
    (hfn : e.getAppFn = .const ``Nat.succ us) (hci : casesInfo? decls ``Nat.succ = none)
    (hca : ctorArity? decls ``Nat.succ = some k) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  cases e with
  | app f a =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    exact visitAppNR_natSuccV hG hRk hQfv hQapp hRadd hm hs1 (hsucc _ us hq hfn) (fun m hm => ih.expr m hm) rfl
      hfn hci hca hctx hq hfu hok hR he ht hrun
  | const c' us' =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    exact visitAppNR_natSuccV hG hRk hQfv hQapp hRadd hm hs1 (hsucc _ us hq hfn) (fun m hm => ih.expr m hm) rfl
      hfn hci hca hctx hq hfu hok hR he ht hrun
  | _ => simp [Lean.Expr.getAppFn] at hfn

/-- **The field `ctor` at every constructor head under `HSuccV`**:
`Nat.zero` (`exprSpecNR_natZero`), `Nat.succ` with at most one argument (`exprSpecNR_natSuccV`),
the others (`exprSpecNR_ctorH`). Counterpart: the `tConstruct` case of MetaRocq's `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem stepsNR_ctorZSV (hG : CoreEnvM E B P decls view cfg)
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
    (hsucc : HSuccV E B Q)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hfn : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = none) (hca : ctorArity? decls c = some k) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  by_cases hz : c = ``Nat.zero
  · subst hz
    exact exprSpecNR_natZero hG hQfv hQapp hm hz0 hfn hci hca
  by_cases hs : c = ``Nat.succ
  · subst hs
    exact exprSpecNR_natSuccV hG hRk hRadd hQfv hQapp hm hs1 hsucc ih hfn hci hca
  exact exprSpecNR_ctorH hG hRk hQfv hQapp hnatC ih ⟨hz, hs⟩ hfn hci hca

end

end EraseProof.Machine.Iface11
