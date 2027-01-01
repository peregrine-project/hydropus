import EraseProof.Machine.Iface12.TravT
import EraseProof.Machine.Iface10.RecCover
import EraseProof.Machine.Iface15.CasesStepC

/-!
# The typing premise on recursor spines, and the traversal's correctness under it

The recursor step needs the arguments of a typed recursor spine to be translated and typed. For a
recursor in the simple shape (`RecSimple`) this is a theorem. For the other recursors in
`RecSimpleT1`, whose induction hypotheses are about any fields, it is a premise.

* `TravMinorsTypedAt E B decls c`, `TravArgsTypedAt E B decls c`: two forms of the premise at the
  recursor `c`, on the minors and on all arguments of its spines. `exprSpecNR_recT1At`: the recursor
  step at `RecSimpleT1` under either form.
* `HookT view cfg E B decls Q`: the premise at the recursors in `RecSimpleT1`, not in `RecSimple`, that
  head a term of the fragment `Q`. It holds vacuously if the recursors other than `Nat.rec` all pass
  `recSimpleB`; `hookTB` checks this (`hookT_of_B`).
* `stepsNR_recr_natRecTH`: the recursor step of the traversal at the heads `HRecQTI`, under `HookT`.
* `erasePureD_travMR_natRZH`: the traversal relates the program's term to its erasure by `ErasesMR`,
  for a fragment `Q` that satisfies the listed premises.

Counterpart: none in MetaRocq for the recursors; MetaRocq's `erases_erase`
(`MR E/ErasureFunction.v:1228`) for the traversal.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface12

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Trav
  EraseProof.Machine.Trav.M Steps StateLemmas TravFrame EraseProof.Machine.Iface5
  EraseProof.Machine.Iface9 EraseProof.Machine.Iface10 EraseProof.Machine.Iface11

/-- **The minors' typing at one recursor**: every spine of the recursor `c` that is translated and
typed in a well-formed context has its minors' translations typed there. Counterpart: none. -/
def TravMinorsTypedAt {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ)
    (decls : List ConstantInfo) (c : Name) : Prop :=
  ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    (_hΓ : E[Γ] ⊢ ok) {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {t : Metalean.Expr ζ lps.length n} {us : List Level} {rv : RecursorVal},
    e.getAppFn = .const c us → findDecl decls c = some (.recInfo rv) →
    TrM E B lps Γ Δ e t → (∃ U, E[Γ] ⊢ t : U) → MinorCheck.MinorsTyped E Γ B Δ rv e

/-- **What the step needs of a recursor's spines**: every argument of a spine of `c` that is
translated and typed has some translation that is typed. `TravMinorsTypedAt` asks this of every
translation of a minor. Counterpart: none. -/
def TravArgsTypedAt {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ)
    (decls : List ConstantInfo) (c : Name) : Prop :=
  ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    (_hΓ : E[Γ] ⊢ ok) {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {t : Metalean.Expr ζ lps.length n} {us : List Level} {rv : RecursorVal},
    e.getAppFn = .const c us → findDecl decls c = some (.recInfo rv) →
    TrM E B lps Γ Δ e t → (∃ U, E[Γ] ⊢ t : U) →
    ∀ a ∈ Steps.spineArgs e, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A

/-- **The typing premise where the traversal uses it**: at the recursors in `RecSimpleT1`, not in
`RecSimple`, that head a term of the fragment `Q`. Either `TravMinorsTypedAt` or `TravArgsTypedAt` is
enough. `Nat.rec` is not in `RecSimpleT1`, so nothing is asked there, and nothing is asked of a recursor
that is in the closure only with its inductive type. Counterpart: none. -/
def HookT {ζ : Metalean.Sigs} (view : EnvView) (cfg : ErasureConfig) (E : Metalean.Env ζ)
    (B : Binds ζ) (decls : List ConstantInfo) (Q : Lean.Expr → Prop) : Prop :=
  ∀ e c us rv, Q e → e.getAppFn = .const c us → findDecl decls c = some (.recInfo rv) →
    RecSimpleT1 view cfg decls c rv → ¬ RecSimple view cfg decls c rv →
    TravMinorsTypedAt E B decls c ∨ TravArgsTypedAt E B decls c

/-- The hook gives `HookT`. Counterpart: none. -/
theorem hookT_of_travMinorsTyped {ζ : Metalean.Sigs} {view : EnvView} {cfg : ErasureConfig}
    {E : Metalean.Env ζ} {B : Binds ζ} {decls : List ConstantInfo} {Q : Lean.Expr → Prop}
    (h : MinorCheck.TravMinorsTyped E B decls) : HookT view cfg E B decls Q :=
  fun _ _ _ _ _ _ _ _ _ => .inl fun hΓ _ _ _ _ _ hfn hrv he ht => h hΓ hfn hrv he ht

/-- **The check of `HookT`**: every recursor of the closure other than `Nat.rec` passes
`recSimpleB`. Counterpart: none. -/
def hookTB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Bool :=
  decls.all fun ci => match ci with
    | .recInfo rv => rv.name == ``Nat.rec || recSimpleB view cfg decls rv.name rv
    | _ => true

/-- `Nat.rec` is not in `RecSimpleT1`. -/
theorem not_recSimpleT1_natRec {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {rv : RecursorVal} : ¬ RecSimpleT1 view cfg decls ``Nat.rec rv := by
  rintro ⟨T, -, -, -, -, -, hc, hT, -⟩
  apply hT
  simp only [mkRecName, Name.mkStr] at hc
  injection hc with hc _
  exact hc.symm

/-- **`hookTB` is sound**: on a closure whose recursors other than `Nat.rec` are all in
`RecSimple`, `HookT` holds vacuously. Counterpart: none. -/
theorem hookT_of_B {ζ : Metalean.Sigs} {view : EnvView} {cfg : ErasureConfig}
    {E : Metalean.Env ζ} {B : Binds ζ} {decls : List ConstantInfo} {Q : Lean.Expr → Prop}
    (h : hookTB view cfg decls = true) : HookT view cfg E B decls Q := by
  intro e c us rv _ _ hrv hT1 hRS
  obtain ⟨hmem, hname⟩ := findDecl_eq_some hrv
  have := List.all_eq_true.1 h _ hmem
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rw [show rv.name = c from hname] at this
  rcases this with rfl | this
  · exact (not_recSimpleT1_natRec hT1).elim
  · exact (hRS (recSimpleB_sound this)).elim

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- **The recursor step at `RecSimpleT1`**, under the typing premise at the head of the spine.
Counterpart: none. -/
theorem exprSpecNR_recT1At (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hfn : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = none) (hca : ctorArity? decls c = none)
    (hrv : findDecl decls c = some (.recInfo rv)) (hS : RecSimpleT1 view cfg decls c rv)
    (htm : TravMinorsTypedAt E B decls c ∨ TravArgsTypedAt E B decls c) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  obtain ⟨T, iv, cvs, motives, minors, hall, hcT, hTN, hblk, hsh, hbnd0, hnsc, hlp⟩ := hS
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  have hor2 : (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok true ∧ r = .box ∧ st' = st ∧
      ps' = ps) ∨ (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false ∧
      (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) := by
    cases e with
    | app f a => rw [visitExpr] at hrun; exact oracle_run hrun
    | const c' us' => rw [visitExpr] at hrun; exact oracle_run hrun
    | _ => simp [Lean.Expr.getAppFn] at hfn
  rcases hor2 with ⟨hor, rfl, rfl, rfl⟩ | ⟨-, hrun⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
      hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
  have hsp : mkAppN (.const c us) (Steps.spineArgs e).toArray = e := by
    rw [← hfn]; exact mkAppN_spine e
  have hQ : ∀ {Q : Lean.Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) → Q e →
      Q e.getAppFn ∧ ∀ a ∈ Steps.spineArgs e, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← mkAppN_toArray, mkAppN_spine]; exact h)
  obtain ⟨-, hqA⟩ := hQ (Q := Q) hQapp hq
  obtain ⟨-, hfA⟩ := hQ (Q := FixUs tc lps) (fun _ _ h => FixUs.app h) hfu
  obtain ⟨U, hU⟩ := ht
  have htyped : ∀ a ∈ Steps.spineArgs e, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A := by
    rcases htm with htm | htm
    · exact Iface11.rec_args_typedTM hG hrv (by rw [hall]; exact List.mem_singleton_self T) hcT hblk
        hctx.wf hfn he hU (htm hctx.wf hfn hrv he ⟨U, hU⟩)
    · exact htm hctx.wf hfn hrv he ⟨U, hU⟩
  have hargs : ∀ a ∈ Steps.spineArgs e, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A :=
    fun a ha => ⟨hqA a ha, htyped a ha⟩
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
      EraseT PureM (Option Nat)).runPure st tc ⟨decls, view⟩ ps = .ok ((none, st), ps) by
    show Except.ok ((ctorArity? decls c, st), ps) = _; rw [hca], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.findConst? (m := PureM) c) :
      EraseT PureM (Option ConstantInfo)).runPure st tc ⟨decls, view⟩ ps =
        .ok ((some (.recInfo rv), st), ps) by
    show Except.ok ((findConst decls c, st), ps) = _
    rw [show findConst decls c = findDecl decls c from rfl, hrv], ok_bind'] at hrun
  dsimp only at hrun
  have hbnd : ∀ motives' minors', recShape rv.numParams rv.numMotives rv.type
      (cvs.map (·.numFields)) = some (motives', minors') → ∀ mi ∈ minors', ∀ h ∈ mi.ihs,
        h.binders = [] := by
    intro m' mi' hs mi hmi h hh
    rw [hsh] at hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact hbnd0 mi hmi h hh
  exact visitRecNR_spec_idxS hG hRk hQfv (fun m hm x => ih.expr m (by omega) x) hrv
    (by rw [hall]; exact List.mem_singleton_self T) hcT hblk hall hTN rfl
    (RecWhred.recBlock?_single hall hblk).1 hbnd hnsc hlp hfn he ⟨U, hU⟩ hctx hargs hfA hok hR hrun

/-- **The field `recr` of the steps at `HRecQTI` under `HookT`**.
Counterpart: none. -/
theorem stepsNR_recr_natRecTH (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRrec : ∀ st fv, R st fv → (fv.bind fun m => m[``Nat.rec]?) = none)
    (hinj : KernameInj decls) (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    (hcl : ClosedDecls decls) (hm : cfg.nat = .machine)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.name = ``Nat.rec ∧
      rv.all = [``Nat] ∧ ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true)
    (hrecQ : HRecQTI view cfg decls Q) (htm : HookT view cfg E B decls Q)
    (htypR : ∀ e us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const ``Nat.rec us →
      findDecl decls ``Nat.rec = some (.recInfo rv) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
        {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n},
      E[Γ] ⊢ ok → TrM E B lps Γ Δ e t → (∃ T, E[Γ] ⊢ t : T) →
      ∀ x ∈ Steps.spineArgs e, ∃ x', TrM E B lps Γ Δ x x' ∧ ∃ A, E[Γ] ⊢ x' : A)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hfn : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = none) (hca : ctorArity? decls c = none)
    (hrv : findDecl decls c = some (.recInfo rv)) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  have hrun0 := hrun
  have hor2 : (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok true ∧ r = .box ∧ st' = st ∧
      ps' = ps) ∨ (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false ∧
      (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) := by
    cases e with
    | app f a => rw [visitExpr] at hrun; exact oracle_run hrun
    | const c' us' => rw [visitExpr] at hrun; exact oracle_run hrun
    | _ => simp [Lean.Expr.getAppFn] at hfn
  rcases hor2 with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, -⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
      hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
  rcases hrecQ e c us rv tc.locals hq hfn hrv hor with ⟨rfl, hmot, hty⟩ | hS | hS | hS
  · obtain ⟨hr, hall, ivs, cvs, hblk, hstay⟩ := hNR rv hrv
    exact Iface14.exprSpecNR_natRecG hG hRk hRrec hinj hax hcl hm hQfv hQapp ih hrv hnb hci hr hall
      hblk hstay hfn hmot hty (htypR _ us rv tc.locals hq hfn hrv hor) hq hfu he ht hctx hok hR hrun0
  · exact exprSpecNR_recS hG hRk hQfv hQapp ih hfn hci hca hrv hS hq hfu he ht hctx hok hR hrun0
  · by_cases hRS : RecSimple view cfg decls c rv
    · exact exprSpecNR_recS hG hRk hQfv hQapp ih hfn hci hca hrv hRS hq hfu he ht hctx hok hR hrun0
    · exact exprSpecNR_recT1At hG hRk hQfv hQapp ih hfn hci hca hrv hS (htm e c us rv hq hfn hrv hS hRS) hq hfu he
        ht hctx hok hR hrun0
  · exact exprSpecNR_recMI hG hRk hQfv hQapp ih hfn hci hca hrv hS hq hfu he ht hctx hok hR hrun0

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- **The traversal relates the program's term to its erasure by `ErasesMR`**, for a fragment `Q` whose
recursor heads satisfy `HRecQTI`, under `HookT`. Counterpart: MetaRocq's
`erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem erasePureD_travMR_natRZH (hG : CoreEnvM E B P decls view cfg)
    (hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hnx : ∀ c, (c = ``Nat.succ ∨ c = ``Nat.ble ∨ c = `_inhabitedExprDummy ∨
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
    (hQfvapp : Iface14.FvClC Q)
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
    (hsucc : HSuccV E B Q)
    (hnatC : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ)
    (hcl : ClosedDecls decls) (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.name = ``Nat.rec ∧
      rv.all = [``Nat] ∧ ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true)
    (hrecQ : HRecQTI view cfg decls Q) (htm : HookT view cfg E B decls Q) (htypR : HTypRN E B decls Q)
    (hF : FragLAM Q) (hC : FragCasesNV cfg Q)
    (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B) (hO : Iface15.CasesOnOK E B cfg decls Q)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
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
        stepsNR_ctorZSV hG (natRA_keep hinj)
          (fun st fv h => ⟨⟨_, h.1.1.1 ``Nat.add (by simp [natAxNames])⟩, h.2.1⟩) hQfv hQapp hm
          hnatC hz0 hs1 hsucc ih hfn hci hca
      cases := fun ih hc hci => Iface15.stepsNR_cases_of_satC hG (natRA_keep hinj) (fun _ _ h => h.1.1)
        hF hQfv hQfvapp hC hNE hNv hO hinj hm hD hbd ih hc hci
      quot := fun ih hfn hci hca hqv hqs =>
        exprSpecNR_quot hG (natRA_keep hinj) hQfv hQapp ih hfn hci hca hqv hqs
      recr := fun ih hfn hci hca hrv => stepsNR_recr_natRecTH hG (natRA_keep hinj)
        (fun _ _ h => h.1.2) hinj hax hcl hm hQfv hQapp hnb hNR hrecQ htm htypR ih hfn hci hca hrv
      mutDeclStep := fun ih => mutDeclStepNR_axA hG hM hD natRA_none natRA_fixM (natRA_keep hinj) hinj
        (fun st fv c h hc => natR_reg st fv c h.1.1 hc)
        (natR_ax hnx) hm hirr hrax hall hint hdum0 ih }
    hinj hax hm hpa hirr hbd hnpB hdd hq (natRA_declare hG hinj hax hm hpa hirr) he hty hkd hrun
    hns

end

end EraseProof.Machine.Iface12
