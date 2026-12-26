import EraseProof.Machine.Iface4.CtorN
import EraseProof.Machine.Iface4.EtaN

/-!
# The constructor-spine step over `StateOKMX`

A step of the traversal's correctness, for the state invariant `StateOKMX` (with an exception for
`Nat.rec`) and the relations `ErasesMR` (`visitAppN_ctor`, `exprSpecN_ctor`; the versions over
`ErasesM` are in `Trav/M/Ctor.lean`). A constructor spine other than
`Nat.zero` and `Nat.succ` that the oracle keeps is η-expanded to its arity
and erased by `ErasesMR.ctor` (`visitConstructorN_spec`).

Counterpart: the `tConstruct` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`),
rule `erases_tConstruct` (`MR E/Extract.v:106`).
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

/-- **`visitApp` on a constructor spine that the oracle keeps, over `StateOKMX`**
(`visitAppM_ctorI` at `ErasesMR`, without the scope): `visitConstApp`'s constructor
branch, η-expanded by `withAppEtaToMinArity`. Counterpart: MetaRocq's rule `erases_tConstruct`
(`MR E/Extract.v:106`). -/
theorem visitAppN_ctor (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hnatC : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ) {fuel : Nat}
    (ih : ∀ m ≤ fuel, ∀ e, Q e → ExprSpecN E B view cfg decls m e)
    {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (hzs : c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hq : Q e)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hor : Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false)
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
  have hnat : cfg.nat = .machine → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ := fun _ => hzs
  have hnn : cv.induct ≠ ``Nat := fun h => by
    rcases hnatC c cv hc h with rfl | rfl
    · exact hzs.1 rfl
    · exact hzs.2 rfl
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
  -- the inductive is not in `Prop`: the oracle would have erased the spine
  have hnprop : ¬ PropInductive E B cv.induct := by
    intro hprop
    obtain ⟨ι₀, ζ₀, E₀, B₀, η₀, lps₀, Is, Cs, Rs, orders, s₀, k₀, hblk, hcv, hIs⟩ :=
      SrcProof.ctor_mem_block hG.prog (findDecl_eq_some hcP).1
    have hfI := CasesWhred.findDecl_of_nodup hG.prog.fresh hIs
    obtain ⟨-, -, hind, -⟩ := hblk.ctor s₀ k₀
    rw [CasesWhred.name_inductInfo, ← hind, ← hcv] at hfI
    obtain ⟨-, -, -, hcl, -⟩ := hG.deps _ (findDecl_eq_some hc).1
    obtain ⟨ci₁, hci₁⟩ := Option.isSome_iff_exists.mp (hcl cv rfl)
    have h1 := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hci₁
    rw [hfI] at h1
    cases h1
    obtain ⟨-, -, ⟨nn, u, har, hu⟩, -⟩ := hG.phase _ (findDecl_eq_some hci₁).1
    have hu0 : u = .zero := (RegisterInd.propInductive_iff hG.prog hG.wf hfI har
      (hu.imp_right (Or.imp_right fun h => h.1))).1 hprop
    have hpi : (evalEnvOf view cfg decls).propInd cv.induct = true := by
      simp [EvalEnv.propInd, evalEnvOf, hci₁, har, hu0, EvidentZero]
    have hev := SrcProof.ctor_evidentProp hG.prog hG.wf hG.sub hc hpi
    have := Pure.isErasable_ctorProp (σ := evalEnvOf view cfg decls) rfl hc hev
      (by rw [hsp]; exact hor)
    cases this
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
  refine withAppEtaN_spec hG hQfv hc (by simp [specialArity, evalEnvOf, hc]) hpk ?_
    hfn hctx hargs hok he ht hrun
  intro lps' n' Γ' Δ' st₁ st₁' tc' ps₁ ps₁' r' as' hctx' hargs' hlen' hok' _ hrun'

  beta_reduce at hrun'
  cases f2 with
  | zero => rw [visitConstructor] at hrun'; cases hrun'
  | succ g =>
  exact visitConstructorN_spec hG (j := g) (fun m hm => ih m (by omega)) hctx' hargs' hc hlen'
    hnprop hnn hnat hok' hrun'

/-- **The `ctor` step over `StateOKMX`** (`visitExprM_ctor_stepI` at `ErasesMR`,
without the scope): an application or a constant whose head is a constructor and not
a recognized `casesOn` constant, through `visitAppN_ctor`. Reference: the `tConstruct` case of
MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`), rule `erases_tConstruct`
(`MR E/Extract.v:106`). -/
theorem exprSpecN_ctor {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {k : Nat}
    (hG : CoreEnvM E B P decls view cfg) (hQfv : ∀ x, Q (.fvar x))
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hQctor : ∀ e c us, Q e → e.getAppFn = .const c us → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hnatC : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ)
    (ih : ∀ m ≤ fuel, ∀ e, Q e → ExprSpecN E B view cfg decls m e) (hq : Q e)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = some k) :
    ExprSpecN E B view cfg decls (fuel + 1) e := by
  intro lps n Γ Δ tc t he ht st ps r st' ps' hctx hok hrun
  cases e with
  | app f a =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    exact visitAppN_ctor hG hQfv hQapp hnatC ih (hQctor _ c us hq hfn) hfn hci hca hctx hq
      hok he ht hor hrun
  | const c' us' =>
    rw [visitExpr] at hrun
    rcases oracle_run hrun with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, hrun⟩
    · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
        hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
    exact visitAppN_ctor hG hQfv hQapp hnatC ih (hQctor _ c us hq hfn) hfn hci hca hctx hq
      hok he ht hor hrun
  | _ => simp [Lean.Expr.getAppFn] at hfn

end

end EraseProof.Machine.Iface4
