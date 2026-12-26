import EraseProof.Machine.Iface7.NoLimbsDecl
import EraseProof.Machine.Iface7.KnConstApp

/-!
# The dispatch of the constant-application arm in the result frame for `noLimbs`

`ResIn.visitConstApp`: a run of `visitConstApp` returns a term without a λ named `limbs` and keeps
`NoLimbsI` when the runs of `visitCases`, `visitConstructor`, `visitRec`, the constant step
`visitConst`, `visitExpr` (the quotients' function or argument) and `visitAppArgs` do; the
η-expansion `withAppEtaToMinArity` names its λs by `binderNameOf` (`mkLambda`).
`ResIn.visitExpr_allN4`: the fuel induction of `ResAll.lean` with the constant-application arm
split into these four sub-arms.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat Middle.LBoxNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

section
variable {pc : PureCtx} {I : ErasureState → Prop} {C' : TravCtx → Prop}

/-- `forallMonocular` returns what its continuation returns. -/
theorem ResIn.forallMonocular {cfg : ErasureConfig} {α : Type} {P : α → Prop} {t : Lean.Expr}
    {k : FVarId → Lean.Expr → EraseT PureM α}
    (hk : ∀ y b, ResIn pc (fun tc => tc.config = cfg) I P (k y b)) :
    ResIn pc (fun tc => tc.config = cfg) I P (Erasure.forallMonocular (m := PureM) t k) := by
  unfold Erasure.forallMonocular Erasure.withLocalDecl
  dsimp only
  repeat' with_reducible_and_instances first
    | exact hk _ _
    | exact ResIn.throwM _
    | refine ResIn.read_bind fun _ _ => ?_
    | refine ResIn.bind (Pa := fun _ => True) (ResIn.liftM fun _ => trivial) fun _ _ => ?_
    | refine ResIn.bind (Pa := fun _ => True) (ResIn.pure trivial) fun _ _ => ?_
    | refine ResIn.ite (fun _ => ?_) (fun _ => ?_)
    | refine ResIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) ?_
    | split

theorem ResIn.withAppEtaToMinArity_go {cfg : ErasureConfig} {arity : Nat} {f : Lean.Expr}
    {k : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm}
    (hk : ∀ args, ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true) (k f args)) :
    ∀ (fuel : Nat) (T : Lean.Expr) (args : Array Lean.Expr),
      ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true)
        (Erasure.withAppEtaToMinArity.go (m := PureM) arity k fuel T f args)
  | 0, _, _ => by rw [Erasure.withAppEtaToMinArity.go]; exact ResIn.throwM _
  | fuel + 1, T, args => by
    rw [Erasure.withAppEtaToMinArity.go]
    refine ResIn.ite (fun _ => hk args) fun _ => ResIn.forallMonocular fun y b => ?_
    exact ResIn.bind (ResIn.withAppEtaToMinArity_go hk fuel b _) fun t ht => ResIn.mkLambda ht

/-- **`withAppEtaToMinArity` returns what its continuation returns, under λs named by
`binderNameOf`.** -/
theorem ResIn.withAppEtaToMinArity {cfg : ErasureConfig} {fuel arity : Nat} {e : Lean.Expr}
    {k : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm}
    (hk : ∀ args, ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true)
      (k e.getAppFn args)) :
    ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true)
      (Erasure.withAppEtaToMinArity (m := PureM) fuel e arity k) := by
  rw [Erasure.withAppEtaToMinArity]
  refine ResIn.read_bind fun _ _ => ?_
  refine ResIn.read_bind fun _ _ => ?_
  refine ResIn.bind (Pa := fun _ => True) (ResIn.liftM fun _ => trivial) fun _ _ => ?_
  rw [FrameM.withApp_eq]
  exact ResIn.withAppEtaToMinArity_go hk fuel _ _

/-- **The dispatch of an application whose head is a constant**, for `noLimbs`. Counterpart:
none. -/
theorem ResIn.visitConstApp {cfg : ErasureConfig} {m : Nat} {e : Lean.Expr}
    {c : Name} {us : List Level} (hhead : e.getAppFn = .const c us)
    (hcases : ∀ ci args, ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true)
      (Erasure.visitCases (m := PureM) m ci args))
    (hctor : ∀ args, ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true)
      (Erasure.visitConstructor (m := PureM) m c args))
    (hrec : ∀ r, ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true)
      (Erasure.visitRec (m := PureM) m r e))
    (hconst : ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true)
      (Erasure.visitConst (m := PureM) m (.const c us)))
    (hV : ∀ a, ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true)
      (visitExpr (m := PureM) m a))
    (hA : ∀ t args, noLimbs t = true → ResIn pc (fun tc => tc.config = cfg) I
      (fun r => noLimbs r = true) (Erasure.visitAppArgs (m := PureM) m t args)) :
    ResIn pc (fun tc => tc.config = cfg) I (fun r => noLimbs r = true)
      (Erasure.visitConstApp (m := PureM) (m + 1) e) := by
  rw [Erasure.visitConstApp, FrameM.withApp_eq, hhead]
  dsimp only
  refine ResIn.bind (Pa := fun _ => True) (ResIn.liftM fun _ => trivial) fun o _ => ?_
  split
  · exact ResIn.withAppEtaToMinArity fun args => hcases _ _
  · refine ResIn.bind (Pa := fun _ => True) (ResIn.liftM fun _ => trivial) fun o2 _ => ?_
    split
    · exact ResIn.withAppEtaToMinArity fun args => hctor _
    · refine ResIn.bind (Pa := fun _ => True) (ResIn.liftM fun _ => trivial) fun o3 _ => ?_
      split
      · refine ResIn.withAppEtaToMinArity fun args => ?_
        refine ResIn.bind (Pa := fun _ => True)
          (ResIn.of_invIn (InvIn.getOrFail _ _) fun _ => trivial) fun a _ => ?_
        exact ResIn.bind (hV a) fun t ht => hA t _ ht
      · refine ResIn.withAppEtaToMinArity fun args => ?_
        refine ResIn.bind (Pa := fun _ => True)
          (ResIn.of_invIn (InvIn.getOrFail _ _) fun _ => trivial) fun a _ => ?_
        exact ResIn.bind (hV a) fun t ht => hA t _ ht
      · exact hrec _
      · exact ResIn.bind hconst fun t ht => hA t _ ht

theorem ResIn.visitConstApp_zero {P : LBTerm → Prop} {e : Lean.Expr} :
    ResIn pc C' I P (Erasure.visitConstApp (m := PureM) 0 e) := by
  rw [Erasure.visitConstApp]
  exact ResIn.throwM _

/-- **The fuel induction of the result frame for `noLimbs` with the constant-application arm
split** into `visitCases`, `visitConstructor`, `visitRec` and the constant step `visitConst`.
Counterpart: none. -/
theorem ResIn.visitExpr_allN4 {cfg : ErasureConfig} {σ : EvalEnv} (hnat : cfg.nat = .machine)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hcases : ∀ m, (∀ j ≤ m, ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI
        (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) → ∀ ci args,
      ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitCases (m := PureM) m ci args))
    (hctor : ∀ m, (∀ j ≤ m, ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI
        (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) → ∀ c args,
      ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitConstructor (m := PureM) m c args))
    (hrec : ∀ m, (∀ j ≤ m, ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI
        (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) → ∀ r e,
      ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitRec (m := PureM) m r e))
    (hconst : ∀ m, (∀ j ≤ m, ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI
        (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) → ∀ c us,
      ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitConst (m := PureM) m (.const c us))) :
    ∀ n x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (visitExpr (m := PureM) n x) := by
  refine ResIn.visitExpr_allN hnat hdecls hirr hext hnd fun m ih e => ?_
  cases m with
  | zero => exact ResIn.visitConstApp_zero
  | succ j =>
    by_cases hc : ∃ c us, e.getAppFn = .const c us
    · obtain ⟨c, us, hc⟩ := hc
      have ih' : ∀ i ≤ j, ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI
          (fun r => noLimbs r = true) (visitExpr (m := PureM) i x) := fun i hi => ih i (by omega)
      refine ResIn.visitConstApp hc (hcases j ih') (hctor j ih' c) (hrec j ih' · e)
        (hconst j ih' c us) (ih j (by omega)) fun t args ht => ?_
      cases j with
      | zero => exact ResIn.visitAppArgs_zero
      | succ i => exact ResIn.visitAppArgs ht fun a _ => ih i (by omega) a
    · rw [Erasure.visitConstApp, FrameM.withApp_eq]
      split
      · rename_i heq
        exact absurd ⟨_, _, heq⟩ hc
      · intro st tc ps r st' ps' _ hs hr
        unfold panicWithPosWithDecl _root_.panic _root_.panicCore at hr
        cases hr
        exact ⟨rfl, hs⟩

end

end EraseProof.Machine.Iface7
