import EraseProof.Machine.Iface7.KnAll

/-!
# The η-expansion of a spine in the invariant frame

`InvIn pc C I x` (`KnFrame.lean`) says that every run of `x` in a context satisfying `C` keeps the
invariant `I` of the state. `withAppEtaToMinArity` η-expands the spine of a constant to a given
arity and calls a continuation on the arguments. `InvIn.withAppEtaToMinArity`: it keeps every
invariant that its continuation keeps. `InvIn.visitConstApp_zero`: so does `visitConstApp` at fuel
`0`, which fails.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

section
variable {pc : PureCtx} {I : ErasureState → Prop} {C' : TravCtx → Prop}

/-- `forallMonocular` keeps what its continuation keeps. -/
theorem InvIn.forallMonocular {cfg : ErasureConfig} {α : Type} {t : Lean.Expr}
    {k : FVarId → Lean.Expr → EraseT PureM α}
    (hk : ∀ y b, InvIn pc (fun tc => tc.config = cfg) I (k y b)) :
    InvIn pc (fun tc => tc.config = cfg) I (Erasure.forallMonocular (m := PureM) t k) := by
  unfold Erasure.forallMonocular Erasure.withLocalDecl
  dsimp only
  repeat' with_reducible_and_instances first
    | exact InvIn.pure _
    | exact InvIn.liftM
    | exact hk _ _
    | refine InvIn.read_bind fun _ _ => ?_
    | refine InvIn.bind ?_ fun _ => ?_
    | refine InvIn.ite (fun _ => ?_) (fun _ => ?_)
    | refine InvIn.withReader (C' := fun tc => tc.config = cfg) (fun tc h => h) ?_
    | split

theorem InvIn.withAppEtaToMinArity_go {cfg : ErasureConfig} {arity : Nat} {f : Lean.Expr}
    {k : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm}
    (hk : ∀ args, InvIn pc (fun tc => tc.config = cfg) I (k f args)) :
    ∀ (fuel : Nat) (T : Lean.Expr) (args : Array Lean.Expr),
      InvIn pc (fun tc => tc.config = cfg) I
        (Erasure.withAppEtaToMinArity.go (m := PureM) arity k fuel T f args)
  | 0, _, _ => by rw [Erasure.withAppEtaToMinArity.go]; exact InvIn.liftM
  | fuel + 1, T, args => by
    rw [Erasure.withAppEtaToMinArity.go]
    refine InvIn.ite (fun _ => hk args) fun _ => InvIn.forallMonocular fun y b => ?_
    refine InvIn.bind (InvIn.withAppEtaToMinArity_go hk fuel b _) fun _ => ?_
    unfold Erasure.mkLambda
    exact InvIn.bind InvIn.fvar_to_name fun _ => InvIn.pure _

/-- **`withAppEtaToMinArity` keeps what its continuation keeps.** -/
theorem InvIn.withAppEtaToMinArity {cfg : ErasureConfig} {fuel arity : Nat} {e : Lean.Expr}
    {k : Lean.Expr → Array Lean.Expr → EraseT PureM LBTerm}
    (hk : ∀ args, InvIn pc (fun tc => tc.config = cfg) I (k e.getAppFn args)) :
    InvIn pc (fun tc => tc.config = cfg) I
      (Erasure.withAppEtaToMinArity (m := PureM) fuel e arity k) := by
  rw [Erasure.withAppEtaToMinArity]
  repeat' with_reducible_and_instances first
    | exact InvIn.liftM
    | refine InvIn.read_bind fun _ _ => ?_
    | refine InvIn.bind ?_ fun _ => ?_
  rw [FrameM.withApp_eq]
  exact InvIn.withAppEtaToMinArity_go hk fuel _ _

/-- **The dispatch of an application whose head is a constant** (`visitConstApp`, at every
positive fuel): a run keeps what the runs of `visitCases`, `visitConstructor`, `visitRec`, the
constant step, `visitExpr` (the quotients' function or argument) and `visitAppArgs` keep at the
fuel below. Counterpart: the `tApp`, `tCase`, `tConstruct` cases of `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitConstApp {cfg : ErasureConfig} {m : Nat} {e : Lean.Expr}
    {c : Name} {us : List Level} (hhead : e.getAppFn = .const c us)
    (hcases : ∀ ci args,
      InvIn pc (fun tc => tc.config = cfg) I (Erasure.visitCases (m := PureM) m ci args))
    (hctor : ∀ args,
      InvIn pc (fun tc => tc.config = cfg) I (Erasure.visitConstructor (m := PureM) m c args))
    (hrec : ∀ r, InvIn pc (fun tc => tc.config = cfg) I (Erasure.visitRec (m := PureM) m r e))
    (hconst : InvIn pc (fun tc => tc.config = cfg) I
      (Erasure.visitConst (m := PureM) m (.const c us)))
    (hV : ∀ a, InvIn pc (fun tc => tc.config = cfg) I (visitExpr (m := PureM) m a))
    (hA : ∀ t args, InvIn pc (fun tc => tc.config = cfg) I
      (Erasure.visitAppArgs (m := PureM) m t args)) :
    InvIn pc (fun tc => tc.config = cfg) I (Erasure.visitConstApp (m := PureM) (m + 1) e) := by
  rw [Erasure.visitConstApp, FrameM.withApp_eq, hhead]
  dsimp only
  repeat' with_reducible_and_instances first
    | exact InvIn.liftM
    | exact hrec _
    | exact hcases _ _
    | exact hctor _
    | exact hconst
    | exact hV _
    | exact hA _ _
    | refine InvIn.withAppEtaToMinArity (k := fun _ args => _) fun args => ?_
    | exact InvIn.getOrFail _ _
    | refine InvIn.bind ?_ fun _ => ?_
    | split

theorem InvIn.visitConstApp_zero {e : Lean.Expr} :
    InvIn pc C' I (Erasure.visitConstApp (m := PureM) 0 e) := by
  rw [Erasure.visitConstApp]
  exact InvIn.liftM

/-- **The fuel induction of the invariant frame for distinct kernames with the
constant-application arm split**: every run of `visitExpr` keeps `KnI` when `visitCases`,
`visitConstructor`, `visitRec` and the constant step `visitConst` do, at every fuel at which the
runs of `visitExpr` below do. Counterpart: the induction of `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitExpr_allK4 {cfg : ErasureConfig} {σ : EvalEnv} (hnat : cfg.nat = .machine)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls)
    (hcases : ∀ m, (∀ j ≤ m, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
        (visitExpr (m := PureM) j x)) → ∀ ci args, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
          (Erasure.visitCases (m := PureM) m ci args))
    (hctor : ∀ m, (∀ j ≤ m, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
        (visitExpr (m := PureM) j x)) → ∀ c args, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
          (Erasure.visitConstructor (m := PureM) m c args))
    (hrec : ∀ m, (∀ j ≤ m, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
        (visitExpr (m := PureM) j x)) → ∀ r e, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
          (Erasure.visitRec (m := PureM) m r e))
    (hconst : ∀ m, (∀ j ≤ m, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
        (visitExpr (m := PureM) j x)) → ∀ c us, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
          (Erasure.visitConst (m := PureM) m (.const c us))) :
    ∀ n x, InvIn pc (fun tc => tc.config = cfg) (KnI σ) (visitExpr (m := PureM) n x) := by
  refine InvIn.visitExpr_allK hnat hdecls hirr hext hbn hIB fun m ih e => ?_
  cases m with
  | zero => exact InvIn.visitConstApp_zero
  | succ j =>
    by_cases hc : ∃ c us, e.getAppFn = .const c us
    · obtain ⟨c, us, hc⟩ := hc
      have ih' : ∀ i ≤ j, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
          (visitExpr (m := PureM) i x) := fun i hi => ih i (by omega)
      refine InvIn.visitConstApp hc (hcases j ih') (hctor j ih' c) (hrec j ih' · e)
        (hconst j ih' c us) (ih j (by omega)) fun t args => ?_
      cases j with
      | zero => exact InvIn.visitAppArgs_zero
      | succ i => exact InvIn.visitAppArgs fun a _ => ih i (by omega) a
    · rw [Erasure.visitConstApp, FrameM.withApp_eq]
      split
      · rename_i heq
        exact absurd ⟨_, _, heq⟩ hc
      · intro st tc ps r st' ps' _ hs hr
        unfold panicWithPosWithDecl _root_.panic _root_.panicCore at hr
        cases hr
        exact hs

end

end EraseProof.Machine.Iface7
