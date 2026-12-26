import EraseProof.Machine.Iface7.ConstArm

/-!
# Steps that change no state, in the invariant frame

`InvIn pc C I x` (`KnFrame.lean`) says that every run of `x` in a context satisfying `C` keeps the
invariant `I` of the state. This file proves it, for every invariant, for `getConst` and `panic`,
which do not change the state, and for `visitConstructor` at fuel `0`, which fails.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

section
variable {pc : PureCtx} {C : TravCtx → Prop} {I : ErasureState → Prop}

theorem InvIn.getConstK {n : Name} : InvIn pc C I (Erasure.getConst (m := PureM) n) := by
  intro st tc ps r st' ps' _ hs h
  obtain ⟨rfl, -⟩ := EraseProof.Machine.RunsP.getConst (tc := tc) (pc := pc) ⟨ps, ps', h⟩
  exact hs

theorem InvIn.panicK {msg : String} : InvIn pc C I (_root_.panic msg : EraseT PureM PUnit) := by
  intro st tc ps r st' ps' _ hs h
  unfold _root_.panic _root_.panicCore at h
  cases h
  exact hs

end

section
variable {pc : PureCtx}

/-- **The constructor sub-arm keeps `KnI`** when the arguments' fold, the literal step and the
constant step do. Counterpart: the `tConstruct` case of `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitConstructorK {cfg : ErasureConfig} {σ : EvalEnv} {fuel : Nat} {c : Name}
    {args : Array Lean.Expr} (hdecls : pc.decls = σ.decls)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls)
    (hA : ∀ t (args : Array Lean.Expr), InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitAppArgs (m := PureM) fuel t args))
    (hLit : ∀ l, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitLiteral (m := PureM) fuel l))
    (hconst : ∀ c us, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitConst (m := PureM) fuel (.const c us))) :
    InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (Erasure.visitConstructor (m := PureM) (fuel + 1) c args) := by
  rw [Erasure.visitConstructor]
  dsimp only
  repeat' with_reducible_and_instances first
    | exact InvIn.panicK
    | exact hA _ _
    | exact InvIn.liftM
    | exact InvIn.getOrFail _ _
    | exact hconst _ _
    | exact hLit _
    | refine InvIn.bind_run InvIn.getConstK fun _ _ => ?_
    | refine InvIn.read_bind fun _ _ => ?_
    | refine InvIn.bind ?_ fun _ => ?_
    | refine InvIn.ite (fun _ => ?_) (fun _ => ?_)
    | split
  obtain ⟨_, _, _, _, _, _, hg⟩ := ‹∃ st tc ps st' ps', _ ∧
    (Erasure.getConst (m := PureM) _).runPure st tc pc ps =
      Except.ok ((ConstantInfo.inductInfo _, st'), ps')›
  have hfc := (EraseProof.Machine.RunsP.getConst ⟨_, _, hg⟩).2
  rw [hdecls] at hfc
  have key : ∀ {n : Name} {iv : InductiveVal}, findDecl σ.decls n = some (.inductInfo iv) →
      findDecl σ.decls iv.name = some (.inductInfo iv) := by
    intro n iv h
    have hn : iv.name = n := (findDecl_eq_some h).2
    rw [hn]
    exact h
  exact InvIn.register_inductiveB hdecls hirr hext hbn hIB (key hfc)

end

section
variable {pc : PureCtx}

theorem InvIn.visitConstructor_zero {C : TravCtx → Prop} {I : ErasureState → Prop} {c : Name}
    {args : Array Lean.Expr} : InvIn pc C I (Erasure.visitConstructor (m := PureM) 0 c args) := by
  rw [Erasure.visitConstructor]
  exact InvIn.liftM

/-- **The fuel induction of the invariant frame for distinct kernames with three premises
left**: `visitCases`, `visitRec`, and `visitMutual` from states without the constant (the
constructor sub-arm is `InvIn.visitConstructorK`, the constant step `InvIn.visitConstI`).
Counterpart: the induction of `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitExpr_allK3 {cfg : ErasureConfig} {σ : EvalEnv} (hnat : cfg.nat = .machine)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls)
    (hcases : ∀ m, (∀ j ≤ m, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
        (visitExpr (m := PureM) j x)) → ∀ ci args, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
          (Erasure.visitCases (m := PureM) m ci args))
    (hrec : ∀ m, (∀ j ≤ m, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
        (visitExpr (m := PureM) j x)) → ∀ r e, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
          (Erasure.visitRec (m := PureM) m r e))
    (hmut : ∀ i, (∀ j ≤ i, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
        (visitExpr (m := PureM) j x)) → ∀ c st tc ps st' ps', tc.config = cfg → KnI σ st →
      st.constants[c]? = none →
      (visitMutual (m := PureM) i c).runPure st tc pc ps = .ok (((), st'), ps') → KnI σ st') :
    ∀ n x, InvIn pc (fun tc => tc.config = cfg) (KnI σ) (visitExpr (m := PureM) n x) := by
  have hconst : ∀ m, (∀ j ≤ m, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
      (visitExpr (m := PureM) j x)) → ∀ c us, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
        (Erasure.visitConst (m := PureM) m (.const c us)) :=
    fun m ih c us => InvIn.visitConstI fun i hi st tc ps st' ps' hC hs hn hv =>
      hmut i (fun j hj => ih j (by omega)) c st tc ps st' ps' hC hs hn hv
  refine InvIn.visitExpr_allK4 hnat hdecls hirr hext hbn hIB hcases ?_ hrec hconst
  intro m ih c args
  cases m with
  | zero => exact InvIn.visitConstructor_zero
  | succ k =>
    refine InvIn.visitConstructorK hdecls hirr hext hbn hIB (fun t args => ?_) (fun l => ?_)
      (hconst k fun j hj => ih j (by omega))
    · cases k with
      | zero => exact InvIn.visitAppArgs_zero
      | succ i => exact InvIn.visitAppArgs fun a _ => ih i (by omega) a
    · cases k with
      | zero => exact InvIn.visitLiteral_zero
      | succ i => exact InvIn.visitLiteral hnat fun n => ih i (by omega) _

end

end EraseProof.Machine.Iface7
