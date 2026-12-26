import EraseProof.Machine.Iface7.ProjArms
import EraseProof.Machine.Iface7.KnTop

/-!
# The runs at fuel `0` and the applications in the invariant frame

`InvIn pc C I x` (`KnFrame.lean`) says that every run of `x` in a context satisfying `C` keeps the
invariant `I` of the state. This file proves it, for an arbitrary invariant, for some arms of
`visitExpr`:

* the visitors at fuel `0`, which fail (`InvIn.visitExpr_zero` and the lemmas after it);
* an application whose head is no constant, from the runs on the head and the arguments
  (`InvIn.visitApp_headT`);
* an application whose head is a constant, from the run of `visitConstApp` (`InvIn.visitApp_constT`).

Counterpart: the `tApp` case of MetaRocq's `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

section
variable {pc : PureCtx} {C : TravCtx → Prop} {I : ErasureState → Prop}

theorem InvIn.visitExpr_zero {e : Lean.Expr} : InvIn pc C I (visitExpr (m := PureM) 0 e) := by
  rw [Erasure.visitExpr]
  exact InvIn.liftM

theorem InvIn.visitAppArgs_zero {f : LBTerm} {args : Array Lean.Expr} :
    InvIn pc C I (Erasure.visitAppArgs (m := PureM) 0 f args) := by
  rw [Erasure.visitAppArgs]
  exact InvIn.liftM

theorem InvIn.visitApp_zero {e : Lean.Expr} : InvIn pc C I (Erasure.visitApp (m := PureM) 0 e) := by
  rw [Erasure.visitApp]
  exact InvIn.liftM

theorem InvIn.visitProj_zero {s : Name} {i : Nat} {e : Lean.Expr} :
    InvIn pc C I (Erasure.visitProj (m := PureM) 0 s i e) := by
  rw [Erasure.visitProj]
  exact InvIn.liftM

theorem InvIn.visitLambda_zero {e : Lean.Expr} :
    InvIn pc C I (Erasure.visitLambda (m := PureM) 0 e) := by
  rw [Erasure.visitLambda]
  exact InvIn.liftM

theorem InvIn.visitLet_zero {e : Lean.Expr} : InvIn pc C I (Erasure.visitLet (m := PureM) 0 e) := by
  rw [Erasure.visitLet]
  exact InvIn.liftM

theorem InvIn.visitLiteral_zero {l : Literal} :
    InvIn pc C I (Erasure.visitLiteral (m := PureM) 0 l) := by
  rw [Erasure.visitLiteral]
  exact InvIn.liftM

/-- **An application whose head is no constant** at every positive fuel: the head's run at the
fuel below and the arguments' fold. -/
theorem InvIn.visitApp_headT {m : Nat} {e : Lean.Expr} (hnc : ∀ c us, e.getAppFn ≠ .const c us)
    (hf : InvIn pc C I (visitExpr (m := PureM) m e.getAppFn))
    (ha : ∀ t (args : Array Lean.Expr), InvIn pc C I (Erasure.visitAppArgs (m := PureM) m t args)) :
    InvIn pc C I (Erasure.visitApp (m := PureM) (m + 1) e) := by
  rw [Erasure.visitApp]
  split
  · rename_i c us h
    exact absurd h (hnc c us)
  · rw [FrameM.withApp_eq]
    exact InvIn.bind hf fun t => ha t _

/-- **An application whose head is a constant** is the constant-application arm at the fuel
below. -/
theorem InvIn.visitApp_constT {m : Nat} {e : Lean.Expr} {c : Name} {us : List Level}
    (hc : e.getAppFn = .const c us)
    (h : InvIn pc C I (Erasure.visitConstApp (m := PureM) m e)) :
    InvIn pc C I (Erasure.visitApp (m := PureM) (m + 1) e) := by
  rw [Erasure.visitApp]
  split
  · exact h
  · rename_i hne
    exact absurd hc (hne c us)

/-- **The fuel induction of the invariant frame for distinct kernames**: every run of `visitExpr`
keeps `KnI` when the constant-application arm does (`hCA`). Counterpart: the induction of
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem InvIn.visitExpr_allK {cfg : ErasureConfig} {σ : EvalEnv} (hnat : cfg.nat = .machine)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hbn : BlockNamesInj σ.decls) (hIB : IndBlocksOK σ.decls)
    (hCA : ∀ m, (∀ j ≤ m, ∀ x, InvIn pc (fun tc => tc.config = cfg) (KnI σ)
        (visitExpr (m := PureM) j x)) →
      ∀ e, InvIn pc (fun tc => tc.config = cfg) (KnI σ) (Erasure.visitConstApp (m := PureM) m e)) :
    ∀ n x, InvIn pc (fun tc => tc.config = cfg) (KnI σ) (visitExpr (m := PureM) n x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact fun _ => InvIn.visitExpr_zero
    | succ n =>
      intro e
      have happ : InvIn pc (fun tc => tc.config = cfg) (KnI σ)
          (Erasure.visitApp (m := PureM) n e) := by
        cases n with
        | zero => exact InvIn.visitApp_zero
        | succ m =>
          by_cases hc : ∃ c us, e.getAppFn = .const c us
          · obtain ⟨c, us, hc⟩ := hc
            exact InvIn.visitApp_constT hc (hCA m (fun j hj => ih j (by omega)) e)
          · refine InvIn.visitApp_headT (fun c us h => hc ⟨c, us, h⟩) (ih m (by omega) _) ?_
            intro t args
            cases m with
            | zero => exact InvIn.visitAppArgs_zero
            | succ k => exact InvIn.visitAppArgs fun a _ => ih k (by omega) a
      refine InvIn.visitExpr_succ (fun _ _ _ => happ) (fun _ _ _ => happ) ?_ ?_ ?_ ?_ ?_
      · intro s i b _
        cases n with
        | zero => exact InvIn.visitProj_zero
        | succ m => exact InvIn.visitProj hdecls hirr hext hbn hIB (ih m (by omega) b)
      · intro d b _
        exact ih n (by omega) b
      · rintro x A b bi rfl
        cases n with
        | zero => exact InvIn.visitLambda_zero
        | succ m => exact InvIn.visitLambda fun y => ih m (by omega) _
      · rintro x A v b nd rfl
        cases n with
        | zero => exact InvIn.visitLet_zero
        | succ m => exact InvIn.visitLet (ih m (by omega) v) fun y => ih m (by omega) _
      · intro l _
        cases n with
        | zero => exact InvIn.visitLiteral_zero
        | succ m => exact InvIn.visitLiteral hnat fun k => ih m (by omega) _

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}

/-- **`NoShadow` of the eraser's output from the constant-application arm**: the premise `hns` of
the assembly holds when `visitConstApp` keeps `KnI` (`noShadow_of_invIn` with
`InvIn.visitExpr_allK`). Counterpart: `fresh_global` (MetaRocq,
`MR common/theories/EnvironmentTyping.v`). -/
theorem noShadow_of_constApp {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    {e : Lean.Expr} (hG : CoreEnvM E B P decls view cfg) (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hirr : cfg.remove_irrel_constr_args = false)
    (hCA : ∀ m, (∀ j ≤ m, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
        (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) j x)) →
      ∀ e, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
        (Erasure.visitConstApp (m := PureM) m e)) :
    ∀ (pr : Program) (inl : List Kername), erasePureD view cfg decls e = .ok (pr, inl) →
      ∀ lenv tb, pr = .untyped lenv tb → NoShadow lenv := by
  have hext : ∀ cn cv, findDecl (evalEnvOf view cfg decls).decls cn = some (.ctorInfo cv) →
      cfg.1 = .preferAxiom → view.isExtern cn = false := by
    intro cn cv hc hcfg
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  exact noShadow_of_invIn hG hinj hax hm hpa hirr
    (InvIn.visitExpr_allK hm rfl hirr hext hG.bn (indBlocksOK_of hG.prog hG.sub) hCA travFuel e)

end

end EraseProof.Machine.Iface7
