import EraseProof.Machine.Iface7.KnAll

/-!
# The fuel induction of the result frame for `noLimbs`

`ResIn.visitExpr_allN`: every run of `visitExpr` at every fuel, from a state whose stored bodies
have no λ named `limbs` (`NoLimbsI`), returns a term without one and keeps `NoLimbsI`, from the
arms of `ResFrame.lean` and `ProjArms.lean` and one premise, the constant-application arm
(`hCA`). There is no bound on the literals of the program.

Counterpart: none (MetaRocq's λ□ has no machine-integer encoding of literals).
-/

open Lean Erasure EraseProof AsmNat Middle.LBoxNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

section
variable {pc : PureCtx} {C : TravCtx → Prop} {I : ErasureState → Prop}

/-- A run that fails at every state. -/
theorem ResIn.of_fail {α : Type} {P : α → Prop} {x : EraseT PureM α}
    (h : ∀ st tc ps, ∃ err, x.runPure st tc pc ps = .error err) : ResIn pc C I P x := by
  intro st tc ps r st' ps' _ _ hr
  obtain ⟨err, he⟩ := h st tc ps
  rw [he] at hr
  cases hr

theorem ResIn.visitExpr_zero {P : LBTerm → Prop} {e : Lean.Expr} :
    ResIn pc C I P (visitExpr (m := PureM) 0 e) := by
  rw [Erasure.visitExpr]
  exact ResIn.throwM _

theorem ResIn.visitAppArgs_zero {P : LBTerm → Prop} {f : LBTerm} {args : Array Lean.Expr} :
    ResIn pc C I P (Erasure.visitAppArgs (m := PureM) 0 f args) := by
  rw [Erasure.visitAppArgs]
  exact ResIn.throwM _

theorem ResIn.visitApp_zero {P : LBTerm → Prop} {e : Lean.Expr} :
    ResIn pc C I P (Erasure.visitApp (m := PureM) 0 e) := by
  rw [Erasure.visitApp]
  exact ResIn.throwM _

theorem ResIn.visitProj_zero {P : LBTerm → Prop} {s : Name} {i : Nat} {e : Lean.Expr} :
    ResIn pc C I P (Erasure.visitProj (m := PureM) 0 s i e) := by
  rw [Erasure.visitProj]
  exact ResIn.throwM _

theorem ResIn.visitLambda_zero {P : LBTerm → Prop} {e : Lean.Expr} :
    ResIn pc C I P (Erasure.visitLambda (m := PureM) 0 e) := by
  rw [Erasure.visitLambda]
  exact ResIn.throwM _

theorem ResIn.visitLet_zero {P : LBTerm → Prop} {e : Lean.Expr} :
    ResIn pc C I P (Erasure.visitLet (m := PureM) 0 e) := by
  rw [Erasure.visitLet]
  exact ResIn.throwM _

theorem ResIn.visitLiteral_zero {P : LBTerm → Prop} {l : Literal} :
    ResIn pc C I P (Erasure.visitLiteral (m := PureM) 0 l) := by
  rw [Erasure.visitLiteral]
  exact ResIn.throwM _

/-- **An application whose head is no constant**, at every positive fuel. -/
theorem ResIn.visitApp_headT {m : Nat} {e : Lean.Expr} (hnc : ∀ c us, e.getAppFn ≠ .const c us)
    (hf : ResIn pc C I (fun r => noLimbs r = true) (visitExpr (m := PureM) m e.getAppFn))
    (ha : ∀ t (args : Array Lean.Expr), noLimbs t = true →
      ResIn pc C I (fun r => noLimbs r = true) (Erasure.visitAppArgs (m := PureM) m t args)) :
    ResIn pc C I (fun r => noLimbs r = true) (Erasure.visitApp (m := PureM) (m + 1) e) := by
  rw [Erasure.visitApp]
  split
  · rename_i c us h
    exact absurd h (hnc c us)
  · rw [FrameM.withApp_eq]
    exact ResIn.bind hf fun t ht => ha t _ ht

/-- **An application whose head is a constant** is the constant-application arm. -/
theorem ResIn.visitApp_constT {P : LBTerm → Prop} {m : Nat} {e : Lean.Expr} {c : Name}
    {us : List Level} (hc : e.getAppFn = .const c us)
    (h : ResIn pc C I P (Erasure.visitConstApp (m := PureM) m e)) :
    ResIn pc C I P (Erasure.visitApp (m := PureM) (m + 1) e) := by
  rw [Erasure.visitApp]
  split
  · exact h
  · rename_i hne
    exact absurd hc (hne c us)

/-- **The fuel induction of the result frame for `noLimbs`**: every run of `visitExpr` returns a
term without a λ named `limbs` and keeps `NoLimbsI`, when the constant-application arm does
(`hCA`). Counterpart: none. -/
theorem ResIn.visitExpr_allN {cfg : ErasureConfig} {σ : EvalEnv} (hnat : cfg.nat = .machine)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hCA : ∀ m, (∀ j ≤ m, ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI
        (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) →
      ∀ e, ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitConstApp (m := PureM) m e)) :
    ∀ n x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (visitExpr (m := PureM) n x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact fun _ => ResIn.visitExpr_zero
    | succ n =>
      intro e
      have happ : ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
          (Erasure.visitApp (m := PureM) n e) := by
        cases n with
        | zero => exact ResIn.visitApp_zero
        | succ m =>
          by_cases hc : ∃ c us, e.getAppFn = .const c us
          · obtain ⟨c, us, hc⟩ := hc
            exact ResIn.visitApp_constT hc (hCA m (fun j hj => ih j (by omega)) e)
          · refine ResIn.visitApp_headT (fun c us h => hc ⟨c, us, h⟩) (ih m (by omega) _) ?_
            intro t args ht
            cases m with
            | zero => exact ResIn.visitAppArgs_zero
            | succ k => exact ResIn.visitAppArgs ht fun a _ => ih k (by omega) a
      refine ResIn.visitExpr_succ (fun _ _ _ => happ) (fun _ _ _ => happ) ?_ ?_ ?_ ?_ ?_
      · intro s i b _
        cases n with
        | zero => exact ResIn.visitProj_zero
        | succ m => exact ResIn.visitProj hdecls hirr hext hnd (ih m (by omega) b)
      · intro d b _
        exact ih n (by omega) b
      · rintro x A b bi rfl
        cases n with
        | zero => exact ResIn.visitLambda_zero
        | succ m => exact ResIn.visitLambda fun y => ih m (by omega) _
      · rintro x A v b nd rfl
        cases n with
        | zero => exact ResIn.visitLet_zero
        | succ m => exact ResIn.visitLet (ih m (by omega) v) fun y => ih m (by omega) _
      · intro l _
        cases n with
        | zero => exact ResIn.visitLiteral_zero
        | succ m => exact ResIn.visitLiteral hnat fun k => ih m (by omega) _

end

/-- **`noLimbsProg` of the eraser's output from the constant-application arm**: the eighth
conjunct of `TravMRStatementFN` without the literal bound, when `visitConstApp` keeps the result
frame and the declare phase leaves stored bodies without a λ named `limbs` (`hdecl`).
Counterpart: none. -/
theorem noLimbsProg_of_constApp {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    {e : Lean.Expr} (hm : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false)
    (hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hCA : ∀ m, (∀ j ≤ m, ∀ x, ResIn ⟨decls, view⟩ (fun tc => tc.config = cfg) NoLimbsI
        (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) →
      ∀ e, ResIn ⟨decls, view⟩ (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitConstApp (m := PureM) m e))
    (hdecl : ∀ u s ps', (declareNatMachineDeps (m := PureM)).runPure {} { «config» := cfg }
      ⟨decls, view⟩ {} = .ok ((u, s), ps') → NoLimbsI s) :
    ∀ (lenv : GlobalDeclarations) (tb : LBTerm) (inl : List Kername),
      erasePureD view cfg decls e = .ok (.untyped lenv (some tb), inl) →
      noLimbsProg (lenv, tb) = true := by
  intro lenv tb inl hrun
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hd, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hres := ResIn.visitExpr_allN (pc := ⟨decls, view⟩) (σ := evalEnvOf view cfg decls) hm rfl
    hirr hext hnd hCA travFuel e _ _ _ _ _ _ rfl (hdecl u st₁ ps₁ hd) hvis
  unfold NoLimbsI at hres
  simp [noLimbsProg, hres.1, hres.2]

end EraseProof.Machine.Iface7
